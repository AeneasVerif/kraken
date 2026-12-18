/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Unified Exact-`LkRcAcc` HashMap & PSet Externs
(`SingleFile/UnivTcCicUnifiedWpCache`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of ALL `6` HashMap & PSet
externs over `SfUnifiedTcInvAt` with exact `LkRcAcc` ST refcount accounting and 19-rule
`IsDefEqCastB` — **ZERO `SfMapEvictSafe`**, **ZERO `LkDecDropSafe`**!:

1. **`sfu_mapInsert_spec` & `sfu_mapInsert_ok`**: real compiled `lk_expr_map_insert` backed by
   `lkExprMapInsertRcLiveSpec lkDecExtCoreSpec` (rehash preserves `sfMapSlotRc` identically;
   empty-slot uses `sfTcCaches_mapRc_update_empty`; overwrite transfers exact ownership via
   `sfTcCaches_mapRc_update_overwrite` and calls `sfu_lk_dec_spec` unconditionally!).
2. **`sfu_mapFind_spec`, `sfu_mapFind_whnf_sound`, `sfu_mapFind_infer_sound`,
   `sfu_mapFind_infer_sort_sound`**: real compiled `lk_expr_map_find` on all `5` cache slots
   returning 19-rule `IsDefEqCastB` / `SfTcInferPostCastB` / sort-boundary `LiveExprIn`.
3. **`sfu_psetInsert_ok` & `sfu_psetContains_defEq_sound`**: real compiled `lk_expr_pset_insert`
   (absorbing permanent pair-set refs into `R_pin`, leaving caller `(R, A, F)` untouched) and
   `lk_expr_pset_contains` (symmetric 19-rule `IsDefEqCastB`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpCache leaked arch imports: {arch.toList}"

/-! ## 0. Private Cache-Slot, Buffer-Disjointness, & Exact-RC Helpers -/

private def lkZoneCore_cast_ext_c {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 e2 0 := h ▸ w

private theorem lkZoneCore_cast_ext_fields_c {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    (lkZoneCore_cast_ext_c h w).regs = w.regs ∧ (lkZoneCore_cast_ext_c h w).live = w.live ∧
    (lkZoneCore_cast_ext_c h w).rm = w.rm ∧ (lkZoneCore_cast_ext_c h w).addrs = w.addrs ∧
    (lkZoneCore_cast_ext_c h w).dsRest = w.dsRest ∧
    (lkZoneCore_cast_ext_c h w).dsCapBytes = w.dsCapBytes := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sfu_heapState_incAtN {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o) :
    H ⊆_heap H.incAtN x 1 ∧ LkHeapWf (H.incAtN x 1) ∧ LkHeapNoDanglingH (H.incAtN x 1) ∧
    LkHeapTcWf M (H.incAtN x 1) ∧ LkHeapMpzWf (H.incAtN x 1) ∧
    LkHeapMpzBoundWf (H.incAtN x 1) ∧
    (∀ p o, (H.incAtN x 1) p = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_incAtN H x 1
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN x 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hpayOf : ∀ p o, (H.incAtN x 1) p = some o → ∃ o0, H p = some o0 ∧ o.pay = o0.pay := by
    intro p o hp; unfold LkHeapMap.incAtN at hp
    cases hx : H x with
    | none => rw [hx] at hp; exact ⟨o, hp, rfl⟩
    | some ox =>
      rw [hx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
        subst hp; exact ⟨ox, hx, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o, hp, rfl⟩
  refine ⟨hle,
    fun p o hp => let ⟨o0, h0, _⟩ := hpayOf p o hp; hwf p o0 h0,
    fun p o hp c hc => let ⟨o0, h0, hpay⟩ := hpayOf p o hp; hup c (hnd p o0 h0 c (hpay ▸ hc)),
    lkHeapTcWf_incAtN htc x 1,
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpz p o0 a s d ls c h0 (hpeq ▸ hpay),
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpzB p o0 a s d ls c h0 (hpeq ▸ hpay),
    lkObjCsSzWf_incAtN hcs0 x 1⟩

private theorem sfu_slot_entryOk_exprs {InBound bud env oc lkenv lps vVal fvSt H k val}
    (slot : SfCacheSlot)
    (h : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot k val) :
    (∃ kE, LiveExprIn H k kE) ∧ (∃ vE, LiveExprIn H val vE) := by
  cases slot <;> (rcases h with ⟨kE, vE, hk, hv, _⟩; exact ⟨⟨kE, hk⟩, ⟨vE, hv⟩⟩)

private theorem sfu_slot_entryOk_mono {InBound bud env oc lkenv lps vVal fvSt H H' k val}
    (slot : SfCacheSlot) (hle : H ⊆_heap H')
    (h : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot k val) :
    SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H' slot k val := by
  cases slot with
  | infer =>
    rcases h with ⟨kE, vE, hk, hv, hp⟩
    exact ⟨kE, vE, liveExprIn_mono hle hk, liveExprIn_mono hle hv,
      fun Δ hc hfv hlc hpre => (hp Δ hc hfv hlc hpre).mono_on hle.to_on (heapClosed_true H) trivial⟩
  | inferOnly =>
    rcases h with ⟨kE, vE, hk, hv, hsort, hor⟩
    exact ⟨kE, vE, liveExprIn_mono hle hk, liveExprIn_mono hle hv,
      fun uE hst => liveExprIn_mono hle (hsort uE hst),
      hor.imp
        (fun hp Δ hc hfv hlc hpre =>
          (hp Δ hc hfv hlc hpre).mono_on hle.to_on (heapClosed_true H) trivial)
        (fun ⟨uE, u', hs, hu, hvS⟩ => ⟨uE, u', hs, hu, liveExprIn_mono hle hvS⟩)⟩
  | whnf | whnfCore | unfold =>
    rcases h with ⟨kE, vE, hk, hv, hlc, hp⟩
    exact ⟨kE, vE, liveExprIn_mono hle hk, liveExprIn_mono hle hv, hlc, hp⟩

private theorem sfu_psetSlot_entryOk_mono {InBound bud env oc lkenv lps vVal fvSt H H' a b}
    (slot : SfPsetSlot) (hle : H ⊆_heap H')
    (h : SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot a b) :
    SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H' slot a b := by
  cases slot with
  | defEq =>
    rcases h with ⟨aE, bE, ha, hb, hp⟩
    exact ⟨aE, bE, liveExprIn_mono hle ha, liveExprIn_mono hle hb, hp⟩
  | fail =>
    exact ⟨let ⟨aE, ha⟩ := h.1; ⟨aE, liveExprIn_mono hle ha⟩,
           let ⟨bE, hb⟩ := h.2; ⟨bE, liveExprIn_mono hle hb⟩⟩

private theorem sfu_psetSlot_entryOk_symm {InBound bud env oc lkenv lps vVal fvSt H a b}
    (slot : SfPsetSlot)
    (h : SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot a b) :
    SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot b a := by
  cases slot with
  | defEq =>
    rcases h with ⟨aE, bE, ha, hb, hp⟩
    exact ⟨bE, aE, hb, ha, fun Δ x y A hc hcx hcy htr hxT =>
      hp Δ x y A hc hcy hcx (htr.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
        hxT⟩
  | fail => exact ⟨h.2, h.1⟩

private theorem sfu_getMap_wf {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (slot : SfCacheSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    (sfGetMap cs slot).Wf ∧ SfMapState01 (sfGetMap cs slot).es ∧
      SfMapSemOk (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
        (sfGetMap cs slot).es := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    _, _, _, _, _, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›⟩

private theorem sfu_getPset_wf {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (slot : SfPsetSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    (sfGetPset cs slot).Wf ∧
      SfPsetSemOk (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
        (sfGetPset cs slot).es ∧
      (∀ e ∈ (sfGetPset cs slot).es, e.state ≠ 0#64 →
        HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w6, s6, r6, w7, s7, r7⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›⟩

private theorem sfu_wf_setMap {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hW' : ms'.Wf) (hZ' : SfMapState01 ms'.es)
    (hS' : SfMapSemOk
      (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot) ms'.es) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin (sfSetMap cs slot ms') := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, s6, r6, w7, s7, r7⟩
  cases slot <;> dsimp only [sfSetMap]
  · exact ⟨hW', hZ', hS', w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5, w6, s6, r6, w7, s7, r7⟩
  · exact ⟨w1, z1, s1, hW', hZ', hS', w3, z3, s3, w4, z4, s4, w5, z5, s5, w6, s6, r6, w7, s7, r7⟩
  · exact ⟨w1, z1, s1, w2, z2, s2, hW', hZ', hS', w4, z4, s4, w5, z5, s5, w6, s6, r6, w7, s7, r7⟩
  · exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, hW', hZ', hS', w5, z5, s5, w6, s6, r6, w7, s7, r7⟩
  · exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, hW', hZ', hS', w6, s6, r6, w7, s7, r7⟩

private theorem sfu_wf_setPset {InBound bud env oc lkenv lps vVal fvSt H R_pin cs}
    (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hW' : ps'.Wf)
    (hS' : SfPsetSemOk
      (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot) ps'.es)
    (hR' : ∀ e ∈ ps'.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin (sfSetPset cs slot ps') := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, s6, r6, w7, s7, r7⟩
  cases slot <;> dsimp only [sfSetPset]
  · exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5, hW', hS', hR', w7, s7, r7⟩
  · exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5, w6, s6, r6, hW', hS', hR'⟩

private theorem mapBufFoot_mem_base_c {ms : SfMapState} (hw : ms.Wf) (hne : ms.entries ≠ 0#64)
    {m : Mem 64} (hm : lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap m) :
    ms.entries ∈ m := by
  unfold lkExprMapBufFoot at hm; rw [ite_eq_right hne] at hm
  have hcap0 : ms.cap ≠ 0#64 := fun h => hne (hw.2.1.mpr h)
  have hpos : 0 < ms.es.length := by
    rw [(hw.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
  cases hes : ms.es with
  | nil => rw [hes] at hpos; simp at hpos
  | cons hd tl =>
    rw [hes] at hm; unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at hm
    exact sep_mem_of_left
      (by fperm hm : (cell64 ms.entries hd.key ⋆ _) _) (fun _ => cell64_mem_base)

private theorem psetBufFoot_mem_base_c {ps : SfPsetState} (hw : ps.Wf) (hne : ps.entries ≠ 0#64)
    {m : Mem 64} (hm : lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap m) :
    ps.entries ∈ m := by
  unfold lkExprPsetBufFoot at hm; rw [ite_eq_right hne] at hm
  have hcap0 : ps.cap ≠ 0#64 := fun h => hne (hw.2.1.mpr h)
  have hpos : 0 < ps.es.length := by
    rw [(hw.2.2.2 hne).1]; exact Nat.pos_of_ne_zero fun h => hcap0 (BitVec.eq_of_toNat_eq h)
  cases hes : ps.es with
  | nil => rw [hes] at hpos; simp at hpos
  | cons hd tl =>
    rw [hes] at hm; unfold lkExprPsetEntriesMem LkExprPairEntryVal.atPtr at hm
    exact sep_mem_of_left
      (by fperm hm : (cell64 ps.entries hd.a ⋆ _) _) (fun _ => cell64_mem_base)

private theorem sep_mem_ne_c {P1 P2 F : Mem 64 → Prop} {p1 p2 : BitVec 64} {m : Mem 64}
    (h1 : ∀ mA, P1 mA → p1 ∈ mA) (h2 : ∀ mB, P2 mB → p2 ∈ mB)
    (hm : (P1 ⋆ P2 ⋆ F) m) : p1 ≠ p2 := by
  obtain ⟨mA, mBC, _, hd1, hA, hBC⟩ := sep_iff.mp (by fperm hm : (P1 ⋆ (P2 ⋆ F)) m)
  obtain ⟨mB, mC, hu2, _, hB, _⟩ := sep_iff.mp hBC
  intro heq; subst heq
  have hIn1 := h1 mA hA
  have hIn2 : p1 ∈ mBC := by
    rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl (h2 mB hB)
  have hInt : p1 ∈ mA.inter mBC := by
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hIn1, hIn2⟩
  rw [hd1] at hInt; exact Std.ExtHashMap.not_mem_empty hInt

private theorem sfu_bufs_disj_pairs {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) :
    let e1 := cs.mInfer.entries; let e2 := cs.mInferOnly.entries
    let e3 := cs.mWhnf.entries; let e4 := cs.mWhnfCore.entries
    let e5 := cs.mUnfold.entries; let e6 := cs.pDefEq.entries; let e7 := cs.pFail.entries
    (e1 ≠ 0#64 → e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e1 ≠ e5 ∧ e1 ≠ e6 ∧ e1 ≠ e7) ∧
    (e2 ≠ 0#64 → e2 ≠ e1 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ e5 ∧ e2 ≠ e6 ∧ e2 ≠ e7) ∧
    (e3 ≠ 0#64 → e3 ≠ e1 ∧ e3 ≠ e2 ∧ e3 ≠ e4 ∧ e3 ≠ e5 ∧ e3 ≠ e6 ∧ e3 ≠ e7) ∧
    (e4 ≠ 0#64 → e4 ≠ e1 ∧ e4 ≠ e2 ∧ e4 ≠ e3 ∧ e4 ≠ e5 ∧ e4 ≠ e6 ∧ e4 ≠ e7) ∧
    (e5 ≠ 0#64 → e5 ≠ e1 ∧ e5 ≠ e2 ∧ e5 ≠ e3 ∧ e5 ≠ e4 ∧ e5 ≠ e6 ∧ e5 ≠ e7) ∧
    (e6 ≠ 0#64 → e6 ≠ e1 ∧ e6 ≠ e2 ∧ e6 ≠ e3 ∧ e6 ≠ e4 ∧ e6 ≠ e5 ∧ e6 ≠ e7) ∧
    (e7 ≠ 0#64 → e7 ≠ e1 ∧ e7 ≠ e2 ∧ e7 ≠ e3 ∧ e7 ≠ e4 ∧ e7 ≠ e5 ∧ e7 ≠ e6) := by
  rcases hcs with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, w7, _, _⟩
  let b1 := lkExprMapBufFoot cs.mInfer.entries cs.mInfer.cap cs.mInfer.es cs.mInfer.allocCap
  let b2 := lkExprMapBufFoot cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.es
    cs.mInferOnly.allocCap
  let b3 := lkExprMapBufFoot cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.es cs.mWhnf.allocCap
  let b4 := lkExprMapBufFoot cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.es
    cs.mWhnfCore.allocCap
  let b5 := lkExprMapBufFoot cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.es cs.mUnfold.allocCap
  let b6 := lkExprPsetBufFoot cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.es cs.pDefEq.allocCap
  let b7 := lkExprPsetBufFoot cs.pFail.entries cs.pFail.cap cs.pFail.es cs.pFail.allocCap
  have hb' : ∃ Rh, (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh) m := by
    unfold SfTcCaches.mem SfMapState.mem SfPsetState.mem at hm
    exact ⟨_, by dsimp only [b1, b2, b3, b4, b5, b6, b7]; fperm hm⟩
  obtain ⟨Rh, hb⟩ := hb'
  have mm : ∀ {m1 m2 : SfMapState}, m1.Wf → m2.Wf →
      (∃ F, (lkExprMapBufFoot m1.entries m1.cap m1.es m1.allocCap ⋆
        lkExprMapBufFoot m2.entries m2.cap m2.es m2.allocCap ⋆ F) m) →
      m1.entries ≠ 0#64 → m1.entries ≠ m2.entries := fun {m1 m2} hw1 hw2 ⟨F, hsep⟩ h1 => by
    by_cases h2 : m2.entries = 0#64
    · rw [h2]; exact h1
    · exact sep_mem_ne_c (fun _ => mapBufFoot_mem_base_c hw1 h1)
        (fun _ => mapBufFoot_mem_base_c hw2 h2) hsep
  have mp : ∀ {m1 : SfMapState} {p2 : SfPsetState}, m1.Wf → p2.Wf →
      (∃ F, (lkExprMapBufFoot m1.entries m1.cap m1.es m1.allocCap ⋆
        lkExprPsetBufFoot p2.entries p2.cap p2.es p2.allocCap ⋆ F) m) →
      m1.entries ≠ 0#64 → m1.entries ≠ p2.entries := fun {m1 p2} hw1 hw2 ⟨F, hsep⟩ h1 => by
    by_cases h2 : p2.entries = 0#64
    · rw [h2]; exact h1
    · exact sep_mem_ne_c (fun _ => mapBufFoot_mem_base_c hw1 h1)
        (fun _ => psetBufFoot_mem_base_c hw2 h2) hsep
  have pp : ∀ {p1 p2 : SfPsetState}, p1.Wf → p2.Wf →
      (∃ F, (lkExprPsetBufFoot p1.entries p1.cap p1.es p1.allocCap ⋆
        lkExprPsetBufFoot p2.entries p2.cap p2.es p2.allocCap ⋆ F) m) →
      p1.entries ≠ 0#64 → p1.entries ≠ p2.entries := fun {p1 p2} hw1 hw2 ⟨F, hsep⟩ h1 => by
    by_cases h2 : p2.entries = 0#64
    · rw [h2]; exact h1
    · exact sep_mem_ne_c (fun _ => psetBufFoot_mem_base_c hw1 h1)
        (fun _ => psetBufFoot_mem_base_c hw2 h2) hsep
  have d12 := mm w1 w2 ⟨b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d13 := mm w1 w3 ⟨b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d14 := mm w1 w4 ⟨b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d15 := mm w1 w5 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d16 := mp w1 w6 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d17 := mp w1 w7 ⟨b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb⟩
  have d23 := mm w2 w3 ⟨b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d24 := mm w2 w4 ⟨b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d25 := mm w2 w5 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d26 := mp w2 w6 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d27 := mp w2 w7 ⟨b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb⟩
  have d34 := mm w3 w4 ⟨b1 ⋆ b2 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d35 := mm w3 w5 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d36 := mp w3 w6 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d37 := mp w3 w7 ⟨b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb⟩
  have d45 := mm w4 w5 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b6 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d46 := mp w4 w6 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d47 := mp w4 w7 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ Rh, by fperm hb⟩
  have d56 := mp w5 w6 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh, by fperm hb⟩
  have d57 := mp w5 w7 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ Rh, by fperm hb⟩
  have d67 := pp w6 w7 ⟨b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh, by fperm hb⟩
  have sym : ∀ {a b : BitVec 64}, (a ≠ 0#64 → a ≠ b) → (b ≠ 0#64 → b ≠ a) :=
    fun h hb heq => h (heq ▸ hb) heq.symm
  exact
    ⟨fun h => ⟨d12 h, d13 h, d14 h, d15 h, d16 h, d17 h⟩,
     fun h => ⟨sym d12 h, d23 h, d24 h, d25 h, d26 h, d27 h⟩,
     fun h => ⟨sym d13 h, sym d23 h, d34 h, d35 h, d36 h, d37 h⟩,
     fun h => ⟨sym d14 h, sym d24 h, sym d34 h, d45 h, d46 h, d47 h⟩,
     fun h => ⟨sym d15 h, sym d25 h, sym d35 h, sym d45 h, d56 h, d57 h⟩,
     fun h => ⟨sym d16 h, sym d26 h, sym d36 h, sym d46 h, sym d56 h, d67 h⟩,
     fun h => ⟨sym d17 h, sym d27 h, sym d37 h, sym d47 h, sym d57 h, sym d67 h⟩⟩

private theorem sfu_bufLive_get_map {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hne : (sfGetMap cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetMap cs slot).entries = some (sfGetMap cs slot).allocCap := by
  have hd := sfu_bufs_disj_pairs hcs hm
  have hstep : ∀ {ext : AllocMap} {p q : BitVec 64} {c : Nat},
      (p ≠ 0#64 → q ≠ p) → (if p = 0#64 then ext else AllocMap.insert ext p c) q = ext q := by
    intro ext p q c hne'; by_cases hp : p = 0#64
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; simp [AllocMap.insert, hne' hp]
  cases slot <;> dsimp only [sfGetMap, SfTcCaches.bufLive] at hne ⊢
  · obtain ⟨h12, h13, h14, h15, h16, h17⟩ := hd.1 hne
    rw [hstep (fun _ => h17), hstep (fun _ => h16), hstep (fun _ => h15), hstep (fun _ => h14),
      hstep (fun _ => h13), hstep (fun _ => h12), ite_eq_right hne]; simp [AllocMap.insert]
  · obtain ⟨_, h23, h24, h25, h26, h27⟩ := hd.2.1 hne
    rw [hstep (fun _ => h27), hstep (fun _ => h26), hstep (fun _ => h25), hstep (fun _ => h24),
      hstep (fun _ => h23), ite_eq_right hne]; simp [AllocMap.insert]
  · obtain ⟨_, _, h34, h35, h36, h37⟩ := hd.2.2.1 hne
    rw [hstep (fun _ => h37), hstep (fun _ => h36), hstep (fun _ => h35), hstep (fun _ => h34),
      ite_eq_right hne]; simp [AllocMap.insert]
  · obtain ⟨_, _, _, h45, h46, h47⟩ := hd.2.2.2.1 hne
    rw [hstep (fun _ => h47), hstep (fun _ => h46), hstep (fun _ => h45), ite_eq_right hne]
    simp [AllocMap.insert]
  · obtain ⟨_, _, _, _, h56, h57⟩ := hd.2.2.2.2.1 hne
    rw [hstep (fun _ => h57), hstep (fun _ => h56), ite_eq_right hne]; simp [AllocMap.insert]

private theorem sfu_bufLive_get_pset {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfPsetSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hne : (sfGetPset cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetPset cs slot).entries = some (sfGetPset cs slot).allocCap := by
  have hd := sfu_bufs_disj_pairs hcs hm
  have hstep : ∀ {ext : AllocMap} {p q : BitVec 64} {c : Nat},
      (p ≠ 0#64 → q ≠ p) → (if p = 0#64 then ext else AllocMap.insert ext p c) q = ext q := by
    intro ext p q c hne'; by_cases hp : p = 0#64
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; simp [AllocMap.insert, hne' hp]
  cases slot <;> dsimp only [sfGetPset, SfTcCaches.bufLive] at hne ⊢
  · obtain ⟨_, _, _, _, _, h67⟩ := hd.2.2.2.2.2.1 hne
    rw [hstep (fun _ => h67), ite_eq_right hne]; simp [AllocMap.insert]
  · rw [ite_eq_right hne]; simp [AllocMap.insert]

private def sfuBufLiveList : List (BitVec 64 × Nat) → AllocMap
  | [] => AllocMap.empty
  | (b, c) :: tl => if b = 0#64 then sfuBufLiveList tl else AllocMap.insert (sfuBufLiveList tl) b c

private theorem sfuBufLiveList_none_of_not_mem :
    ∀ {xs : List (BitVec 64 × Nat)} {q : BitVec 64},
      (∀ x ∈ xs, x.1 ≠ q) → sfuBufLiveList xs q = none
  | [], _, _ => rfl
  | (b, c) :: tl, q, hall => by
    unfold sfuBufLiveList; by_cases hb : b = 0#64
    · rw [ite_eq_left hb]
      exact sfuBufLiveList_none_of_not_mem fun x hx => hall x (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right hb, AllocMap.insert_ne _ (Ne.symm (hall (b, c) List.mem_cons_self))]
      exact sfuBufLiveList_none_of_not_mem fun x hx => hall x (List.mem_cons_of_mem _ hx)

private theorem sfuBufLiveList_not_mem_of_none :
    ∀ {xs : List (BitVec 64 × Nat)} {q : BitVec 64},
      q ≠ 0#64 → sfuBufLiveList xs q = none → ∀ x ∈ xs, x.1 ≠ q
  | [], _, _, _, _, h => nomatch h
  | (b, c) :: tl, q, hq0, hn, x, hx => by
    unfold sfuBufLiveList at hn; by_cases hb : b = 0#64
    · rw [ite_eq_left hb] at hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fun h => hq0 (h.symm.trans hb)
      · exact sfuBufLiveList_not_mem_of_none hq0 hn x hx'
    · rw [ite_eq_right hb] at hn
      have hqb : q ≠ b := fun h => by subst h; simp [AllocMap.insert] at hn
      rw [AllocMap.insert_ne _ hqb] at hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Ne.symm hqb
      · exact sfuBufLiveList_not_mem_of_none hq0 hn x hx'

private theorem sfuBufLiveList_swap {pre post : List (BitVec 64 × Nat)}
    {oldB newB : BitVec 64} {oldC newC : Nat} (hneNew : newB ≠ 0#64)
    (hNewNone : sfuBufLiveList (pre ++ (oldB, oldC) :: post) newB = none)
    (hOldDisj : oldB ≠ 0#64 → (∀ x ∈ pre, x.1 ≠ oldB) ∧ (∀ x ∈ post, x.1 ≠ oldB)) :
    sfuBufLiveList (pre ++ (newB, newC) :: post) =
      if oldB = 0#64 then AllocMap.insert (sfuBufLiveList (pre ++ (oldB, oldC) :: post)) newB newC
      else (AllocMap.insert (sfuBufLiveList (pre ++ (oldB, oldC) :: post)) newB newC).erase
        oldB := by
  have hNotNew := sfuBufLiveList_not_mem_of_none hneNew hNewNone
  have hOldNeNew : oldB ≠ newB := hNotNew (oldB, oldC) (by simp)
  induction pre with
  | nil =>
    funext q; simp only [List.nil_append, sfuBufLiveList, ite_eq_right hneNew]
    by_cases hqn : q = newB
    · subst hqn; simp only [AllocMap.insert_self]
      by_cases ho : oldB = 0#64
      · rw [ite_eq_left ho, AllocMap.insert_self]
      · rw [ite_eq_right ho, AllocMap.erase_ne _ hOldNeNew.symm, AllocMap.insert_self]
    · rw [AllocMap.insert_ne _ hqn]
      by_cases ho : oldB = 0#64
      · rw [ite_eq_left ho, ite_eq_left ho, AllocMap.insert_ne _ hqn]
      · rw [ite_eq_right ho, ite_eq_right ho]
        by_cases hqo : q = oldB
        · subst hqo; rw [AllocMap.erase_self]
          exact sfuBufLiveList_none_of_not_mem (hOldDisj ho).2
        · rw [AllocMap.erase_ne _ hqo, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqo]
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩
    have hNewTl : sfuBufLiveList (tl ++ (oldB, oldC) :: post) newB = none :=
      sfuBufLiveList_none_of_not_mem fun x hx => hNotNew x (List.mem_cons_of_mem _ hx)
    have hih := ih hNewTl (fun ho => ⟨fun x hx => (hOldDisj ho).1 x (List.mem_cons_of_mem _ hx),
      (hOldDisj ho).2⟩) (fun x hx => hNotNew x (List.mem_cons_of_mem _ hx))
    have hbn : b ≠ newB := hNotNew (b, c) List.mem_cons_self
    funext q; simp only [List.cons_append, sfuBufLiveList]
    by_cases hb0 : b = 0#64
    · rw [ite_eq_left hb0, ite_eq_left hb0, hih]
    · rw [ite_eq_right hb0, ite_eq_right hb0]
      by_cases hqb : q = b
      · subst hqb; rw [AllocMap.insert_self]
        by_cases ho : oldB = 0#64
        · rw [ite_eq_left ho, AllocMap.insert_ne _ hbn, AllocMap.insert_self]
        · have hbo : q ≠ oldB := (hOldDisj ho).1 (q, c) List.mem_cons_self
          rw [ite_eq_right ho, AllocMap.erase_ne _ hbo, AllocMap.insert_ne _ hbn,
            AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqb, hih]
        by_cases ho : oldB = 0#64
        · rw [ite_eq_left ho, ite_eq_left ho]
          by_cases hqn : q = newB
          · subst hqn; simp [AllocMap.insert]
          · rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqb]
        · rw [ite_eq_right ho, ite_eq_right ho]
          by_cases hqo : q = oldB
          · subst hqo; simp [AllocMap.erase]
          · rw [AllocMap.erase_ne _ hqo, AllocMap.erase_ne _ hqo]
            by_cases hqn : q = newB
            · subst hqn; simp [AllocMap.insert]
            · rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqb]

private theorem sfu_bufLive_swap_map {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hneNew : ms'.entries ≠ 0#64)
    (hNewNotIn : cs.bufLive ms'.entries = none) :
    (sfSetMap cs slot ms').bufLive =
      if (sfGetMap cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ms'.entries ms'.allocCap
      else (AllocMap.insert cs.bufLive ms'.entries ms'.allocCap).erase
        (sfGetMap cs slot).entries := by
  have hd := sfu_bufs_disj_pairs hcs hm
  cases slot
  · exact sfuBufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
               (cs.mWhnf.entries, cs.mWhnf.allocCap),
               (cs.mInferOnly.entries, cs.mInferOnly.allocCap)])
      (post := []) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         fun _ h => nomatch h⟩
  · exact sfuBufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
               (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact a.symm⟩
  · exact sfuBufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)])
      hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact sfuBufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact sfuBufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)])
      hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem sfu_bufLive_swap_pset {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hneNew : ps'.entries ≠ 0#64)
    (hNewNotIn : cs.bufLive ps'.entries = none) :
    (sfSetPset cs slot ps').bufLive =
      if (sfGetPset cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ps'.entries ps'.allocCap
      else (AllocMap.insert cs.bufLive ps'.entries ps'.allocCap).erase
        (sfGetPset cs slot).entries := by
  have hd := sfu_bufs_disj_pairs hcs hm
  cases slot
  · exact sfuBufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
                (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact f.symm,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact sfuBufLiveList_swap
      (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
                (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)])
      hneNew hNewNotIn fun ho =>
        let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.2 ho
        ⟨(fun _ h => nomatch h),
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem allocMapUnion_swap_left {B B' A : AllocMap} {oldB newB : BitVec 64}
    {oldC newC : Nat} (hdisj : ∀ p, B p = none ∨ A p = none) (hNewA : A newB = none)
    (hOld : oldB ≠ 0#64 → B oldB = some oldC)
    (hSwap : B' = if oldB = 0#64 then AllocMap.insert B newB newC
                  else (AllocMap.insert B newB newC).erase oldB) :
    (∀ p, B' p = none ∨ A p = none) ∧
    allocMapUnion B' A =
      if oldB = 0#64 then AllocMap.insert (allocMapUnion B A) newB newC
      else (AllocMap.insert (allocMapUnion B A) newB newC).erase oldB := by
  have hOldA : oldB ≠ 0#64 → A oldB = none := fun ho =>
    (hdisj oldB).elim (fun h => by rw [hOld ho] at h; cases h) id
  constructor
  · intro q; rw [hSwap]
    by_cases hqn : q = newB
    · subst hqn; exact Or.inr hNewA
    · by_cases ho : oldB = 0#64
      · rw [ite_eq_left ho, AllocMap.insert_ne _ hqn]; exact hdisj q
      · rw [ite_eq_right ho]
        by_cases hqo : q = oldB
        · subst hqo; exact Or.inl (AllocMap.erase_self _ _)
        · rw [AllocMap.erase_ne _ hqo, AllocMap.insert_ne _ hqn]; exact hdisj q
  · funext q; rw [hSwap]; unfold allocMapUnion
    by_cases ho : oldB = 0#64
    · rw [ite_eq_left ho, ite_eq_left ho]
      by_cases hqn : q = newB
      · subst hqn; simp [AllocMap.insert]
      · simp [AllocMap.insert, hqn]
    · rw [ite_eq_right ho, ite_eq_right ho]
      by_cases hqo : q = oldB
      · subst hqo; rw [AllocMap.erase_self, AllocMap.erase_self, hOldA ho]
      · rw [AllocMap.erase_ne _ hqo, AllocMap.erase_ne _ hqo]
        by_cases hqn : q = newB
        · subst hqn; simp [AllocMap.insert]
        · simp [AllocMap.insert, hqn]

private theorem sfMapState01_set_empty {es : List LkExprMapEntryVal} {dst : Nat}
    (h01 : SfMapState01 es) (hdst : dst < es.length) (k v : BitVec 64) (kh : BitVec 32) :
    SfMapState01 (es.set dst ⟨k, v, kh, 1#32⟩) := by
  intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.length_set] at hj; by_cases hjd : j = dst
  · subst hjd; simp
  · rw [List.getElem_set_ne (Ne.symm hjd)]; exact h01 _ (List.getElem_mem hj)

private theorem sfMapState01_set_overwrite {es : List LkExprMapEntryVal} {dst : Nat}
    (h01 : SfMapState01 es) (hdst : dst < es.length) (v : BitVec 64) :
    SfMapState01 (es.set dst { es[dst]'hdst with val := v }) := by
  intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.length_set] at hj; by_cases hjd : j = dst
  · subst hjd; simp only [List.getElem_set_self]; exact h01 _ (List.getElem_mem hdst)
  · rw [List.getElem_set_ne (Ne.symm hjd)]; exact h01 _ (List.getElem_mem hj)

private theorem sfu_stripMData_sort_tr_chk {InBound bud env oc lkenv lps v Δ} :
    ∀ {eE : LkExpr} {uE : LkLevel} {u' : VLevel},
      lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' →
      InBound (u'.eval v + 1) →
      TrExprS env lkenv lps Δ eE (.sort u') ∧
      TcCheckRuleCastB InBound bud env oc lkenv lps v Δ eE (.sort (.succ uE)) := by
  intro eE; induction eE with
  | sort _ => intro _ _ hst hu hB1; cases hst; exact ⟨.sort hu, .sort hu hB1⟩
  | mdata _ inner ih =>
    intro uE u' hst hu hB1
    obtain ⟨htr, hchk⟩ := ih hst hu hB1
    exact ⟨.mdata htr, .mdata hchk⟩
  | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | proj _ _ _ => intro _ _ hst _ _; cases hst

private theorem sfu_stripMData_sort_inferPost {InBound bud env oc lkenv lps v H Δ eE uE u' hit}
    (hIb : InBoundWf InBound) (hst : lkStripMData eE = .sort uE)
    (hu : lkLevelToVLevel lps uE = some u') (hB2 : InBound (u'.eval v + 2))
    (hhit : LiveExprIn H hit (.sort (.succ uE))) :
    SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ eE hit := by
  have hB1 : InBound (u'.eval v + 1) := hIb.2.2 (by omega) hB2
  obtain ⟨htrE, hchk⟩ := sfu_stripMData_sort_tr_chk (InBound := InBound) (bud := bud) (env := env)
    (oc := oc) (lkenv := lkenv) (v := v) (Δ := Δ) hst hu hB1
  have huSucc : lkLevelToVLevel lps (.succ uE) = some (.succ u') := by
    simp [lkLevelToVLevel, hu]
  have hwfU : u'.WF lps.length := lkLevelToVLevel_wf hu
  have hB2' : InBound ((VLevel.succ (.succ u')).eval v) := by
    simpa [VLevel.eval, Nat.add_assoc] using hB2
  have hB2s : InBound ((VLevel.succ u').eval v + 1) := by
    simpa [VLevel.eval, Nat.add_assoc] using hB2
  exact ⟨.sort (.succ uE), .sort u', .sort (.succ u'), .succ (.succ u'), hhit, rfl,
    trExprCohSub_of_noProj trivial, ⟨eE, lkExpr_eqWith_refl false eE, hchk⟩, htrE, .sort huSucc,
    .sortDF hwfU hwfU (fun _ => rfl) hB1, hB2',
    .sortDF hwfU hwfU (fun _ => rfl) hB2s⟩

private theorem sfu_repack_mono_cs {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R A F Δ lps k m'}
    {dyn : SfTcDyn} {cs' : SfTcCaches} {R_pin' : BitVec 64 → Nat}
    (hFr : LkExtFramed A F) (hdisjA : ∀ p, cs'.bufLive p = none ∨ A p = none)
    (hle : H ⊆_heap H') (hwf' : LkHeapWf H') (hnd' : LkHeapNoDanglingH H')
    (htc' : LkHeapTcWf cfg.base.M H') (hmpz' : LkHeapMpzWf H') (hmpzB' : LkHeapMpzBoundWf H')
    (hcs0' : ∀ p o, H' p = some o → LkObjCsSzWf o) (hndH : LkHeapNoDanglingH H)
    (hRlive' : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs' q + R_pin' q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H' p)
    (hRpinEnv : ∀ p, rcSupp (fun q => R_pin' q + cfg.R_env q) p → LkLiveObjAtH H p)
    (hrc' : LkRcInv H' (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs' q + R_pin' q) +
      rcFull cfg.R_env R q))
    (hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin' cs')
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs'.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
        dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs'.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' := by
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q))) :=
    liveFootprint_reach hndH hRpinEnv
  have hch' := liveVLCtxChainWfCastB_mono_on hle.to_on (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hle.to_on (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hRpinEnv q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hle.to_on hx)
    (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
  exact ⟨hFr, dyn, cs', R_pin', hdisjA, hwf', hnd', htc', hmpz', hmpzB', hcs0', hrc', hRlive',
    hcs', hfl, hcompat, hndV, hch', hlp', hrlp', by fperm hmEnv⟩

private theorem sfu_inc_objs_step {addrs : List (BitVec 64)} {H : LkHeapMap} {p : BitVec 64}
    {F' : Mem 64 → Prop} {m' : Mem 64} {Q' : Post []}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32)
    (hp : LkLiveObjAtH H p) (hm' : (lkHeapObjsMem H addrs ⋆ F') m')
    (hQ' : ∀ m'', (lkHeapObjsMem (H.incAtN p 1) addrs ⋆ F') m'' → Q' () m'') :
    lkIncSpec (p, ()) m' Q' (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]
    have hEq : H.incAtN p 1 = H := by
      unfold LkHeapMap.incAtN; cases h : H p with
      | none => rfl
      | some o =>
        rcases hskip with rfl | hsc
        · exact absurd rfl (hwf 0#64 o h).1
        · rw [(hwf p o h).2.1] at hsc; cases hsc
    rw [hEq] at hQ'; exact hQ' m' hm'
  · rw [ite_eq_right hskip]
    rcases hp with h0 | hsc | ⟨op, hop⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hmemA : p ∈ addrs := (hdom p).mp ⟨op, hop⟩
      have hExt : ∀ (xs : List (BitVec 64)) (F0 : Mem 64 → Prop) (m0 : Mem 64),
          xs.Nodup → p ∈ xs → (lkHeapObjsMem H xs ⋆ F0) m0 →
          ∃ R0, (LeanObjHdr.bytesRep.atPtr p op.hdr ⋆ R0) m0 ∧
            ∀ m1, (LeanObjHdr.bytesRep.atPtr p (lkIncRcN op.hdr 1) ⋆ R0) m1 →
              (lkHeapObjsMem (H.incAtN p 1) xs ⋆ F0) m1 := by
        intro xs; induction xs with
        | nil => intro _ _ _ h; cases h
        | cons x tl ih =>
          intro F0 m0 hnd' hmem hm0; rcases List.nodup_cons.mp hnd' with ⟨hxtl, hndtl⟩
          unfold lkHeapObjsMem at hm0 ⊢
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [hop] at hm0; unfold LkHeapObj.atPtr at hm0
            refine ⟨op.pay.atPtr p op.cap ⋆ lkHeapObjsMem H tl ⋆ F0, by fperm hm0,
              fun m1 hm1 => ?_⟩
            have hcongr := lkHeapObjsMem_congr (H1 := H) (H2 := H.incAtN p 1) tl
              fun q hq => by
                have hqp : q ≠ p := fun h => hxtl (h ▸ hq)
                unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hqp]
            have hself : H.incAtN p 1 p = some { op with hdr := lkIncRcN op.hdr 1 } := by
              unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert]
            rw [hself, ← hcongr]; unfold LkHeapObj.atPtr; fperm hm1
          · have hxp : x ≠ p := fun h => hxtl (h ▸ hmem')
            cases hx : H x with
            | none => rw [hx] at hm0; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm0
                      obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
            | some ox =>
              rw [hx] at hm0
              obtain ⟨R0, hR0, hBack⟩ := ih (ox.atPtr x ⋆ F0) m0 hndtl hmem' (by fperm hm0 :
                (lkHeapObjsMem H tl ⋆ (ox.atPtr x ⋆ F0)) m0)
              refine ⟨R0, hR0, fun m1 hm1 => ?_⟩
              have h1 := hBack m1 hm1
              have hxh : H.incAtN p 1 x = some ox := by
                unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hxp, hx]
              rw [hxh]; dsimp only; fperm h1
      obtain ⟨R0, hR0, hBack⟩ := hExt addrs F' m' hnd hmemA hm'
      exact ⟨op.hdr, R0, hR0, fun m'' hm'' => hQ' m'' (hBack m'' hm'')⟩

private theorem sfu_same_incAtN {H : LkHeapMap} (p : BitVec 64)
    (hrc : ∀ q o, H q = some o → o.hdr.rc ≠ 0#32) :
    (∀ q, (∃ o, H.incAtN p 1 q = some o) ↔ (∃ o, H q = some o)) ∧
    (∀ q o, H.incAtN p 1 q = some o → ∃ o0, H q = some o0 ∧ o.cap = o0.cap ∧
      o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
      o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32) := by
  have hInc := heapIncAt_of_incAtN (H := H) (v := p) fun o ho => hrc p o ho
  constructor
  · intro q; by_cases hqp : q = p
    · subst hqp; cases hp : H q with
      | none => have h2 := hInc.2; rw [hp] at h2; simp [h2]
      | some op =>
        have h2 := hInc.2; rw [hp] at h2; obtain ⟨oh, hoh, _⟩ := h2; simp [hoh]
    · rw [hInc.1 q hqp]
  · intro q o hq; by_cases hqp : q = p
    · subst hqp; cases hp : H q with
      | none => have h2 := hInc.2; rw [hp] at h2; rw [h2] at hq; cases hq
      | some op =>
        have h2 := hInc.2; rw [hp] at h2
        obtain ⟨oh, hoh, _, hoh0, hcap, hpay, htag, hoth, hcsz, _⟩ := h2
        rw [hoh] at hq; injection hq with hEq; subst hEq
        exact ⟨op, rfl, hcap, hpay, htag, hoth, hcsz, hoh0⟩
    · rw [hInc.1 q hqp] at hq; exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl, hrc q o hq⟩

private theorem sfu_mapInsert_after_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {slot : SfCacheSlot} {kE vVal : BitVec 64} {kExpr vExpr : LkExpr}
    {msA : SfMapState} {mObjs mA : Mem 64} {Q : Post [i32]}
    (wA : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion (sfSetMap cs slot msA).bufLive A) 0)
    (hFr : LkExtFramed A F)
    (hdisjA : ∀ p, (sfSetMap cs slot msA).bufLive p = none ∨ A p = none)
    (hwfH : LkHeapWf H) (hndH : LkHeapNoDanglingH H) (htc : LkHeapTcWf cfg.base.M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H (fun q => (rcUnit dyn.head q +
      sfTcCachesMapRc (sfSetMap cs slot msA) q + R_pin q) + rcFull cfg.R_env R q))
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q +
      sfTcCachesMapRc (sfSetMap cs slot msA) q + R_pin q) + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H p)
    (hcsA : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin (sfSetMap cs slot msA))
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hNoSynObjs : LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs)
    (hmObjs : lkHeapObjsMem H wA.addrs mObjs)
    (hkLive : LiveExprIn H kE kExpr) (hvLive : LiveExprIn H vVal vExpr)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE vVal)
    (hneA : msA.entries ≠ 0#64) (hcapA : msA.cap ≠ 0#64) (hlenLt : msA.len.toNat < msA.cap.toNat)
    (hmA : (MultiHeapInv cfg.base.rt wA.regs wA.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.base.rt wA.rm ⋆
      lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.base.st) ⋆
      sfRestMapMem cs slot cfg.base.st ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
        dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) mA)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' → (r = 2#32 → H' = H) →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') :
    lkExprMapInsertAfterLiveSpec lkDecExtCoreSpec cfg.base.rt cfg.base.pool
      (slot.addr cfg.base.st) kE vVal mA Q := by
  let csA := sfSetMap cs slot msA
  obtain ⟨hmsAW, hmsAZ, hmsAS⟩ := sfu_getMap_wf slot hcsA
  have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
  rw [hmsEq] at hmsAW hmsAZ hmsAS
  have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
    cases slot <;> rfl
  let Ftc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.base.st ⋆ Ftc
  let FtailA : Mem 64 → Prop :=
    lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
    unfold SfMapState.mem at hmA; dsimp only [FtailA, TcTail, Ftc]; fperm hmA :
    (MultiHeapInv cfg.base.rt wA.regs wA.live ⋆
     (Eq mObjs ⋆ lkRtMetaMem cfg.base.rt wA.rm ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) msA.entries msA.cap msA.len ⋆
      lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA)) mA)
  have hwfA : LkMapHeapWf cfg.base.M wA.live H wA.addrs mObjs :=
    ⟨wA.nd, wA.domH, htc, hNoSynObjs, fun p o hp =>
      let hw := wA.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcs0 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hkeyOf : ∀ e ∈ msA.es, e.state ≠ 0#32 → ∃ ke, LiveExprIn H e.key ke := fun e he hs =>
    (sfu_slot_entryOk_exprs slot (hmsAS e he hs)).1
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
      LiveExprIn H e.key (keyOf e.key) := fun e he hs _ => by
    have hex := hkeyOf e he hs; dsimp only [keyOf]; rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have mkExt : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom wA.regs regs' → (MultiHeapInv cfg.base.rt regs' wA.live ⋆ Eq mR) m' →
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion csA.bufLive A) ⋆
       (msA.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' := fun regs' m' _ hm' => by
    have h1 : (MultiHeapInv cfg.base.rt regs' wA.live ⋆ Eq mObjs ⋆ lkRtMetaMem cfg.base.rt wA.rm ⋆
        lkExprMapHdrMem (slot.addr cfg.base.st) msA.entries msA.cap msA.len ⋆
        lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA) m' := by
      have h := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'; fperm h
    have h2 := sep_mono (P' := lkHeapObjsMem H wA.addrs)
      (fun _ hx => by subst hx; exact hmObjs) (by fperm h1 : (Eq mObjs ⋆ _) m')
    let wA' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
        (allocMapUnion csA.bufLive A) 0 := { wA with regs := regs' }
    have hcore := lkZoneCore_pack wA'
      (F := LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.base.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, wA', FtailA] at h2 ⊢; unfold SfMapState.mem; fperm h2)
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  have unfocus : ∀ {H' : LkHeapMap} {msB : SfMapState} {mB : Mem 64},
      (sfSetMap cs slot msB).bufLive = csA.bufLive →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion csA.bufLive A) ⋆
       (msB.mem (slot.addr cfg.base.st) ⋆ TcTail)) mB →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion (sfSetMap cs slot msB).bufLive A) ⋆
       (sfSetMap cs slot msB).mem cfg.base.st ⋆ Ftc) mB := by
    intro H' msB mB hblEq hmB; rw [← hblEq] at hmB
    have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmB; fperm hmB)
    fperm hmCs
  have hR0 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csA r + R_pin r) +
      cfg.R_env r) q → LkLiveObjAtH H q :=
    fun q hq => hRlive q (by
      dsimp only [csA] at hq; unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
  refine ⟨cfg.base.M, H, keyOf, kExpr, wA.regs, wA.live, wA.rm, wA.addrs, msA.entries, msA.cap,
    msA.len, msA.es, msA.allocCap, FtailA, mObjs, mR, hwfA, hcapA, hneA, (hmsAW.2.2.2 hneA).1,
    (hmsAW.2.2.2 hneA).2.1, sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩, hmObjs, hmR, hkLive,
    hSlotKeys,
    fun regs' m' hg hm' =>
      hQ 2#32 H m' (LkHeapLeOn.refl _ H) (fun _ => rfl)
        ⟨hFr, dyn, csA, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcsA,
         hfl, hcompat, hndV, hch, hlp, hrlp,
         by have h := unfocus rfl (mkExt regs' m' hg hm'); dsimp only [Ftc] at h; fperm h⟩,
    fun dst hdst regs' m2 hst0 hg hm2 => ?_,
    fun dst hdst regs' m2 hstNe hkh heqv hg hm2 => ?_⟩
  · have hm2Ext := mkExt regs' m2 hg hm2
    have hkLiveAt := liveExprIn_liveObjAtH hkLive
    refine lkTwoZoneExt_inc_step (by fperm hm2Ext) hkLiveAt fun m3 hm3 => ?_
    obtain ⟨hle1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01⟩ :=
      sfu_heapState_incAtN kE hwfH hndH htc hmpz hmpzB hcs0
    let H1 := H.incAtN kE 1
    have hvLiveAt1 := liveExprIn_liveObjAtH (liveExprIn_mono hle1 hvLive)
    refine ⟨LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty (allocMapUnion csA.bufLive A) ⋆
        TcTail,
      by unfold SfMapState.mem at hm3; fperm hm3,
      lkTwoZoneExt_inc_step (by fperm hm3) hvLiveAt1 fun m4 hm4 => ?_⟩
    obtain ⟨hle12, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02⟩ :=
      sfu_heapState_incAtN vVal hwf1 hnd1 htc1 hmpz1 hmpzB1 hcs01
    have hle2 := hle1.trans hle12; let H2 := H1.incAtN vVal 1
    refine ⟨LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty (allocMapUnion csA.bufLive A) ⋆
        TcTail,
      by unfold SfMapState.mem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    let msNew : SfMapState :=
      { msA with len := msA.len + 1#64,
                 es := msA.es.set dst ⟨kE, vVal, lkDataHash kExpr.data, 1#32⟩ }
    let csNew := sfSetMap cs slot msNew
    have hlen1 : (msA.len + 1#64).toNat = msA.len.toNat + 1 := by
      have hlt := (hmsAW.2.2.2 hneA).2.1
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hWNew : msNew.Wf := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
      refine ⟨by dsimp only [msNew]; omega, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
        ⟨by simp [msNew, h1], h2, by
          dsimp only [msNew]; rw [hlen1]
          exact Nat.le_trans (mapCountUsed_set_empty msA.es dst hdst _ hst0) (Nat.succ_le_succ h3),
         h4, h5, h6⟩⟩
    have hZNew : SfMapState01 msNew.es := sfMapState01_set_empty hmsAZ hdst kE vVal _
    have hSNew : SfMapSemOk
        (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H2 slot) msNew.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msNew, List.getElem_set_self]
        exact sfu_slot_entryOk_mono slot hle2 hent
      · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfu_slot_entryOk_mono slot hle2
          (hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst)
    have hcsA2 : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin csA :=
      sfUnifiedCachesWf_mono_on hndH
        (fun q hq => hRlive q (by
          dsimp only [csA] at hq; unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
        hle2.to_on hcsA
    have hcsNew : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin csNew := by
      dsimp only [csNew]; rw [← hcsSetId msNew]
      exact sfu_wf_setMap slot msNew hcsA2 hWNew hZNew hSNew
    have hblNew : csNew.bufLive = csA.bufLive := by
      dsimp only [csNew]; rw [← hcsSetId msNew]
      exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
    have hrcNewEq : sfTcCachesMapRc csNew = rcAdd1 (rcAdd1 (sfTcCachesMapRc csA) kE) vVal := by
      have hlenIgn : sfTcCachesMapRc csNew =
          sfTcCachesMapRc (sfSetMap csA slot
            { msA with es := msA.es.set dst ⟨kE, vVal, lkDataHash kExpr.data, 1#32⟩ }) := by
        cases slot <;> rfl
      rw [hlenIgn]
      exact sfTcCaches_mapRc_update_empty csA slot hdst hst0 kE vVal _ (fun _ => by rw [hmsEq])
    have htotEq :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin q) + rcFull cfg.R_env R q) =
        rcAdd1 (rcAdd1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csA q + R_pin q) +
          rcFull cfg.R_env R q) kE) vVal := by
      funext q; rw [hrcNewEq]; simp only [rcAdd1]; omega
    have hrc2 : LkRcInv H2 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin q) +
        rcFull cfg.R_env R q) := by
      rw [htotEq]; exact lkRcInv_inc (lkRcInv_inc hrc kE) vVal
    have hup2 : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH H2 q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle2 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive2 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csNew r + R_pin r) +
        rcFull cfg.R_env R r) q → LkLiveObjAtH H2 q := fun q hq => by
      rw [htotEq] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqv : q = vVal
      · subst hqv; exact hup2 q (liveExprIn_liveObjAtH hvLive)
      · rw [ite_eq_right hqv, Nat.add_zero] at hq
        by_cases hqk : q = kE
        · subst hqk; exact hup2 q hkLiveAt
        · rw [ite_eq_right hqk, Nat.add_zero] at hq; exact hup2 q (hRlive q hq)
    have hRpinEnv : ∀ q, rcSupp (fun r => R_pin r + cfg.R_env r) q → LkLiveObjAtH H q :=
      fun q hq => hR0 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
    have hm5Cs := unfocus hblNew (by unfold SfMapState.mem; fperm hm5)
    have hInv5 := sfu_repack_mono_cs hFr (hblNew ▸ hdisjA) hle2 hwf2 hnd2 htc2 hmpz2 hmpzB2 hcs02
      hndH hRlive2 hRpinEnv hrc2 hcsNew hfl hcompat hndV hch hlp hrlp
      (by dsimp only [Ftc] at hm5Cs; fperm hm5Cs)
    exact hQ 1#32 H2 m5 hle2.to_on (fun h => absurd h (by decide)) hInv5
  · have hm2Ext := mkExt regs' m2 hg hm2
    have hvLiveAt := liveExprIn_liveObjAtH hvLive
    refine lkTwoZoneExt_inc_step (by fperm hm2Ext) hvLiveAt fun m3 hm3 => ?_
    obtain ⟨hle1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01⟩ :=
      sfu_heapState_incAtN vVal hwfH hndH htc hmpz hmpzB hcs0
    let H1 := H.incAtN vVal 1
    refine ⟨LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty (allocMapUnion csA.bufLive A) ⋆
        TcTail,
      by unfold SfMapState.mem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
    let ent := msA.es[dst]'hdst
    let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := vVal } }
    let csUpd := sfSetMap cs slot msUpd
    have hWUpd : msUpd.Wf := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
      refine ⟨hmsAW.1, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
        ⟨by simp [msUpd, h1], h2,
         by dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3, h4, h5, h6⟩⟩
    have hZUpd : SfMapState01 msUpd.es := sfMapState01_set_overwrite hmsAZ hdst vVal
    have hEntKeyLive : LiveExprIn H ent.key (keyOf ent.key) :=
      hSlotKeys ent (List.getElem_mem hdst) hstNe hkh
    have hSUpd : SfMapSemOk
        (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H1 slot) msUpd.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msUpd, List.getElem_set_self]
        have hent1 := sfu_slot_entryOk_mono slot hle1 hent
        cases slot with
        | whnf | whnfCore | unfold =>
          rcases hent1 with ⟨kE', vE', hk', hv', hlcV, hpost⟩
          have hkEq1 := liveExprIn_func hwf1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
          refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv', hlcV,
            fun Δ' e' A' hcompat' hcoh' htr' heT' => hpost Δ' e' A' hcompat'
              (trExprCohSub_of_eqv heqv hcoh') (trExprS_of_eqv heqv htr') heT'⟩
        | infer =>
          rcases hent1 with ⟨kE', vE', hk', hv', hpost⟩
          have hkEq1 := liveExprIn_func hwf1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
          refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv',
            fun Δ' hcompat' hfv' hlc' hpre' =>
              sfTcInferPostCastB_of_eqv (lkExpr_eqv_symm _ _ heqv)
                (hpost Δ' hcompat' (lkExprFVarsIn_of_eqv heqv hfv') (lkExprLC_of_eqv heqv hlc')
                  (tcInferPreCastB_of_eqv heqv hpre'))⟩
        | inferOnly =>
          rcases hent1 with ⟨kE', vE', hk', hv', hsort, hor⟩
          have hkEq1 := liveExprIn_func hwf1 hk' (liveExprIn_mono hle1 hkLive); subst hkEq1
          refine ⟨keyOf ent.key, vE', liveExprIn_mono hle1 hEntKeyLive, hv',
            (fun uE hstE => hsort uE (lkStripMData_sort_of_eqv heqv hstE)),
            hor.imp
              (fun hpost Δ' hcompat' hfv' hlc' hpre' =>
                sfTcInferPostCastB_of_eqv (lkExpr_eqv_symm _ _ heqv)
                  (hpost Δ' hcompat' (lkExprFVarsIn_of_eqv heqv hfv') (lkExprLC_of_eqv heqv hlc')
                    (tcInferPreCastB_of_eqv heqv hpre')))
              (fun ⟨uE, u', hs, hu, hvS⟩ =>
                ⟨uE, u', lkStripMData_sort_of_eqv (lkExpr_eqv_symm _ _ heqv) hs, hu, hvS⟩)⟩
      · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfu_slot_entryOk_mono slot hle1
          (hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst)
    have hcsA1 : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H1 R_pin csA :=
      sfUnifiedCachesWf_mono_on hndH
        (fun q hq => hRlive q (by
          dsimp only [csA] at hq; unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
        hle1.to_on hcsA
    have hcsUpd : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H1 R_pin csUpd := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      exact sfu_wf_setMap slot msUpd hcsA1 hWUpd hZUpd hSUpd
    have hblUpd : csUpd.bufLive = csA.bufLive := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
    have hrcSwap := sfTcCaches_mapRc_update_overwrite csA slot hdst hstNe vVal
      (fun _ => by rw [hmsEq])
    have htotEq :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csUpd q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 R ent.val) q) =
        rcAdd1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csA q + R_pin q) +
          rcFull cfg.R_env R q) vVal := by
      funext q
      have hq := congrFun hrcSwap q
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      dsimp only [msUpd, ent] at hq ⊢
      simp only [rcFull, rcAdd1] at hq ⊢; omega
    have hrc1 : LkRcInv H1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csUpd q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R ent.val) q) := by
      rw [htotEq]; exact lkRcInv_inc hrc vVal
    have hup1 : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH H1 q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle1 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive1 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csUpd r + R_pin r) +
        rcFull cfg.R_env (rcAdd1 R ent.val) r) q → LkLiveObjAtH H1 q := fun q hq => by
      rw [htotEq] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqv : q = vVal
      · subst hqv; exact hup1 q hvLiveAt
      · rw [ite_eq_right hqv, Nat.add_zero] at hq; exact hup1 q (hRlive q hq)
    have hRpinEnv : ∀ q, rcSupp (fun r => R_pin r + cfg.R_env r) q → LkLiveObjAtH H q :=
      fun q hq => hR0 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
    have hm4Cs := unfocus hblUpd (by unfold SfMapState.mem; fperm hm4)
    have hInv4 : SfUnifiedTcInvAt cfg Ψ fvSt H1 (rcAdd1 R ent.val, A, F) Δ lps k m4 :=
      sfu_repack_mono_cs hFr (hblUpd ▸ hdisjA) hle1 hwf1 hnd1 htc1 hmpz1 hmpzB1 hcs01
        hndH hRlive1 hRpinEnv hrc1 hcsUpd hfl hcompat hndV hch hlp hrlp
        (by dsimp only [Ftc] at hm4Cs; fperm hm4Cs)
    refine sfu_lk_dec_spec hInv4 fun _ H2 m5 hle12 hm5 => ?_
    have hfpRc : LiveFootprint H (sfRcReach cfg H R) :=
      liveFootprint_reach hndH fun q hq =>
        hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      hle1.to_on.trans (hle12.anti (heapReach_of_heapLeOn hfpRc hle1.to_on
        fun _ hp => TwoZoneReach.root hp))
    exact hQ 0#32 H2 m5 hle02 (fun h => absurd h (by decide)) hm5

public section

/-! ## 1. Exact-`LkRcAcc` `lk_expr_map_insert` (ZERO `SfMapEvictSafe`!) -/

/-- Exact-`LkRcAcc` `lk_expr_map_insert` spec discharge (**ZERO `SfMapEvictSafe`!**):
rehash preserves `sfMapSlotRc` identically via `lkExprMapRehashRcSpec`, empty-slot absorbs
`lk_inc(kE)` + `lk_inc(vVal)` via `sfTcCaches_mapRc_update_empty`, and overwrite unconditionally
drops `ent.val` via `sfTcCaches_mapRc_update_overwrite` + `sfu_lk_dec_spec`! -/
theorem sfu_mapInsert_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k}
    {slot : SfCacheSlot} {kE vVal : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE vVal)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' → (r = 2#32 → H' = H) →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') :
    lkExprMapInsertRcLiveSpec lkDecExtCoreSpec
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, vVal, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  obtain ⟨⟨kExpr, hkLive⟩, ⟨vExpr, hvLive⟩⟩ := sfu_slot_entryOk_exprs slot hent
  obtain ⟨hmsW, hmsZ, hmsS⟩ := sfu_getMap_wf slot hcs
  let ms := sfGetMap cs slot
  let Ftc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.base.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.base.st ⋆
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Ftc)) m := by
    dsimp only [Ftc]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot hcsMem
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  obtain ⟨mObjs, mNonObjs, huO0, hdO0, hmObjs, hmRest0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0 :
      (lkHeapObjsMem H w0.addrs ⋆
       (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ lkRtMetaMem cfg.base.rt w0.rm ⋆
        lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  have hNoSynObjs : LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs :=
    fun p md e' k' s hExpr hMem =>
      hNoSyn p md e' k' s (lkExprMemAt_lift_b (F := Eq mNonObjs)
        (by have h0 : (Eq mObjs ⋆ Eq mNonObjs) m :=
              sep_iff.mpr ⟨mObjs, mNonObjs, huO0, hdO0, rfl, rfl⟩
            fperm h0) hExpr) hMem
  have hmUnp0 : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mObjs ⋆
      lkRtMetaMem cfg.base.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ms.mem (slot.addr cfg.base.st) ⋆ TcTail) m := by
    have h0 := sep_iff.mpr ⟨mObjs, mNonObjs, huO0, hdO0, rfl, hmRest0⟩; fperm h0
  let RReh : Mem 64 → Prop :=
    Eq mObjs ⋆ lkRtMetaMem cfg.base.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  have hmReh : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ RReh) m := by
    unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0
  have hOldDisj : ms.entries ≠ 0#64 →
      ms.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ms.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (ms.entries, lc) → False) ∧
      allocMapUnion cs.bufLive A ms.entries = some ms.allocCap := fun hne => by
    have hbl := sfu_bufLive_get_map slot hcs (by fperm hmem) hne
    have hblU : allocMapUnion cs.bufLive A ms.entries = some ms.allocCap := by
      unfold allocMapUnion; rw [hbl]
    have hreg : (region ms.entries ms.allocCap ⋆ w0.mem ⋆
        (lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ms.entries ms.allocCap)
        (fun _ hx => mapBufFoot_to_region hmsW hne hx)
        (by unfold SfMapState.mem at hmW0; fperm hmW0 :
          (lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
            (w0.mem ⋆ lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hmsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  have doRehash : ∀ (newCap : BitVec 64),
      lkExprMapRehashRcSpec (cfg.base.rt, slot.addr cfg.base.st, newCap, ()) m
        (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterLiveSpec lkDecExtCoreSpec cfg.base.rt cfg.base.pool
            (slot.addr cfg.base.st) kE vVal m1 Q)
        (fun _ _ _ _ => False) := by
    intro newCap
    refine ⟨w0.regs, w0.live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, RReh,
      fun h => let x := hmsW.2.2.2 h
               ⟨hmsZ, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
                w0.extra ms.entries ms.allocCap (hOldDisj h).2.2.2⟩,
      hmReh, fun ok m1 hok => ?_⟩
    rcases hok with ⟨rfl, _, hm1⟩ |
      ⟨rfl, hc1, _, hcapMax, hlenLt, regs1, ne, newEs, newAllocCap,
        _, hne0, _, hnone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hrc1, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      have hm1Objs := sep_mono (P' := lkHeapObjsMem H w0.addrs)
        (fun _ hx => by subst hx; exact hmObjs)
        (by dsimp only [RReh] at hm1; fperm hm1 : (Eq mObjs ⋆ _) m1)
      have hcore1 := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem]; unfold SfMapState.mem; fperm hm1Objs)
      have hm1Ext : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore1)⟩
      have hm1Cs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm1Ext; fperm hm1Ext)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hm1Cs
      exact hQ 2#32 H m1 (LkHeapLeOn.refl _ H) (fun _ => rfl)
        ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs,
         hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Ftc] at hm1Cs; fperm hm1Cs⟩
    · dsimp only; rw [ite_eq_right (by decide)]
      have hsub1 : ∀ e ∈ newEs, e.state ≠ 0#32 →
          ∃ e0 ∈ ms.es, e0.state ≠ 0#32 ∧ e0.key = e.key ∧ e0.val = e.val := by
        intro e he hst
        have hs1 : e.state = 1#32 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmem1 e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        exact ⟨e0, he0, by rw [hs0]; decide, hk0, hv0⟩
      let ms1 : SfMapState := ⟨ne, newCap, ms.len, newEs, newAllocCap⟩
      have hW1 : ms1.Wf :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hc1⟩,
         fun h => absurd h hne0, fun _ =>
          ⟨hesLen1, by dsimp only [ms1]; omega, by
            dsimp only [ms1]; rw [hcnt1]; split; · exact Nat.zero_le _
            · exact (hmsW.2.2.2 ‹_›).2.2.1,
           hle1, hfit1, by
            have hcapPos : 0 < newCap.toNat :=
              Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
            have hle1' : newCap.toNat * 24 ≤ newAllocCap := hle1
            dsimp only [ms1]; omega⟩⟩
      have hS1 : SfMapSemOk
          (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot) ms1.es :=
        fun e he hst => by
          obtain ⟨e0, he0, hs0, hk0, hv0⟩ := hsub1 e he hst
          rw [← hk0, ← hv0]; exact hmsS e0 he0 hs0
      have hcs1 := sfu_wf_setMap slot ms1 hcs hW1 hst1 hS1
      have hNeNotInU : allocMapUnion cs.bufLive A ne = none := by
        cases h : allocMapUnion cs.bufLive A ne with
        | none => rfl
        | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hNeNotInCs : cs.bufLive ne = none := by
        cases h : cs.bufLive ne with
        | none => rfl
        | some c => unfold allocMapUnion at hNeNotInU; rw [h] at hNeNotInU; cases hNeNotInU
      have hNeNotInA : A ne = none := by
        unfold allocMapUnion at hNeNotInU; rw [hNeNotInCs] at hNeNotInU; exact hNeNotInU
      have hbl1Eq := sfu_bufLive_swap_map slot ms1 hcs hcsMem hne0 hNeNotInCs
      obtain ⟨hdisj1, hblU1⟩ := allocMapUnion_swap_left hdisjA hNeNotInA
        (fun h => sfu_bufLive_get_map slot hcs hcsMem h) hbl1Eq
      have hm1Objs := sep_mono (P' := lkHeapObjsMem H w0.addrs)
        (fun _ hx => by subst hx; exact hmObjs)
        (by dsimp only [RReh] at hm1; fperm hm1 : (Eq mObjs ⋆ _) m1)
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := ms1.mem (slot.addr cfg.base.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1]; fperm hm1Objs)
      let w1 := lkZoneCore_cast_ext_c hblU1.symm w1Raw
      obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_c hblU1.symm w1Raw
      have hslotRcEq : ∀ q, sfMapSlotRc ms1.es q = sfMapSlotRc ms.es q := fun q => by
        dsimp only [ms1]; rw [hrc1 q]; by_cases he0 : ms.entries = 0#64
        · rw [ite_eq_left he0, hmsW.2.2.1 he0]; rfl
        · rw [ite_eq_right he0]
      have hmapRcEq : sfTcCachesMapRc (sfSetMap cs slot ms1) = sfTcCachesMapRc cs := by
        funext q; have h := sfTcCaches_mapRc_set cs slot ms1 q; have hq := hslotRcEq q
        dsimp only [ms] at hq; omega
      have hm1Ready : (MultiHeapInv cfg.base.rt w1.regs w1.live ⋆ Eq mObjs ⋆
          lkRtMetaMem cfg.base.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
          ms1.mem (slot.addr cfg.base.st) ⋆ sfRestMapMem cs slot cfg.base.st ⋆ Ftc) m1 := by
        rw [hR1, hL1, hRm1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, ms1]
        unfold SfMapState.mem; dsimp only [RReh, TcTail] at hm1; fperm hm1
      exact sfu_mapInsert_after_spec w1 hFr hdisj1 hwfH hndH htc hmpz hmpzB hcs0
        (by rw [hmapRcEq]; exact hrc) (by rw [hmapRcEq]; exact hRlive) hcs1 hfl hcompat hndV hch
        hlp hrlp hNoSynObjs (by rw [hA1]; exact hmObjs) hkLive hvLive hent hne0 hc1 hlenLt
        (by dsimp only [Ftc] at hm1Ready; fperm hm1Ready) hQ
  refine ⟨ms.entries, ms.cap, ms.len,
    lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
    MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ RReh, by fperm hmReh, ?_⟩
  by_cases hc0 : ms.cap = 0#64
  · rw [ite_eq_left hc0]; exact doRehash 16#64
  · rw [ite_eq_right hc0]
    by_cases hgr : ms.cap.ult ((ms.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr]; exact doRehash (ms.cap <<< 1#64)
    · rw [ite_eq_right hgr]
      have he0 : ms.entries ≠ 0#64 := fun h => hc0 (hmsW.2.1.mp h)
      have hcapLt : ms.cap.toNat < 2 ^ 59 := (hmsW.2.2.2 he0).2.1
      have hlenLt : ms.len.toNat < ms.cap.toNat := by
        have hle : ms.len.toNat ≤ ms.cap.toNat := hmsW.1
        have hf : ms.cap.ult ((ms.len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgr
        unfold BitVec.ult at hf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hf
        have ha1 : (ms.len + 1#64).toNat = ms.len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h1 : ((ms.len + 1#64) * 2#64).toNat = (ms.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      have hbl0Eq : allocMapUnion cs.bufLive A = allocMapUnion (sfSetMap cs slot ms).bufLive A := by
        rw [hsetEq]
      let w0' := lkZoneCore_cast_ext_c hbl0Eq w0
      obtain ⟨hR0, hL0, hRm0, hA0, hDs0, hDc0⟩ := lkZoneCore_cast_ext_fields_c hbl0Eq w0
      have hmUnp0' : (MultiHeapInv cfg.base.rt w0'.regs w0'.live ⋆ Eq mObjs ⋆
          lkRtMetaMem cfg.base.rt w0'.rm ⋆ lkDelStackMem w0'.rm [] w0'.dsRest w0'.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
          ms.mem (slot.addr cfg.base.st) ⋆ sfRestMapMem cs slot cfg.base.st ⋆ Ftc) m := by
        rw [hR0, hL0, hRm0, hDs0, hDc0]; dsimp only [TcTail] at hmUnp0; fperm hmUnp0
      exact sfu_mapInsert_after_spec w0' hFr (by rw [hsetEq]; exact hdisjA) hwfH hndH htc hmpz
        hmpzB hcs0 (by rw [hsetEq]; exact hrc) (by rw [hsetEq]; exact hRlive)
        (by rw [hsetEq]; exact hcs) hfl hcompat hndV hch hlp hrlp hNoSynObjs
        (by rw [hA0]; exact hmObjs) hkLive hvLive hent he0 hc0 hlenLt
        (by dsimp only [Ftc] at hmUnp0'; fperm hmUnp0') hQ

/-- Extern 14 (`mapInsert_ok`, ZERO `SfMapEvictSafe`!): compiled live `lk_expr_map_insert` on all
`5` cache slots over `SfUnifiedTcInvAt` with exact `LkRcAcc`! -/
theorem sfu_mapInsert_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k} {slot : SfCacheSlot} {kE vVal m} {Q : Post [i32]}
    (hMapIns : Γ.Has "lk_expr_map_insert" (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE vVal)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') :
    Γ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, vVal, ()) m Q
      (fun _ _ _ _ => False) :=
  hMapIns _ _ _ _ (sfu_mapInsert_spec hm hNoSyn hent fun r H' m' hle _ hm' => hQ r H' m' hle hm')

/-! ## 2. Exact-`LkRcAcc` `lk_expr_map_find` Externs (`whnf`, `infer`, `infer_sort`) -/

/-- Generic `lk_expr_map_find` spec discharge on any of the `5` cache slots over
`SfUnifiedTcInvAt`. -/
theorem sfu_mapFind_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt H R A F Δ lps k}
    {slot : SfCacheSlot} {e eE m} {Q : Post [i64]}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m) (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kP kE, LiveExprIn H kP kE ∧ kE.eqv eE = true ∧
          SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kP hit) →
      Q (hit, ()) m') :
    lkExprMapFindLiveSpec (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  obtain ⟨hmsW, _, hmsS⟩ := sfu_getMap_wf slot hcs; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    sfRestMapMem cs slot cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 := lkZoneCore_to_mapHeapWf w0 htc hcs0 hNoSyn hLift
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  refine ⟨cfg.base.M, H, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs, ms.entries, ms.cap, ms.len,
    ms.es, ms.allocCap, Ftail, mR, hwf0, hLift, hmR, he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      have hex := (sfu_slot_entryOk_exprs slot (hmsS ent hmE hsE)).1
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
        (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs,
      hfl, hcompat, hndV, hch, hlp, hrlp, by fperm h3⟩
  refine hQ ret m' hmInv' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · have hex := (sfu_slot_entryOk_exprs slot (hmsS ent hmE hsE)).1
    have hliveK : LiveExprIn H ent.key (keyOf ent.key) := by
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ⟨ent.key, keyOf ent.key, hliveK, heqv, hmsS ent hmE hsE⟩

/-- Extern 15 (`mapFind_whnf_sound`): real compiled `lk_expr_map_find` on `st+88`/`st+112`
returning 19-rule `denVOfHC` + `IsDefEqCastB`! -/
theorem sfu_mapFind_whnf_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k mp e e' Aty m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hmp : mp = cfg.base.st + 88#64 ∨ mp = cfg.base.st + 112#64)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H Δ hit r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, mp, e, ()) m Q (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  have hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact hc
  obtain ⟨eE, he, _, hcoh, htr⟩ := hd
  have go : ∀ slot : SfCacheSlot, (slot = .whnf ∨ slot = .whnfCore) →
      Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
        (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, e, ()) m Q
        (fun _ _ _ _ => False) := fun slot hSl => by
    apply hEnv.hMapFind
    refine sfu_mapFind_spec (slot := slot) hm hNoSyn he fun hit m' hm' hhit =>
      hQ hit m' hm' fun hne2 hne0 => ?_
    obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
    have hwhnf : SfUnifiedWhnfEntryOk InBound bud env oc lkenv lps v fvSt H kP hit := by
      rcases hSl with rfl | rfl <;> exact hok
    rcases hwhnf with ⟨kE', vE, hk', hv', hlcV, hpost⟩
    have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
    have hsym := lkExpr_eqv_symm _ _ heqv
    obtain ⟨r', hcohV, hrTr, hdeq⟩ :=
      hpost Δ e' Aty hcompat (trExprCohSub_of_eqv hsym hcoh) (trExprS_of_eqv hsym htr) heT
    exact ⟨r', ⟨vE, hv', hlcV, hcohV, hrTr⟩, hdeq⟩
  rcases hmp with rfl | rfl
  · exact go .whnf (Or.inl rfl)
  · exact go .whnfCore (Or.inr rfl)

/-- Extern 16 (`mapFind_infer_sound`): real compiled `lk_expr_map_find` on `st+40`/`st+64`
returning alpha-equiv-invariant 19-rule `SfTcInferPostCastB` (including sort-boundary entries
promoted via `TcInferPreCastB`!). -/
theorem sfu_mapFind_infer_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k} {io : Bool} {e eE m} {Q : Post [i64]}
    (hIb : InBoundWf InBound) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (he : LiveExprIn H e eE) (hfv : LkExprFVarsIn Δ eE) (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE)
    (hQ : ∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPostCastB InBound bud env oc lkenv lps v H Δ eE hit) →
      Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  have hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩; exact hc
  let slot : SfCacheSlot := if io then .inferOnly else .infer
  have haddr : (if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64) =
      slot.addr cfg.base.st := by cases io <;> rfl
  rw [haddr]; apply hEnv.hMapFind
  refine sfu_mapFind_spec (slot := slot) hm hNoSyn he fun hit m' hm' hhit =>
    hQ hit m' hm' fun hne2 hne0 => ?_
  obtain ⟨kP, kE, hkLive, heqv, hok⟩ := hhit hne2 hne0
  have hsym := lkExpr_eqv_symm _ _ heqv
  cases io with
  | false =>
    rcases hok with ⟨kE', _, hk', _, hpost⟩
    have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
    exact sfTcInferPostCastB_of_eqv heqv
      (hpost Δ hcompat (lkExprFVarsIn_of_eqv hsym hfv) (lkExprLC_of_eqv hsym hlc)
        (tcInferPreCastB_of_eqv hsym hpre))
  | true =>
    rcases hok with ⟨kE', _, hk', _, _, hor⟩
    have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
    rcases hor with hpost | ⟨uE, u', hst, hu, hhitS⟩
    · exact sfTcInferPostCastB_of_eqv heqv
        (hpost Δ hcompat (lkExprFVarsIn_of_eqv hsym hfv) (lkExprLC_of_eqv hsym hlc)
          (tcInferPreCastB_of_eqv hsym hpre))
    · have hstE := lkStripMData_sort_of_eqv heqv hst
      exact sfu_stripMData_sort_inferPost hIb hstE hu ((hpre.2 rfl).2 uE u' hstE hu) hhitS

/-- Extern 16b (`mapFind_infer_sort_sound`): real compiled `lk_expr_map_find` on `st+64`
returning `LiveExprIn H hit (.sort (.succ uE))` unconditionally (even at top sort boundary!). -/
theorem sfu_mapFind_infer_sort_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e eE uE m} {Q : Post [i64]}
    (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (he : LiveExprIn H e eE) (hst : lkStripMData eE = .sort uE)
    (hQ : ∀ hit m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → LiveExprIn H hit (.sort (.succ uE))) → Q (hit, ()) m') :
    Γ "lk_expr_map_find" [i64, i64, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, cfg.base.st + 64#64, e, ()) m Q (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  apply hEnv.hMapFind
  refine sfu_mapFind_spec (slot := .inferOnly) hm hNoSyn he fun hit m' hm' hhit =>
    hQ hit m' hm' fun hne2 hne0 => ?_
  obtain ⟨kP, kE, hkLive, heqv, kE', _, hk', _, hsort, _⟩ := hhit hne2 hne0
  have hkEq := liveExprIn_func hwfH hkLive hk'; subst hkEq
  exact hsort uE (lkStripMData_sort_of_eqv (lkExpr_eqv_symm _ _ heqv) hst)

/-! ## 3. Exact-`LkRcAcc` `lk_expr_pset_insert` & `lk_expr_pset_contains` Externs -/

/-- Extern 17 (`psetInsert_ok`): real compiled `lk_expr_pset_insert` on `st+160`/`st+184` over
`SfUnifiedTcInvAt`, absorbing permanent pair-set refs into `R_pin` while keeping caller `(R, A, F)`
completely unchanged! -/
theorem sfu_psetInsert_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k} {slot : SfPsetSlot} {a b m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hent : SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot a b)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q (r, ()) m') :
    Γ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  obtain ⟨hpsW, hpsS, hpsR⟩ := sfu_getPset_wf slot hcs; let ps := sfGetPset cs slot
  have hab : (∃ ea, LiveExprIn H a ea) ∧ (∃ eb, LiveExprIn H b eb) := by
    cases slot with
    | defEq => rcases hent with ⟨ea, eb, ha, hb, _⟩; exact ⟨⟨ea, ha⟩, ⟨eb, hb⟩⟩
    | fail => exact hent
  obtain ⟨⟨ea, haLive⟩, ⟨eb, hbLive⟩⟩ := hab
  let Ftc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.base.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.base.st ⋆
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Ftc)) m := by
    dsimp only [Ftc]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ps.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot hcsMem
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; dsimp only [Ftail]; fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (ps.mem (slot.addr cfg.base.st) ⋆
      (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆ Ftail))) m)
  obtain ⟨mPs, mObj, hu1, hd1, hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hmR : (lkExprPsetHdrMem (slot.addr cfg.base.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Eq mObj) mR := by
    unfold SfPsetState.mem at hmPs
    have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1, hmPs, rfl⟩; fperm h
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩
  have hwf0 := lkZoneCore_to_mapHeapWf w0 htc hcs0 hNoSyn hLift
  have hOldDisj : ps.entries ≠ 0#64 →
      ps.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ps.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (ps.entries, lc) → False) ∧
      allocMapUnion cs.bufLive A ps.entries = some ps.allocCap := fun hne => by
    have hbl := sfu_bufLive_get_pset slot hcs (by fperm hmem) hne
    have hblU : allocMapUnion cs.bufLive A ps.entries = some ps.allocCap := by
      unfold allocMapUnion; rw [hbl]
    have hreg : (region ps.entries ps.allocCap ⋆ w0.mem ⋆
        (lkExprPsetHdrMem (slot.addr cfg.base.st) ps.entries ps.cap ps.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ps.entries ps.allocCap)
        (fun _ hx => psetBufFoot_to_region hpsW hne hx)
        (by unfold SfPsetState.mem at hmW0; fperm hmW0 :
          (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆
            (w0.mem ⋆ lkExprPsetHdrMem (slot.addr cfg.base.st) ps.entries ps.cap ps.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hpsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn H p e then Classical.choose h else .bvar 0
  have hExprOf : ∀ p, (∃ e, LiveExprIn H p e) → LiveExprIn H p (exprOf p) := fun p hex => by
    dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hR0 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc cs r + R_pin r) +
      cfg.R_env r) q → LkLiveObjAtH H q :=
    fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
  have hMapRcSetPset : ∀ psB, sfTcCachesMapRc (sfSetPset cs slot psB) = sfTcCachesMapRc cs :=
    fun _ => by cases slot <;> rfl
  apply hEnv.hPsetIns
  refine ⟨cfg.base.M, H, exprOf, ea, eb, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap,
    ps.len, ps.es, ps.allocCap, Ftail, mObj, mR, hwf0, hpsW.2.1,
    fun h => let x := hpsW.2.2.2 h; let d := hOldDisj h
             ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ d.2.2.2,
              fun _ => ⟨by cases hH : H ps.entries with
                          | none => rfl | some o => exact absurd ((w0.domH _).mp ⟨o, hH⟩) d.1,
                        fun q o hq lc hmp => d.2.2.1 q o lc hq hmp⟩⟩,
    hLift, hmR, hmObj, haLive, hbLive,
    fun _ _ e hmE hsE _ _ => by
      have habE : (∃ ea', LiveExprIn H e.a ea') ∧ (∃ eb', LiveExprIn H e.b eb') := by
        cases slot with
        | defEq => rcases hpsS e hmE hsE with ⟨x, y, hx, hy, _⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        | fail => exact hpsS e hmE hsE
      exact ⟨hExprOf _ habE.1, hExprOf _ habE.2⟩,
    fun r regs' m' _ _ hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt => ?_⟩
  · have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
        (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.base.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        (ps.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    rw [hsetEq] at hmCs
    exact hQ r H m' (LkHeapLe.refl H)
      ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs,
       hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Ftc] at hmCs; fperm hmCs⟩
  · rcases hSt with
      ⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    let cs1 := sfSetPset cs slot ps1
    have hcap1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
    have hsubAndW : ps.len.toNat < cap1.toNat ∧ (∀ p, cs1.bufLive p = none ∨ A p = none) ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        ∃ (w1 : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
            (allocMapUnion cs1.bufLive A) 0),
          w1.regs = regs1 ∧ w1.live = live1 ∧
          (MultiHeapInv cfg.base.rt regs1 live1 ⋆ lkRtMetaMem cfg.base.rt w1.rm ⋆
           lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H w1.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
           ps1.mem (slot.addr cfg.base.st) ⋆ TcTail) m1 := by
      have hm1Full := sep_mono (fun _ hx => by subst hx; exact hmObj)
        (by fperm hm1 : (Eq mObj ⋆ _) m1)
      by_cases hrg : ps.cap = 0#64 ∨ ps.cap.ult ((ps.len + 1#64) * 2#64) = true
      · obtain ⟨hnone1, hlenLt1, hst1, hliveEq⟩ := hReh hrg
        have hsub1 : ∀ e ∈ es1, e.state ≠ 0#64 →
            ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b := by
          intro e he hst
          have hs1 : e.state = 1#64 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
          obtain ⟨_, e0, he0, hs0, ha0, hb0, _, _⟩ := (hmem1 e.a e.b e.ha e.hb).mp
            ⟨e, he, hs1, rfl, rfl, rfl, rfl⟩
          exact ⟨e0, he0, by rw [hs0]; decide, ha0, hb0⟩
        have hNotInU : allocMapUnion cs.bufLive A entries1 = none := by
          cases h : allocMapUnion cs.bufLive A entries1 with
          | none => rfl | some c => rw [w0.extra entries1 c h] at hnone1; cases hnone1
        have hNotInCs : cs.bufLive entries1 = none := by
          cases h : cs.bufLive entries1 with
          | none => rfl
          | some c => unfold allocMapUnion at hNotInU; rw [h] at hNotInU; cases hNotInU
        have hNotInA : A entries1 = none := by
          unfold allocMapUnion at hNotInU; rw [hNotInCs] at hNotInU; exact hNotInU
        have hbl1Eq := sfu_bufLive_swap_pset slot ps1 hcs hcsMem he1 hNotInCs
        obtain ⟨hdisj1, hblU1⟩ := allocMapUnion_swap_left hdisjA hNotInA
          (fun h => sfu_bufLive_get_pset slot hcs hcsMem h) hbl1Eq
        subst hliveEq
        let w1Raw := lkZoneCore_swap_ext w0 regs1 ps.entries entries1 ps.allocCap allocCap1 hnone1
          hOldDisj (F' := ps1.mem (slot.addr cfg.base.st) ⋆ TcTail)
          (by unfold SfPsetState.mem; dsimp only [ps1, Ftail] at hm1Full ⊢; fperm hm1Full)
        let w1 := lkZoneCore_cast_ext_c hblU1.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_c hblU1.symm w1Raw
        refine ⟨hlenLt1, hdisj1, hsub1, w1, hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
      · have hc0 : ps.cap ≠ 0#64 := fun h => hrg (Or.inl h)
        have hgf : ps.cap.ult ((ps.len + 1#64) * 2#64) = false :=
          Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)
        obtain ⟨hlEq, heEq, hcEq, hesEq⟩ := hnoReh hc0 hgf
        subst hlEq; subst heEq; subst hcEq; subst hesEq
        have hlenLt1 : ps.len.toNat < ps.cap.toNat := by
          have hle : ps.len.toNat ≤ ps.cap.toNat := hpsW.1
          have hlt : ps.cap.toNat < 2 ^ 58 := (hpsW.2.2.2 he1).2.1
          unfold BitVec.ult at hgf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgf
          have ha1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1' : ((ps.len + 1#64) * 2#64).toNat = (ps.len.toNat + 1) * 2 := by
            rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        have hAllocEq : allocCap1 = ps.allocCap :=
          Option.some.inj (hlive1.symm.trans (w0.extra _ _ (hOldDisj he1).2.2.2))
        have hblEq : cs1.bufLive = cs.bufLive := sfTcCaches_bufLive_same_pset rfl hAllocEq
        have hblUEq : allocMapUnion cs1.bufLive A = allocMapUnion cs.bufLive A := by rw [hblEq]
        let w1Raw : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
            (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs1 }
        let w1 := lkZoneCore_cast_ext_c hblUEq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_c hblUEq.symm w1Raw
        refine ⟨hlenLt1, hblEq.symm ▸ hdisjA, (fun e he hs => ⟨e, he, hs, rfl, rfl⟩), w1,
          hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
    obtain ⟨hlenLt1, hdisj1, hsub1, w1, hw1Regs, hw1Live, hm1W⟩ := hsubAndW
    have hPackW1 : ∀ {H' : LkHeapMap} {psB : SfPsetState} {mB : Mem 64},
        (∀ p, (∃ o, H' p = some o) ↔ (∃ o, H p = some o)) →
        (∀ p o, H' p = some o → ∃ o0, H p = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
          o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
          o.hdr.rc ≠ 0#32) →
        (sfSetPset cs slot psB).bufLive = cs1.bufLive →
        (MultiHeapInv cfg.base.rt regs1 live1 ⋆ lkRtMetaMem cfg.base.rt w1.rm ⋆
         lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H' w1.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
         psB.mem (slot.addr cfg.base.st) ⋆ TcTail) mB →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
          (allocMapUnion (sfSetPset cs slot psB).bufLive A) ⋆
         (psB.mem (slot.addr cfg.base.st) ⋆ TcTail)) mB := by
      intro H' psB mB hdomEq hSame hblEq hmB
      let w' : LkZoneCoreData cfg.base.rt H' [] LkHeapMap.empty 0
          (allocMapUnion cs1.bufLive A) 0 :=
        { w1 with
          disjHQ := fun _ => Or.inr rfl,
          domH := fun q => (hdomEq q).trans (w1.domH q),
          objWf := fun q o hqo => by
            rcases hqo with h1 | h2
            · obtain ⟨o0, h0, hcap, hpay, htag, hoth, hcsz, hrc0⟩ := hSame q o h1
              have hw := w1.objWf q o0 (Or.inl h0)
              have hwfP' : o.pay.Wf o.hdr o.cap := by
                have hwf0 := hw.2.2.2.2.2.1
                rw [hpay, hcap]; cases hp0 : o0.pay <;>
                  (rw [hp0] at hwf0; dsimp only [LkObjPayload.Wf] at hwf0 ⊢
                   try rw [htag]
                   try rw [hoth]
                   exact hwf0)
              exact ⟨hw.1, hw.2.1, hw.2.2.1, hrc0, hcap ▸ hw.2.2.2.2.1, hwfP',
                fun d l hdl => hw.2.2.2.2.2.2 d l (hpay ▸ hdl)⟩
            · unfold LkHeapMap.empty at h2; cases h2
          liveDom := fun q => by
            rw [w1.liveDom q]; constructor
            · rintro (h1 | h2 | h3 | h4 | ⟨r, o0, lc, hr0, hmp⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · rcases hr0 with h1 | h2
                · obtain ⟨o1, h1'⟩ := (hdomEq r).mpr ⟨o0, h1⟩
                  obtain ⟨o0', h0', _, hpay, _, _, _, _⟩ := hSame r o1 h1'
                  rw [h1] at h0'; injection h0' with hEq; subst hEq
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o1, lc, Or.inl h1', hpay ▸ hmp⟩)))
                · unfold LkHeapMap.empty at h2; cases h2
            · rintro (h1 | h2 | h3 | h4 | ⟨r, o1, lc, hr1, hmp⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · rcases hr1 with h1 | h2
                · obtain ⟨o0, h0, _, hpay, _, _, _, _⟩ := hSame r o1 h1
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o0, lc, Or.inl h0, hpay ▸ hmp⟩)))
                · unfold LkHeapMap.empty at h2; cases h2 }
      have hcore := lkZoneCore_pack w'
        (F := LkPersistMem LkPersistMap.empty ⋆ psB.mem (slot.addr cfg.base.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, w']; rw [hw1Regs, hw1Live]; fperm hmB)
      rw [hblEq]; exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
    have hm1Ext := hPackW1 (psB := ps1) (fun _ => Iff.rfl)
      (fun p o hp => ⟨o, hp, rfl, rfl, rfl, rfl, rfl, (w1.objWf p o (Or.inl hp)).2.2.2.1⟩)
      rfl hm1W
    have hW1 : ps1.Wf :=
      ⟨Nat.le_of_lt hlenLt1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
       fun h => absurd h he1, fun _ =>
        ⟨hes1, hcapLt1, by dsimp only [ps1]; rw [hcnt1]; split; · exact Nat.zero_le _
                           · exact (hpsW.2.2.2 ‹_›).2.2.1,
         hle1, hfit1, by dsimp only [ps1]; omega⟩⟩
    have hS1 : SfPsetSemOk
        (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot) ps1.es :=
      fun e he hst => by
        obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hst
        rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
    have hR1 : ∀ e ∈ ps1.es, e.state ≠ 0#64 →
        HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b := fun e he hst => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hst
      rw [← ha0, ← hb0]; exact hpsR e0 he0 hs0
    have hcs1 := sfu_wf_setPset slot ps1 hcs hW1 hS1 hR1
    have hm1Cs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hm1Ext; fperm hm1Ext)
    refine ⟨hQ 2#32 H m1 (LkHeapLe.refl H)
        ⟨hFr, dyn, cs1, R_pin, hdisj1, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
         by rw [hMapRcSetPset ps1]; exact hrc, by rw [hMapRcSetPset ps1]; exact hRlive,
         hcs1, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Ftc] at hm1Cs; fperm hm1Cs⟩,
      ?_⟩
    dsimp only [lkExprPsetCanonPair]
    let pC := if (lkDataHash ea.data).ule (lkDataHash eb.data) = true then
                (a, b, lkDataHash ea.data, lkDataHash eb.data)
              else (b, a, lkDataHash eb.data, lkDataHash ea.data)
    have hCanonOk :
        SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot pC.1 pC.2.1 := by
      dsimp only [pC]; split; · exact hent
      · exact sfu_psetSlot_entryOk_symm slot hent
    have hCanonLive : LkLiveObjAtH H pC.1 ∧ LkLiveObjAtH H pC.2.1 := by
      dsimp only [pC]; split
      · exact ⟨liveExprIn_liveObjAtH haLive, liveExprIn_liveObjAtH hbLive⟩
      · exact ⟨liveExprIn_liveObjAtH hbLive, liveExprIn_liveObjAtH haLive⟩
    have hwfH0' : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o hq => let hw := w1.objWf q o (Or.inl hq); ⟨hw.1, hw.2.1, hw.2.2.2.1⟩
    intro dst hdst hst0
    refine sfu_inc_objs_step w1.nd w1.domH hwfH0' hCanonLive.1 (by fperm hm1W) fun m2 hm2 => ?_
    obtain ⟨hleA, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01⟩ :=
      sfu_heapState_incAtN pC.1 hwfH hndH htc hmpz hmpzB hcs0
    let H1 := H.incAtN pC.1 1
    obtain ⟨hdom1Eq, hSame1⟩ := sfu_same_incAtN pC.1 (fun q o hq => (hwfH0' q o hq).2.2)
    have hwfH1' : ∀ q o, H1 q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o hq =>
        let ⟨o0, h0, _, _, _, _, _, hrc0⟩ := hSame1 q o hq
        ⟨(hwfH0' q o0 h0).1, (hwfH0' q o0 h0).2.1, hrc0⟩
    have hLive2_1 : LkLiveObjAtH H1 pC.2.1 :=
      hCanonLive.2.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hleA _ oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    refine ⟨lkRtMetaMem cfg.base.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem H1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ TcTail,
      by unfold SfPsetState.mem at hm2; dsimp only [ps1] at hm2; fperm hm2,
      sfu_inc_objs_step w1.nd (fun q => (hdom1Eq q).trans (w1.domH q)) hwfH1' hLive2_1
        (by fperm hm2) fun m3 hm3 => ?_⟩
    obtain ⟨hle12, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02⟩ :=
      sfu_heapState_incAtN pC.2.1 hwf1 hnd1 htc1 hmpz1 hmpzB1 hcs01
    have hleB := hleA.trans hle12; let H2 := H1.incAtN pC.2.1 1
    obtain ⟨hdom2Eq, hSame2⟩ := sfu_same_incAtN pC.2.1 (fun q o hq => (hwfH1' q o hq).2.2)
    refine ⟨lkRtMetaMem cfg.base.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem H2 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ TcTail,
      by unfold SfPsetState.mem at hm3; dsimp only [ps1] at hm3; fperm hm3, fun m4 hm4 => ?_⟩
    let psNew : SfPsetState :=
      ⟨entries1, cap1, ps.len + 1#64,
        es1.set dst ⟨pC.1, pC.2.1, pC.2.2.1, pC.2.2.2, 1#64⟩, allocCap1⟩
    let csNew := sfSetPset cs slot psNew
    let R_pin' : BitVec 64 → Nat := rcAdd1 (rcAdd1 R_pin pC.1) pC.2.1
    have hPinLe : ∀ q, R_pin q ≤ R_pin' q := fun q => by
      dsimp only [R_pin']; unfold rcAdd1; omega
    have hlen1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hWNew : psNew.Wf := by
      obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hW1.2.2.2 he1
      refine ⟨by dsimp only [psNew]; omega, hW1.2.1, fun h0 => absurd h0 he1, fun _ =>
        ⟨by dsimp only [psNew]; rw [List.length_set, h1'], h2', by
          dsimp only [psNew]; rw [hlen1]
          exact Nat.le_trans (psetCountUsed_set_empty es1 dst hdst _ hst0) (Nat.succ_le_succ h3'),
         h4', h5', h6'⟩⟩
    have hSNew : SfPsetSemOk
        (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H2 slot) psNew.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; dsimp only [psNew] at hst ⊢; rw [List.getElem_set_self]
        exact sfu_psetSlot_entryOk_mono slot hleB hCanonOk
      · dsimp only [psNew] at hst ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfu_psetSlot_entryOk_mono slot hleB
          (hS1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst)
    have hRNew : ∀ e ∈ psNew.es, e.state ≠ 0#64 →
        HeapReach H2 (rcSupp R_pin') e.a ∧ HeapReach H2 (rcSupp R_pin') e.b := by
      have hfpPin : LiveFootprint H (HeapReach H (rcSupp R_pin)) :=
        liveFootprint_reach hndH fun q hq =>
          hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; dsimp only [psNew]; rw [List.getElem_set_self]
        exact ⟨TwoZoneReach.root (by
                  unfold rcSupp; dsimp only [R_pin']; unfold rcAdd1
                  rw [ite_eq_left rfl]; omega),
               TwoZoneReach.root (by
                  unfold rcSupp; dsimp only [R_pin']; unfold rcAdd1
                  rw [ite_eq_left rfl]; omega)⟩
      · dsimp only [psNew] at hst ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        obtain ⟨ra, rb⟩ := hR1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst
        have hlift : ∀ p, HeapReach H (rcSupp R_pin) p → HeapReach H2 (rcSupp R_pin') p :=
          fun p hp => heapReach_mono_root (fun q hq => by
            unfold rcSupp at hq ⊢; have := hPinLe q; omega) p
            (heapReach_of_heapLeOn hfpPin hleB.to_on (fun _ h => TwoZoneReach.root h) p hp)
        exact ⟨hlift _ ra, hlift _ rb⟩
    have hcsSetId : sfSetPset cs1 slot psNew = csNew := by cases slot <;> rfl
    have hcs1_2 : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin' cs1 :=
      sfUnifiedCachesWf_mono_Rpin hPinLe
        (sfUnifiedCachesWf_mono_on hndH
          (fun q hq => hRlive q (by rw [hMapRcSetPset ps1] at hq
                                    unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
          hleB.to_on hcs1)
    have hcsNew : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin' csNew := by
      rw [← hcsSetId]; exact sfu_wf_setPset slot psNew hcs1_2 hWNew hSNew hRNew
    have hblNew : csNew.bufLive = cs1.bufLive := by
      rw [← hcsSetId]
      have hpsEq : sfGetPset cs1 slot = ps1 := by cases slot <;> rfl
      exact sfTcCaches_bufLive_same_pset (by rw [hpsEq]) (by rw [hpsEq])
    have hm4Ext := hPackW1 (psB := psNew) (fun q => (hdom2Eq q).trans (hdom1Eq q))
      (fun q o hq =>
        let ⟨o1, h1, c2, p2, t2, o2, s2, r2⟩ := hSame2 q o hq
        let ⟨o0, h0, c1, p1, t1, o1', s1, _⟩ := hSame1 q o1 h1
        ⟨o0, h0, c2.trans c1, p2.trans p1, t2.trans t1, o2.trans o1', s2.trans s1, r2⟩)
      hblNew (by unfold SfPsetState.mem; dsimp only [psNew, pC]; fperm hm4)
    have hm4Cs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hm4Ext; fperm hm4Ext)
    have htotEq :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin' q) + rcFull cfg.R_env R q) =
        rcAdd1 (rcAdd1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env R q) pC.1) pC.2.1 := by
      funext q; rw [hMapRcSetPset psNew]; dsimp only [R_pin']; simp only [rcAdd1]; omega
    have hrc2 : LkRcInv H2 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin' q) +
        rcFull cfg.R_env R q) := by
      rw [htotEq]; exact lkRcInv_inc (lkRcInv_inc hrc pC.1) pC.2.1
    have hup2 : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH H2 q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hleB q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive2 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csNew r + R_pin' r) +
        rcFull cfg.R_env R r) q → LkLiveObjAtH H2 q := fun q hq => by
      rw [htotEq] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hq2 : q = pC.2.1
      · subst hq2; exact hup2 pC.2.1 hCanonLive.2
      · rw [ite_eq_right hq2, Nat.add_zero] at hq
        by_cases hq1 : q = pC.1
        · subst hq1; exact hup2 pC.1 hCanonLive.1
        · rw [ite_eq_right hq1, Nat.add_zero] at hq; exact hup2 q (hRlive q hq)
    have hrlp2 : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
      hrlp.imp id (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only at hq ⊢; have := hPinLe q; omega) dyn.lpP)
    have hRpinEnv' : ∀ q, rcSupp (fun r => R_pin' r + cfg.R_env r) q → LkLiveObjAtH H q :=
      fun q hq => by
        unfold rcSupp at hq; dsimp only [R_pin'] at hq; unfold rcAdd1 at hq
        by_cases hq2 : q = pC.2.1
        · subst hq2; exact hCanonLive.2
        · rw [ite_eq_right hq2, Nat.add_zero] at hq
          by_cases hq1 : q = pC.1
          · subst hq1; exact hCanonLive.1
          · rw [ite_eq_right hq1, Nat.add_zero] at hq
            exact hR0 q (by unfold rcSupp; dsimp only; omega)
    exact hQ 1#32 H2 m4 hleB
      (sfu_repack_mono_cs hFr (hblNew ▸ hdisj1) hleB hwf2 hnd2 htc2 hmpz2 hmpzB2 hcs02
        hndH hRlive2 hRpinEnv' hrc2 hcsNew hfl hcompat hndV hch hlp hrlp2
        (by dsimp only [Ftc] at hm4Cs; fperm hm4Cs))

/-- Extern 18 (`psetContains_defEq_sound`): real compiled `lk_expr_pset_contains` on `st+160`
returning symmetric 19-rule `IsDefEqCastB`! -/
theorem sfu_psetContains_defEq_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k a b a' b' Aty m} {Q : Post [i32]}
    (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (hda : denVOfHC InBound bud env oc lkenv lps v H Δ a a')
    (hdb : denVOfHC InBound bud env oc lkenv lps v H Δ b b')
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' Aty ∨
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx b' Aty)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 →
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx a' b' Aty) → Q (r, ()) m') :
    Γ "lk_expr_pset_contains" [i64, i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, cfg.base.st + 160#64, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  have hwfH := hm.to_heapWf
  obtain ⟨aE, ha, _, hcoha, htra⟩ := hda
  obtain ⟨bE, hb, _, hcohb, htrb⟩ := hdb
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, _, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  obtain ⟨hpsW, hpsS, _⟩ := sfu_getPset_wf .defEq hcs; let ps := cs.pDefEq
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    sfRestPsetMem cs .defEq cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      (ps.mem (cfg.base.st + 160#64) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .defEq (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ps, SfPsetSlot.addr] at h1 ⊢; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 160#64) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprPsetHdrMem (cfg.base.st + 160#64) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 := lkZoneCore_to_mapHeapWf w0 htc hcs0 hNoSyn hLift
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn H p e then Classical.choose h else .bvar 0
  have hExprOf : ∀ p, (∃ e, LiveExprIn H p e) → LiveExprIn H p (exprOf p) := fun p hex => by
    dsimp only [exprOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  apply hEnv.hPsetCont
  refine ⟨cfg.base.M, H, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries, ps.cap,
    ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0, hLift, hmR, ha, hb,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      rcases hpsS ent hmE hsE with ⟨x, y, hx, hy, _⟩; exact ⟨hExprOf _ ⟨x, hx⟩, hExprOf _ ⟨y, hy⟩⟩⟩,
    fun res regs' m' _ hm' hres => ?_⟩
  have hmInv' : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
        (allocMapUnion cs.bufLive A) 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 160#64) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        (ps.mem (cfg.base.st + 160#64) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_pset_unfocus .defEq
      (by dsimp only [SfPsetSlot.addr, TcTail] at hmExt' ⊢; fperm hmExt')
    have hsetEq : sfSetPset cs .defEq ps = cs := rfl
    rw [hsetEq] at h3
    exact ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs,
      hfl, hcompat, hndV, hch, hlp, hrlp, by fperm h3⟩
  refine hQ res m' hmInv' fun hne2 hne0 => ?_
  rcases hres with rfl | rfl | ⟨rfl, ent, hmE, hsE, hpair⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · rcases hpsS ent hmE hsE with ⟨xE, yE, hx, hy, hpost⟩
    have hxEq := liveExprIn_func hwfH (hExprOf _ ⟨xE, hx⟩) hx
    have hyEq := liveExprIn_func hwfH (hExprOf _ ⟨yE, hy⟩) hy
    dsimp only [exprOf] at hxEq hyEq hpair
    rw [dite_eq_left ⟨xE, hx⟩] at hxEq hpair
    rw [dite_eq_left ⟨yE, hy⟩] at hyEq hpair
    rw [hxEq, hyEq] at hpair
    rcases hpair with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · have hsa := lkExpr_eqv_symm _ _ hxa; have hsb := lkExpr_eqv_symm _ _ hyb
      exact hpost Δ a' b' Aty hcompat (trExprCohSub_of_eqv hsa hcoha)
        (trExprCohSub_of_eqv hsb hcohb) (Or.inl ⟨trExprS_of_eqv hsa htra, trExprS_of_eqv hsb htrb⟩)
        hT
    · have hsb := lkExpr_eqv_symm _ _ hxb; have hsa := lkExpr_eqv_symm _ _ hya
      exact hpost Δ a' b' Aty hcompat (trExprCohSub_of_eqv hsb hcohb)
        (trExprCohSub_of_eqv hsa hcoha) (Or.inr ⟨trExprS_of_eqv hsb htrb, trExprS_of_eqv hsa htra⟩)
        hT

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfu_mapInsert_spec
#assert_std3 sfu_mapInsert_ok
#assert_std3 sfu_mapFind_spec
#assert_std3 sfu_mapFind_whnf_sound
#assert_std3 sfu_mapFind_infer_sound
#assert_std3 sfu_mapFind_infer_sort_sound
#assert_std3 sfu_psetInsert_ok
#assert_std3 sfu_psetContains_defEq_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
