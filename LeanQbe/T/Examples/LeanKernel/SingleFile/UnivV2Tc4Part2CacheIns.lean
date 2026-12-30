/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Cache
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 5: Semantic 7-Cache Insert Operations on `v2TcSemInvB`
(`SingleFile/UnivV2Tc4Part2CacheIns`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `v2Sem_mapEntryValid_heap_fwd`: transfers `v2Sem_mapEntryValid` forward across any heap
   extension preserving `LiveExprIn H vPtr rE`.
2. `v2Sem_mapInsert_ok`: exact-RC + semantic `lk_expr_map_insert` on `v2TcSemInvB` (`c0..c4`),
   supporting rehash, empty-slot insert, and key-equivalent overwrite (with `lk_dec` on old val)
   while preserving `v2TcSemCachesValidB`.
3. `v2Sem_psetInsert_ok`: exact-RC + semantic `lk_expr_pset_insert` on `v2TcSemInvB` (`s0, s1`),
   supporting rehash and canonical-pair insert while preserving `v2TcSemCachesValidB`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2CacheIns

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsData Core.ProofsTwoZone Core.ProofsExpr
open Core.ProofsCoreAlgExprMap Core.ProofsCoreAlgExprMap2
open Env.Spec
open TypeChecker.LocalCtxProofs TypeChecker.EngineProofs TypeChecker.EngineWpState
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivTcCicEnvWpZoneEx
open UnivTcCicEnvWpInv
open UnivTcCicEnvWpCacheBase
open UnivTcCicUnifiedWpBase
open UnivTcCicUnifiedWpMapRc
open UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_liveObjAtH
open UnivTcWhnfDeepWpInstBase
open UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open UnivTcFullAssemblyWpBase
open UnivTcTotalTermBase
open UnivTcTotalTermEnv
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeBase
open UnivMpzBoundLeMapRc
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_extra sfMpzBoundLeExtraSpecs)
open UnivMpzBoundLePart1Cache (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr
  lkExprSubHeap_liveExpr_rev lkExprSubHeap_tcWf liveExprIn_of_strictSub)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Cache
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2CacheIns leaked arch imports: {arch.toList}"

local macro "mem_extra_idx_ci" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

/-! ## 0. Private Cache-Buffer, IncAtN, & Semantic Transfer Helpers -/

private def ci_cast_ext {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 e2 0 := h ▸ w

private theorem ci_cast_ext_fields {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    (ci_cast_ext h w).regs = w.regs ∧ (ci_cast_ext h w).live = w.live ∧
    (ci_cast_ext h w).rm = w.rm ∧ (ci_cast_ext h w).addrs = w.addrs ∧
    (ci_cast_ext h w).dsRest = w.dsRest ∧ (ci_cast_ext h w).dsCapBytes = w.dsCapBytes := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ci_getMap_wf {H R_pin cs} (slot : SfCacheSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) :
    (sfGetMap cs slot).Wf ∧ SfMapState01 (sfGetMap cs slot).es ∧
    SfMapSemOk (SfMemSafePairOk H) (sfGetMap cs slot).es ∧
    SfMapSlabWf (sfGetMap cs slot) := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    _, _, _, _, _, _, _, _, sl1, sl2, sl3, sl4, sl5, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem ci_getPset_wf {H R_pin cs} (slot : SfPsetSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) :
    (sfGetPset cs slot).Wf ∧ SfPsetState01 (sfGetPset cs slot).es ∧
    SfPsetSemOk (SfMemSafePairOk H) (sfGetPset cs slot).es ∧
    (∀ e ∈ (sfGetPset cs slot).es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) ∧
    SfPsetSlabWf (sfGetPset cs slot) := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    w6, z6, s6, c6, w7, z7, s7, c7, _, _, _, _, _, sl6, sl7, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem ci_wf_setMap {H R_pin cs} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hw : ms'.Wf) (hz : SfMapState01 ms'.es)
    (hs : SfMapSemOk (SfMemSafePairOk H) ms'.es) (hsl : SfMapSlabWf ms') :
    SfMemSafeCachesWf H R_pin (sfSetMap cs slot ms') := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, hrcP⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    w6, z6, s6, c6, w7, z7, s7, c7, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, sl6, sl7, hrcP⟩

private theorem ci_wf_setPset {H R_pin cs} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hw : ps'.Wf) (hz : SfPsetState01 ps'.es)
    (hs : SfPsetSemOk (SfMemSafePairOk H) ps'.es)
    (hc : ∀ e ∈ ps'.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b)
    (hsl : SfPsetSlabWf ps')
    (hrcP' : ∀ p, sfPsetSlotRc (sfSetPset cs slot ps').pDefEq.es p +
      sfPsetSlotRc (sfSetPset cs slot ps').pFail.es p ≤ R_pin p) :
    SfMemSafeCachesWf H R_pin (sfSetPset cs slot ps') := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, _⟩
  cases slot <;> exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, sl1, sl2, sl3, sl4, sl5, ‹_›, ‹_›, hrcP'⟩

private theorem ci_caches_pin_mono {H R_pin R_pin' cs} (hle : ∀ q, R_pin q ≤ R_pin' q)
    (hcs : SfMemSafeCachesWf H R_pin cs) : SfMemSafeCachesWf H R_pin' cs := by
  have hr : ∀ {p}, HeapReach H (rcSupp R_pin) p → HeapReach H (rcSupp R_pin') p := fun {p} hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; have := hle q; omega) p hp
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, hSlab⟩
  exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, fun e he hs => ⟨hr (c6 e he hs).1, hr (c6 e he hs).2⟩,
    w7, z7, s7, fun e he hs => ⟨hr (c7 e he hs).1, hr (c7 e he hs).2⟩,
    sfCachesSlabRcWf_pin_mono hle hSlab⟩

private theorem ci_cachesMapRc_ge_slot (cs : SfTcCaches) (slot : SfCacheSlot) (p : BitVec 64) :
    sfMapSlotRc (sfGetMap cs slot).es p ≤ sfTcCachesMapRc cs p := by
  cases slot <;> unfold sfTcCachesMapRc sfGetMap <;> dsimp only <;> omega

private theorem ci_buf_disj_ne {p1 p2 : BitVec 64} {c1 c2 : Nat} {P1 P2 R : Mem 64 → Prop}
    {m : Mem 64} (h1 : ∀ m1, P1 m1 → region p1 c1 m1) (h2 : ∀ m2, P2 m2 → region p2 c2 m2)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hm : (P1 ⋆ P2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m23, _, hd12, hm1, hm23⟩ := sep_iff.mp (by fperm hm : (P1 ⋆ (P2 ⋆ R)) m)
  obtain ⟨m2, w, rfl, _, hm2, _⟩ := sep_iff.mp hm23
  have hmem : p1 ∈ m1.inter (m2.union w) :=
    Std.ExtHashMap.mem_inter_iff.mpr ⟨mem_dom_of_region_pos hc1 (h1 m1 hm1),
      Std.ExtHashMap.mem_union_iff.mpr (Or.inl (mem_dom_of_region_pos hc2 (h2 m2 hm2)))⟩
  rw [hd12] at hmem; simp at hmem

private theorem ci_bufs_disj {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m) :
    let m1 := cs.mInfer; let m2 := cs.mInferOnly; let m3 := cs.mWhnf
    let m4 := cs.mWhnfCore; let m5 := cs.mUnfold; let p6 := cs.pDefEq; let p7 := cs.pFail
    (m1.entries ≠ 0#64 → m1.entries ≠ m2.entries ∧ m1.entries ≠ m3.entries ∧
      m1.entries ≠ m4.entries ∧ m1.entries ≠ m5.entries ∧ m1.entries ≠ p6.entries ∧
      m1.entries ≠ p7.entries) ∧
    (m2.entries ≠ 0#64 → m2.entries ≠ m1.entries ∧ m2.entries ≠ m3.entries ∧
      m2.entries ≠ m4.entries ∧ m2.entries ≠ m5.entries ∧ m2.entries ≠ p6.entries ∧
      m2.entries ≠ p7.entries) ∧
    (m3.entries ≠ 0#64 → m3.entries ≠ m1.entries ∧ m3.entries ≠ m2.entries ∧
      m3.entries ≠ m4.entries ∧ m3.entries ≠ m5.entries ∧ m3.entries ≠ p6.entries ∧
      m3.entries ≠ p7.entries) ∧
    (m4.entries ≠ 0#64 → m4.entries ≠ m1.entries ∧ m4.entries ≠ m2.entries ∧
      m4.entries ≠ m3.entries ∧ m4.entries ≠ m5.entries ∧ m4.entries ≠ p6.entries ∧
      m4.entries ≠ p7.entries) ∧
    (m5.entries ≠ 0#64 → m5.entries ≠ m1.entries ∧ m5.entries ≠ m2.entries ∧
      m5.entries ≠ m3.entries ∧ m5.entries ≠ m4.entries ∧ m5.entries ≠ p6.entries ∧
      m5.entries ≠ p7.entries) ∧
    (p6.entries ≠ 0#64 → p6.entries ≠ m1.entries ∧ p6.entries ≠ m2.entries ∧
      p6.entries ≠ m3.entries ∧ p6.entries ≠ m4.entries ∧ p6.entries ≠ m5.entries ∧
      p6.entries ≠ p7.entries) ∧
    (p7.entries ≠ 0#64 → p7.entries ≠ m1.entries ∧ p7.entries ≠ m2.entries ∧
      p7.entries ≠ m3.entries ∧ p7.entries ≠ m4.entries ∧ p7.entries ≠ m5.entries ∧
      p7.entries ≠ p6.entries) := by
  rcases hcs with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, _, w7, _, _, _, _⟩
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
  have mm : ∀ {a b : SfMapState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprMapBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ci_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
        (fun _ => mapBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have mp : ∀ {a : SfMapState} {b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf →
      a.entries ≠ 0#64 → (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ci_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
        (fun _ => psetBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have pp : ∀ {a b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprPsetBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries := by
    intro a b Q ha hb hne hsep
    by_cases h0 : b.entries = 0#64
    · rw [h0]; exact hne
    · exact ci_buf_disj_ne (fun _ => psetBufFoot_to_region ha hne)
        (fun _ => psetBufFoot_to_region hb h0)
        (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have flip : ∀ {x y : BitVec 64}, (x ≠ 0#64 → x ≠ y) → y ≠ 0#64 → y ≠ x :=
    fun h hy heq => h (heq ▸ hy) heq.symm
  have d12 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mInferOnly.entries := fun h =>
    mm w1 w2 h (by fperm hb : (b1 ⋆ b2 ⋆ (b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d13 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mWhnf.entries := fun h =>
    mm w1 w3 h (by fperm hb : (b1 ⋆ b3 ⋆ (b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d14 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mWhnfCore.entries := fun h =>
    mm w1 w4 h (by fperm hb : (b1 ⋆ b4 ⋆ (b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d15 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.mUnfold.entries := fun h =>
    mm w1 w5 h (by fperm hb : (b1 ⋆ b5 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d16 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.pDefEq.entries := fun h =>
    mp w1 w6 h (by fperm hb : (b1 ⋆ b6 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d17 : cs.mInfer.entries ≠ 0#64 → cs.mInfer.entries ≠ cs.pFail.entries := fun h =>
    mp w1 w7 h (by fperm hb : (b1 ⋆ b7 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d23 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.mWhnf.entries := fun h =>
    mm w2 w3 h (by fperm hb : (b2 ⋆ b3 ⋆ (b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d24 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.mWhnfCore.entries := fun h =>
    mm w2 w4 h (by fperm hb : (b2 ⋆ b4 ⋆ (b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d25 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.mUnfold.entries := fun h =>
    mm w2 w5 h (by fperm hb : (b2 ⋆ b5 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d26 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.pDefEq.entries := fun h =>
    mp w2 w6 h (by fperm hb : (b2 ⋆ b6 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d27 : cs.mInferOnly.entries ≠ 0#64 → cs.mInferOnly.entries ≠ cs.pFail.entries := fun h =>
    mp w2 w7 h (by fperm hb : (b2 ⋆ b7 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d34 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.mWhnfCore.entries := fun h =>
    mm w3 w4 h (by fperm hb : (b3 ⋆ b4 ⋆ (b1 ⋆ b2 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d35 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.mUnfold.entries := fun h =>
    mm w3 w5 h (by fperm hb : (b3 ⋆ b5 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d36 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.pDefEq.entries := fun h =>
    mp w3 w6 h (by fperm hb : (b3 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d37 : cs.mWhnf.entries ≠ 0#64 → cs.mWhnf.entries ≠ cs.pFail.entries := fun h =>
    mp w3 w7 h (by fperm hb : (b3 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d45 : cs.mWhnfCore.entries ≠ 0#64 → cs.mWhnfCore.entries ≠ cs.mUnfold.entries := fun h =>
    mm w4 w5 h (by fperm hb : (b4 ⋆ b5 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d46 : cs.mWhnfCore.entries ≠ 0#64 → cs.mWhnfCore.entries ≠ cs.pDefEq.entries := fun h =>
    mp w4 w6 h (by fperm hb : (b4 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d47 : cs.mWhnfCore.entries ≠ 0#64 → cs.mWhnfCore.entries ≠ cs.pFail.entries := fun h =>
    mp w4 w7 h (by fperm hb : (b4 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d56 : cs.mUnfold.entries ≠ 0#64 → cs.mUnfold.entries ≠ cs.pDefEq.entries := fun h =>
    mp w5 w6 h (by fperm hb : (b5 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh)) m)
  have d57 : cs.mUnfold.entries ≠ 0#64 → cs.mUnfold.entries ≠ cs.pFail.entries := fun h =>
    mp w5 w7 h (by fperm hb : (b5 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ Rh)) m)
  have d67 : cs.pDefEq.entries ≠ 0#64 → cs.pDefEq.entries ≠ cs.pFail.entries := fun h =>
    pp w6 w7 h (by fperm hb : (b6 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh)) m)
  exact ⟨fun h => ⟨d12 h, d13 h, d14 h, d15 h, d16 h, d17 h⟩,
    fun h => ⟨flip d12 h, d23 h, d24 h, d25 h, d26 h, d27 h⟩,
    fun h => ⟨flip d13 h, flip d23 h, d34 h, d35 h, d36 h, d37 h⟩,
    fun h => ⟨flip d14 h, flip d24 h, flip d34 h, d45 h, d46 h, d47 h⟩,
    fun h => ⟨flip d15 h, flip d25 h, flip d35 h, flip d45 h, d56 h, d57 h⟩,
    fun h => ⟨flip d16 h, flip d26 h, flip d36 h, flip d46 h, flip d56 h, d67 h⟩,
    fun h => ⟨flip d17 h, flip d27 h, flip d37 h, flip d47 h, flip d57 h, flip d67 h⟩⟩

private def ciBufList : List (BitVec 64 × Nat) → AllocMap
  | [] => AllocMap.empty
  | (b, c) :: tl => if b = 0#64 then ciBufList tl else AllocMap.insert (ciBufList tl) b c

private theorem ciBufList_get {pre post : List (BitVec 64 × Nat)} {b : BitVec 64} {c : Nat}
    (hb : b ≠ 0#64) (hpre : ∀ x ∈ pre, x.1 ≠ b) :
    ciBufList (pre ++ (b, c) :: post) b = some c := by
  induction pre with
  | nil => simp only [List.nil_append, ciBufList, ite_eq_right hb, AllocMap.insert, ↓reduceIte]
  | cons hd tl ih =>
    simp only [List.cons_append, ciBufList]
    have hne : b ≠ hd.1 := Ne.symm (hpre hd List.mem_cons_self)
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0]; exact ih fun x hx => hpre x (List.mem_cons_of_mem hd hx)
    · rw [ite_eq_right h0, AllocMap.insert_ne _ hne]
      exact ih fun x hx => hpre x (List.mem_cons_of_mem hd hx)

private theorem ciBufList_none_mem {xs : List (BitVec 64 × Nat)} {b : BitVec 64}
    (h : ciBufList xs b = none) : ∀ x ∈ xs, x.1 ≠ b ∨ b = 0#64 := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons hd tl ih =>
    intro x hx; simp only [ciBufList] at h
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · by_cases hb0 : b = 0#64
        · exact Or.inr hb0
        · exact Or.inl (by rw [h0]; exact Ne.symm hb0)
      · exact ih h x htl
    · rw [ite_eq_right h0] at h
      have hne : b ≠ hd.1 := fun heq => by subst heq; simp [AllocMap.insert] at h
      rw [AllocMap.insert_ne _ hne] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact Or.inl hne.symm
      · exact ih h x htl

private theorem ciBufList_swap {pre post : List (BitVec 64 × Nat)} {oldB newB : BitVec 64}
    {oldC newC : Nat} (hne : newB ≠ 0#64)
    (hnone : ciBufList (pre ++ (oldB, oldC) :: post) newB = none)
    (hold : oldB ≠ 0#64 → (∀ x ∈ pre, x.1 ≠ oldB) ∧ (∀ x ∈ post, x.1 ≠ oldB)) :
    ciBufList (pre ++ (newB, newC) :: post) =
      if oldB = 0#64 then AllocMap.insert (ciBufList (pre ++ (oldB, oldC) :: post)) newB newC
      else (AllocMap.insert (ciBufList (pre ++ (oldB, oldC) :: post)) newB newC).erase oldB := by
  have hall := ciBufList_none_mem hnone
  have hnewPre : ∀ x ∈ pre, x.1 ≠ newB := fun x hx =>
    (hall x (List.mem_append_left _ hx)).elim id fun h => absurd h hne
  have hnewOld : oldB ≠ newB :=
    (hall (oldB, oldC) (List.mem_append_right _ List.mem_cons_self)).elim id fun h => absurd h hne
  induction pre with
  | nil =>
    simp only [List.nil_append, ciBufList, ite_eq_right hne]
    by_cases ho0 : oldB = 0#64
    · rw [ite_eq_left ho0, ite_eq_left ho0]
    · rw [ite_eq_right ho0, ite_eq_right ho0]
      have hpost := (hold ho0).2
      have hnotPost : ciBufList post oldB = none := by
        clear hnone hall hnewPre hold
        induction post with
        | nil => rfl
        | cons hd tl ih =>
          simp only [ciBufList]
          by_cases h0 : hd.1 = 0#64
          · rw [ite_eq_left h0]; exact ih fun x hx => hpost x (List.mem_cons_of_mem hd hx)
          · rw [ite_eq_right h0, AllocMap.insert_ne _ (Ne.symm (hpost hd List.mem_cons_self))]
            exact ih fun x hx => hpost x (List.mem_cons_of_mem hd hx)
      funext q
      by_cases hqo : q = oldB
      · subst hqo; simp [AllocMap.erase, AllocMap.insert, hnewOld, hnotPost]
      · by_cases hqn : q = newB
        · subst hqn; simp [AllocMap.erase, AllocMap.insert, hqo]
        · simp [AllocMap.erase, AllocMap.insert, hqo, hqn]
  | cons hd tl ih =>
    have hnoneTl : ciBufList (tl ++ (oldB, oldC) :: post) newB = none := by
      simp only [List.cons_append, ciBufList] at hnone
      by_cases h0 : hd.1 = 0#64
      · rwa [ite_eq_left h0] at hnone
      · rw [ite_eq_right h0,
          AllocMap.insert_ne _ (Ne.symm (hnewPre hd List.mem_cons_self))] at hnone
        exact hnone
    have hih := ih hnoneTl
      (fun ho => let ⟨h1, h2⟩ := hold ho; ⟨fun x hx => h1 x (List.mem_cons_of_mem hd hx), h2⟩)
      (fun x hx => hall x (List.mem_cons_of_mem hd hx))
      (fun x hx => hnewPre x (List.mem_cons_of_mem hd hx))
    simp only [List.cons_append, ciBufList]
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0, ite_eq_left h0]; exact hih
    · rw [ite_eq_right h0, ite_eq_right h0, hih]
      have hhdN : hd.1 ≠ newB := hnewPre hd List.mem_cons_self
      by_cases ho0 : oldB = 0#64
      · rw [ite_eq_left ho0, ite_eq_left ho0]
        funext q; by_cases hqn : q = newB <;> by_cases hqd : q = hd.1
        · subst hqn; exact absurd hqd.symm hhdN
        · subst hqn; simp [AllocMap.insert, hqd]
        · subst hqd; simp [AllocMap.insert, hqn]
        · simp [AllocMap.insert, hqn, hqd]
      · rw [ite_eq_right ho0, ite_eq_right ho0]
        have hhdO : hd.1 ≠ oldB := (hold ho0).1 hd List.mem_cons_self
        funext q; by_cases hqo : q = oldB <;> by_cases hqn : q = newB <;> by_cases hqd : q = hd.1
        · subst hqo; exact absurd hqn hnewOld
        · subst hqo; exact absurd hqn hnewOld
        · subst hqo; exact absurd hqd.symm hhdO
        · subst hqo; simp [AllocMap.erase, AllocMap.insert, hqd]
        · subst hqn; exact absurd hqd.symm hhdN
        · subst hqn; simp [AllocMap.erase, AllocMap.insert, hqo, hqd]
        · subst hqd; simp [AllocMap.erase, AllocMap.insert, hqo, hqn]
        · simp [AllocMap.erase, AllocMap.insert, hqo, hqn, hqd]

private theorem ci_bufLive_get_map {H R_pin st cs R m} (slot : SfCacheSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne : (sfGetMap cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetMap cs slot).entries = some (sfGetMap cs slot).allocCap := by
  have hd := ci_bufs_disj hcs hm
  cases slot
  · exact ciBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact ciBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact ciBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact ciBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · exact ciBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
        (cs.mWhnf.entries, cs.mWhnf.allocCap), (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; obtain ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›)

private theorem ci_bufLive_get_pset {H R_pin st cs R m} (slot : SfPsetSlot)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne : (sfGetPset cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetPset cs slot).entries = some (sfGetPset cs slot).allocCap := by
  have hd := ci_bufs_disj hcs hm
  cases slot
  · exact ciBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; have := hd.2.2.2.2.2.1 hne
          simp only [List.mem_singleton] at hx; rw [hx]; exact Ne.symm this.2.2.2.2.2)
  · exact ciBufList_get (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hne (fun _ h => nomatch h)

private theorem ci_bufLive_swap_map {H R_pin st cs R m} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hneNew : ms'.entries ≠ 0#64) (hNewNotIn : cs.bufLive ms'.entries = none) :
    (sfSetMap cs slot ms').bufLive =
      if (sfGetMap cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ms'.entries ms'.allocCap
      else (AllocMap.insert cs.bufLive ms'.entries ms'.allocCap).erase
        (sfGetMap cs slot).entries := by
  have hd := ci_bufs_disj hcs hm
  cases slot
  · exact ciBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       fun _ h => nomatch h⟩
  · exact ciBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact a.symm⟩
  · exact ciBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact ciBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact ciBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
        (cs.mWhnf.entries, cs.mWhnf.allocCap), (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact Ne.symm ‹_›,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem ci_bufLive_swap_pset {H R_pin st cs R m} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hneNew : ps'.entries ≠ 0#64) (hNewNotIn : cs.bufLive ps'.entries = none) :
    (sfSetPset cs slot ps').bufLive =
      if (sfGetPset cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ps'.entries ps'.allocCap
      else (AllocMap.insert cs.bufLive ps'.entries ps'.allocCap).erase
        (sfGetPset cs slot).entries := by
  have hd := ci_bufs_disj hcs hm
  cases slot
  · exact ciBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.1 ho
      ⟨by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact f.symm,
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact ciBufList_swap (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
        (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
        (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
        (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn fun ho =>
      let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.2 ho
      ⟨(fun _ h => nomatch h),
       by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem ci_allocMapUnion_swap_cs {rawBase A_ext b1 b2 A : AllocMap}
    {oldB newB : BitVec 64} {oldC newC : Nat}
    (hdisjRB : ∀ p, rawBase p = none ∨ b1 p = none)
    (hdisjEB : ∀ p, A_ext p = none ∨ b1 p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext b1) p = none ∨ A p = none)
    (hNotIn : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b1)) A newB = none)
    (hold : oldB ≠ 0#64 → b1 oldB = some oldC)
    (hswap : b2 = if oldB = 0#64 then AllocMap.insert b1 newB newC
      else (AllocMap.insert b1 newB newC).erase oldB) :
    (∀ p, rawBase p = none ∨ b2 p = none) ∧
    (∀ p, A_ext p = none ∨ b2 p = none) ∧
    (∀ p, allocMapUnion rawBase (allocMapUnion A_ext b2) p = none ∨ A p = none) ∧
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b2)) A =
      if oldB = 0#64 then
        AllocMap.insert (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b1)) A) newB newC
      else (AllocMap.insert (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b1)) A)
        newB newC).erase oldB := by
  have hNewAll : rawBase newB = none ∧ A_ext newB = none ∧ b1 newB = none ∧ A newB = none := by
    rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotIn
    exact ⟨hNotIn.1.1, hNotIn.1.2.1, hNotIn.1.2.2, hNotIn.2⟩
  have hOldOut : oldB ≠ 0#64 →
      rawBase oldB = none ∧ A_ext oldB = none ∧ A oldB = none := fun h => by
    have hb := hold h
    refine ⟨?_, ?_, ?_⟩
    · rcases hdisjRB oldB with h1 | h1; exact h1; rw [hb] at h1; cases h1
    · rcases hdisjEB oldB with h1 | h1; exact h1; rw [hb] at h1; cases h1
    · rcases hdisjBA oldB with h1 | h1
      · rw [allocMapUnion_none_iff, allocMapUnion_none_iff] at h1; rw [hb] at h1; cases h1.2.2
      · exact h1
  have hDisjKeep : ∀ {X : AllocMap}, (∀ p, X p = none ∨ b1 p = none) → X newB = none →
      ∀ p, X p = none ∨ b2 p = none := fun {X} hX hXnew p => by
    subst hswap
    by_cases hp : p = newB
    · subst hp; exact Or.inl hXnew
    · by_cases hpo : p = oldB
      · subst hpo; by_cases ho0 : p = 0#64
        · rw [ite_eq_left ho0, AllocMap.insert_ne _ hp]; exact hX p
        · rw [ite_eq_right ho0]; right; simp [AllocMap.erase]
      · by_cases ho0 : oldB = 0#64
        · rw [ite_eq_left ho0, AllocMap.insert_ne _ hp]; exact hX p
        · rw [ite_eq_right ho0, AllocMap.erase_ne _ hpo, AllocMap.insert_ne _ hp]; exact hX p
  have hdisjRB2 := hDisjKeep hdisjRB hNewAll.1
  have hdisjEB2 := hDisjKeep hdisjEB hNewAll.2.1
  have hdisjB1A : ∀ p, b1 p = none ∨ A p = none := fun p => by
    rcases hdisjBA p with h1 | h1
    · rw [allocMapUnion_none_iff, allocMapUnion_none_iff] at h1; exact Or.inl h1.2.2
    · exact Or.inr h1
  have hdisjB2A : ∀ p, b2 p = none ∨ A p = none := by
    intro p; exact (hDisjKeep (fun q => (hdisjB1A q).symm) hNewAll.2.2.2 p).symm
  refine ⟨hdisjRB2, hdisjEB2, fun p => ?_, ?_⟩
  · rcases hdisjBA p with h1 | h1
    · rw [allocMapUnion_none_iff, allocMapUnion_none_iff] at h1
      rcases hdisjB2A p with hb2 | ha
      · left; rw [allocMapUnion_none_iff, allocMapUnion_none_iff]; exact ⟨h1.1, h1.2.1, hb2⟩
      · exact Or.inr ha
    · exact Or.inr h1
  · subst hswap; funext p; unfold allocMapUnion
    by_cases ho0 : oldB = 0#64
    · rw [ite_eq_left ho0, ite_eq_left ho0]
      by_cases hp : p = newB
      · subst hp; simp [AllocMap.insert, hNewAll.1, hNewAll.2.1]
      · simp [AllocMap.insert, hp]
    · rw [ite_eq_right ho0, ite_eq_right ho0]
      by_cases hpo : p = oldB
      · subst hpo; obtain ⟨h1, h2, h3⟩ := hOldOut ho0; simp [AllocMap.erase, h1, h2, h3]
      · by_cases hp : p = newB
        · subst hp; simp [AllocMap.erase, AllocMap.insert, hpo, hNewAll.1, hNewAll.2.1]
        · simp [AllocMap.erase, AllocMap.insert, hpo, hp]

private theorem ci_inc_objs_step {addrs : List (BitVec 64)} {H : LkHeapMap} {p : BitVec 64}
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

private theorem ci_same_incAtN {H : LkHeapMap} (p : BitVec 64)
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
      | some op => have h2 := hInc.2; rw [hp] at h2; obtain ⟨oh, hoh, _⟩ := h2; simp [hoh]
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

private theorem ci_zoneCore_pack_same {rt : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {mB : Mem 64} (w1 : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hdomEq : ∀ p, (∃ o, H' p = some o) ↔ (∃ o, H p = some o))
    (hSame : ∀ p o, H' p = some o → ∃ o0, H p = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
      o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
      o.hdr.rc ≠ 0#32)
    (hmB : (MultiHeapInv rt w1.regs w1.live ⋆ lkRtMetaMem rt w1.rm ⋆
      lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H' w1.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) mB) :
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) mB := by
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
    { w1 with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => (hdomEq q).trans (w1.domH q),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · obtain ⟨o0, h0, hcap, hpay, htag, hoth, hcsz, hrc0⟩ := hSame q o h1
          have hw := w1.objWf q o0 (Or.inl h0)
          have hwfP' : o.pay.Wf o.hdr o.cap := by
            have hwf0 := hw.2.2.2.2.2.1; rw [hpay, hcap]
            cases hp0 : o0.pay <;>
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
  have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F)
    (by dsimp only [LkZoneCoreData.mem, w']; fperm hmB)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩

private theorem ci_heap_incAtN_state_le {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundLe H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    H ⊆_heap H.incAtN x 1 ∧ LkHeapWf (H.incAtN x 1) ∧ LkHeapNoDanglingH (H.incAtN x 1) ∧
    (∀ p e, LiveExprIn (H.incAtN x 1) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) ∧
    LkHeapMpzWf (H.incAtN x 1) ∧ LkHeapMpzBoundLe (H.incAtN x 1) ∧
    (∀ p o, H.incAtN x 1 p = some o → LkObjCsSzWf o) := by
  have hsub : ∀ p o', H.incAtN x 1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := by
    intro p o' hp'; unfold LkHeapMap.incAtN at hp'
    cases hx : H x with
    | none => rw [hx] at hp'; exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
    | some ox =>
      rw [hx] at hp'; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨ox, hx, rfl, by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp'
        exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
  have hleBack : H.incAtN x 1 ⊆_heap H := fun p o' _ hp' =>
    let ⟨o0, h0, h1, h2, h3, h4, _⟩ := hsub p o' hp'
    ⟨o0, h0, h1.symm, h2.symm, h3.symm, h4.symm⟩
  refine ⟨lkHeapLe_of_incAtN H x 1,
    fun p o' hp' => let ⟨o0, h0, _⟩ := hsub p o' hp'; hwf p o0 h0,
    fun p o' hp' c hc => ?_,
    fun p e he => hmd p e (liveExprIn_mono hleBack he),
    fun p o' a s d ls c hp' hpay =>
      let ⟨o0, h0, h1, _⟩ := hsub p o' hp'; hmpz p o0 a s d ls c h0 (h1 ▸ hpay),
    fun p o' a s d ls c hp' hpay =>
      let ⟨o0, h0, h1, _⟩ := hsub p o' hp'; hmpzB p o0 a s d ls c h0 (h1 ▸ hpay),
    fun p o' hp' objs sc hpay => let ⟨o0, h0, h1, _, _, h4, h5⟩ := hsub p o' hp'
      h4 ▸ h5 ▸ hcs p o0 h0 objs sc (h1 ▸ hpay)⟩
  obtain ⟨o0, h0, h1, _⟩ := hsub p o' hp'
  rcases hnd p o0 h0 c (h1 ▸ hc) with h0c | hsc | ⟨oc, hoc⟩
  · exact Or.inl h0c
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨oc', hoc', _⟩ := lkHeapLe_of_incAtN H x 1 c oc trivial hoc
    exact Or.inr (Or.inr ⟨oc', hoc'⟩)

private theorem ci_mpzOnReach_incAtN_pair {H_sub H : LkHeapMap}
    {roots : BitVec 64 → Prop} {x y : BitVec 64}
    (hSub : LkHeapStrictSub H_sub H roots) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hLe : LkHeapMpzBoundLe H) (hx : LkLiveObjAtH H_sub x) (hy : LkLiveObjAtH H_sub y) :
    LkHeapMpzBoundWfOnReach ((H.incAtN x 1).incAtN y 1) (fun q => roots q ∨ q = x ∨ q = y) := by
  have hB1 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hLe hx
  have hle1 : H ⊆_heap H.incAtN x 1 := lkHeapLe_of_incAtN H x 1
  have hsub1 : ∀ p o', H.incAtN x 1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
    unfold LkHeapMap.incAtN at hp'
    cases hx0 : H x with
    | none => rw [hx0] at hp'; exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
    | some ox =>
      rw [hx0] at hp'; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨ox, hx0, rfl, by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp'
        exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
  have hwf1 : LkHeapWf (H.incAtN x 1) := fun p o' hp' =>
    let ⟨o0, h0, _⟩ := hsub1 p o' hp'; hwf p o0 h0
  have hpayWf1 : ∀ p o', H.incAtN x 1 p = some o' → o'.pay.Wf o'.hdr o'.cap := by
    intro p o' hp'
    obtain ⟨o0, h0, hpay, ht, hot, _, hcap⟩ := hsub1 p o' hp'
    have h0w := hpayWf p o0 h0
    rw [hpay, hcap]
    cases hpo : o0.pay <;> simp only [hpo, LkObjPayload.Wf] at h0w ⊢
    · exact ⟨ht.symm ▸ h0w.1, hot.symm ▸ h0w.2.1, h0w.2.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, hot.symm ▸ h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
  let H1_sub := lkHeapUnionReach H_sub (H.incAtN x 1) (fun q => roots q ∨ q = x)
  have hSub1 : LkHeapStrictSub H1_sub (H.incAtN x 1) (fun q => roots q ∨ q = x) :=
    lkHeapUnionReach_strictSub hSub hnd hwf1 hle1 hB1
  have hy1 : LkLiveObjAtH H1_sub y := by
    rcases hy with rfl | hsc | ⟨oy, hoy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨oy1, hoy1, _⟩ := hle1 y oy trivial (hSub.1 y oy hoy)
      exact Or.inr (Or.inr ⟨oy1, by
        unfold H1_sub lkHeapUnionReach; rw [ite_eq_left (Or.inl (by simp [hoy]))]; exact hoy1⟩)
  have hB2 := lkHeapMpzBoundWfOnReach_of_incAtN hSub1 hwf1 hpayWf1 hB1.1 hy1
  exact ⟨hB2.1, fun p o a s d ls c hr hp hpay => hB2.2 p o a s d ls c
    (heapReach_mono_root (fun q hq => by
      rcases hq with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) p hr) hp hpay⟩

private theorem ci_mpzOnReach_mono_roots {H : LkHeapMap} {r1 r2 : BitVec 64 → Prop}
    (hB : LkHeapMpzBoundWfOnReach H r1) (himp : ∀ q, r2 q → r1 q) :
    LkHeapMpzBoundWfOnReach H r2 :=
  ⟨hB.1, fun p o a s d ls c hr hp hpay =>
    hB.2 p o a s d ls c (heapReach_mono_root himp p hr) hp hpay⟩

private theorem ci_cachesValid_transfer_strict {bud env lkenv lps v pfx0 pfx idx0 idx fvSt
    H_sub H_sub' H_real H_real' roots roots' R_pin cs}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hwf' : LkHeapWf H_real')
    (hle : H_real ⊆_heap H_real')
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q)
    (hRoots' : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots' q)
    (hV : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub) cs) :
    v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx idx0 idx fvSt
      (lkHeapMaskTwoZone H_sub') cs := by
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hLeToSub' : LkHeapLeOn (HeapReach H_real' roots') H_real' H_sub' := fun p o hr hp =>
    ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hBack : ∀ p e, HeapReach H_real roots p → (∃ e0, LiveExprIn H_real p e0) →
      LiveExprIn (lkHeapMaskTwoZone H_sub') p e → LiveExprIn (lkHeapMaskTwoZone H_sub) p e := by
    intro p e hr ⟨e0, he0⟩ he2
    have he0' := liveExprIn_mono hle he0
    have he2' := liveExprIn_mono (lkHeapStrictSub_le hSub') (liveExprIn_mask_iff.mp he2)
    have hEq := liveExprIn_func hwf' he2' he0'; subst hEq
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr he0)
  have hFwd : ∀ p e, HeapReach H_real roots p → HeapReach H_real' roots' p →
      LiveExprIn (lkHeapMaskTwoZone H_sub) p e → LiveExprIn (lkHeapMaskTwoZone H_sub') p e := by
    intro p e _ hr' he1
    have heR' := liveExprIn_mono hle (liveExprIn_mono (lkHeapStrictSub_le hSub)
      (liveExprIn_mask_iff.mp he1))
    exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub' (heapClosed_reach _ _) hr' heR')
  rcases hcsWf with ⟨_, _, hs0, _, _, hs1, _, _, hs2, _, _, hs3, _, _, hs4,
    _, _, hp0, hpr0, _, _, hp1, hpr1, _⟩
  refine v2TcSemCachesValidB_transfer ?_ ?_ hV
  · intro e he hst
    have hPos : 0 < sfTcCachesMapRc cs e.key ∧ 0 < sfTcCachesMapRc cs e.val ∧
        (∃ k0, LiveExprIn H_real e.key k0) ∧ (∃ v0, LiveExprIn H_real e.val v0) := by
      simp only [List.mem_append] at he
      rcases he with (((h0 | h1) | h2) | h3) | h4
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs0 e h0 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h0 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs1 e h1 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h1 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs2 e h2 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h2 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs3 e h3 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h3 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
      · obtain ⟨k0, v0, hk0, hv0⟩ := hs4 e h4 hst; obtain ⟨p1, p2⟩ := sfMapSlotRc_pos_of_mem h4 hst
        exact ⟨by unfold sfTcCachesMapRc; omega, by unfold sfTcCachesMapRc; omega,
          ⟨k0, hk0⟩, ⟨v0, hv0⟩⟩
    have hrk : HeapReach H_real roots e.key := TwoZoneReach.root (hRoots e.key (by omega))
    have hrv : HeapReach H_real roots e.val := TwoZoneReach.root (hRoots e.val (by omega))
    have hrv' : HeapReach H_real' roots' e.val := TwoZoneReach.root (hRoots' e.val (by omega))
    exact ⟨fun kE hk2 => hBack _ _ hrk hPos.2.2.1 hk2,
      fun vE hv2 => hBack _ _ hrv hPos.2.2.2 hv2, fun rE hrE => hFwd _ _ hrv hrv' hrE⟩
  · intro e he hst
    have hPin : HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b ∧
        (∃ a0, LiveExprIn H_real e.a a0) ∧ (∃ b0, LiveExprIn H_real e.b b0) := by
      rcases List.mem_append.mp he with h0 | h1
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp0 e h0 hst
        exact ⟨(hpr0 e h0 hst).1, (hpr0 e h0 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
      · obtain ⟨a0, b0, ha0, hb0⟩ := hp1 e h1 hst
        exact ⟨(hpr1 e h1 hst).1, (hpr1 e h1 hst).2, ⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
    have hra :=
      heapReach_mono_root (fun q hq => hRoots q (by unfold rcSupp at hq; omega)) _ hPin.1
    have hrb := heapReach_mono_root (fun q hq => hRoots q
      (by unfold rcSupp at hq; omega)) _ hPin.2.1
    exact ⟨fun aE ha2 => hBack _ _ hra hPin.2.2.1 ha2,
      fun bE hb2 => hBack _ _ hrb hPin.2.2.2 hb2⟩

private theorem ci_chain_lps_transfer {bud env lkenv lps v fvSt}
    {H_sub H_sub' H_real H_real' : LkHeapMap} {roots roots' : BitVec 64 → Prop}
    {R_env : BitVec 64 → Nat} {head lpP : BitVec 64} {es : List (Option LkName × VLocalDecl)}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hSub' : LkHeapStrictSub H_sub' H_real' roots')
    (hle : H_real ⊆_heap H_real')
    (_hHd : roots head) (hHd' : roots' head)
    (_hEnv : ∀ q, rcSupp R_env q → roots q) (hEnv' : ∀ q, rcSupp R_env q → roots' q)
    (hlpR : lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real lpP lps' ∧
      (lpP = 1#64 ∨ HeapReach H_real (rcSupp R_env) lpP)))
    (hCh : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H_sub) head es)
    (hlpM : lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) lpP lps)
    (hStM : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) head es.length) :
    LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H_sub') head es ∧
    (lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub') lpP lps) ∧
    v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub') head es.length := by
  have hLeToSub' : LkHeapLeOn (HeapReach H_real' roots') H_real' H_sub' := fun p o hr hp =>
    ⟨o, hSub'.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hLeHd : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H_sub) (Eq head))
      (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') := by
    refine lkHeapLeOn_mask fun p o hSp hp => ?_
    have hqReal := heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p (heapReach_mask_iff.mp hSp)
    have hqR' : HeapReach H_real' roots' p :=
      heapReach_mono_root (fun x hx => by subst hx; exact hHd') p
        (heapReach_mono_le_sub hle p hqReal)
    obtain ⟨o', ho', h1, h2, h3, h4⟩ := hle p o trivial (hSub.1 p o hp)
    exact ⟨o', hSub'.2.2.2 p o' hqR' ho', h1, h2, h3, h4⟩
  have hCh' : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H_sub') head es :=
    liveVLCtxChainWfCastB_mono_on hLeHd (heapClosed_reach _ _) (TwoZoneReach.root rfl) hCh
  have hSt' : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub') head es.length :=
    v2LiveVLCtxMatchesStore_mono_on (heapClosed_reach _ _) hLeHd (TwoZoneReach.root rfl) hStM
  refine ⟨hCh', ?_, hSt'⟩
  rcases hlpM with rfl | hL
  · exact Or.inl rfl
  · rcases hlpR with rfl | ⟨_, _, h1 | hR⟩
    · exact Or.inl rfl
    · right; rw [h1] at hL ⊢
      cases lps with
      | nil => exact rfl
      | cons _ _ =>
        rcases hL with ⟨_, _, hc, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · right
      have hRtot' : HeapReach H_real' roots' lpP :=
        heapReach_mono_root hEnv' _ (heapReach_mono_le_sub hle _ hR)
      have hLR' := liveLpsIn_mono hle (liveLpsIn_mono (lkHeapStrictSub_le hSub)
        (liveLpsIn_mask_iff.mp hL))
      exact liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeToSub' (heapClosed_reach _ _) hRtot' hLR')

public section

/-! ## 1. Forward Heap Transfer for `v2Sem_mapEntryValid` -/

theorem v2Sem_mapEntryValid_heap_fwd {bud env lkenv lps v pfx0 pfx idx0 idx fvSt H1 H2 slot
    kE vE vPtr}
    (_hfwd : ∀ rE, LiveExprIn H1 vPtr rE → LiveExprIn H2 vPtr rE)
    (h : v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt H1 slot kE vE vPtr) :
    v2Sem_mapEntryValid bud env lkenv lps v pfx0 pfx idx0 idx fvSt H2 slot kE vE vPtr := h

/-! ## 2. Exact-RC + Semantic `lk_expr_map_insert` on `v2TcSemInvB` -/

private theorem ci_mapInsert_empty {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H H_sub H_real R A F Δ k mF mExt mEnv cs csA R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes
    slot msA kE kEE vVal vEE dst m2} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hH : H = lkHeapMaskTwoZone H_sub) (hcsA_def : csA = sfSetMap cs slot msA)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hSubA : LkHeapStrictSub H_sub H_real
      (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRCA : ∀ p, rawBase p = none ∨ csA.bufLive p = none)
    (hdisjECA : ∀ p, A_ext p = none ∨ csA.bufLive p = none)
    (hdisjBAA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext csA.bufLive) p = none ∨
      A p = none)
    (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real) (hmpzLe : LkHeapMpzBoundLe H_real)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (hStA : LkAlgHeapInvLe cfg.M H_real
      (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
    (hcsA : SfMemSafeCachesWf H_real R_pin csA)
    (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn) (hlen : lctxNodes.length = Δ.entries.length)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hsem1 : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm ngIdx.toNat id)
    (hsem2 : v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt)
    (hsem3 : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries)
    (hsem4 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hsem5 : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries)
    (hsem6 : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ)
    (hsem7 : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) dyn.lpP lps)
    (hsem8A : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) csA)
    (hsem9 : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries.length)
    (hkRaw : LiveExprIn H_sub kE kEE) (hvRaw : LiveExprIn H_sub vVal vEE)
    (hEnt0 : v2Sem_mapEntryValid bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) slot kEE vEE vVal)
    (hneA : msA.entries ≠ 0#64) (hlenLt : msA.len.toNat < msA.cap.toNat)
    (hdst : dst < msA.es.length) (hst0 : (msA.es[dst]'hdst).state = 0#32)
    (hm2Ext : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext csA.bufLive)) A) ⋆
      (msA.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))) m2)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      Q (r, ()) m') :
    lkCps lkIncSpec (kE, ()) (fun () m3 =>
      ∃ R2 : Mem 64 → Prop,
        (lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
         lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ R2) m3 ∧
        lkCps lkIncSpec (vVal, ()) (fun () m4 =>
          ∃ R3 : Mem 64 → Prop,
            (lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
             lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ R3) m4 ∧
            ∀ m5, (lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap (msA.len + 1#64) ⋆
              lkExprMapBufFoot msA.entries msA.cap
                (msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩) msA.allocCap ⋆ R3) m5 →
              Q (1#32, ()) m5) m3) m2 := by
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Ftc
  have hkLiveR : LiveExprIn H_real kE kEE := liveExprIn_mono (lkHeapStrictSub_le hSubA) hkRaw
  have hvLiveR : LiveExprIn H_real vVal vEE := liveExprIn_mono (lkHeapStrictSub_le hSubA) hvRaw
  obtain ⟨hmsAW, hmsAZ, hmsAS, hmsASl⟩ := ci_getMap_wf slot hcsA
  have hmsEq : sfGetMap csA slot = msA := by rw [hcsA_def]; cases slot <;> rfl
  rw [hmsEq] at hmsAW hmsAZ hmsAS hmsASl
  have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
    rw [hcsA_def]; cases slot <;> rfl
  have hLiveA := hStA.2.2.2.2.2.2.2
  refine lkAlgLe_inc hStA (liveExprIn_liveObjAtH hkLiveR) hm2Ext fun m3 hle1 hSt1 hm3 => ?_
  refine ⟨LkTwoZoneExtInv cfg.rt (H_real.incAtN kE 1) LkPersistMap.empty (extOf csA.bufLive) ⋆
      TcTail,
    by unfold SfMapState.mem at hm3; dsimp only [extOf, TcTail, Ftc]; fperm hm3,
    lkAlgLe_inc hSt1 (liveExprIn_liveObjAtH (liveExprIn_mono hle1 hvLiveR)) hm3
      fun m4 hle12 hSt2 hm4 => ?_⟩
  let H2 := (H_real.incAtN kE 1).incAtN vVal 1; have hle2 := hle1.trans hle12
  refine ⟨LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csA.bufLive) ⋆ TcTail,
    by unfold SfMapState.mem at hm4; dsimp only [extOf, TcTail, Ftc]; fperm hm4, fun m5 hm5 => ?_⟩
  let msNew : SfMapState :=
    { msA with len := msA.len + 1#64,
               es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }
  let csNew := sfSetMap cs slot msNew
  have hlen1 : (msA.len + 1#64).toNat = msA.len.toNat + 1 := by
    have hlt := (hmsAW.2.2.2 hneA).2.1
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hWNew : msNew.Wf := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
    refine ⟨by dsimp only [msNew]; omega, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
      ⟨by simp [msNew, h1], h2, by
        dsimp only [msNew]; rw [hlen1]
        exact Nat.le_trans (mapCountUsed_set_empty msA.es dst hdst _ hst0)
          (Nat.succ_le_succ h3), h4, h5, h6⟩⟩
  have hZNew : SfMapState01 msNew.es := fun e he => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp [msNew]
    · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)]
      exact hmsAZ (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _)
  have hSNew0 : SfMapSemOk (SfMemSafePairOk H_real) msNew.es := fun e he hst => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [msNew, List.getElem_set_self]; exact ⟨kEE, vEE, hkLiveR, hvLiveR⟩
    · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
      exact hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst
  have hcsNew0 : SfMemSafeCachesWf H_real R_pin csNew := by
    dsimp only [csNew]; rw [← hcsSetId msNew]
    exact ci_wf_setMap slot msNew hcsA hWNew hZNew hSNew0 hmsASl
  have hblNew : csNew.bufLive = csA.bufLive := by
    dsimp only [csNew]; rw [← hcsSetId msNew]
    exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
  have hrcNewEq : sfTcCachesMapRc csNew = rcAdd1 (rcAdd1 (sfTcCachesMapRc csA) kE) vVal := by
    have hlenIgn : sfTcCachesMapRc csNew = sfTcCachesMapRc (sfSetMap csA slot
        { msA with es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }) := by
      rw [hcsA_def]; cases slot <;> rfl
    rw [hlenIgn]
    exact sfTcCaches_mapRc_update_empty csA slot hdst hst0 kE vVal _ (fun _ => by rw [hmsEq])
  have hSt2Eq : rcAdd1 (rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env R p) kE) vVal =
      fun p => (msLocRc dyn csNew R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
    funext p; simp only [msLocRc]; rw [hrcNewEq]; simp only [rcAdd1]; omega
  have hB2 : LkHeapMpzBoundWfOnReach H2
      (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) :=
    ci_mpzOnReach_mono_roots
      (ci_mpzOnReach_incAtN_pair hSubA hwf hnd hpayWf hmpzLe
        (liveExprIn_liveObjAtH hkRaw) (liveExprIn_liveObjAtH hvRaw))
      fun q hq => by
        rw [← hSt2Eq] at hq
        by_cases hqv : q = vVal
        · exact Or.inr (Or.inr hqv)
        · by_cases hqk : q = kE
          · exact Or.inr (Or.inl hqk)
          · left; simp only [rcSupp, rcAdd1, hqk, hqv, ↓reduceIte] at hq ⊢; omega
  let H2_sub := lkHeapReachPart H2
    (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
  have hSub2 := lkHeapReachPart_strictSub hB2
  have hst2 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H2_sub) := by
    rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSubA hle2.to_on fun q hq => by
      rw [← hSt2Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only
      split <;> split <;> omega)
  have hm5Cs : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csNew.bufLive) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csNew.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m5 := by
    rw [hblNew]
    have h1 := sfTcCaches_map_unfocus slot (by
      unfold SfMapState.mem; dsimp only [msNew]; dsimp only [TcTail] at hm5; fperm hm5 :
      (msNew.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
        (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csA.bufLive) ⋆ Ftc)) m5)
    dsimp only [csNew, Ftc, extOf] at h1 ⊢; fperm h1
  have hsem8A2 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H2_sub) csA :=
    ci_cachesValid_transfer_strict hSubA hSub2 hSt2.1 hle2 hcsA
      (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega)
      (fun q hq => by
        rw [← hSt2Eq]; unfold rcSupp rcAdd1 msLocRc; dsimp only; split <;> split <;> omega)
      hsem8A
  have hsem8New : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H2_sub) csNew := by
    dsimp only [csNew]; rw [← hcsSetId msNew]
    refine v2Sem_cachesValid_setMap slot msNew hsem8A2 fun e he hst kE' vE' hk' hv' => ?_
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [msNew, List.getElem_set_self] at hk' hv' ⊢
      have hkEq : kE' = kEE := liveExprIn_func hSt2.1
        (liveExprIn_mono (lkHeapStrictSub_le hSub2) (liveExprIn_mask_iff.mp hk'))
        (liveExprIn_mono hle2 hkLiveR)
      have hvEq : vE' = vEE := liveExprIn_func hSt2.1
        (liveExprIn_mono (lkHeapStrictSub_le hSub2) (liveExprIn_mask_iff.mp hv'))
        (liveExprIn_mono hle2 hvLiveR)
      subst hkEq; subst hvEq
      refine v2Sem_mapEntryValid_heap_fwd (fun rE hrE => ?_) hEnt0
      have hLeTo2 : LkHeapLeOn (HeapReach H2 (rcSupp (fun q =>
          (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))) H2 H2_sub :=
        fun p o hr hp => ⟨o, hSub2.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
      have hrV2 : HeapReach H2 (rcSupp (fun q =>
          (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) vVal :=
        TwoZoneReach.root (by rw [← hSt2Eq]; unfold rcSupp rcAdd1; simp)
      exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeTo2 (heapClosed_reach _ _) hrV2
        (liveExprIn_mono hle2 (liveExprIn_mono (lkHeapStrictSub_le hSubA)
          (liveExprIn_mask_iff.mp hrE))))
    · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst hk' hv' ⊢
      exact v2Sem_mapEntryValid_of_cachesValid slot hsem8A2
        (by rw [hmsEq]; exact List.getElem_mem _) hst hk' hv'
  have ⟨hsem5', hsem7', hsem9'⟩ := ci_chain_lps_transfer hSubA hSub2 hle2
    (by unfold rcSupp msLocRc rcUnit; simp; omega)
    (by rw [← hSt2Eq]; unfold rcSupp rcAdd1 msLocRc rcUnit; simp; split <;> split <;> omega)
    (fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
    (fun q hq => by
      rw [← hSt2Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1 rcFull; dsimp only
      split <;> split <;> omega)
    hlp hsem5 hsem7 hsem9
  have hLiveNew0 : ∀ p, rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p := fun p hp => by
    rw [← hSt2Eq] at hp; by_cases hpv : p = vVal
    · subst hpv; exact liveExprIn_liveObjAtH hvLiveR
    · by_cases hpk : p = kE
      · subst hpk; exact liveExprIn_liveObjAtH hkLiveR
      · exact hLiveA p (by simp only [rcSupp, rcAdd1, hpv, hpk, ↓reduceIte] at hp ⊢; omega)
  have hSt2' : LkAlgHeapInvLe cfg.M H2
      (fun p => (msLocRc dyn csNew R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) :=
    hSt2Eq ▸ hSt2
  have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
    hLiveA q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
  exact hQ 1#32 (lkHeapMaskTwoZone H2_sub) m5 hst2 fun hD5 =>
    ⟨H2_sub, mF, mExt, mEnv, H2, csNew, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
     rfl, hD5, hmF, hAF, hFr, extMono hle2.to_on hmExt,
     sfEnvCovPinned_mono_on hnd hLiveEnv0 hle2.to_on hmEnv, hRaw, hSub2, hdisjRE,
     hblNew.symm ▸ hdisjRCA, hblNew.symm ▸ hdisjECA, hblNew.symm ▸ hdisjBAA,
     hSt2'.1, hSt2'.2.1, hSt2'.2.2.1, hSt2'.2.2.2.1, hSt2'.2.2.2.2.1, hSt2'.2.2.2.2.2.1,
     hSt2'.2.2.2.2.2.2.1, hSt2'.2.2.2.2.2.2.2,
     sfMemSafeCachesWf_mono_on hnd (fun q hq => hLiveNew0 q (by
       unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only at hq ⊢; omega)) hle2.to_on hcsNew0,
     hfl, herr0,
     lkLiveObjAtH_mono_on (S := fun _ => True) hle2.to_on trivial hd1,
     lkLiveObjAtH_mono_on (S := fun _ => True) hle2.to_on trivial hd2,
     lkLiveObjAtH_mono_on (S := fun _ => True) hle2.to_on trivial hd3,
     hlen, liveLctxChainMemSafe_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hch,
     hlp.imp id (fun ⟨lps', hlps', h1r⟩ => ⟨lps', liveLpsIn_mono hle2 hlps',
       h1r.imp id (fun hR => heapReach_mono_le_sub hle2 _ hR)⟩),
     liveNameIn_mono hle2 hng, hngIdx, hm5Cs,
     hsem1, hsem2, hsem3, hsem4, hsem5', hsem6, hsem7', hsem8New, hsem9'⟩

private theorem ci_mapInsert_overwrite {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H H_sub H_real R A F Δ k mF mExt mEnv cs csA R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes
    slot msA kEE vVal vEE entKeyE dst m2} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hH : H = lkHeapMaskTwoZone H_sub) (hcsA_def : csA = sfSetMap cs slot msA)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hSubA : LkHeapStrictSub H_sub H_real
      (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRCA : ∀ p, rawBase p = none ∨ csA.bufLive p = none)
    (hdisjECA : ∀ p, A_ext p = none ∨ csA.bufLive p = none)
    (hdisjBAA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext csA.bufLive) p = none ∨
      A p = none)
    (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real) (hmpzLe : LkHeapMpzBoundLe H_real)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (hStA : LkAlgHeapInvLe cfg.M H_real
      (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
    (hcsA : SfMemSafeCachesWf H_real R_pin csA)
    (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = Δ.entries.length)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hsem1 : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm ngIdx.toNat id)
    (hsem2 : v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt)
    (hsem3 : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries)
    (hsem4 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hsem5 : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries)
    (hsem6 : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ)
    (hsem7 : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) dyn.lpP lps)
    (hsem8A : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) csA)
    (hsem9 : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries.length)
    (hvRaw : LiveExprIn H_sub vVal vEE)
    (hEnt0 : v2Sem_mapEntryValid bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) slot kEE vEE vVal)
    (hneA : msA.entries ≠ 0#64) (hdst : dst < msA.es.length)
    (hstNe : (msA.es[dst]'hdst).state ≠ 0#32)
    (hEntKeySub : LiveExprIn H_sub (msA.es[dst]'hdst).key entKeyE)
    (hEqv : entKeyE.eqv kEE = true)
    (hm2Ext : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext csA.bufLive)) A) ⋆
      (msA.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))) m2)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      Q (r, ()) m') :
    let ent := msA.es[dst]'hdst
    lkCps lkIncSpec (vVal, ()) (fun () m3 =>
      ∃ R2 : Mem 64 → Prop,
        (lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
         lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ R2) m3 ∧
        ∀ m4, (lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
          lkExprMapBufFoot msA.entries msA.cap
            (msA.es.set dst { ent with val := vVal }) msA.allocCap ⋆ R2) m4 →
          lkCps lkDecExtCoreSpec (cfg.rt, ent.val, ()) (fun _ m5 => Q (0#32, ()) m5) m4) m2 := by
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Ftc
  have hvLiveR : LiveExprIn H_real vVal vEE := liveExprIn_mono (lkHeapStrictSub_le hSubA) hvRaw
  have hEntKeyLiveR : LiveExprIn H_real (msA.es[dst]'hdst).key entKeyE :=
    liveExprIn_mono (lkHeapStrictSub_le hSubA) hEntKeySub
  obtain ⟨hmsAW, hmsAZ, hmsAS, hmsASl⟩ := ci_getMap_wf slot hcsA
  have hmsEq : sfGetMap csA slot = msA := by rw [hcsA_def]; cases slot <;> rfl
  rw [hmsEq] at hmsAW hmsAZ hmsAS hmsASl
  have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
    rw [hcsA_def]; cases slot <;> rfl
  have hLiveA := hStA.2.2.2.2.2.2.2
  refine lkAlgLe_inc hStA (liveExprIn_liveObjAtH hvLiveR) hm2Ext fun m3 hle1 hSt1 hm3 => ?_
  let H1 := H_real.incAtN vVal 1
  refine ⟨LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csA.bufLive) ⋆ TcTail,
    by unfold SfMapState.mem at hm3; dsimp only [extOf, TcTail, Ftc]; fperm hm3, fun m4 hm4 => ?_⟩
  let ent := msA.es[dst]'hdst
  let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := vVal } }
  let csUpd := sfSetMap cs slot msUpd
  have hWUpd : msUpd.Wf := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
    refine ⟨hmsAW.1, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
      ⟨by simp [msUpd, h1], h2, by
        dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3, h4, h5, h6⟩⟩
  have hZUpd : SfMapState01 msUpd.es := fun e he => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [msUpd, List.getElem_set_self]
      exact hmsAZ ent (List.getElem_mem hdst)
    · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)]
      exact hmsAZ (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _)
  have hEntNoMd : lkExprNoMData entKeyE = true := by
    obtain ⟨_, v0, _, hv0R⟩ := hmsAS ent (List.getElem_mem hdst) hstNe
    obtain ⟨_, hvPos⟩ := sfMapSlotRc_pos_of_mem (List.getElem_mem hdst) hstNe
    have hrv : HeapReach H_real (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.val :=
      TwoZoneReach.root (by
        have h2 := ci_cachesMapRc_ge_slot csA slot ent.val
        rw [hmsEq] at h2; unfold rcSupp msLocRc; dsimp only [ent] at h2 hvPos ⊢; omega)
    have hv0Sub := liveExprIn_of_strictSub hSubA hrv hv0R
    exact (v2Sem_mapEntryValid_of_cachesValid slot hsem8A
      (by rw [hmsEq]; exact List.getElem_mem hdst) hstNe
      (liveExprIn_mask_iff.mpr hEntKeySub) (liveExprIn_mask_iff.mpr hv0Sub)).2.2.1
  have hSUpd0 : SfMapSemOk (SfMemSafePairOk H_real) msUpd.es := fun e he hst => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [msUpd, List.getElem_set_self]
      exact ⟨entKeyE, vEE, hEntKeyLiveR, hvLiveR⟩
    · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
      exact hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst
  have hcsUpd0 : SfMemSafeCachesWf H_real R_pin csUpd := by
    dsimp only [csUpd]; rw [← hcsSetId msUpd]
    exact ci_wf_setMap slot msUpd hcsA hWUpd hZUpd hSUpd0 hmsASl
  have hblUpd : csUpd.bufLive = csA.bufLive := by
    dsimp only [csUpd]; rw [← hcsSetId msUpd]
    exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
  have hrcUpdEq : rcAdd1 (sfTcCachesMapRc csA) vVal = rcAdd1 (sfTcCachesMapRc csUpd) ent.val := by
    have heq1 : sfTcCachesMapRc csUpd = sfTcCachesMapRc (sfSetMap csA slot msUpd) := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
    rw [heq1]
    exact (sfTcCaches_mapRc_update_overwrite csA slot hdst hstNe vVal
      (fun _ => by rw [hmsEq])).symm
  have hSt1Eq : rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env R p) vVal =
      fun p => (msLocRc dyn csUpd R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R ent.val) p := by
    funext p; have h1p := congrFun hrcUpdEq p
    by_cases hpv : p = vVal <;> by_cases hpe : p = ent.val <;>
      simp only [msLocRc, rcFull, rcAdd1, hpv, hpe, ↓reduceIte] at h1p ⊢ <;> omega
  have hB1 : LkHeapMpzBoundWfOnReach H1
      (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env (rcAdd1 R ent.val) q)) :=
    hSt1Eq ▸ v2Sem_mpzOnReach_incAtN hSubA hwf hpayWf hmpzLe (liveExprIn_liveObjAtH hvRaw)
  let H1_sub := lkHeapReachPart H1
    (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env (rcAdd1 R ent.val) q))
  have hSub1 := lkHeapReachPart_strictSub hB1
  have hst1Raw : MsStep cfg.R_env R H_sub H1_sub :=
    lkHeapStrictSub_msStep hSubA hle1.to_on fun q hq => by
      rw [← hSt1Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> omega
  have hm4Cs : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csUpd.bufLive) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csUpd.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m4 := by
    rw [hblUpd]
    have h1 := sfTcCaches_map_unfocus slot (by
      unfold SfMapState.mem; dsimp only [msUpd, ent]; dsimp only [TcTail] at hm4; fperm hm4 :
      (msUpd.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
        (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csA.bufLive) ⋆ Ftc)) m4)
    dsimp only [csUpd, Ftc, extOf] at h1 ⊢; fperm h1
  have hsem8A1 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H1_sub) csA :=
    ci_cachesValid_transfer_strict hSubA hSub1 hSt1.1 hle1 hcsA
      (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega)
      (fun q hq => by rw [← hSt1Eq]; unfold rcSupp rcAdd1 msLocRc; dsimp only; split <;> omega)
      hsem8A
  have hsem8Upd : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H1_sub) csUpd := by
    dsimp only [csUpd]; rw [← hcsSetId msUpd]
    refine v2Sem_cachesValid_setMap slot msUpd hsem8A1 fun e he hst kE' vE' hk' hv' => ?_
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [msUpd, List.getElem_set_self] at hk' hv' ⊢
      have hkEq : kE' = entKeyE := liveExprIn_func hSt1.1
        (liveExprIn_mono (lkHeapStrictSub_le hSub1) (liveExprIn_mask_iff.mp hk'))
        (liveExprIn_mono hle1 hEntKeyLiveR)
      have hvEq : vE' = vEE := liveExprIn_func hSt1.1
        (liveExprIn_mono (lkHeapStrictSub_le hSub1) (liveExprIn_mask_iff.mp hv'))
        (liveExprIn_mono hle1 hvLiveR)
      subst hkEq; subst hvEq
      refine v2Sem_mapEntryValid_heap_fwd (fun rE hrE => ?_)
        (v2Sem_mapEntryValid_eqv_key hEntNoMd hEqv hEnt0)
      have hLeTo1 : LkHeapLeOn (HeapReach H1 (rcSupp (fun q =>
          (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
            rcFull cfg.R_env (rcAdd1 R ent.val) q))) H1 H1_sub :=
        fun p o hr hp => ⟨o, hSub1.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
      have hrV1 : HeapReach H1 (rcSupp (fun q =>
          (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
            rcFull cfg.R_env (rcAdd1 R ent.val) q)) vVal :=
        TwoZoneReach.root (by rw [← hSt1Eq]; unfold rcSupp rcAdd1; simp)
      exact liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeTo1 (heapClosed_reach _ _) hrV1
        (liveExprIn_mono hle1 (liveExprIn_mono (lkHeapStrictSub_le hSubA)
          (liveExprIn_mask_iff.mp hrE))))
    · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst hk' hv' ⊢
      exact v2Sem_mapEntryValid_of_cachesValid slot hsem8A1
        (by rw [hmsEq]; exact List.getElem_mem _) hst hk' hv'
  have ⟨hsem5_1, hsem7_1, hsem9_1⟩ := ci_chain_lps_transfer hSubA hSub1 hle1
    (by unfold rcSupp msLocRc rcUnit; simp; omega)
    (by rw [← hSt1Eq]; unfold rcSupp rcAdd1 msLocRc rcUnit; simp; split <;> omega)
    (fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
    (fun q hq => by
      rw [← hSt1Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1 rcFull; dsimp only; split <;> omega)
    hlp hsem5 hsem7 hsem9
  have hSt1' : LkAlgHeapInvLe cfg.M H1
      (fun p => (msLocRc dyn csUpd R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R ent.val) p) := hSt1Eq ▸ hSt1
  have hLiveUpd0 : ∀ p, rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env (rcAdd1 R ent.val) q) p → LkLiveObjAtH H_real p := fun p hp => by
    rw [← hSt1Eq] at hp; by_cases hpv : p = vVal
    · subst hpv; exact liveExprIn_liveObjAtH hvLiveR
    · exact hLiveA p (by simp only [rcSupp, rcAdd1, hpv, ↓reduceIte] at hp ⊢; omega)
  have hcsUpd1 : SfMemSafeCachesWf H1 R_pin csUpd :=
    sfMemSafeCachesWf_mono_on hnd (fun q hq => hLiveUpd0 q (by
      unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only at hq ⊢; omega)) hle1.to_on hcsUpd0
  have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
    hLiveA q (by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
  have hFrRest : LkExtFramed (extOf csUpd.bufLive)
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csUpd.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) := by
    dsimp only [extOf]
    exact msReachEx_extFramed (cfg := cfg) (H_real := H1) (dyn := dyn) (ngPfx := ngPfx)
      (ngIdx := ngIdx) hRaw (extFramed (extMono hle1.to_on hmExt)) hcsUpd1 hFr
  have hRcDecEq : (fun p => (msLocRc dyn csUpd R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R ent.val) p) =
      rcAdd1 (fun p => (msLocRc dyn csUpd R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env R p) ent.val := by
    funext p; unfold rcFull rcAdd1; dsimp only; split <;> omega
  have hpayWf1 := v2Sem_twoZoneExt_payWf hm4Cs
  refine lkAlgLe_dec hFrRest (hRcDecEq ▸ hSt1') hm4Cs fun _ H2 m5 hle12 hsub12 hLe2 hm5 => ?_
  have hB2 : LkHeapMpzBoundWfOnReach H2
      (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hSt1'.1 hpayWf1 hB1 hLe2.2.2.2.2.1 hsub12 fun q hq => by
      unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; dsimp only at hq ⊢; split <;> omega
  let H2_sub := lkHeapReachPart H2
    (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
  have hSub2 := lkHeapReachPart_strictSub hB2
  have hSub1R : LkHeapStrictSub H1_sub H1
      (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) :=
    ⟨hSub1.1, hSub1.2.1, hSub1.2.2.1, fun p o hr hp => hSub1.2.2.2 p o
      (heapReach_mono_root (fun q hq => by
        unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; dsimp only at hq ⊢; split <;> omega) p hr) hp⟩
  have hst12Raw : MsStep cfg.R_env R H1_sub H2_sub :=
    lkHeapStrictSub_msStep hSub1R hle12 fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only; omega
  have hstTot : MsStep cfg.R_env R H (lkHeapMaskTwoZone H2_sub) := by
    rw [hH]; refine msStep_mask fun p o hr hp => ?_
    obtain ⟨o1, ho1, h1p, h1t, h1o, h1c⟩ := hst1Raw p o hr hp
    have hr1 := heapReach_mono_leOn_sub (heapClosed_reach H_sub _) hst1Raw
      (fun _ h => TwoZoneReach.root h) p hr
    obtain ⟨o2, ho2, h2p, h2t, h2o, h2c⟩ := hst12Raw p o1 hr1 ho1
    exact ⟨o2, ho2, h2p.trans h1p, h2t.trans h1t, h2o.trans h1o, h2c.trans h1c⟩
  have hLiveSub1R : ∀ p, rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H1 p := fun p hp =>
    hSt1'.2.2.2.2.2.2.2 p (by
      unfold rcSupp rcFull at hp ⊢; unfold rcAdd1; dsimp only at hp ⊢; split <;> omega)
  exact hQ 0#32 (lkHeapMaskTwoZone H2_sub) m5 hstTot fun hD5 =>
    v2Sem_repack_sameMeta (cs := csUpd) extMono hmF hAF hFr (extMono hle1.to_on hmExt)
      (sfEnvCovPinned_mono_on hnd hLiveEnv0 hle1.to_on hmEnv) hRaw hSub1R hdisjRE
      (hblUpd.symm ▸ hdisjRCA) (hblUpd.symm ▸ hdisjECA) (hblUpd.symm ▸ hdisjBAA)
      hSt1'.2.1 hLiveSub1R hcsUpd1 hfl herr0 hlen
      (liveLctxChainMemSafe_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hch)
      (hlp.imp id (fun ⟨lps', hlps', h1r⟩ => ⟨lps', liveLpsIn_mono hle1 hlps',
        h1r.imp id (fun hR => heapReach_mono_le_sub hle1 _ hR)⟩))
      (liveNameIn_mono hle1 hng) hngIdx
      hsem1 hsem2 hsem3 hsem4 hsem5_1 hsem6 hsem7_1 hsem8Upd hsem9_1
      hle12 hLe2 hSub2 hm5 hD5

/-- Exact-RC + semantic `lk_expr_map_insert` on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):
supports rehash, empty-slot insert, and key-equivalent overwrite (with exact-RC `lk_dec` on the
overwritten value) while preserving `v2TcSemCachesValidB`! -/
theorem v2Sem_mapInsert_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k} {slot : SfCacheSlot} {kE kEE vVal vEE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hkLive : LiveExprIn H kE kEE) (hvLive : LiveExprIn H vVal vEE)
    (hEnt : ∀ {pfx ngIdx},
      (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) →
      v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt →
      v2Sem_mapEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt H slot kEE vEE vVal)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, vVal, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprMapInsertRcLeSpec lkDecExtCoreSpec)
    (by mem_extra_idx_ci 33)
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  have hkRaw : LiveExprIn H_sub kE kEE := liveExprIn_mask_iff.mp (hH ▸ hkLive)
  have hvRaw : LiveExprIn H_sub vVal vEE := liveExprIn_mask_iff.mp (hH ▸ hvLive)
  have hkLiveR : LiveExprIn H_real kE kEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hkRaw
  have hvLiveR : LiveExprIn H_real vVal vEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hvRaw
  have hEnt0 : v2Sem_mapEntryValid bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) slot kEE vEE vVal := hH ▸ hEnt hsem1 hsem2
  obtain ⟨hmsW, hmsZ, hmsS, _⟩ := ci_getMap_wf slot hcsWf; let ms := sfGetMap cs slot
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.st ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆ Ftc)) m := by
    dsimp only [Ftc, extOf]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot hcsMem; dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hAfter : ∀ (msA : SfMapState) (mA : Mem 64)
      (wA : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
        (extOf (sfSetMap cs slot msA).bufLive) 0),
      (∀ p, rawBase p = none ∨ (sfSetMap cs slot msA).bufLive p = none) →
      (∀ p, A_ext p = none ∨ (sfSetMap cs slot msA).bufLive p = none) →
      (∀ p, allocMapUnion rawBase (allocMapUnion A_ext (sfSetMap cs slot msA).bufLive) p = none ∨
        A p = none) →
      sfTcCachesMapRc (sfSetMap cs slot msA) = sfTcCachesMapRc cs →
      SfMemSafeCachesWf H_real R_pin (sfSetMap cs slot msA) →
      v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
        (lkHeapMaskTwoZone H_sub) (sfSetMap cs slot msA) →
      msA.entries ≠ 0#64 → msA.cap ≠ 0#64 → msA.len.toNat < msA.cap.toNat →
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆ lkHeapObjsMem H_real wA.addrs ⋆
       lkRtMetaMem cfg.rt wA.rm ⋆ lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
       msA.mem (slot.addr cfg.st) ⋆ TcTail) mA →
      lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool (slot.addr cfg.st)
        kE vVal mA Q := by
    intro msA mA wA hdisjRCA hdisjECA hdisjBAA hrcEqA hcsA hsem8A hneA hcapA hlenLt hmA
    let csA := sfSetMap cs slot msA
    obtain ⟨hmsAW, hmsAZ, hmsAS, hmsASl⟩ := ci_getMap_wf slot hcsA
    have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
    rw [hmsEq] at hmsAW hmsAZ hmsAS hmsASl
    have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
      cases slot <;> rfl
    let FtailA : Mem 64 → Prop :=
      lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail
    obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
      unfold SfMapState.mem at hmA; dsimp only [FtailA]; fperm hmA :
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆
       (lkRtMetaMem cfg.rt wA.rm ⋆ lkHeapObjsMem H_real wA.addrs ⋆
        lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
        lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA)) mA)
    have hwfA : LkMapHeapRcWfLe cfg.M wA.live (lkExprSubHeap H_sub) H_real wA.addrs :=
      ⟨wA.nd, wA.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
       lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
        let hw := wA.objWf p o (Or.inl hp)
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
         hw.2.2.2.2.2.2⟩⟩
    have hLocEq : (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [msLocRc, csA, hrcEqA]
    have hSubA : LkHeapStrictSub H_sub H_real
        (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
      rw [hLocEq]; exact hSub
    let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
      if h : ∃ ke, LiveExprIn (lkExprSubHeap H_sub) p ke then Classical.choose h else .bvar 0
    have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kEE.data →
        LiveExprIn (lkExprSubHeap H_sub) e.key (keyOf e.key) := fun e he hs _ => by
      obtain ⟨ke, _, hkeR, _⟩ := hmsAS e he hs
      obtain ⟨hkPos, _⟩ := sfMapSlotRc_pos_of_mem he hs
      have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q)) e.key :=
        TwoZoneReach.root (by
          have h2 := ci_cachesMapRc_ge_slot csA slot e.key
          rw [hmsEq] at h2; unfold rcSupp msLocRc; dsimp only; omega)
      have hkeH : LiveExprIn H_sub e.key ke := liveExprIn_of_strictSub hSubA hkR hkeR
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H_sub) e.key ke :=
        ⟨ke, lkExprSubHeap_liveExpr hkeH⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have mkExt : ∀ (regs' : List RegionEntry) (m' : Mem 64),
        (MultiHeapInv cfg.rt regs' wA.live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf csA.bufLive) ⋆
         (msA.mem (slot.addr cfg.st) ⋆ TcTail)) m' := fun regs' m' hm' => by
      have h2 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
      let wA' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf csA.bufLive) 0 :=
        { wA with regs := regs' }
      have hcore := lkZoneCore_pack wA'
        (F := LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, wA', FtailA] at h2 ⊢; unfold SfMapState.mem; fperm h2)
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
    have hStA : LkAlgHeapInvLe cfg.M H_real
        (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) := by
      rw [hLocEq]; exact v2AlgLe_of_parts hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive
    have hLiveA : ∀ p, rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p := hStA.2.2.2.2.2.2.2
    refine ⟨cfg.M, lkExprSubHeap H_sub, H_real, keyOf, kEE, wA.regs, wA.live, wA.rm, wA.addrs,
      msA.entries, msA.cap, msA.len, msA.es, msA.allocCap, FtailA, mR, hwfA, hcapA, hneA,
      (hmsAW.2.2.2 hneA).1, (hmsAW.2.2.2 hneA).2.1, sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩,
      hmR, lkExprSubHeap_liveExpr hkRaw, hSlotKeys,
      fun regs' m' _ hm' => by
        have hExt' := mkExt regs' m' hm'
        have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hExt'; fperm hExt')
        exact hQ 2#32 H m' (msStep_refl _ _ _) fun hD' =>
          ⟨H_sub, mF, mExt, mEnv, H_real, csA, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
           hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubA, hdisjRE, hdisjRCA, hdisjECA,
           hdisjBAA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
           by simpa [msLocRc] using hStA.2.2.2.2.2.2.1,
           by simpa [msLocRc] using hLiveA, hcsA, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
           hngIdx, by dsimp only [Ftc, csA, extOf] at hmCs ⊢; fperm hmCs,
           hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8A, hsem9⟩,
      fun dst hdst regs' m2 hst0 _ hm2 =>
        ci_mapInsert_empty (extInv := extInv) (fun hle h => extMono hle h) hH rfl hmF hAF hFr
          hmExt hmEnv hRaw hSubA hdisjRE hdisjRCA hdisjECA hdisjBAA hwf hnd hmpzLe hpayWf hStA
          hcsA hfl herr0 hd1 hd2 hd3 hlen hch hlp hng hngIdx hsem1 hsem2 hsem3 hsem4 hsem5 hsem6
          hsem7 hsem8A hsem9 hkRaw hvRaw hEnt0 hneA hlenLt hdst hst0
          (by have hm2' := mkExt regs' m2 hm2
              dsimp only [extOf, csA, TcTail, Ftc] at hm2'; fperm hm2') hQ,
      fun dst hdst regs' m2 hstNe hkh hEqv _ hm2 =>
        ci_mapInsert_overwrite (extInv := extInv) (fun hle h => extMono hle h)
          (fun h => extFramed h) hH rfl hmF hAF hFr hmExt hmEnv hRaw hSubA hdisjRE hdisjRCA
          hdisjECA hdisjBAA hwf hnd hmpzLe hpayWf hStA hcsA hfl herr0 hlen hch hlp hng hngIdx
          hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hsem8A hsem9 hvRaw hEnt0 hneA hdst hstNe
          (lkExprSubHeap_liveExpr_rev (hSlotKeys (msA.es[dst]'hdst) (List.getElem_mem hdst)
            hstNe hkh))
          hEqv (by have hm2' := mkExt regs' m2 hm2
                   dsimp only [extOf, csA, TcTail, Ftc] at hm2'; fperm hm2') hQ⟩
  let RReh : Mem 64 → Prop :=
    lkHeapObjsMem H_real w0.addrs ⋆ lkRtMetaMem cfg.rt w0.rm ⋆
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  have hmUnp0 : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkRtMetaMem cfg.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0
  have hOldDisj : ms.entries ≠ 0#64 →
      ms.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ms.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H_real q = some o → o.pay.mpzBuf? = some (ms.entries, lc) → False) ∧
      extOf cs.bufLive ms.entries = some ms.allocCap := fun hne => by
    have hbl := ci_bufLive_get_map slot hcsWf hcsMem hne
    have hrb0 : rawBase ms.entries = none := by
      rcases hdisjRC ms.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hae0 : A_ext ms.entries = none := by
      rcases hdisjEC ms.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hblU : extOf cs.bufLive ms.entries = some ms.allocCap := by
      dsimp only [extOf]; unfold allocMapUnion; rw [hrb0, hae0, hbl]
    have hreg : (region ms.entries ms.allocCap ⋆ w0.mem ⋆
        (lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ms.entries ms.allocCap)
        (fun _ hx => mapBufFoot_to_region hmsW hne hx)
        (by unfold SfMapState.mem at hmW0; fperm hmW0 :
          (lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
            (w0.mem ⋆ lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hmsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  have doRehash : ∀ (newCap : BitVec 64),
      lkCps lkExprMapRehashRcSpec (cfg.rt, slot.addr cfg.st, newCap, ())
        (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool
            (slot.addr cfg.st) kE vVal m1 Q) m := fun newCap => by
    refine ⟨w0.regs, w0.live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, RReh,
      fun hne => let x := hmsW.2.2.2 hne
        ⟨hmsZ, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ (hOldDisj hne).2.2.2⟩,
      by unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0, fun ok m1 hbr => ?_⟩
    rcases hbr with ⟨rfl, _, hm1⟩ |
        ⟨rfl, hnc0, hpow0, hncMax, hlenLt, regs1, ne, newEs, newAllocCap, _, hne0, _, hnone,
         hfit, hle64, hnelen, hcntEq, hstNew, hmemNew, hrcNew, hacNew, hm1⟩
    · simp only [↓reduceIte]
      have hm1Full := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, RReh] at hm1 ⊢; unfold SfMapState.mem; fperm hm1)
      have hmExt1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
          (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hm1Full)⟩
      have hmCs1 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt1; fperm hmExt1)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hmCs1
      exact hQ 2#32 H m1 (msStep_refl _ _ _) fun hD1 =>
        ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hH, hD1, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
    · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
      let ms1 : SfMapState := ⟨ne, newCap, ms.len, newEs, newAllocCap⟩
      have hncPos : 0 < newCap.toNat := Nat.pos_of_ne_zero fun h => hnc0 (BitVec.eq_of_toNat_eq h)
      have hW1 : ms1.Wf :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hnc0⟩,
         fun h => absurd h hne0, fun _ =>
          ⟨hnelen, by dsimp only [ms1]; omega, by
            rw [hcntEq]; by_cases h0 : ms.entries = 0#64
            · rw [ite_eq_left h0]; exact Nat.zero_le _
            · rw [ite_eq_right h0]; exact (hmsW.2.2.2 h0).2.2.1, hfit, hle64,
            by dsimp only [ms1]; omega⟩⟩
      have hS1 : SfMapSemOk (SfMemSafePairOk H_real) newEs := fun e he hs => by
        have hs1 : e.state = 1#32 := (hstNew e he).elim (fun h => absurd h hs) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmemNew e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        rw [← hk0, ← hv0]; exact hmsS e0 he0 (by rw [hs0]; decide)
      have hsem8_1 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
          (lkHeapMaskTwoZone H_sub) (sfSetMap cs slot ms1) :=
        v2Sem_cachesValid_setMap slot ms1 hsem8 fun e he hs kE' vE' hk' hv' => by
          have hs1 : e.state = 1#32 := (hstNew e he).elim (fun h => absurd h hs) id
          obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmemNew e.key e.val e.keyHash).mp
            ⟨e, he, hs1, rfl, rfl, rfl⟩
          rw [← hv0]; exact v2Sem_mapEntryValid_of_cachesValid slot hsem8 he0
            (by rw [hs0]; decide) (hk0 ▸ hk') (hv0 ▸ hv')
      have hNotInU : extOf cs.bufLive ne = none := by
        cases h : extOf cs.bufLive ne with
        | none => rfl | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hNotInCs : cs.bufLive ne = none := by
        dsimp only [extOf] at hNotInU
        rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotInU
        exact hNotInU.1.2.2
      have hbl1 := ci_bufLive_swap_map slot ms1 hcsWf hcsMem hne0 hNotInCs
      obtain ⟨hdisjRC1, hdisjEC1, hdisjBA1, hblU1⟩ := ci_allocMapUnion_swap_cs hdisjRC hdisjEC
        hdisjBA hNotInU (fun h => ci_bufLive_get_map slot hcsWf hcsMem h) hbl1
      have hrc1 : sfTcCachesMapRc (sfSetMap cs slot ms1) = sfTcCachesMapRc cs := by
        have hEqEs : ∀ q, sfMapSlotRc newEs q = sfMapSlotRc ms.es q := fun q => by
          rw [hrcNew q]; by_cases h0 : ms.entries = 0#64
          · rw [ite_eq_left h0, hmsW.2.2.1 h0]; rfl
          · rw [ite_eq_right h0]
        funext p; have h1 := sfTcCaches_mapRc_set cs slot ms1 p; have h2 := hEqEs p
        dsimp only [ms1, ms] at h1 h2 ⊢; omega
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := ms1.mem (slot.addr cfg.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1, RReh] at hm1 ⊢; fperm hm1)
      let w1 := ci_cast_ext hblU1.symm w1Raw
      obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := ci_cast_ext_fields hblU1.symm w1Raw
      refine hAfter ms1 m1 w1 hdisjRC1 hdisjEC1 hdisjBA1 hrc1
        (ci_wf_setMap slot ms1 hcsWf hW1 hstNew hS1 (fun _ => ⟨hpow0, hacNew⟩))
        hsem8_1 hne0 hnc0 hlenLt ?_
      rw [hR1, hL1, hRm1, hA1, hDs1, hDc1]
      dsimp only [w1Raw, lkZoneCore_swap_ext, RReh] at hm1 ⊢
      unfold SfMapState.mem; dsimp only [ms1]; fperm hm1
  refine ⟨ms.entries, ms.cap, ms.len, _,
    by unfold SfMapState.mem at hmUnp0; fperm hmUnp0, ?_⟩
  by_cases hc0 : ms.cap = 0#64
  · rw [ite_eq_left hc0]; exact doRehash 16#64
  · rw [ite_eq_right hc0]
    by_cases hgr : ms.cap.ult ((ms.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr]; exact doRehash (ms.cap <<< (1#64 : BitVec 64))
    · rw [ite_eq_right hgr]
      have hne0 : ms.entries ≠ 0#64 := fun h => hc0 (hmsW.2.1.mp h)
      have hlenLt : ms.len.toNat < ms.cap.toNat := by
        have hle := hmsW.1; have hlt := (hmsW.2.2.2 hne0).2.1
        dsimp only [ms] at hle hlt ⊢
        unfold BitVec.ult at hgr; simp only [decide_eq_true_eq, Nat.not_lt] at hgr
        dsimp only [ms] at hgr
        have ha1 : ((sfGetMap cs slot).len + 1#64).toNat = (sfGetMap cs slot).len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h1' : (((sfGetMap cs slot).len + 1#64) * 2#64).toNat =
            ((sfGetMap cs slot).len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      have hbl0 : extOf cs.bufLive = extOf (sfSetMap cs slot ms).bufLive := by rw [hsetEq]
      let w0' := ci_cast_ext hbl0 w0
      obtain ⟨hR0, hL0, hRm0, hA0, hDs0, hDc0⟩ := ci_cast_ext_fields hbl0 w0
      refine hAfter ms m w0' (hsetEq.symm ▸ hdisjRC) (hsetEq.symm ▸ hdisjEC)
        (hsetEq.symm ▸ hdisjBA) (by rw [hsetEq]) (hsetEq.symm ▸ hcsWf) (hsetEq.symm ▸ hsem8)
        hne0 hc0 hlenLt ?_
      rw [hR0, hL0, hRm0, hA0, hDs0, hDc0]; exact hmUnp0

/-! ## 3. Exact-RC + Semantic `lk_expr_pset_insert` on `v2TcSemInvB` -/

private theorem ci_psetInsert_commit {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H H_sub H_real R A F Δ k mF mExt mEnv cs cs1 R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes
    slot ps ps1 p1 p2 h1v h2v e1C e2C regs1 live1 dst m1} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hH : H = lkHeapMaskTwoZone H_sub) (hps : ps = sfGetPset cs slot)
    (hcs1_def : cs1 = sfSetPset cs slot ps1) (hps1_len : ps1.len = ps.len)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hSub : LkHeapStrictSub H_sub H_real
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRC1 : ∀ p, rawBase p = none ∨ cs1.bufLive p = none)
    (hdisjEC1 : ∀ p, A_ext p = none ∨ cs1.bufLive p = none)
    (hdisjBA1 : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs1.bufLive) p = none ∨
      A p = none)
    (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real)
    (hmd : ∀ p e, LiveExprIn H_real p e → lkMDataDepth e ≤ cfg.M ∧ LkExprEmptyMData e)
    (hmpz : LkHeapMpzWf H_real) (hmpzLe : LkHeapMpzBoundLe H_real)
    (hcsSz : ∀ p o, H_real p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H_real
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
    (hLive : ∀ p, rcSupp
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H_real p)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn) (hlen : lctxNodes.length = Δ.entries.length)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H_real dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hsem1 : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm ngIdx.toNat id)
    (hsem2 : v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt)
    (hsem3 : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries)
    (hsem4 : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hsem5 : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries)
    (hsem6 : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      cfg.lkenv lps v fvSt Δ)
    (hsem7 : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H_sub) dyn.lpP lps)
    (hcs1 : SfMemSafeCachesWf H_real R_pin cs1)
    (hsem8_1 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H_sub) cs1)
    (hsem9 : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) dyn.head Δ.entries.length)
    (he1 : ps1.entries ≠ 0#64) (hlenLt1 : ps.len.toNat < ps1.cap.toNat)
    (hPsetRc1 : ∀ p, sfPsetSlotRc cs1.pDefEq.es p + sfPsetSlotRc cs1.pFail.es p ≤ R_pin p)
    (w1 : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs1.bufLive)) A) 0)
    (hw1R : w1.regs = regs1) (hw1L : w1.live = live1)
    (hm1W : (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
      lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H_real w1.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ps1.mem (slot.addr cfg.st) ⋆ sfRestPsetMem cs slot cfg.st ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m1)
    (h1Live : LiveExprIn H_sub p1 e1C) (h2Live : LiveExprIn H_sub p2 e2C)
    (hCValid : v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      slot e1C e2C)
    (hdst : dst < ps1.es.length) (hst0 : (ps1.es[dst]'hdst).state = 0#64)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      Q (r, ()) m') :
    lkCps lkIncSpec (p1, ()) (fun () m2 =>
      ∃ R2 : Mem 64 → Prop,
        (MultiHeapInv cfg.rt regs1 live1 ⋆
         lkExprPsetHdrMem (slot.addr cfg.st) ps1.entries ps1.cap ps.len ⋆
         lkExprPsetBufFoot ps1.entries ps1.cap ps1.es ps1.allocCap ⋆ R2) m2 ∧
        lkCps lkIncSpec (p2, ()) (fun () m3 =>
          ∃ R3 : Mem 64 → Prop,
            (MultiHeapInv cfg.rt regs1 live1 ⋆
             lkExprPsetHdrMem (slot.addr cfg.st) ps1.entries ps1.cap ps.len ⋆
             lkExprPsetBufFoot ps1.entries ps1.cap ps1.es ps1.allocCap ⋆ R3) m3 ∧
            ∀ m4, (MultiHeapInv cfg.rt regs1 live1 ⋆
              lkExprPsetHdrMem (slot.addr cfg.st) ps1.entries ps1.cap (ps.len + 1#64) ⋆
              lkExprPsetBufFoot ps1.entries ps1.cap
                (ps1.es.set dst ⟨p1, p2, h1v, h2v, 1#64⟩) ps1.allocCap ⋆ R3) m4 →
              Q (1#32, ()) m4) m2) m1 := by
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.st ⋆ Ftc
  have hMapRcSet : ∀ psB, sfTcCachesMapRc (sfSetPset cs slot psB) = sfTcCachesMapRc cs :=
    fun _ => by cases slot <;> rfl
  obtain ⟨hW1, hst1, hS1, hR1, hSl1⟩ := ci_getPset_wf slot hcs1
  have hps1Eq : sfGetPset cs1 slot = ps1 := by rw [hcs1_def]; cases slot <;> rfl
  rw [hps1Eq] at hW1 hst1 hS1 hR1 hSl1
  have h1LiveR : LiveExprIn H_real p1 e1C := liveExprIn_mono (lkHeapStrictSub_le hSub) h1Live
  have h2LiveR : LiveExprIn H_real p2 e2C := liveExprIn_mono (lkHeapStrictSub_le hSub) h2Live
  have hwfObj0 : ∀ q o, H_real q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
    fun q o ho => let w := w1.objWf q o (Or.inl ho); ⟨w.1, w.2.1, w.2.2.2.1⟩
  have hdomW1 : ∀ q, (∃ o, H_real q = some o) ↔ q ∈ w1.addrs := w1.domH
  refine ci_inc_objs_step w1.nd hdomW1 hwfObj0 (liveExprIn_liveObjAtH h1LiveR)
    (by fperm hm1W) fun m2 hm2 => ?_
  let H1 := H_real.incAtN p1 1
  obtain ⟨hdom1, hsame1⟩ := ci_same_incAtN p1 fun q o ho => (hwfObj0 q o ho).2.2
  obtain ⟨hle1, hwf1, hnd1, hmd1, hmpz1, hmpzLe1, hcsSz1⟩ :=
    ci_heap_incAtN_state_le p1 hwf hnd hmd hmpz hmpzLe hcsSz
  have hwfObj1 : ∀ q o, H1 q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
    fun q o ho => let ⟨o0, h0, _, _, _, _, _, hrc1⟩ := hsame1 q o ho
      ⟨(hwfObj0 q o0 h0).1, (hwfObj0 q o0 h0).2.1, hrc1⟩
  refine ⟨lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
      lkHeapObjsMem H1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail,
    by unfold SfPsetState.mem at hm2; rw [hps1_len] at hm2; dsimp only [TcTail, Ftc]; fperm hm2,
    ci_inc_objs_step w1.nd (fun q => (hdom1 q).trans (hdomW1 q)) hwfObj1
      (liveExprIn_liveObjAtH (liveExprIn_mono hle1 h2LiveR)) (by fperm hm2) fun m3 hm3 => ?_⟩
  let H2 := H1.incAtN p2 1
  obtain ⟨hdom2, hsame2⟩ := ci_same_incAtN p2 fun q o ho => (hwfObj1 q o ho).2.2
  obtain ⟨hle12, hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2⟩ :=
    ci_heap_incAtN_state_le p2 hwf1 hnd1 hmd1 hmpz1 hmpzLe1 hcsSz1
  have hle2 := hle1.trans hle12
  have hdom20 : ∀ q, (∃ o, H2 q = some o) ↔ (∃ o, H_real q = some o) :=
    fun q => (hdom2 q).trans (hdom1 q)
  have hsame20 : ∀ q o, H2 q = some o → ∃ o0, H_real q = some o0 ∧ o.cap = o0.cap ∧
      o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
      o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32 := fun q o ho => by
    obtain ⟨o1, h1, c1, p1', t1, ot1, cs1', r1⟩ := hsame2 q o ho
    obtain ⟨o0, h0, c0, p0, t0, ot0, cs0', _⟩ := hsame1 q o1 h1
    exact ⟨o0, h0, c1.trans c0, p1'.trans p0, t1.trans t0, ot1.trans ot0, cs1'.trans cs0', r1⟩
  refine ⟨lkRtMetaMem cfg.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
      lkHeapObjsMem H2 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail,
    by unfold SfPsetState.mem at hm3; rw [hps1_len] at hm3; dsimp only [TcTail, Ftc]; fperm hm3,
    fun m4 hm4 => ?_⟩
  let psNew : SfPsetState :=
    { ps1 with len := ps.len + 1#64, es := ps1.es.set dst ⟨p1, p2, h1v, h2v, 1#64⟩ }
  let csNew := sfSetPset cs slot psNew
  let R_pin' : BitVec 64 → Nat := fun q => R_pin q + rcUnit p1 q + rcUnit p2 q
  have hcsEq : csNew = sfSetPset cs1 slot psNew := by rw [hcs1_def]; cases slot <;> rfl
  have hblNew : csNew.bufLive = cs1.bufLive := by
    rw [hcsEq]; exact sfTcCaches_bufLive_same_pset (by rw [hps1Eq]) (by rw [hps1Eq])
  have hlen1 : (ps.len + 1#64).toNat = ps.len.toNat + 1 := by
    have hlt := (hW1.2.2.2 he1).2.1
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hWNew : psNew.Wf := by
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hW1.2.2.2 he1
    rw [hps1_len] at x3
    refine ⟨by dsimp only [psNew]; rw [hlen1]; omega, hW1.2.1, fun h => absurd h he1,
      fun _ => ⟨by simp [psNew, x1], x2, by
        dsimp only [psNew]; rw [hlen1]
        exact Nat.le_trans (psetCountUsed_set_empty ps1.es dst hdst _ hst0)
          (Nat.succ_le_succ x3), x4, x5, x6⟩⟩
  have hZNew : SfPsetState01 psNew.es := fun e he => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp [psNew]
    · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)]
      exact hst1 (ps1.es[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _)
  have hSNew : SfPsetSemOk (SfMemSafePairOk H2) psNew.es := fun e he hst => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [psNew, List.getElem_set_self]
      exact ⟨e1C, e2C, liveExprIn_mono hle2 h1LiveR, liveExprIn_mono hle2 h2LiveR⟩
    · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
      obtain ⟨ea', eb', ha', hb'⟩ := hS1 (ps1.es[j]'(by simp [psNew] at hj; omega))
        (List.getElem_mem _) hst
      exact ⟨ea', eb', liveExprIn_mono hle2 ha', liveExprIn_mono hle2 hb'⟩
  have hRNew : ∀ e ∈ psNew.es, e.state ≠ 0#64 →
      HeapReach H2 (rcSupp R_pin') e.a ∧ HeapReach H2 (rcSupp R_pin') e.b := fun e he hst => by
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [psNew, List.getElem_set_self]
      exact ⟨TwoZoneReach.root (by unfold rcSupp R_pin' rcUnit; simp; try omega),
             TwoZoneReach.root (by unfold rcSupp R_pin' rcUnit; simp; try omega)⟩
    · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
      obtain ⟨hra, hrb⟩ := hR1 (ps1.es[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst
      exact ⟨heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega)
          _ (heapReach_mono_le_sub hle2 _ hra),
        heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin']; omega)
          _ (heapReach_mono_le_sub hle2 _ hrb)⟩
  have hcs1_2 : SfMemSafeCachesWf H2 R_pin cs1 :=
    sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
      simp only [rcSupp, msLocRc, rcFull, hcs1_def, hMapRcSet] at hq ⊢; omega)) hle2.to_on hcs1
  have hcs1_2' : SfMemSafeCachesWf H2 R_pin' cs1 :=
    ci_caches_pin_mono (fun q => by dsimp only [R_pin']; omega) hcs1_2
  have hcsNew : SfMemSafeCachesWf H2 R_pin' csNew := by
    rw [hcsEq]
    refine ci_wf_setPset slot psNew hcs1_2' hWNew hZNew hSNew hRNew hSl1 fun p => ?_
    have h0 := hPsetRc1 p
    cases slot
    · dsimp only [sfSetPset, psNew, R_pin'] at h0 ⊢
      rw [hcs1_def] at h0 ⊢; dsimp only [sfSetPset] at h0 ⊢
      rw [sfPsetSlotRc_set_empty hdst hst0]; omega
    · dsimp only [sfSetPset, psNew, R_pin'] at h0 ⊢
      rw [hcs1_def] at h0 ⊢; dsimp only [sfSetPset] at h0 ⊢
      rw [sfPsetSlotRc_set_empty hdst hst0]; omega
  have hrcEq2 : (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
      rcAdd1 (rcAdd1 (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)
        p1) p2 := by
    funext q; simp only [msLocRc, csNew, hMapRcSet, R_pin', rcAdd1, rcUnit]
    by_cases h1 : q = p1 <;> by_cases h2 : q = p2 <;> simp only [h1, h2, ↓reduceIte] <;> omega
  have hrc2 : LkRcInv H2 (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) := by rw [hrcEq2]; exact lkRcInv_inc (lkRcInv_inc hrc p1) p2
  have hup2 : ∀ q, LkLiveObjAtH H_real q → LkLiveObjAtH H2 q := fun q hq =>
    lkLiveObjAtH_mono_on (S := fun _ => True) hle2.to_on trivial hq
  have hLive2 : ∀ p, rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H2 p := fun p hp => by
    rw [hrcEq2] at hp; by_cases h2 : p = p2
    · subst h2; exact hup2 _ (liveExprIn_liveObjAtH h2LiveR)
    · by_cases h1 : p = p1
      · subst h1; exact hup2 _ (liveExprIn_liveObjAtH h1LiveR)
      · exact hup2 p (hLive p (by
          simp only [rcSupp, msLocRc, rcAdd1, h1, h2, ↓reduceIte] at hp ⊢; omega))
  have hB2 : LkHeapMpzBoundWfOnReach H2
      (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q)) :=
    ci_mpzOnReach_mono_roots
      (ci_mpzOnReach_incAtN_pair hSub hwf hnd hpayWf hmpzLe
        (liveExprIn_liveObjAtH h1Live) (liveExprIn_liveObjAtH h2Live))
      fun q hq => by
        rw [hrcEq2] at hq
        by_cases h2 : q = p2
        · exact Or.inr (Or.inr h2)
        · by_cases h1 : q = p1
          · exact Or.inr (Or.inl h1)
          · left; simp only [rcSupp, rcAdd1, h1, h2, ↓reduceIte] at hq ⊢; omega
  let H2_sub := lkHeapReachPart H2
    (rcSupp (fun q => (msLocRc dyn csNew R_pin' ngPfx q + R_ext q) + rcFull cfg.R_env R q))
  have hSub2 := lkHeapReachPart_strictSub hB2
  have hst2 : MsStep cfg.R_env R H (lkHeapMaskTwoZone H2_sub) := by
    rw [hH]; exact msStep_mask (lkHeapStrictSub_msStep hSub hle2.to_on fun q hq => by
      rw [hrcEq2]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> split <;> omega)
  have hSub10 : LkHeapStrictSub H_sub H_real
      (rcSupp (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
    have hEq : (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
        fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q := by
      funext q; simp only [msLocRc, hcs1_def, hMapRcSet]
    rw [hEq]; exact hSub
  have hsem8_1_2 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H2_sub) cs1 :=
    ci_cachesValid_transfer_strict hSub10 hSub2 hwf2 hle2 hcs1
      (fun q hq => by unfold rcSupp msLocRc; dsimp only; omega)
      (fun q hq => by
        rw [hrcEq2]; unfold rcSupp rcAdd1 msLocRc; rw [hcs1_def, hMapRcSet] at hq
        dsimp only at hq ⊢; split <;> split <;> omega)
      hsem8_1
  have hsem8New : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
      (lkHeapMaskTwoZone H2_sub) csNew := by
    rw [hcsEq]
    refine v2Sem_cachesValid_setPset slot psNew hsem8_1_2 fun e he hst aE' bE' ha' hb' => ?_
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    by_cases hjd : j = dst
    · subst hjd; simp only [psNew, List.getElem_set_self] at ha' hb' ⊢
      have haEq : aE' = e1C := liveExprIn_func hwf2
        (liveExprIn_mono (lkHeapStrictSub_le hSub2) (liveExprIn_mask_iff.mp ha'))
        (liveExprIn_mono hle2 h1LiveR)
      have hbEq : bE' = e2C := liveExprIn_func hwf2
        (liveExprIn_mono (lkHeapStrictSub_le hSub2) (liveExprIn_mask_iff.mp hb'))
        (liveExprIn_mono hle2 h2LiveR)
      subst haEq; subst hbEq; exact hCValid
    · simp only [psNew, List.getElem_set_ne (Ne.symm hjd)] at hst ha' hb' ⊢
      exact v2Sem_psetEntryValid_of_cachesValid slot hsem8_1_2
        (by rw [hps1Eq]; exact List.getElem_mem _) hst ha' hb'
  have ⟨hsem5', hsem7', hsem9'⟩ := ci_chain_lps_transfer hSub hSub2 hle2
    (by unfold rcSupp msLocRc rcUnit; simp; omega)
    (by rw [hrcEq2]; unfold rcSupp rcAdd1 msLocRc rcUnit; simp; split <;> split <;> omega)
    (fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega)
    (fun q hq => by
      rw [hrcEq2]; unfold rcSupp at hq ⊢; unfold rcAdd1 rcFull; dsimp only
      split <;> split <;> omega)
    hlp hsem5 hsem7 hsem9
  have hPack4 := ci_zoneCore_pack_same w1 hdom20 hsame20
    (F := psNew.mem (slot.addr cfg.st) ⋆ TcTail)
    (by rw [hw1R, hw1L]; unfold SfPsetState.mem
        dsimp only [psNew, TcTail, Ftc] at hm4 ⊢; fperm hm4)
  rw [← hblNew] at hPack4
  have hmCs4 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hPack4; fperm hPack4)
  have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
  have hfpEnv : LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
    liveFootprint_reach hnd hLiveEnv0
  have hlp2 : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H2 dyn.lpP lps' ∧
      (dyn.lpP = 1#64 ∨ HeapReach H2 (rcSupp cfg.R_env) dyn.lpP)) := by
    rcases hlp with h0 | ⟨lps', hlps', h1 | hR⟩
    · exact Or.inl h0
    · exact Or.inr ⟨lps', liveLpsIn_mono hle2 hlps', Or.inl h1⟩
    · exact Or.inr ⟨lps', liveLpsIn_mono hle2 hlps', Or.inr (heapReach_of_heapLeOn
        ⟨hfpEnv.2, hfpEnv.1⟩ hle2.to_on (fun _ h => TwoZoneReach.root h) _ hR)⟩
  exact hQ 1#32 (lkHeapMaskTwoZone H2_sub) m4 hst2 fun hD4 =>
    ⟨H2_sub, mF, mExt, mEnv, H2, csNew, R_pin', R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
     rfl, hD4, hmF, hAF, hFr, extMono hle2.to_on hmExt,
     sfEnvCovPinned_mono_on hnd hLiveEnv0 hle2.to_on hmEnv, hRaw, hSub2, hdisjRE,
     hblNew.symm ▸ hdisjRC1, hblNew.symm ▸ hdisjEC1, hblNew.symm ▸ hdisjBA1,
     hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2,
     by simpa [msLocRc] using hrc2, by simpa [msLocRc] using hLive2, hcsNew, hfl, herr0,
     hup2 _ hd1, hup2 _ hd2, hup2 _ hd3, hlen,
     liveLctxChainMemSafe_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hch,
     hlp2, liveNameIn_mono hle2 hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs4 ⊢; fperm hmCs4,
     hsem1, hsem2, hsem3, hsem4, hsem5', hsem6, hsem7', hsem8New, hsem9'⟩

/-- Exact-RC + semantic `lk_expr_pset_insert` on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`):
supports rehash and canonical-pair insert while preserving `v2TcSemCachesValidB`! -/
theorem v2Sem_psetInsert_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k} {slot : SfPsetSlot} {a aE b bE m} {Q : Post [i32]}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (haLive : LiveExprIn H a aE) (hbLive : LiveExprIn H b bE)
    (hEntAB : ∀ {pfx ngIdx},
      (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) →
      v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt →
      v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt slot aE bE)
    (hEntBA : ∀ {pfx ngIdx},
      (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfx ngIdx id) →
      v2TcFVarStoreWf pfx0 pfx ng0 ngIdx fvSt →
      v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfx ng0 ngIdx fvSt slot bE aE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      (m'.inter ro.mem = ∅ →
        v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m') →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_pset_insert" [i64, i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, slot.addr cfg.st, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_extra (S := lkExprPsetInsertRcLeSpec) (by mem_extra_idx_ci 36)
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hH, _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  have haRaw : LiveExprIn H_sub a aE := liveExprIn_mask_iff.mp (hH ▸ haLive)
  have hbRaw : LiveExprIn H_sub b bE := liveExprIn_mask_iff.mp (hH ▸ hbLive)
  have haLiveR : LiveExprIn H_real a aE := liveExprIn_mono (lkHeapStrictSub_le hSub) haRaw
  have hbLiveR : LiveExprIn H_real b bE := liveExprIn_mono (lkHeapStrictSub_le hSub) hbRaw
  have hAB0 := hEntAB hsem1 hsem2
  have hBA0 := hEntBA hsem1 hsem2
  obtain ⟨hpsW, hpsZ, hpsS, hpsR, hpsSl⟩ := ci_getPset_wf slot hcsWf; let ps := sfGetPset cs slot
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.st ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆ Ftc)) m := by
    dsimp only [Ftc, extOf]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
      (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot hcsMem; dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu0, hd0, hmMH, hmR0⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; dsimp only [Ftail]; fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (ps.mem (slot.addr cfg.st) ⋆
      (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆ Ftail))) m)
  obtain ⟨mPs, mObj, hu1, hd1', hmPs, hmObj⟩ := sep_iff.mp hmR0
  have hmR : (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Eq mObj) mR := by
    unfold SfPsetState.mem at hmPs
    have h := sep_iff.mpr ⟨mPs, mObj, hu1, hd1', hmPs, rfl⟩; fperm h
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H_sub) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hOldDisj : ps.entries ≠ 0#64 →
      ps.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ps.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H_real q = some o → o.pay.mpzBuf? = some (ps.entries, lc) → False) ∧
      extOf cs.bufLive ps.entries = some ps.allocCap := fun hne => by
    have hbl := ci_bufLive_get_pset slot hcsWf hcsMem hne
    have hrb0 : rawBase ps.entries = none := by
      rcases hdisjRC ps.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hae0 : A_ext ps.entries = none := by
      rcases hdisjEC ps.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hblU : extOf cs.bufLive ps.entries = some ps.allocCap := by
      dsimp only [extOf]; unfold allocMapUnion; rw [hrb0, hae0, hbl]
    have hreg : (region ps.entries ps.allocCap ⋆ w0.mem ⋆
        (lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ps.entries ps.allocCap)
        (fun _ hx => psetBufFoot_to_region hpsW hne hx)
        (by unfold SfPsetState.mem at hmW0; fperm hmW0 :
          (lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆
            (w0.mem ⋆ lkExprPsetHdrMem (slot.addr cfg.st) ps.entries ps.cap ps.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hpsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (lkExprSubHeap H_sub) p e then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only; omega)
      p hp
  have hMapRcSet : ∀ psB, sfTcCachesMapRc (sfSetPset cs slot psB) = sfTcCachesMapRc cs :=
    fun _ => by cases slot <;> rfl
  refine ⟨cfg.M, lkExprSubHeap H_sub, H_real, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mObj, mR, hwf0, hpsW.2.1,
    fun h => let x := hpsW.2.2.2 h; let d := hOldDisj h
      ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ d.2.2.2,
       fun _ => ⟨by cases hH0 : H_real ps.entries with
                   | none => rfl | some o => exact absurd ((w0.domH _).mp ⟨o, hH0⟩) d.1,
                 fun q o hq lc hmp => d.2.2.1 q o lc hq hmp⟩⟩,
    sep_iff.mpr ⟨mMH, mR, hu0, hd0, hmMH, rfl⟩, hmR, hmObj,
    lkExprSubHeap_liveExpr haRaw, lkExprSubHeap_liveExpr hbRaw,
    fun _ _ e hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS e hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR e hmE hsE
      have ha' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e0, LiveExprIn (lkExprSubHeap H_sub) e.a e0 := ⟨ea', ha'⟩
      have h2 : ∃ e0, LiveExprIn (lkExprSubHeap H_sub) e.b e0 := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩,
    fun r regs' m' _ _ hm' => ?_,
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt => ?_⟩
  · have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    let w' : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 :=
      { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
        (ps.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    rw [hsetEq] at hmCs
    exact hQ r H m' (msStep_refl _ _ _) fun hD' =>
      ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
       hH, hD', hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
       hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs ⊢; fperm hmCs,
       hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  · rcases hSt with
      ⟨⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩, hRehRc⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    let cs1 := sfSetPset cs slot ps1
    have hcap1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
    have hm1Full := sep_mono (fun _ hx => by subst hx; exact hmObj)
      (by fperm hm1 : (Eq mObj ⋆ _) m1)
    have hsubAndW : ps.len.toNat < cap1.toNat ∧
        (∀ p, rawBase p = none ∨ cs1.bufLive p = none) ∧
        (∀ p, A_ext p = none ∨ cs1.bufLive p = none) ∧
        (∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs1.bufLive) p = none ∨ A p = none) ∧
        SfPsetState01 es1 ∧ SfPsetSlabWf ps1 ∧
        (∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc ps.es q) ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        ∃ (w1 : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs1.bufLive) 0),
          w1.regs = regs1 ∧ w1.live = live1 ∧
          (MultiHeapInv cfg.rt regs1 live1 ⋆ lkRtMetaMem cfg.rt w1.rm ⋆
           lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H_real w1.addrs ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
           ps1.mem (slot.addr cfg.st) ⋆ TcTail) m1 := by
      by_cases hrg : ps.cap = 0#64 ∨ ps.cap.ult ((ps.len + 1#64) * 2#64) = true
      · obtain ⟨hnone1, hlenLt1, hst1, hliveEq⟩ := hReh hrg
        obtain ⟨hpow1, hac1, hrc1⟩ := hRehRc hrg
        have hrcEq1 : ∀ q, sfPsetSlotRc es1 q = sfPsetSlotRc ps.es q := fun q => by
          rw [hrc1 q]; by_cases h0 : ps.entries = 0#64
          · rw [ite_eq_left h0, hpsW.2.2.1 h0]; rfl
          · rw [ite_eq_right h0]
        have hsub1 : ∀ e ∈ es1, e.state ≠ 0#64 →
            ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b := fun e he hst => by
          have hs1 : e.state = 1#64 := (hst1 e he).elim (fun h0 => absurd h0 hst) id
          obtain ⟨_, e0, he0, hs0, ha0, hb0, _, _⟩ := (hmem1 e.a e.b e.ha e.hb).mp
            ⟨e, he, hs1, rfl, rfl, rfl, rfl⟩
          exact ⟨e0, he0, by rw [hs0]; decide, ha0, hb0⟩
        have hNotInU : extOf cs.bufLive entries1 = none := by
          cases h : extOf cs.bufLive entries1 with
          | none => rfl | some c => rw [w0.extra entries1 c h] at hnone1; cases hnone1
        have hNotInCs : cs.bufLive entries1 = none := by
          dsimp only [extOf] at hNotInU
          rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotInU
          exact hNotInU.1.2.2
        have hbl1 := ci_bufLive_swap_pset slot ps1 hcsWf hcsMem he1 hNotInCs
        obtain ⟨hdisjRC1, hdisjEC1, hdisjBA1, hblU1⟩ := ci_allocMapUnion_swap_cs hdisjRC hdisjEC
          hdisjBA hNotInU (fun h => ci_bufLive_get_pset slot hcsWf hcsMem h) hbl1
        have hlive1Eq : live1 =
            (if ps.entries = 0#64 then w0.live.insert entries1 allocCap1
             else (w0.live.insert entries1 allocCap1).erase ps.entries) := by rw [hliveEq]
        let w1Raw := lkZoneCore_swap_ext w0 regs1 ps.entries entries1 ps.allocCap allocCap1 hnone1
          hOldDisj (F' := ps1.mem (slot.addr cfg.st) ⋆ TcTail)
          (by rw [← hlive1Eq]; dsimp only [Ftail] at hm1Full ⊢
              unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full)
        let w1 := ci_cast_ext hblU1.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := ci_cast_ext_fields hblU1.symm w1Raw
        refine ⟨hlenLt1, hdisjRC1, hdisjEC1, hdisjBA1, hst1, (fun _ => ⟨hpow1, hac1⟩), hrcEq1,
          hsub1, w1, hR1, hL1.trans hlive1Eq.symm, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
      · have hc0 : ps.cap ≠ 0#64 := fun h => hrg (Or.inl h)
        have hgf : ps.cap.ult ((ps.len + 1#64) * 2#64) = false :=
          Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)
        obtain ⟨hlEq, heEq, hcEq, hesEq⟩ := hnoReh hc0 hgf
        subst hlEq; subst heEq; subst hcEq; subst hesEq
        have hlenLt1 : ps.len.toNat < ps.cap.toNat := by
          have hle := hpsW.1; have hlt := (hpsW.2.2.2 he1).2.1
          dsimp only [ps] at hle hlt ⊢
          unfold BitVec.ult at hgf; simp only [decide_eq_false_iff_not, Nat.not_lt] at hgf
          dsimp only [ps] at hgf
          have ha1 : ((sfGetPset cs slot).len + 1#64).toNat = (sfGetPset cs slot).len.toNat + 1 :=
            by rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have h1' : (((sfGetPset cs slot).len + 1#64) * 2#64).toNat =
              ((sfGetPset cs slot).len.toNat + 1) * 2 := by
            rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          omega
        have hAllocEq : allocCap1 = ps.allocCap :=
          Option.some.inj (hlive1.symm.trans (w0.extra _ _ (hOldDisj he1).2.2.2))
        have hblEq : cs1.bufLive = cs.bufLive := sfTcCaches_bufLive_same_pset rfl hAllocEq
        have hblUEq : extOf cs1.bufLive = extOf cs.bufLive := by rw [hblEq]
        let w1Raw : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive)
            0 := { w0 with regs := regs1 }
        let w1 := ci_cast_ext hblUEq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := ci_cast_ext_fields hblUEq.symm w1Raw
        refine ⟨hlenLt1, hblEq.symm ▸ hdisjRC, hblEq.symm ▸ hdisjEC, hblEq.symm ▸ hdisjBA,
          hpsZ, (fun h => by dsimp only [ps1]; rw [hAllocEq]; exact hpsSl h), (fun _ => rfl),
          (fun e he hs => ⟨e, he, hs, rfl, rfl⟩), w1, hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
    obtain ⟨hlenLt1, hdisjRC1, hdisjEC1, hdisjBA1, hst1, hSl1, hrcEq1, hsub1, w1, hw1R, hw1L,
      hm1W⟩ := hsubAndW
    have hc1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h => hc1 (BitVec.eq_of_toNat_eq h)
    have hW1 : ps1.Wf :=
      ⟨Nat.le_of_lt hlenLt1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
       fun h => absurd h he1, fun _ =>
        ⟨hes1, hcapLt1, by
          rw [hcnt1]; by_cases h0 : ps.entries = 0#64
          · rw [ite_eq_left h0]; exact Nat.zero_le _
          · rw [ite_eq_right h0]; exact (hpsW.2.2.2 h0).2.2.1, hle1, hfit1,
          by dsimp only [ps1]; omega⟩⟩
    have hS1 : SfPsetSemOk (SfMemSafePairOk H_real) es1 := fun e he hs => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs
      rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
    have hR1 : ∀ e ∈ es1, e.state ≠ 0#64 →
        HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b := fun e he hs =>
      by obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs; rw [← ha0, ← hb0]; exact hpsR e0 he0 hs0
    have hPsetRc1 : ∀ p, sfPsetSlotRc cs1.pDefEq.es p + sfPsetSlotRc cs1.pFail.es p ≤ R_pin p := by
      intro p
      have h0 := hcsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p
      cases slot <;> dsimp only [cs1, sfSetPset, ps1] <;> (try rw [hrcEq1 p]) <;> exact h0
    have hcs1 : SfMemSafeCachesWf H_real R_pin cs1 :=
      ci_wf_setPset slot ps1 hcsWf hW1 hst1 hS1 hR1 hSl1 hPsetRc1
    have hsem8_1 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
        (lkHeapMaskTwoZone H_sub) cs1 :=
      v2Sem_cachesValid_setPset slot ps1 hsem8 fun e he hs aE' bE' ha' hb' => by
        obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hs
        exact v2Sem_psetEntryValid_of_cachesValid slot hsem8 he0 hs0 (ha0 ▸ ha') (hb0 ▸ hb')
    have hwfObj0 : ∀ q o, H_real q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o ho => let w := w1.objWf q o (Or.inl ho); ⟨w.1, w.2.1, w.2.2.2.1⟩
    have hPack0 := ci_zoneCore_pack_same w1 (fun _ => Iff.rfl)
      (fun q o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl, (hwfObj0 q o ho).2.2⟩)
      (F := ps1.mem (slot.addr cfg.st) ⋆ TcTail) (by rw [hw1R, hw1L]; fperm hm1W)
    refine ⟨?_, ?_⟩
    · have hmCs1 := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hPack0 ⊢; fperm hPack0)
      have hSub10 : LkHeapStrictSub H_sub H_real
          (rcSupp (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
        have hEq : (fun q => (msLocRc dyn cs1 R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) =
            fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q := by
          funext q; simp only [msLocRc, cs1, hMapRcSet]
        rw [hEq]; exact hSub
      exact hQ 2#32 H m1 (msStep_refl _ _ _) fun hD1 =>
        ⟨H_sub, mF, mExt, mEnv, H_real, cs1, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hH, hD1, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub10, hdisjRE, hdisjRC1, hdisjEC1, hdisjBA1,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, by unfold msLocRc; rw [hMapRcSet]; exact hrc,
         by unfold msLocRc; rw [hMapRcSet]; exact hLive, hcs1, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1,
         hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8_1, hsem9⟩
    · let pC := lkExprPsetCanonPair a b (lkDataHash aE.data) (lkDataHash bE.data)
      have hpC : ∃ e1 e2, LiveExprIn H_sub pC.1 e1 ∧ LiveExprIn H_sub pC.2.1 e2 ∧
          v2Sem_psetEntryValid bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt
            slot e1 e2 := by
        dsimp only [pC, lkExprPsetCanonPair]; split
        · exact ⟨aE, bE, haRaw, hbRaw, hAB0⟩
        · exact ⟨bE, aE, hbRaw, haRaw, hBA0⟩
      obtain ⟨e1C, e2C, h1Live, h2Live, hCValid⟩ := hpC
      intro dst hdst hst0
      have hCom := ci_psetInsert_commit (extInv := extInv) (ps1 := ps1) (p1 := pC.1)
        (p2 := pC.2.1) (h1v := pC.2.2.1) (h2v := pC.2.2.2) (fun hle h => extMono hle h)
        hH rfl rfl rfl hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hdisjRC1 hdisjEC1 hdisjBA1
        hwf hnd hmd hmpz hmpzLe hcsSz hrc hLive hpayWf hfl herr0 hd1 hd2 hd3 hlen hch hlp hng
        hngIdx hsem1 hsem2 hsem3 hsem4 hsem5 hsem6 hsem7 hcs1 hsem8_1 hsem9 he1 hlenLt1 hPsetRc1
        w1 hw1R hw1L (by dsimp only [TcTail, Ftc] at hm1W; fperm hm1W)
        h1Live h2Live hCValid hdst hst0 hQ
      exact hCom

end

#assert_std3 v2Sem_mapEntryValid_heap_fwd
#assert_std3 v2Sem_mapInsert_ok
#assert_std3 v2Sem_psetInsert_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2CacheIns
