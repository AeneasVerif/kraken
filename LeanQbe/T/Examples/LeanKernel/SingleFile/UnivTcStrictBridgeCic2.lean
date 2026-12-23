/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Bridge: Self-Closed `SfStrictTcInvHAt` Discharges
(`SingleFile/UnivTcStrictBridgeCic2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) **self-closed**
(`SfStrictTcInvHAt → SfStrictTcInvHAt`, preserving BOTH `lkNameGenMem (st+24) ngPfx ngIdx` AND
`Fr.headPin`, ZERO downgrade to `SfUnifiedTcInvAt`!) direct **`0`-`Γrem`** discharges on
`sfFullCompiledTcEnv Ψ`:

1. **`sfStrict_psetInsert_ok`** (Boundary 8/16: `lk_expr_pset_insert`),
2. **`sfStrict_mapInsert_spec` & `sfStrict_mapInsert_ok`** (Boundary 7/16: `lk_expr_map_insert`),
3. **`sfStrict_mapFind_spec`** (generic cache lookup on all `5` slots, used by `unfoldDef` in
   `UnivTcStrictBridgeCic3.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack LkZoneCoreData lkZoneCore_disjoint_of_region)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2 (lkExprPsetCanonPair)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag lkCps)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkHeapTcWf_incAtN lkObjCsSzWf_incAtN lkLiveObjAt_ne_of_fresh
   lkHeapTcWf_of_fresh_insert)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfCacheSlot SfPsetSlot SfMapState SfPsetState SfMapSemOk SfPsetSemOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
  (sfGetMap sfSetMap sfRestMapMem sfTcCaches_map_focus sfTcCaches_map_unfocus
   sfGetPset sfSetPset sfRestPsetMem sfTcCaches_pset_focus sfTcCaches_pset_unfocus
   lkExpr_eqv_symm mapBufFoot_to_region psetBufFoot_to_region mapCountUsed_set_empty
   mapCountUsed_set_used psetCountUsed_set_empty sfTcCaches_bufLive_same_map
   sfTcCaches_bufLive_same_pset lkZoneCore_swap_ext heapIncAt_of_incAtN)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_inc_step lkDecExtCoreSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
  (LkMapHeapRcWf lkExprMapInsertRcLiveSpec lkExprMapInsertAfterRcLiveSpec
   lkExprMapRehashRcSpec lkExprMapFindRcLiveSpec lkExprPsetInsertRcLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rcSupp_sub_add1 heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcInv_inc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeCic2 leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

/-! ## 0. Shared `SfStrictTcInvHAt`-Preserving Cache & Repack Helpers -/

private def lkZoneCore_cast_ext_c2 {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 e2 0 := h ▸ w

private theorem lkZoneCore_cast_ext_fields_c2 {rt : BitVec 64} {H : LkHeapMap} {e1 e2 : AllocMap}
    (h : e1 = e2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 e1 0) :
    (lkZoneCore_cast_ext_c2 h w).regs = w.regs ∧ (lkZoneCore_cast_ext_c2 h w).live = w.live ∧
    (lkZoneCore_cast_ext_c2 h w).rm = w.rm ∧ (lkZoneCore_cast_ext_c2 h w).addrs = w.addrs ∧
    (lkZoneCore_cast_ext_c2 h w).dsRest = w.dsRest ∧
    (lkZoneCore_cast_ext_c2 h w).dsCapBytes = w.dsCapBytes := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem headPin_of_headEq_c2 {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame}
    {dyn : SfTcDyn} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hM1 : ∃ R2, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R2) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' := by
  intro h hh
  obtain ⟨R0, hR0⟩ := hp h hh
  obtain ⟨R1, hR1⟩ := hM0
  have hEq : h = dyn.head := Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
  rw [hEq]; exact hM1

private theorem sfc2_repack_mono_cs {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R Fr Δ lps k m m'}
    {dyn : SfTcDyn} {cs' : SfTcCaches} {R_pin' : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hdisjA : ∀ p, cs'.bufLive p = none ∨ Fr.tcFr.allocs p = none)
    (hle : H ⊆_heap H') (hndH : LkHeapNoDanglingH H)
    (hSt' : LkAlgRcState cfg.base.M H'
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs' q + R_pin' q + rcUnit ngPfx q) +
        rcFull cfg.R_env R q))
    (hRpinEnv : ∀ p, rcSupp (fun q => R_pin' q + cfg.R_env q) p → LkLiveObjAtH H p)
    (hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin' cs')
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
        dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs'.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m') :
    SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' := by
  have hfpPinEnv : UnivTcWhnfDeepWpBase.LiveFootprint H
      (HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q))) :=
    let h := liveFootprint_reach hndH hRpinEnv; ⟨h.2, h.1⟩
  have hch' := liveVLCtxChainWfCastB_mono_on hle.to_on (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hng' := liveNameIn_mono hle hng
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPinEnv hle.to_on
        (fun _ hp0 => TwoZoneReach.root hp0) dyn.lpP hhr
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hRpinEnv q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hle.to_on hx)
    (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
  refine ⟨⟨hFr, dyn, cs', R_pin', ngPfx, ngIdx, pfxNm, hdisjA, hSt', hcs', hfl, hcompat, hndV,
    hch', hlp', hrlp', hng', by fperm hmEnv⟩,
    headPin_of_headEq_c2 hp hM0 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv
                                    exact ⟨_, by fperm hmEnv⟩)⟩

private theorem sfc2_heapState_incAtN {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : UnivTcWhnfDeepWpBase.LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o) :
    H ⊆_heap H.incAtN x 1 ∧ LkHeapWf (H.incAtN x 1) ∧ LkHeapNoDanglingH (H.incAtN x 1) ∧
    LkHeapTcWf M (H.incAtN x 1) ∧ UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN x 1) ∧
    LkHeapMpzBoundWf (H.incAtN x 1) ∧ (∀ p o, (H.incAtN x 1) p = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_incAtN H x 1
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
    fun p o hp c hc => let ⟨o0, h0, hpay⟩ := hpayOf p o hp
      lkLiveObjAtH_mono_on hle trivial (hnd p o0 h0 c (hpay ▸ hc)),
    lkHeapTcWf_incAtN htc x 1,
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpz p o0 a s d ls c h0 (hpeq ▸ hpay),
    fun p o a s d ls c hp hpay =>
      let ⟨o0, h0, hpeq⟩ := hpayOf p o hp; hmpzB p o0 a s d ls c h0 (hpeq ▸ hpay),
    lkObjCsSzWf_incAtN hcs0 x 1⟩

private theorem sfc2_slot_entryOk_exprs {InBound bud env oc lkenv lps vVal fvSt H k val}
    (slot : SfCacheSlot)
    (h : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot k val) :
    (∃ kE, LiveExprIn H k kE) ∧ (∃ vE, LiveExprIn H val vE) := by
  cases slot <;> (rcases h with ⟨kE, vE, hk, hv, _⟩; exact ⟨⟨kE, hk⟩, ⟨vE, hv⟩⟩)

private theorem sfc2_slot_entryOk_mono {InBound bud env oc lkenv lps vVal fvSt H H' k val}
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

private theorem sfc2_psetSlot_entryOk_mono {InBound bud env oc lkenv lps vVal fvSt H H' a b}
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

private theorem sfc2_psetSlot_entryOk_symm {InBound bud env oc lkenv lps vVal fvSt H a b}
    (slot : SfPsetSlot)
    (h : SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot a b) :
    SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot b a := by
  cases slot with
  | defEq =>
    rcases h with ⟨aE, bE, ha, hb, hp⟩
    exact ⟨bE, aE, hb, ha, fun Δ x y A hc hcx hcy htr hxT =>
      hp Δ x y A hc hcy hcx
        (htr.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)) hxT⟩
  | fail => exact ⟨h.2, h.1⟩

private theorem sfc2_getMap_wf {InBound bud env oc lkenv lps vVal fvSt H R_pin} {cs : SfTcCaches}
    (slot : SfCacheSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    (sfGetMap cs slot).Wf ∧ SfMapState01 (sfGetMap cs slot).es ∧
    SfMapSemOk (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
      (sfGetMap cs slot).es := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5, _⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›⟩

private theorem sfc2_getPset_wf {InBound bud env oc lkenv lps vVal fvSt H R_pin} {cs : SfTcCaches}
    (slot : SfPsetSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs) :
    (sfGetPset cs slot).Wf ∧ SfPsetState01 (sfGetPset cs slot).es ∧
    SfPsetSemOk (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
      (sfGetPset cs slot).es ∧
    (∀ e ∈ (sfGetPset cs slot).es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) := by
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w6, z6, s6, r6, w7, z7, s7, r7⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem sfc2_wf_setMap {InBound bud env oc lkenv lps vVal fvSt H R_pin} {cs : SfTcCaches}
    (slot : SfCacheSlot) (ms : SfMapState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hw : ms.Wf) (hz : SfMapState01 ms.es)
    (hs : SfMapSemOk (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
      ms.es) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin (sfSetMap cs slot ms) := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7⟩
  cases slot <;>
    exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
           w6, z6, s6, r6, w7, z7, s7, r7⟩

private theorem sfc2_wf_setPset {InBound bud env oc lkenv lps vVal fvSt H R_pin} {cs : SfTcCaches}
    (slot : SfPsetSlot) (ps : SfPsetState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hw : ps.Wf) (hz : SfPsetState01 ps.es)
    (hs : SfPsetSemOk (SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps vVal fvSt H slot)
      ps.es)
    (hr : ∀ e ∈ ps.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b) :
    SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin (sfSetPset cs slot ps) := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7⟩
  cases slot <;>
    exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
           ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

private theorem sfc2_bufs_disj_pairs {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) :
    let e1 := cs.mInfer.entries; let e2 := cs.mInferOnly.entries; let e3 := cs.mWhnf.entries
    let e4 := cs.mWhnfCore.entries; let e5 := cs.mUnfold.entries
    let e6 := cs.pDefEq.entries; let e7 := cs.pFail.entries
    (e1 ≠ 0#64 → e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e1 ≠ e5 ∧ e1 ≠ e6 ∧ e1 ≠ e7) ∧
    (e2 ≠ 0#64 → e2 ≠ e1 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ e5 ∧ e2 ≠ e6 ∧ e2 ≠ e7) ∧
    (e3 ≠ 0#64 → e3 ≠ e1 ∧ e3 ≠ e2 ∧ e3 ≠ e4 ∧ e3 ≠ e5 ∧ e3 ≠ e6 ∧ e3 ≠ e7) ∧
    (e4 ≠ 0#64 → e4 ≠ e1 ∧ e4 ≠ e2 ∧ e4 ≠ e3 ∧ e4 ≠ e5 ∧ e4 ≠ e6 ∧ e4 ≠ e7) ∧
    (e5 ≠ 0#64 → e5 ≠ e1 ∧ e5 ≠ e2 ∧ e5 ≠ e3 ∧ e5 ≠ e4 ∧ e5 ≠ e6 ∧ e5 ≠ e7) ∧
    (e6 ≠ 0#64 → e6 ≠ e1 ∧ e6 ≠ e2 ∧ e6 ≠ e3 ∧ e6 ≠ e4 ∧ e6 ≠ e5 ∧ e6 ≠ e7) ∧
    (e7 ≠ 0#64 → e7 ≠ e1 ∧ e7 ≠ e2 ∧ e7 ≠ e3 ∧ e7 ≠ e4 ∧ e7 ≠ e5 ∧ e7 ≠ e6) := by
  rcases hcs with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, _, w7, _, _, _⟩
  have sepNe : ∀ {P1 P2 F : Mem 64 → Prop} {a b : BitVec 64},
      (∀ m1, P1 m1 → a ∈ m1) → (∀ m2, P2 m2 → b ∈ m2) → (P1 ⋆ P2 ⋆ F) m → a ≠ b :=
    fun {P1 P2 F} {a b} h1 h2 hsep heq => by
      subst heq
      obtain ⟨m1, m23, _, hd1, hm1, hm23⟩ := sep_iff.mp (by fperm hsep : (P1 ⋆ (P2 ⋆ F)) m)
      obtain ⟨m2, m3, hu23, _, hm2, _⟩ := sep_iff.mp hm23
      have ha1 := h1 m1 hm1
      have ha23 : a ∈ m23 := by
        rw [← hu23, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl (h2 m2 hm2)
      have hInt : a ∈ m1.inter m23 := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha1, ha23⟩
      rw [hd1] at hInt; exact Std.ExtHashMap.not_mem_empty hInt
  have mapMem : ∀ {ms : SfMapState}, ms.Wf → ms.entries ≠ 0#64 →
      ∀ m0, lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap m0 → ms.entries ∈ m0 :=
    fun hw hne _ hx =>
      mem_dom_of_region_pos (hw.2.2.2 hne).2.2.2.2.2 (mapBufFoot_to_region hw hne hx)
  have psetMem : ∀ {ps : SfPsetState}, ps.Wf → ps.entries ≠ 0#64 →
      ∀ m0, lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap m0 → ps.entries ∈ m0 :=
    fun hw hne _ hx =>
      mem_dom_of_region_pos (hw.2.2.2 hne).2.2.2.2.2 (psetBufFoot_to_region hw hne hx)
  unfold SfTcCaches.mem SfMapState.mem SfPsetState.mem at hm
  let b1 := lkExprMapBufFoot cs.mInfer.entries cs.mInfer.cap cs.mInfer.es cs.mInfer.allocCap
  let b2 := lkExprMapBufFoot cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.es
    cs.mInferOnly.allocCap
  let b3 := lkExprMapBufFoot cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.es cs.mWhnf.allocCap
  let b4 := lkExprMapBufFoot cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.es
    cs.mWhnfCore.allocCap
  let b5 := lkExprMapBufFoot cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.es cs.mUnfold.allocCap
  let b6 := lkExprPsetBufFoot cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.es cs.pDefEq.allocCap
  let b7 := lkExprPsetBufFoot cs.pFail.entries cs.pFail.cap cs.pFail.es cs.pFail.allocCap
  obtain ⟨Rh, hb⟩ : ∃ Rh, (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh) m :=
    ⟨_, by dsimp only [b1, b2, b3, b4, b5, b6, b7]; fperm hm⟩
  have mm : ∀ {m1 m2 : SfMapState}, m1.Wf → m2.Wf →
      (∃ F, (lkExprMapBufFoot m1.entries m1.cap m1.es m1.allocCap ⋆
        lkExprMapBufFoot m2.entries m2.cap m2.es m2.allocCap ⋆ F) m) →
      m1.entries ≠ 0#64 → m1.entries ≠ m2.entries := fun {m1 m2} hw1 hw2 ⟨_, hsep⟩ h1 => by
    by_cases h2 : m2.entries = 0#64
    · rw [h2]; exact h1
    · exact sepNe (mapMem hw1 h1) (mapMem hw2 h2) hsep
  have mp : ∀ {m1 : SfMapState} {p2 : SfPsetState}, m1.Wf → p2.Wf →
      (∃ F, (lkExprMapBufFoot m1.entries m1.cap m1.es m1.allocCap ⋆
        lkExprPsetBufFoot p2.entries p2.cap p2.es p2.allocCap ⋆ F) m) →
      m1.entries ≠ 0#64 → m1.entries ≠ p2.entries := fun {m1 p2} hw1 hw2 ⟨_, hsep⟩ h1 => by
    by_cases h2 : p2.entries = 0#64
    · rw [h2]; exact h1
    · exact sepNe (mapMem hw1 h1) (psetMem hw2 h2) hsep
  have pp : ∀ {p1 p2 : SfPsetState}, p1.Wf → p2.Wf →
      (∃ F, (lkExprPsetBufFoot p1.entries p1.cap p1.es p1.allocCap ⋆
        lkExprPsetBufFoot p2.entries p2.cap p2.es p2.allocCap ⋆ F) m) →
      p1.entries ≠ 0#64 → p1.entries ≠ p2.entries := fun {p1 p2} hw1 hw2 ⟨_, hsep⟩ h1 => by
    by_cases h2 : p2.entries = 0#64
    · rw [h2]; exact h1
    · exact sepNe (psetMem hw1 h1) (psetMem hw2 h2) hsep
  have d12 := mm w1 w2 ⟨_, by fperm hb⟩; have d13 := mm w1 w3 ⟨_, by fperm hb⟩
  have d14 := mm w1 w4 ⟨_, by fperm hb⟩; have d15 := mm w1 w5 ⟨_, by fperm hb⟩
  have d16 := mp w1 w6 ⟨_, by fperm hb⟩; have d17 := mp w1 w7 ⟨_, by fperm hb⟩
  have d23 := mm w2 w3 ⟨_, by fperm hb⟩; have d24 := mm w2 w4 ⟨_, by fperm hb⟩
  have d25 := mm w2 w5 ⟨_, by fperm hb⟩; have d26 := mp w2 w6 ⟨_, by fperm hb⟩
  have d27 := mp w2 w7 ⟨_, by fperm hb⟩; have d34 := mm w3 w4 ⟨_, by fperm hb⟩
  have d35 := mm w3 w5 ⟨_, by fperm hb⟩; have d36 := mp w3 w6 ⟨_, by fperm hb⟩
  have d37 := mp w3 w7 ⟨_, by fperm hb⟩; have d45 := mm w4 w5 ⟨_, by fperm hb⟩
  have d46 := mp w4 w6 ⟨_, by fperm hb⟩; have d47 := mp w4 w7 ⟨_, by fperm hb⟩
  have d56 := mp w5 w6 ⟨_, by fperm hb⟩; have d57 := mp w5 w7 ⟨_, by fperm hb⟩
  have d67 := pp w6 w7 ⟨_, by fperm hb⟩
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

private theorem sfc2_bufLive_get_map {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hne : (sfGetMap cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetMap cs slot).entries = some (sfGetMap cs slot).allocCap := by
  have hd := sfc2_bufs_disj_pairs hcs hm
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

private theorem sfc2_bufLive_get_pset {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfPsetSlot)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hne : (sfGetPset cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetPset cs slot).entries = some (sfGetPset cs slot).allocCap := by
  have hd := sfc2_bufs_disj_pairs hcs hm
  have hstep : ∀ {ext : AllocMap} {p q : BitVec 64} {c : Nat},
      (p ≠ 0#64 → q ≠ p) → (if p = 0#64 then ext else AllocMap.insert ext p c) q = ext q := by
    intro ext p q c hne'; by_cases hp : p = 0#64
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp]; simp [AllocMap.insert, hne' hp]
  cases slot <;> dsimp only [sfGetPset, SfTcCaches.bufLive] at hne ⊢
  · obtain ⟨_, _, _, _, _, h67⟩ := hd.2.2.2.2.2.1 hne
    rw [hstep (fun _ => h67), ite_eq_right hne]; simp [AllocMap.insert]
  · rw [ite_eq_right hne]; simp [AllocMap.insert]

private def sfc2BufLiveList : List (BitVec 64 × Nat) → AllocMap
  | [] => AllocMap.empty
  | (b, c) :: tl =>
    if b = 0#64 then sfc2BufLiveList tl else AllocMap.insert (sfc2BufLiveList tl) b c

private theorem sfc2BufLiveList_none :
    ∀ {xs : List (BitVec 64 × Nat)} {q : BitVec 64},
      (∀ x ∈ xs, x.1 ≠ q) → sfc2BufLiveList xs q = none
  | [], _, _ => rfl
  | (b, c) :: tl, q, hall => by
    unfold sfc2BufLiveList; by_cases hb : b = 0#64
    · rw [ite_eq_left hb]; exact sfc2BufLiveList_none fun x hx => hall x (List.mem_cons_of_mem _ hx)
    · rw [ite_eq_right hb, AllocMap.insert_ne _ (Ne.symm (hall (b, c) List.mem_cons_self))]
      exact sfc2BufLiveList_none fun x hx => hall x (List.mem_cons_of_mem _ hx)

private theorem sfc2BufLiveList_not_mem :
    ∀ {xs : List (BitVec 64 × Nat)} {q : BitVec 64},
      q ≠ 0#64 → sfc2BufLiveList xs q = none → ∀ x ∈ xs, x.1 ≠ q
  | [], _, _, _, _, h => nomatch h
  | (b, c) :: tl, q, hq0, hn, x, hx => by
    unfold sfc2BufLiveList at hn; by_cases hb : b = 0#64
    · rw [ite_eq_left hb] at hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact fun h => hq0 (h.symm.trans hb)
      · exact sfc2BufLiveList_not_mem hq0 hn x hx'
    · rw [ite_eq_right hb] at hn
      have hqb : q ≠ b := fun h => by subst h; simp [AllocMap.insert] at hn
      rw [AllocMap.insert_ne _ hqb] at hn
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Ne.symm hqb
      · exact sfc2BufLiveList_not_mem hq0 hn x hx'

private theorem sfc2BufLiveList_swap {pre post : List (BitVec 64 × Nat)}
    {oldB newB : BitVec 64} {oldC newC : Nat} (hneNew : newB ≠ 0#64)
    (hNewNone : sfc2BufLiveList (pre ++ (oldB, oldC) :: post) newB = none)
    (hOldDisj : oldB ≠ 0#64 → (∀ x ∈ pre, x.1 ≠ oldB) ∧ (∀ x ∈ post, x.1 ≠ oldB)) :
    sfc2BufLiveList (pre ++ (newB, newC) :: post) =
      if oldB = 0#64 then AllocMap.insert (sfc2BufLiveList (pre ++ (oldB, oldC) :: post)) newB newC
      else (AllocMap.insert (sfc2BufLiveList (pre ++ (oldB, oldC) :: post)) newB newC).erase
        oldB := by
  have hNotNew := sfc2BufLiveList_not_mem hneNew hNewNone
  have hOldNeNew : oldB ≠ newB := hNotNew (oldB, oldC) (by simp)
  induction pre with
  | nil =>
    funext q; simp only [List.nil_append, sfc2BufLiveList, ite_eq_right hneNew]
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
          exact sfc2BufLiveList_none (hOldDisj ho).2
        · rw [AllocMap.erase_ne _ hqo, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqo]
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩
    have hNewTl : sfc2BufLiveList (tl ++ (oldB, oldC) :: post) newB = none :=
      sfc2BufLiveList_none fun x hx => hNotNew x (List.mem_cons_of_mem _ hx)
    have hih := ih hNewTl (fun ho => ⟨fun x hx => (hOldDisj ho).1 x (List.mem_cons_of_mem _ hx),
      (hOldDisj ho).2⟩) (fun x hx => hNotNew x (List.mem_cons_of_mem _ hx))
    have hbn : b ≠ newB := hNotNew (b, c) List.mem_cons_self
    funext q; simp only [List.cons_append, sfc2BufLiveList]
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

private theorem sfc2_bufLive_swap_map {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfCacheSlot) (ms' : SfMapState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hneNew : ms'.entries ≠ 0#64)
    (hNewNotIn : cs.bufLive ms'.entries = none) :
    (sfSetMap cs slot ms').bufLive =
      if (sfGetMap cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ms'.entries ms'.allocCap
      else (AllocMap.insert cs.bufLive ms'.entries ms'.allocCap).erase
        (sfGetMap cs slot).entries := by
  have hd := sfc2_bufs_disj_pairs hcs hm
  cases slot
  · exact sfc2BufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
               (cs.mWhnf.entries, cs.mWhnf.allocCap),
               (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         fun _ h => nomatch h⟩
  · exact sfc2BufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
               (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact a.symm⟩
  · exact sfc2BufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap),
               (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap)])
      (post := [(cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact sfc2BufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
               (cs.mUnfold.entries, cs.mUnfold.allocCap)])
      (post := [(cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact sfc2BufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap)])
      (post := [(cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Ne.symm ‹_›,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem sfc2_bufLive_swap_pset {InBound bud env oc lkenv lps vVal fvSt H R_pin st}
    {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64} (slot : SfPsetSlot) (ps' : SfPsetState)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps vVal fvSt H R_pin cs)
    (hm : (cs.mem st ⋆ R) m) (hneNew : ps'.entries ≠ 0#64)
    (hNewNotIn : cs.bufLive ps'.entries = none) :
    (sfSetPset cs slot ps').bufLive =
      if (sfGetPset cs slot).entries = 0#64 then AllocMap.insert cs.bufLive ps'.entries ps'.allocCap
      else (AllocMap.insert cs.bufLive ps'.entries ps'.allocCap).erase
        (sfGetPset cs slot).entries := by
  have hd := sfc2_bufs_disj_pairs hcs hm
  cases slot
  · exact sfc2BufLiveList_swap
      (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
      (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
                (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.1 ho
        ⟨by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact f.symm,
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩
  · exact sfc2BufLiveList_swap (pre := [])
      (post := [(cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
                (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
                (cs.mWhnf.entries, cs.mWhnf.allocCap),
                (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
                (cs.mInfer.entries, cs.mInfer.allocCap)]) hneNew hNewNotIn
      fun ho => let ⟨a, b, c, d, e, f⟩ := hd.2.2.2.2.2.2 ho
        ⟨(fun _ h => nomatch h),
         by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›⟩

private theorem allocMapUnion_swap_left_c2 {B B' A : AllocMap} {oldB newB : BitVec 64}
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
      · subst hqo; simp [AllocMap.erase, hOldA ho]
      · rw [AllocMap.erase_ne _ hqo, AllocMap.erase_ne _ hqo]
        by_cases hqn : q = newB
        · subst hqn; simp [AllocMap.insert]
        · simp [AllocMap.insert, hqn]

private theorem sfMapState01_set_empty_c2 {es : List LkExprMapEntryVal} {dst : Nat}
    (h01 : SfMapState01 es) (hdst : dst < es.length) (k v : BitVec 64) (kh : BitVec 32) :
    SfMapState01 (es.set dst ⟨k, v, kh, 1#32⟩) := by
  intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.length_set] at hj; by_cases hjd : j = dst
  · subst hjd; simp
  · rw [List.getElem_set_ne (Ne.symm hjd)]; exact h01 _ (List.getElem_mem hj)

private theorem sfMapState01_set_overwrite_c2 {es : List LkExprMapEntryVal} {dst : Nat}
    (h01 : SfMapState01 es) (hdst : dst < es.length) (v : BitVec 64) :
    SfMapState01 (es.set dst { es[dst]'hdst with val := v }) := by
  intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.length_set] at hj; by_cases hjd : j = dst
  · subst hjd; simp only [List.getElem_set_self]; exact h01 _ (List.getElem_mem hdst)
  · rw [List.getElem_set_ne (Ne.symm hjd)]; exact h01 _ (List.getElem_mem hj)

private theorem sfPsetState01_set_empty_c2 {es : List LkExprPairEntryVal} {dst : Nat}
    (h01 : SfPsetState01 es) (hdst : dst < es.length) (a b : BitVec 64) (ha hb : BitVec 32) :
    SfPsetState01 (es.set dst ⟨a, b, ha, hb, 1#64⟩) := by
  intro e he; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.length_set] at hj; by_cases hjd : j = dst
  · subst hjd; simp
  · rw [List.getElem_set_ne (Ne.symm hjd)]; exact h01 _ (List.getElem_mem hj)

private theorem sfc2_inc_objs_step {H : LkHeapMap} {addrs : List (BitVec 64)} {p : BitVec 64}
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
            have hcongr := lkHeapObjsMem_congr (H1 := H) (H2 := H.incAtN p 1) tl fun q hq => by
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

private theorem sfc2_same_incAtN {H : LkHeapMap} (p : BitVec 64)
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
        obtain ⟨oh, hoh, _, hrc', hcap, hpay, htag, hoth, hcsz, _⟩ := h2
        rw [hoh] at hq; injection hq with hEq; subst hEq
        exact ⟨op, rfl, hcap, hpay, htag, hoth, hcsz, hrc'⟩
    · rw [hInc.1 q hqp] at hq
      exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl, hrc q o hq⟩


private theorem sfc2_pack_same_heap {rt : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hdomEq : ∀ p, (∃ o, H' p = some o) ↔ (∃ o, H p = some o))
    (hSame : ∀ p o, H' p = some o → ∃ o0, H p = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
      o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
      o.hdr.rc ≠ 0#32)
    (hm : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H' w.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m) :
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m := by
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => (hdomEq q).trans (w.domH q),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · obtain ⟨o0, h0, hcap, hpay, htag, hoth, hcsz, hrc0⟩ := hSame q o h1
          have hw := w.objWf q o0 (Or.inl h0)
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
        rw [w.liveDom q]; constructor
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
    (by dsimp only [LkZoneCoreData.mem, w']; fperm hm)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩

public section

/-! ## 1. Self-Closed `sfStrict_psetInsert_ok` (Boundary 8/16) -/

/-- **Boundary 8/16 (`psetInsert_ok`, SELF-CLOSED `SfStrictTcInvHAt → SfStrictTcInvHAt`!):**
real compiled `lk_expr_pset_insert` directly in `sfFullCompiledTcEnv Ψ` preserving FULL
`SfStrictTcInvHAt` (`lkNameGenMem (st+24)` & `Fr.headPin` intact, `0` `hNoSyn`, `0` `Γrem`)! -/
theorem sfStrict_psetInsert_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k} {slot : SfPsetSlot} {a b m} {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hent : SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot a b)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_pset_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨hpsW, hpsZ, hpsS, hpsR⟩ := sfc2_getPset_wf slot hcs; let ps := sfGetPset cs slot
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
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  let TcTail : Mem 64 → Prop := sfRestPsetMem cs slot cfg.base.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.base.st ⋆
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
       Ftc)) m := by dsimp only [Ftc]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ (ps.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus slot hcsMem; dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 ⋆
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
  have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
    ⟨w0.nd, w0.domH, hSt.2.2.1, fun p o hp0 =>
      let hw := w0.objWf p o (Or.inl hp0)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hSt.2.2.2.2.2.1 p o hp0,
       hw.2.2.2.2.2.2⟩⟩
  have hOldDisj : ps.entries ≠ 0#64 →
      ps.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ps.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (ps.entries, lc) → False) ∧
      allocMapUnion cs.bufLive Fr.tcFr.allocs ps.entries = some ps.allocCap := fun hne => by
    have hbl := sfc2_bufLive_get_pset slot hcs (by fperm hmem) hne
    have hblU : allocMapUnion cs.bufLive Fr.tcFr.allocs ps.entries = some ps.allocCap := by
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
  have hMapRcSetPset : ∀ psB, sfTcCachesMapRc (sfSetPset cs slot psB) = sfTcCachesMapRc cs :=
    fun _ => by cases slot <;> rfl
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hPsetInsRc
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
    fun regs1 live1 entries1 cap1 es1 allocCap1 m1 hSt1 => ?_⟩
  · have h1 := sep_mono (fun _ hx => by subst hx; exact hmObj) (by fperm hm' : (Eq mObj ⋆ _) m')
    let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
        (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (slot.addr cfg.base.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ (ps.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have hmCs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetPset cs slot ps = cs := by cases slot <;> rfl
    rw [hsetEq] at hmCs
    exact hQ r H m' (LkHeapLe.refl H)
      ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
        hrlp, hng, by dsimp only [Ftc] at hmCs; fperm hmCs⟩,
       headPin_of_headEq_c2 hp hM0 (by dsimp only [Ftc] at hmCs
                                       unfold lkTypeCheckerMem lkLocalCtxMem at hmCs
                                       exact ⟨_, by fperm hmCs⟩)⟩
  · rcases hSt1.1 with
      ⟨_, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm1⟩
    let ps1 : SfPsetState := ⟨entries1, cap1, ps.len, es1, allocCap1⟩
    let cs1 := sfSetPset cs slot ps1
    have hcap1Pos : 0 < cap1.toNat := Nat.pos_of_ne_zero fun h0 => hc1 (BitVec.eq_of_toNat_eq h0)
    have hsubAndW : ps.len.toNat < cap1.toNat ∧
        (∀ p, cs1.bufLive p = none ∨ Fr.tcFr.allocs p = none) ∧
        SfPsetState01 es1 ∧
        (∀ e ∈ es1, e.state ≠ 0#64 → ∃ e0 ∈ ps.es, e0.state ≠ 0#64 ∧ e0.a = e.a ∧ e0.b = e.b) ∧
        ∃ (w1 : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
            (allocMapUnion cs1.bufLive Fr.tcFr.allocs) 0),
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
        have hNotInU : allocMapUnion cs.bufLive Fr.tcFr.allocs entries1 = none := by
          cases h : allocMapUnion cs.bufLive Fr.tcFr.allocs entries1 with
          | none => rfl | some c => rw [w0.extra entries1 c h] at hnone1; cases hnone1
        have hNotInCs : cs.bufLive entries1 = none := by
          cases h : cs.bufLive entries1 with
          | none => rfl
          | some c => unfold allocMapUnion at hNotInU; rw [h] at hNotInU; cases hNotInU
        have hNotInA : Fr.tcFr.allocs entries1 = none := by
          unfold allocMapUnion at hNotInU; rw [hNotInCs] at hNotInU; exact hNotInU
        have hbl1Eq := sfc2_bufLive_swap_pset slot ps1 hcs hcsMem he1 hNotInCs
        obtain ⟨hdisj1, hblU1⟩ := allocMapUnion_swap_left_c2 hdisj hNotInA
          (fun h => sfc2_bufLive_get_pset slot hcs hcsMem h) hbl1Eq
        subst hliveEq
        let w1Raw := lkZoneCore_swap_ext w0 regs1 ps.entries entries1 ps.allocCap allocCap1 hnone1
          hOldDisj (F' := ps1.mem (slot.addr cfg.base.st) ⋆ TcTail)
          (by unfold SfPsetState.mem; dsimp only [ps1, Ftail] at hm1Full ⊢; fperm hm1Full)
        let w1 := lkZoneCore_cast_ext_c2 hblU1.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_c2 hblU1.symm w1Raw
        refine ⟨hlenLt1, hdisj1, hst1, hsub1, w1, hR1, hL1, ?_⟩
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
        have hblUEq : allocMapUnion cs1.bufLive Fr.tcFr.allocs =
            allocMapUnion cs.bufLive Fr.tcFr.allocs := by rw [hblEq]
        let w1Raw : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
            (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 := { w0 with regs := regs1 }
        let w1 := lkZoneCore_cast_ext_c2 hblUEq.symm w1Raw
        obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_c2 hblUEq.symm w1Raw
        refine ⟨hlenLt1, hblEq.symm ▸ hdisj, hpsZ, (fun e he hs => ⟨e, he, hs, rfl, rfl⟩), w1,
          hR1, hL1, ?_⟩
        rw [hRm1, hA1, hDs1, hDc1]; dsimp only [w1Raw, Ftail] at hm1Full ⊢
        unfold SfPsetState.mem; dsimp only [ps1]; fperm hm1Full
    obtain ⟨hlenLt1, hdisj1, hZ1, hsub1, w1, hw1Regs, hw1Live, hm1W⟩ := hsubAndW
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
          (allocMapUnion (sfSetPset cs slot psB).bufLive Fr.tcFr.allocs) ⋆
         (psB.mem (slot.addr cfg.base.st) ⋆ TcTail)) mB := by
      intro H' psB mB hdomEq hSame hblEq hmB
      rw [hblEq]
      exact sfc2_pack_same_heap w1 hdomEq hSame (by rw [hw1Regs, hw1Live]; fperm hmB)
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
        obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hst; rw [← ha0, ← hb0]; exact hpsS e0 he0 hs0
    have hR1 : ∀ e ∈ ps1.es, e.state ≠ 0#64 →
        HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b := fun e he hst => by
      obtain ⟨e0, he0, hs0, ha0, hb0⟩ := hsub1 e he hst; rw [← ha0, ← hb0]; exact hpsR e0 he0 hs0
    have hcs1 := sfc2_wf_setPset slot ps1 hcs hW1 hZ1 hS1 hR1
    have hm1Cs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hm1Ext; fperm hm1Ext)
    have hSt_cs1 : LkAlgRcState cfg.base.M H
        (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs1 p + R_pin p + rcUnit ngPfx p) +
          rcFull cfg.R_env R p) := by
      have hEq : (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs1 p + R_pin p + rcUnit ngPfx p) +
          rcFull cfg.R_env R p) =
          (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
          rcFull cfg.R_env R p) := by funext p; rw [hMapRcSetPset ps1]
      exact hEq ▸ hSt
    refine ⟨hQ 2#32 H m1 (LkHeapLe.refl H)
        ⟨⟨hFr, dyn, cs1, R_pin, ngPfx, ngIdx, pfxNm, hdisj1, hSt_cs1, hcs1, hfl, hcompat, hndV,
          hch, hlp, hrlp, hng, by dsimp only [Ftc] at hm1Cs; fperm hm1Cs⟩,
         headPin_of_headEq_c2 hp hM0 (by dsimp only [Ftc] at hm1Cs
                                         unfold lkTypeCheckerMem lkLocalCtxMem at hm1Cs
                                         exact ⟨_, by fperm hm1Cs⟩)⟩, ?_⟩
    dsimp only [lkExprPsetCanonPair]
    let pC := if (lkDataHash ea.data).ule (lkDataHash eb.data) = true then
                (a, b, lkDataHash ea.data, lkDataHash eb.data)
              else (b, a, lkDataHash eb.data, lkDataHash ea.data)
    have hCanonOk :
        SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot pC.1 pC.2.1 := by
      dsimp only [pC]; split; · exact hent
      · exact sfc2_psetSlot_entryOk_symm slot hent
    have hCanonLive : LkLiveObjAtH H pC.1 ∧ LkLiveObjAtH H pC.2.1 := by
      dsimp only [pC]; split
      · exact ⟨liveExprIn_liveObjAtH haLive, liveExprIn_liveObjAtH hbLive⟩
      · exact ⟨liveExprIn_liveObjAtH hbLive, liveExprIn_liveObjAtH haLive⟩
    have hwfH0' : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o hq => let hw := w1.objWf q o (Or.inl hq); ⟨hw.1, hw.2.1, hw.2.2.2.1⟩
    intro dst hdst hst0
    refine sfc2_inc_objs_step w1.nd w1.domH hwfH0' hCanonLive.1 (by fperm hm1W) fun m2 hm2 => ?_
    obtain ⟨hleA, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01⟩ :=
      sfc2_heapState_incAtN pC.1 hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.1
    let H1 := H.incAtN pC.1 1
    obtain ⟨hdom1Eq, hSame1⟩ := sfc2_same_incAtN pC.1 (fun q o hq => (hwfH0' q o hq).2.2)
    have hwfH1' : ∀ q o, H1 q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32 :=
      fun q o hq =>
        let ⟨o0, h0, _, _, _, _, _, hrc0⟩ := hSame1 q o hq
        ⟨(hwfH0' q o0 h0).1, (hwfH0' q o0 h0).2.1, hrc0⟩
    have hLive2_1 : LkLiveObjAtH H1 pC.2.1 := lkLiveObjAtH_mono_on hleA trivial hCanonLive.2
    refine ⟨lkRtMetaMem cfg.base.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem H1 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ TcTail,
      by unfold SfPsetState.mem at hm2; dsimp only [ps1] at hm2; fperm hm2,
      sfc2_inc_objs_step w1.nd (fun q => (hdom1Eq q).trans (w1.domH q)) hwfH1' hLive2_1
        (by fperm hm2) fun m3 hm3 => ?_⟩
    obtain ⟨hle12, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02⟩ :=
      sfc2_heapState_incAtN pC.2.1 hwf1 hnd1 htc1 hmpz1 hmpzB1 hcs01
    have hleB := hleA.trans hle12; let H2 := H1.incAtN pC.2.1 1
    obtain ⟨hdom2Eq, hSame2⟩ := sfc2_same_incAtN pC.2.1 (fun q o hq => (hwfH1' q o hq).2.2)
    refine ⟨lkRtMetaMem cfg.base.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
        lkHeapObjsMem H2 w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ TcTail,
      by unfold SfPsetState.mem at hm3; dsimp only [ps1] at hm3; fperm hm3, fun m4 hm4 => ?_⟩
    let psNew : SfPsetState :=
      ⟨entries1, cap1, ps.len + 1#64,
        es1.set dst ⟨pC.1, pC.2.1, pC.2.2.1, pC.2.2.2, 1#64⟩, allocCap1⟩
    let csNew := sfSetPset cs slot psNew
    let R_pin' : BitVec 64 → Nat := rcAdd1 (rcAdd1 R_pin pC.1) pC.2.1
    have hPinLe : ∀ q, R_pin q ≤ R_pin' q := fun q => by dsimp only [R_pin']; unfold rcAdd1; omega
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
        exact sfc2_psetSlot_entryOk_mono slot hleB hCanonOk
      · dsimp only [psNew] at hst ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfc2_psetSlot_entryOk_mono slot hleB
          (hS1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst)
    have hRNew : ∀ e ∈ psNew.es, e.state ≠ 0#64 →
        HeapReach H2 (rcSupp R_pin') e.a ∧ HeapReach H2 (rcSupp R_pin') e.b := by
      have hfpPin : UnivTcWhnfDeepWpBase.LiveFootprint H (HeapReach H (rcSupp R_pin)) :=
        let h := liveFootprint_reach hSt.2.1 fun q hq =>
          hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
        ⟨h.2, h.1⟩
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; dsimp only [psNew]; rw [List.getElem_set_self]
        exact ⟨TwoZoneReach.root (by unfold rcSupp; dsimp only [R_pin']; unfold rcAdd1
                                     rw [ite_eq_left rfl]; omega),
               TwoZoneReach.root (by unfold rcSupp; dsimp only [R_pin']; unfold rcAdd1
                                     rw [ite_eq_left rfl]; omega)⟩
      · dsimp only [psNew] at hst ⊢; rw [List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        obtain ⟨ra, rb⟩ := hR1 (es1[j]'(by simp [psNew] at hj; omega)) (List.getElem_mem _) hst
        have hlift : ∀ p, HeapReach H (rcSupp R_pin) p → HeapReach H2 (rcSupp R_pin') p :=
          fun p hp => heapReach_mono_root (fun q hq => by
            unfold rcSupp at hq ⊢; have := hPinLe q; omega) p
            (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPin hleB.to_on
              (fun _ h => TwoZoneReach.root h) p hp)
        exact ⟨hlift _ ra, hlift _ rb⟩
    have hcsSetId : sfSetPset cs1 slot psNew = csNew := by cases slot <;> rfl
    have hcs1_2 : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin' cs1 :=
      sfUnifiedCachesWf_mono_Rpin hPinLe
        (sfUnifiedCachesWf_mono_on hSt.2.1
          (fun q hq => hSt.2.2.2.2.2.2.2 q (by rw [hMapRcSetPset ps1] at hq
                                               unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
          hleB.to_on hcs1)
    have hcsNew : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin' csNew := by
      rw [← hcsSetId]
      exact sfc2_wf_setPset slot psNew hcs1_2 hWNew
        (sfPsetState01_set_empty_c2 hZ1 hdst _ _ _ _) hSNew hRNew
    have hblNew : csNew.bufLive = cs1.bufLive := by
      rw [← hcsSetId]
      have hpsEq : sfGetPset cs1 slot = ps1 := by cases slot <;> rfl
      exact sfTcCaches_bufLive_same_pset (by rw [hpsEq]) (by rw [hpsEq])
    have htotEq :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin' q + rcUnit ngPfx q) +
          rcFull cfg.R_env R q) =
        rcAdd1 (rcAdd1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q +
          rcUnit ngPfx q) + rcFull cfg.R_env R q) pC.1) pC.2.1 := by
      funext q; rw [hMapRcSetPset psNew]; dsimp only [R_pin']; simp only [rcAdd1]; omega
    have hrc2 : LkRcInv H2 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin' q +
        rcUnit ngPfx q) + rcFull cfg.R_env R q) := by
      rw [htotEq]; exact lkRcInv_inc (lkRcInv_inc hSt.2.2.2.2.2.2.1 pC.1) pC.2.1
    have hRlive2 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csNew r + R_pin' r +
        rcUnit ngPfx r) + rcFull cfg.R_env R r) q → LkLiveObjAtH H2 q := fun q hq => by
      rw [htotEq] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hq2 : q = pC.2.1
      · subst hq2; exact lkLiveObjAtH_mono_on hleB trivial hCanonLive.2
      · rw [ite_eq_right hq2, Nat.add_zero] at hq
        by_cases hq1 : q = pC.1
        · subst hq1; exact lkLiveObjAtH_mono_on hleB trivial hCanonLive.1
        · rw [ite_eq_right hq1, Nat.add_zero] at hq
          exact lkLiveObjAtH_mono_on hleB trivial (hSt.2.2.2.2.2.2.2 q hq)
    have hRpinEnv' : ∀ q, rcSupp (fun r => R_pin' r + cfg.R_env r) q → LkLiveObjAtH H q :=
      fun q hq => by
        unfold rcSupp at hq; dsimp only [R_pin'] at hq; unfold rcAdd1 at hq
        by_cases hq2 : q = pC.2.1
        · subst hq2; exact hCanonLive.2
        · rw [ite_eq_right hq2, Nat.add_zero] at hq
          by_cases hq1 : q = pC.1
          · subst hq1; exact hCanonLive.1
          · rw [ite_eq_right hq1, Nat.add_zero] at hq
            exact hSt.2.2.2.2.2.2.2 q (by unfold rcSupp; dsimp only; unfold rcFull; omega)
    have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
      hrlp.imp id (heapReach_mono_root (fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only at hq ⊢; have := hPinLe q; omega) dyn.lpP)
    have hdom02 : ∀ q, (∃ o, H2 q = some o) ↔ (∃ o, H q = some o) :=
      fun q => (hdom2Eq q).trans (hdom1Eq q)
    have hSame02 : ∀ q o, H2 q = some o → ∃ o0, H q = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
        o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
        o.hdr.rc ≠ 0#32 := fun q o hq => by
      obtain ⟨o1, h1, hc2, hp2, ht2, ho2, hcs2, hr2⟩ := hSame2 q o hq
      obtain ⟨o0, h0, hc1, hp1, ht1, ho1, hcs1, _⟩ := hSame1 q o1 h1
      exact ⟨o0, h0, hc2.trans hc1, hp2.trans hp1, ht2.trans ht1, ho2.trans ho1, hcs2.trans hcs1,
        hr2⟩
    have hm4Ext := hPackW1 (H' := H2) (psB := psNew) hdom02 hSame02 hblNew
      (by unfold SfPsetState.mem; dsimp only [psNew, pC]; fperm hm4)
    have hm4Cs := sfTcCaches_pset_unfocus slot (by dsimp only [TcTail] at hm4Ext; fperm hm4Ext)
    have hSt2 : LkAlgRcState cfg.base.M H2 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q +
        R_pin' q + rcUnit ngPfx q) + rcFull cfg.R_env R q) :=
      ⟨hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hrc2, hRlive2⟩
    exact hQ 1#32 H2 m4 hleB
      (sfc2_repack_mono_cs hFr (hblNew.symm ▸ hdisj1) hleB hSt.2.1 hSt2 hRpinEnv' hcsNew hfl
        hcompat hndV hch hlp hrlp' hng hp hM0 (by dsimp only [Ftc] at hm4Cs; fperm hm4Cs))

end

/-! ## 2. Self-Closed `sfStrict_mapInsert_spec` / `sfStrict_mapInsert_ok` (Boundary 7/16) &
Generic `sfStrict_mapFind_spec` -/

private theorem sfc2_mapInsert_after_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k}
    {slot : SfCacheSlot} {kE vVal : BitVec 64} {kExpr vExpr : LkExpr}
    {dyn : SfTcDyn} {cs : SfTcCaches} {msA : SfMapState} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {m mA : Mem 64} {Q : Post [i32]}
    (wA : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion (sfSetMap cs slot msA).bufLive Fr.tcFr.allocs) 0)
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hdisjA : ∀ p, (sfSetMap cs slot msA).bufLive p = none ∨ Fr.tcFr.allocs p = none)
    (hSt : LkAlgRcState cfg.base.M H
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc (sfSetMap cs slot msA) q + R_pin q +
        rcUnit ngPfx q) + rcFull cfg.R_env R q))
    (hcsA : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin (sfSetMap cs slot msA))
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hkLive : LiveExprIn H kE kExpr) (hvLive : LiveExprIn H vVal vExpr)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE vVal)
    (hneA : msA.entries ≠ 0#64) (hcapA : msA.cap ≠ 0#64) (hlenLt : msA.len.toNat < msA.cap.toNat)
    (hmA : (MultiHeapInv cfg.base.rt wA.regs wA.live ⋆ lkHeapObjsMem H wA.addrs ⋆
      lkRtMetaMem cfg.base.rt wA.rm ⋆ lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      msA.mem (slot.addr cfg.base.st) ⋆ sfRestMapMem cs slot cfg.base.st ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) mA)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' → (r = 2#32 → H' = H) →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q (r, ()) m') :
    lkExprMapInsertAfterRcLiveSpec lkDecExtCoreSpec cfg.base.rt cfg.base.pool
      (slot.addr cfg.base.st) kE vVal mA Q := by
  let csA := sfSetMap cs slot msA
  have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
  obtain ⟨hmsAW, hmsAZ, hmsAS⟩ := sfc2_getMap_wf slot hcsA
  rw [hmsEq] at hmsAW hmsAZ hmsAS
  have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
    cases slot <;> rfl
  let Ftc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.base.st ⋆ Ftc
  let FtailA : Mem 64 → Prop :=
    lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
    unfold SfMapState.mem at hmA; dsimp only [FtailA, TcTail, Ftc]; fperm hmA :
    (MultiHeapInv cfg.base.rt wA.regs wA.live ⋆
     (lkRtMetaMem cfg.base.rt wA.rm ⋆ lkHeapObjsMem H wA.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) msA.entries msA.cap msA.len ⋆
      lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA)) mA)
  have hwfA : LkMapHeapRcWf cfg.base.M wA.live H wA.addrs :=
    ⟨wA.nd, wA.domH, hSt.2.2.1, fun p o hp0 =>
      let hw := wA.objWf p o (Or.inl hp0)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hSt.2.2.2.2.2.1 p o hp0,
       hw.2.2.2.2.2.2⟩⟩
  have hkeyOf : ∀ e ∈ msA.es, e.state ≠ 0#32 → ∃ ke, LiveExprIn H e.key ke := fun e he hs =>
    (sfc2_slot_entryOk_exprs slot (hmsAS e he hs)).1
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
      LiveExprIn H e.key (keyOf e.key) := fun e he hs _ => by
    have hex := hkeyOf e he hs; dsimp only [keyOf]; rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have mkExt : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom wA.regs regs' → (MultiHeapInv cfg.base.rt regs' wA.live ⋆ Eq mR) m' →
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion csA.bufLive Fr.tcFr.allocs) ⋆
       (msA.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' := fun regs' m' _ hm' => by
    have h2 : (MultiHeapInv cfg.base.rt regs' wA.live ⋆ lkRtMetaMem cfg.base.rt wA.rm ⋆
        lkHeapObjsMem H wA.addrs ⋆
        lkExprMapHdrMem (slot.addr cfg.base.st) msA.entries msA.cap msA.len ⋆
        lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA) m' := by
      have h := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'; fperm h
    let wA' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
        (allocMapUnion csA.bufLive Fr.tcFr.allocs) 0 := { wA with regs := regs' }
    have hcore := lkZoneCore_pack wA'
      (F := LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.base.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, wA', FtailA] at h2 ⊢; unfold SfMapState.mem; fperm h2)
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  have unfocus : ∀ {H' : LkHeapMap} {msB : SfMapState} {mB : Mem 64},
      (sfSetMap cs slot msB).bufLive = csA.bufLive →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion csA.bufLive Fr.tcFr.allocs) ⋆
       (msB.mem (slot.addr cfg.base.st) ⋆ TcTail)) mB →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion (sfSetMap cs slot msB).bufLive Fr.tcFr.allocs) ⋆
       (sfSetMap cs slot msB).mem cfg.base.st ⋆ Ftc) mB := by
    intro H' msB mB hblEq hmB; rw [← hblEq] at hmB
    have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmB; fperm hmB)
    fperm hmCs
  have hRpinEnv : ∀ q, rcSupp (fun r => R_pin r + cfg.R_env r) q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by dsimp only [csA] at *; unfold rcSupp at hq ⊢; dsimp only at hq ⊢
                            unfold rcFull; omega)
  refine ⟨cfg.base.M, H, keyOf, kExpr, wA.regs, wA.live, wA.rm, wA.addrs, msA.entries, msA.cap,
    msA.len, msA.es, msA.allocCap, FtailA, mR, hwfA, hcapA, hneA, (hmsAW.2.2.2 hneA).1,
    (hmsAW.2.2.2 hneA).2.1, sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩, hmR, hkLive, hSlotKeys,
    fun regs' m' hg hm' => by
      have hU := unfocus rfl (mkExt regs' m' hg hm')
      exact hQ 2#32 H m' (LkHeapLeOn.refl _ H) (fun _ => rfl)
        ⟨⟨hFr, dyn, csA, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hSt, hcsA, hfl, hcompat, hndV, hch,
          hlp, hrlp, hng, by dsimp only [Ftc] at hU; fperm hU⟩,
         headPin_of_headEq_c2 hp hM0 (by dsimp only [Ftc] at hU
                                         unfold lkTypeCheckerMem lkLocalCtxMem at hU
                                         exact ⟨_, by fperm hU⟩)⟩,
    fun dst hdst regs' m2 hst0 hg hm2 => ?_,
    fun dst hdst regs' m2 hstNe hkh heqv hg hm2 => ?_⟩
  · have hm2Ext := mkExt regs' m2 hg hm2
    have hkLiveAt := liveExprIn_liveObjAtH hkLive
    refine lkTwoZoneExt_inc_step (by fperm hm2Ext) hkLiveAt fun m3 hm3 => ?_
    obtain ⟨hle1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01⟩ :=
      sfc2_heapState_incAtN kE hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.1
    let H1 := H.incAtN kE 1
    have hvLiveAt1 := liveExprIn_liveObjAtH (liveExprIn_mono hle1 hvLive)
    refine ⟨LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
        (allocMapUnion csA.bufLive Fr.tcFr.allocs) ⋆ TcTail,
      by unfold SfMapState.mem at hm3; fperm hm3,
      lkTwoZoneExt_inc_step (by fperm hm3) hvLiveAt1 fun m4 hm4 => ?_⟩
    obtain ⟨hle12, hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02⟩ :=
      sfc2_heapState_incAtN vVal hwf1 hnd1 htc1 hmpz1 hmpzB1 hcs01
    have hle2 := hle1.trans hle12; let H2 := H1.incAtN vVal 1
    refine ⟨LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty
        (allocMapUnion csA.bufLive Fr.tcFr.allocs) ⋆ TcTail,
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
    have hSNew : SfMapSemOk
        (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H2 slot) msNew.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msNew, List.getElem_set_self]
        exact sfc2_slot_entryOk_mono slot hle2 hent
      · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact sfc2_slot_entryOk_mono slot hle2
          (hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst)
    have hcsA2 : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin csA :=
      sfUnifiedCachesWf_mono_on hSt.2.1
        (fun q hq => hSt.2.2.2.2.2.2.2 q (by dsimp only [csA] at hq
                                             unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
        hle2.to_on hcsA
    have hcsNew : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H2 R_pin csNew := by
      dsimp only [csNew]; rw [← hcsSetId msNew]
      exact sfc2_wf_setMap slot msNew hcsA2 hWNew (sfMapState01_set_empty_c2 hmsAZ hdst kE vVal _)
        hSNew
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
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin q + rcUnit ngPfx q) +
          rcFull cfg.R_env R q) =
        rcAdd1 (rcAdd1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csA q + R_pin q +
          rcUnit ngPfx q) + rcFull cfg.R_env R q) kE) vVal := by
      funext q; rw [hrcNewEq]; simp only [rcAdd1]; omega
    have hrc2 : LkRcInv H2 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q + R_pin q +
        rcUnit ngPfx q) + rcFull cfg.R_env R q) := by
      rw [htotEq]; exact lkRcInv_inc (lkRcInv_inc hSt.2.2.2.2.2.2.1 kE) vVal
    have hRlive2 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csNew r + R_pin r +
        rcUnit ngPfx r) + rcFull cfg.R_env R r) q → LkLiveObjAtH H2 q := fun q hq => by
      rw [htotEq] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqv : q = vVal
      · subst hqv; exact lkLiveObjAtH_mono_on hle2 trivial (liveExprIn_liveObjAtH hvLive)
      · rw [ite_eq_right hqv, Nat.add_zero] at hq
        by_cases hqk : q = kE
        · subst hqk; exact lkLiveObjAtH_mono_on hle2 trivial hkLiveAt
        · rw [ite_eq_right hqk, Nat.add_zero] at hq
          exact lkLiveObjAtH_mono_on hle2 trivial (hSt.2.2.2.2.2.2.2 q hq)
    have hSt2 : LkAlgRcState cfg.base.M H2 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csNew q +
        R_pin q + rcUnit ngPfx q) + rcFull cfg.R_env R q) :=
      ⟨hwf2, hnd2, htc2, hmpz2, hmpzB2, hcs02, hrc2, hRlive2⟩
    have hm5Cs := unfocus hblNew (by unfold SfMapState.mem; fperm hm5)
    exact hQ 1#32 H2 m5 hle2.to_on (fun h => absurd h (by decide))
      (sfc2_repack_mono_cs hFr (hblNew ▸ hdisjA) hle2 hSt.2.1 hSt2 hRpinEnv hcsNew hfl hcompat
        hndV hch hlp hrlp hng hp hM0 (by dsimp only [Ftc] at hm5Cs; fperm hm5Cs))
  · have hm2Ext := mkExt regs' m2 hg hm2
    have hvLiveAt := liveExprIn_liveObjAtH hvLive
    refine lkTwoZoneExt_inc_step (by fperm hm2Ext) hvLiveAt fun m3 hm3 => ?_
    obtain ⟨hle1, hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01⟩ :=
      sfc2_heapState_incAtN vVal hSt.1 hSt.2.1 hSt.2.2.1 hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.1
    let H1 := H.incAtN vVal 1
    refine ⟨LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
        (allocMapUnion csA.bufLive Fr.tcFr.allocs) ⋆ TcTail,
      by unfold SfMapState.mem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
    let ent := msA.es[dst]'hdst
    let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := vVal } }
    let csUpd := sfSetMap cs slot msUpd
    have hWUpd : msUpd.Wf := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
      refine ⟨hmsAW.1, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
        ⟨by simp [msUpd, h1], h2,
         by dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3, h4, h5, h6⟩⟩
    have hEntKeyLive : LiveExprIn H ent.key (keyOf ent.key) :=
      hSlotKeys ent (List.getElem_mem hdst) hstNe hkh
    have hSUpd : SfMapSemOk
        (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H1 slot) msUpd.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msUpd, List.getElem_set_self]
        have hent1 := sfc2_slot_entryOk_mono slot hle1 hent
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
        exact sfc2_slot_entryOk_mono slot hle1
          (hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst)
    have hcsA1 : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H1 R_pin csA :=
      sfUnifiedCachesWf_mono_on hSt.2.1
        (fun q hq => hSt.2.2.2.2.2.2.2 q (by dsimp only [csA] at hq
                                             unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
        hle1.to_on hcsA
    have hcsUpd : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H1 R_pin csUpd := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      exact sfc2_wf_setMap slot msUpd hcsA1 hWUpd (sfMapState01_set_overwrite_c2 hmsAZ hdst vVal)
        hSUpd
    have hblUpd : csUpd.bufLive = csA.bufLive := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
    have hrcSwap := sfTcCaches_mapRc_update_overwrite csA slot hdst hstNe vVal
      (fun _ => by rw [hmsEq])
    have htotEq :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csUpd q + R_pin q + rcUnit ngPfx q) +
          rcFull cfg.R_env (rcAdd1 R ent.val) q) =
        rcAdd1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csA q + R_pin q + rcUnit ngPfx q) +
          rcFull cfg.R_env R q) vVal := by
      funext q; have hq := congrFun hrcSwap q
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      dsimp only [msUpd, ent] at hq ⊢; simp only [rcFull, rcAdd1] at hq ⊢; omega
    have hrc1 : LkRcInv H1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csUpd q + R_pin q +
        rcUnit ngPfx q) + rcFull cfg.R_env (rcAdd1 R ent.val) q) := by
      rw [htotEq]; exact lkRcInv_inc hSt.2.2.2.2.2.2.1 vVal
    have hRlive1 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc csUpd r + R_pin r +
        rcUnit ngPfx r) + rcFull cfg.R_env (rcAdd1 R ent.val) r) q → LkLiveObjAtH H1 q :=
      fun q hq => by
        rw [htotEq] at hq; unfold rcSupp rcAdd1 at hq
        by_cases hqv : q = vVal
        · subst hqv; exact lkLiveObjAtH_mono_on hle1 trivial hvLiveAt
        · rw [ite_eq_right hqv, Nat.add_zero] at hq
          exact lkLiveObjAtH_mono_on hle1 trivial (hSt.2.2.2.2.2.2.2 q hq)
    have hSt1 : LkAlgRcState cfg.base.M H1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc csUpd q +
        R_pin q + rcUnit ngPfx q) + rcFull cfg.R_env (rcAdd1 R ent.val) q) :=
      ⟨hwf1, hnd1, htc1, hmpz1, hmpzB1, hcs01, hrc1, hRlive1⟩
    have hm4Cs := unfocus hblUpd (by unfold SfMapState.mem; fperm hm4)
    have hInv4 : SfStrictTcInvHAt cfg Ψ fvSt H1 (rcAdd1 R ent.val) Fr Δ lps k m4 :=
      sfc2_repack_mono_cs hFr (hblUpd ▸ hdisjA) hle1 hSt.2.1 hSt1 hRpinEnv hcsUpd hfl hcompat hndV
        hch hlp hrlp hng hp hM0 (by dsimp only [Ftc] at hm4Cs; fperm hm4Cs)
    refine sfStrict_dec_core_spec hInv4 fun _ H2 m5 hle12 hm5 => ?_
    have hfpRc : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
      let h := liveFootprint_reach hSt.2.1 fun q hq =>
        hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      ⟨h.2, h.1⟩
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      hle1.to_on.trans (hle12.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc hle1.to_on
        fun _ hp => TwoZoneReach.root hp))
    exact hQ 0#32 H2 m5 hle02 (fun h => absurd h (by decide)) hm5

public section

/-- Self-closed spec-level `lk_expr_map_insert` on `SfStrictTcInvHAt` (`lkNameGenMem` & `Fr.headPin`
intact, `0` `SfMapEvictSafe`!). -/
theorem sfStrict_mapInsert_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k} {slot : SfCacheSlot} {kE vVal m} {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE vVal)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' → (r = 2#32 → H' = H) →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q (r, ()) m') :
    lkExprMapInsertRcLiveSpec lkDecExtCoreSpec
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, vVal, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨⟨kExpr, hkLive⟩, ⟨vExpr, hvLive⟩⟩ := sfc2_slot_entryOk_exprs slot hent
  obtain ⟨hmsW, hmsZ, hmsS⟩ := sfc2_getMap_wf slot hcs; let ms := sfGetMap cs slot
  let Ftc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.base.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.base.st ⋆
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
       Ftc)) m := by dsimp only [Ftc]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot hcsMem; dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  have hmUnp0 : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkRtMetaMem cfg.base.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ms.mem (slot.addr cfg.base.st) ⋆ TcTail) m := by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0
  let RReh : Mem 64 → Prop :=
    lkHeapObjsMem H w0.addrs ⋆ lkRtMetaMem cfg.base.rt w0.rm ⋆
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  have hmReh : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ RReh) m := by
    unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0
  have hOldDisj : ms.entries ≠ 0#64 →
      ms.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ms.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (ms.entries, lc) → False) ∧
      allocMapUnion cs.bufLive Fr.tcFr.allocs ms.entries = some ms.allocCap := fun hne => by
    have hbl := sfc2_bufLive_get_map slot hcs (by fperm hmem) hne
    have hblU : allocMapUnion cs.bufLive Fr.tcFr.allocs ms.entries = some ms.allocCap := by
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
          else lkExprMapInsertAfterRcLiveSpec lkDecExtCoreSpec cfg.base.rt cfg.base.pool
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
        _, hne0, _, hnone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hrc1, _, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      have hcore1 := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem]; unfold SfMapState.mem; dsimp only [RReh] at hm1
            fperm hm1)
      have hm1Ext : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
          (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore1)⟩
      have hm1Cs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hm1Ext; fperm hm1Ext)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hm1Cs
      exact hQ 2#32 H m1 (LkHeapLeOn.refl _ H) (fun _ => rfl)
        ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
          hrlp, hng, by dsimp only [Ftc] at hm1Cs; fperm hm1Cs⟩,
         headPin_of_headEq_c2 hp hM0 (by dsimp only [Ftc] at hm1Cs
                                         unfold lkTypeCheckerMem lkLocalCtxMem at hm1Cs
                                         exact ⟨_, by fperm hm1Cs⟩)⟩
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
      have hcs1 := sfc2_wf_setMap slot ms1 hcs hW1 hst1 hS1
      have hNeNotInU : allocMapUnion cs.bufLive Fr.tcFr.allocs ne = none := by
        cases h : allocMapUnion cs.bufLive Fr.tcFr.allocs ne with
        | none => rfl | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hNeNotInCs : cs.bufLive ne = none := by
        cases h : cs.bufLive ne with
        | none => rfl
        | some c => unfold allocMapUnion at hNeNotInU; rw [h] at hNeNotInU; cases hNeNotInU
      have hNeNotInA : Fr.tcFr.allocs ne = none := by
        unfold allocMapUnion at hNeNotInU; rw [hNeNotInCs] at hNeNotInU; exact hNeNotInU
      have hbl1Eq := sfc2_bufLive_swap_map slot ms1 hcs hcsMem hne0 hNeNotInCs
      obtain ⟨hdisj1, hblU1⟩ := allocMapUnion_swap_left_c2 hdisj hNeNotInA
        (fun h => sfc2_bufLive_get_map slot hcs hcsMem h) hbl1Eq
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := ms1.mem (slot.addr cfg.base.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1, RReh] at hm1 ⊢; fperm hm1)
      let w1 := lkZoneCore_cast_ext_c2 hblU1.symm w1Raw
      obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := lkZoneCore_cast_ext_fields_c2 hblU1.symm w1Raw
      have hslotRcEq : ∀ q, sfMapSlotRc ms1.es q = sfMapSlotRc ms.es q := fun q => by
        dsimp only [ms1]; rw [hrc1 q]; by_cases he0 : ms.entries = 0#64
        · rw [ite_eq_left he0, hmsW.2.2.1 he0]; rfl
        · rw [ite_eq_right he0]
      have hmapRcEq : sfTcCachesMapRc (sfSetMap cs slot ms1) = sfTcCachesMapRc cs := by
        funext q; have h := sfTcCaches_mapRc_set cs slot ms1 q; have hq := hslotRcEq q
        dsimp only [ms] at hq; omega
      have hSt1 : LkAlgRcState cfg.base.M H
          (fun q => (rcUnit dyn.head q + sfTcCachesMapRc (sfSetMap cs slot ms1) q + R_pin q +
            rcUnit ngPfx q) + rcFull cfg.R_env R q) := by
        have hEq : (fun q => (rcUnit dyn.head q + sfTcCachesMapRc (sfSetMap cs slot ms1) q +
            R_pin q + rcUnit ngPfx q) + rcFull cfg.R_env R q) =
            (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q) +
            rcFull cfg.R_env R q) := by funext q; rw [hmapRcEq]
        exact hEq ▸ hSt
      have hm1Ready : (MultiHeapInv cfg.base.rt w1.regs w1.live ⋆ lkHeapObjsMem H w1.addrs ⋆
          lkRtMetaMem cfg.base.rt w1.rm ⋆ lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
          ms1.mem (slot.addr cfg.base.st) ⋆ sfRestMapMem cs slot cfg.base.st ⋆ Ftc) m1 := by
        rw [hR1, hL1, hRm1, hA1, hDs1, hDc1]
        dsimp only [w1Raw, lkZoneCore_swap_ext, ms1]
        unfold SfMapState.mem; dsimp only [RReh, TcTail] at hm1; fperm hm1
      exact sfc2_mapInsert_after_spec w1 hFr hdisj1 hSt1 hcs1 hfl hcompat hndV hch hlp hrlp hng
        hp hM0 hkLive hvLive hent hne0 hc1 hlenLt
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
      have hbl0Eq : allocMapUnion cs.bufLive Fr.tcFr.allocs =
          allocMapUnion (sfSetMap cs slot ms).bufLive Fr.tcFr.allocs := by rw [hsetEq]
      let w0' := lkZoneCore_cast_ext_c2 hbl0Eq w0
      obtain ⟨hR0, hL0, hRm0, hA0, hDs0, hDc0⟩ := lkZoneCore_cast_ext_fields_c2 hbl0Eq w0
      have hmUnp0' : (MultiHeapInv cfg.base.rt w0'.regs w0'.live ⋆ lkHeapObjsMem H w0'.addrs ⋆
          lkRtMetaMem cfg.base.rt w0'.rm ⋆ lkDelStackMem w0'.rm [] w0'.dsRest w0'.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
          ms.mem (slot.addr cfg.base.st) ⋆ sfRestMapMem cs slot cfg.base.st ⋆ Ftc) m := by
        rw [hR0, hL0, hRm0, hA0, hDs0, hDc0]; dsimp only [TcTail] at hmUnp0; fperm hmUnp0
      exact sfc2_mapInsert_after_spec w0' hFr (by rw [hsetEq]; exact hdisj)
        (by rw [hsetEq]; exact hSt) (by rw [hsetEq]; exact hcs) hfl hcompat hndV hch hlp hrlp hng
        hp hM0 hkLive hvLive hent he0 hc0 hlenLt
        (by dsimp only [Ftc] at hmUnp0'; fperm hmUnp0') hQ

/-- **Boundary 7/16 (`mapInsert_ok`, SELF-CLOSED `SfStrictTcInvHAt → SfStrictTcInvHAt`!):**
real compiled `lk_expr_map_insert` directly in `sfFullCompiledTcEnv Ψ` preserving FULL
`SfStrictTcInvHAt` (`lkNameGenMem (st+24)` & `Fr.headPin` intact, `0` `SfMapEvictSafe`, `0` `Γrem`)!
-/
theorem sfStrict_mapInsert_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k} {slot : SfCacheSlot} {kE val m} {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE val)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_map_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, val, ()) m Q
      (fun _ _ _ _ => False) :=
  sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hMapInsRc _ _ _ _
    (sfStrict_mapInsert_spec hm hent fun r H' m' hle _ hm' => hQ r H' m' hle hm')

/-- Generic self-closed same-heap `lk_expr_map_find` spec discharge on all `5` cache slots over
`SfStrictTcInvHAt` (`lkNameGenMem` & `Fr.headPin` intact). -/
theorem sfStrict_mapFind_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k} {slot : SfCacheSlot} {e eE m} {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 →
        ∃ kP kE, LiveExprIn H kP kE ∧ kE.eqv eE = true ∧
          SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kP hit) →
      Q (hit, ()) m') :
    lkExprMapFindRcLiveSpec (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨hmsW, _, hmsS⟩ := sfc2_getMap_wf slot hcs; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    sfRestMapMem cs slot cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 ⋆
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
  have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
    ⟨w0.nd, w0.domH, hSt.2.2.1, fun p o hp0 =>
      let hw := w0.objWf p o (Or.inl hp0)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hSt.2.2.2.2.2.1 p o hp0,
       hw.2.2.2.2.2.2⟩⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  have hKeyEx : ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H ent.key ke :=
    fun ent hmE hsE => (sfc2_slot_entryOk_exprs slot (hmsS ent hmE hsE)).1
  refine ⟨cfg.base.M, H, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs, ms.entries, ms.cap, ms.len,
    ms.es, ms.allocCap, Ftail, mR, hwf0, sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      have hex := hKeyEx ent hmE hsE; dsimp only [keyOf]; rw [dite_eq_left hex]
      exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 := { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
  have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
  rw [hsetEq] at h3
  have hmInv' : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m' :=
    ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp,
      hrlp, hng, by fperm h3⟩,
     headPin_of_headEq_c2 hp hM0 (by unfold lkTypeCheckerMem lkLocalCtxMem at h3
                                     exact ⟨_, by fperm h3⟩)⟩
  refine hQ ret m' hmInv' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · have hex := hKeyEx ent hmE hsE
    exact ⟨ent.key, keyOf ent.key, by dsimp only [keyOf]; rw [dite_eq_left hex]
                                      exact Classical.choose_spec hex, heqv, hmsS ent hmE hsE⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_psetInsert_ok
#assert_std3 sfStrict_mapInsert_spec
#assert_std3 sfStrict_mapInsert_ok
#assert_std3 sfStrict_mapFind_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
