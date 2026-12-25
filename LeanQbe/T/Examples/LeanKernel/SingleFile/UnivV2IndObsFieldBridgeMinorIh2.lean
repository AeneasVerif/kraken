/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinorBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — `lk_v2_ind_build_minor` Stage C (IH Loop)
  (`SingleFile/UnivV2IndObsFieldBridgeMinorIh2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Stage-C IH-Loop Walker (`v2Obs_bm_ihLoop_inert_walk`):**
   constructively walks `v2IndBuildMinorIhLoop` (`lk_v2_ind_tc_infer` + `lk_v2_ind_tc_whnf` +
   `v2Obs_bm_xsLoop_inert_walk` + `v2Obs_validAppOut_walk` + `v2IndBuildMinorIhVal` +
   `v2Obs_ihBase_tr_real` + `v2IndBuildMinorIhCln`) directly into `v2Obs_bm_tail_inert_walk`
   with **ZERO `hFieldBr` and ZERO semantic TC hypotheses**!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeMinorIh2 leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open TypeChecker.LocalCtxProofs
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeCheckCtorsBase
open UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorTail UnivV2IndObsFinalCloseBuildMinorStage
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnf2 UnivV2IndObsFieldBridgeC1
open UnivV2IndObsFieldBridgeClean UnivV2IndObsFieldBridgeRecArg UnivV2IndObsFieldBridgeMinorIh
open scoped LeanQbe.T.FC

private theorem bmi2_bv64_mul8 (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_ofNat])

private theorem bmi2_vv_write_pre
    {st rt pool envRaw stRaw lh5 ln5 nparams indName indConst ngPfx ng5 nindices
      levels recNm mC nMin tmpFv capp cur nbu nv vi lh0 : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs' lctxN5 : List (BitVec 64)}
    {H7 : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m7 : Mem 64} {kCont : Mem 64 → Prop}
    (hvvLt : nv.toNat < vv.length) (hnv1 : (nv + 1#64).toNat = nv.toNat + 1)
    (hPre7 : v2IndTcPre st rt pool envRaw stRaw lh5 ln5 te H7 ext ed0 td lctxN5
      (bagAdd (v2BagOfOptPtr vi) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng5 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m7)
    (hk : ∀ m8, v2IndTcPre st rt pool envRaw stRaw lh5 ln5 te H7 ext ed0 td lctxN5
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nv + 1#64).toNat (vv.set nv.toNat vi))
          (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng5 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv (vv.set nv.toNat vi)
          xs' F)) m8 → kCont m8) :
    v2Wr64 (st + 3632#64 + nv * 8#64) vi kCont m7 := by
  have hAddrVv : st + 3632#64 + nv * 8#64 = st + 3632#64 + BitVec.ofNat 64 (nv.toNat * 8) :=
    congrArg (st + 3632#64 + ·) (bmi2_bv64_mul8 nv)
  obtain ⟨Rvv, hVv1, hVv2⟩ := v2Obs_array64_split_idx vv (st + 3632#64) nv.toNat hvvLt vi
  have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
  let Rwr : Mem 64 → Prop :=
    Rvv ⋆ LkTwoZoneExtInv rt H7 LkPersistMap.empty ext ⋆
    td.mem (H7, ext) stRaw rt pool envRaw ⋆ ed0.mem (H7, ext) envRaw ⋆
    cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh5 ln5 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng5 ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
    array64 (st + 3120#64) uv ⋆ array64 (st + 4144#64) xs' ⋆ F
  refine ⟨vv[nv.toNat]'hvvLt, Rwr, ?_, fun m8 hm8 => ?_⟩
  · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm7
    rw [hVv1] at hm7; rw [hAddrVv]; dsimp only [Rwr]; fperm hm7
  rw [hAddrVv] at hm8
  let vv1 := vv.set nv.toNat vi
  have hBagVv1 : bagAdd (v2BagOfOptPtr vi) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) =
      bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nv + 1#64).toNat vv1) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    funext q; rw [hnv1]
    have hSet := v2_bagOfArrPrefix_set_append (arr := vv) (n := nv.toNat) (x := vi) hvvLt q
    simp only [vv1, bagAdd] at hSet ⊢; omega
  have hDomVv : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh5 ln5 te
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng5 nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv1 xs' F)) mx →
      (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh5 ln5 te
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng5 nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m0 →
        q ∈ m0) → q ∈ mx := fun q mx hmx h0 =>
    v2Obs_cell64_dom_eq (st + 3632#64 + BitVec.ofNat 64 (nv.toNat * 8)) (vv[nv.toNat]'hvvLt) vi
      (F := Rvv ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh5 ln5 pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng5 ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) ta ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
        cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
        array64 (st + 528#64) minors ⋆ array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆
        array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆ array64 (st + 4144#64) xs' ⋆
        F) mx
      (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hmx
          dsimp only [vv1] at hmx; rw [hVv2] at hmx; fperm hmx)
      fun mA hmA => h0 mA (by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; rw [hVv1]; fperm hmA)
  have hSpl8 := v2Obs_extSplit_dom_eq hPre7.2.2.2.2.2.2.2.2.2.1 hDomVv
  exact hk m8 ⟨hPre7.1, hPre7.2.1, hPre7.2.2.1, hPre7.2.2.2.1, hPre7.2.2.2.2.1, hPre7.2.2.2.2.2.1,
    hPre7.2.2.2.2.2.2.1, hPre7.2.2.2.2.2.2.2.1, hBagVv1 ▸ hPre7.2.2.2.2.2.2.2.2.1, hSpl8,
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H7) (rt := rt) (pool := pool)
      hSpl8 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
       rw [hVv2]; dsimp only [Rwr] at hm8; fperm hm8⟩

private theorem bmi2_cln_vv_upd {HXs H5 H7 : LkHeapMap} {td : LkDecodeTcStateData}
    {ed0 : LkDecodeEnvData} {xsH lh5 nv vi capp cur nbu lh0 ngPfx : BitVec 64}
    {bu vv lctxXs lctxN5 : List (BitVec 64)} {rest : Bag}
    {vFids : List LkName} {fidNew : LkName} {vDomEs : List LkExpr} {viTyE : LkExpr} {t : Nat}
    (hLctx5 : LiveLctxChainMemSafe H5 lctxN5 lh5) (hvi0 : vi ≠ 0#64)
    (hVFidsL : vFids.length = t) (hVDomL : vDomEs.length = t) (hnvEq : nv.toNat = t)
    (hnv1 : (nv + 1#64).toNat = nv.toNat + 1)
    (hLeXs7 : LkHeapLeOn (HeapReach HXs (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat
        vv)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs H7)
    (hLe57 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh5) (bagAdd (v2BagOfOptPtr vi) (bagAdd (v2BagOfOptPtr capp)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
          (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))))) H5 H7)
    (hLh5R : lh5 ≠ 1#64 → HeapReach H5 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh5) (bagAdd (v2BagOfOptPtr vi) (bagAdd (v2BagOfOptPtr capp)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
          (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))))) lh5)
    (hLiftTyXs7 : ∀ f ty, v2ObsLctxFvarTy HXs lctxXs f ty → v2ObsLctxFvarTy H7 lctxN5 f ty)
    (hViL5 : LiveExprIn H5 vi (.fvar fidNew)) (hViTy5 : v2ObsLctxFvarTy H5 lctxN5 fidNew viTyE)
    (hVvXs : ∀ k (_hk : k < nv.toNat) (hkl : k < vv.length) (hkf : k < vFids.length)
        (hkd : k < vDomEs.length),
      LiveExprIn HXs (vv[k]'hkl) (.fvar (vFids[k]'hkf)) ∧
      v2ObsLctxFvarTy HXs lctxXs (vFids[k]'hkf) (vDomEs[k]'hkd)) :
    ∀ k (_hk : k < (nv + 1#64).toNat) (hkl : k < (vv.set nv.toNat vi).length)
      (hkf : k < (vFids ++ [fidNew]).length) (hkd : k < (vDomEs ++ [viTyE]).length),
      LiveExprIn H7 ((vv.set nv.toNat vi)[k]'hkl) (.fvar ((vFids ++ [fidNew])[k]'hkf)) ∧
      v2ObsLctxFvarTy H7 lctxN5 ((vFids ++ [fidNew])[k]'hkf) ((vDomEs ++ [viTyE])[k]'hkd) := by
  intro k hk hkl hkf hkd
  let vv1 := vv.set nv.toNat vi
  by_cases hklt : k < nv.toNat
  · have hget : vv1[k]'hkl = vv[k]'(by simp at hkl; exact hkl) :=
      List.getElem_set_ne (by omega) hkl
    obtain ⟨hL, hTy⟩ := hVvXs k hklt (by simp at hkl; exact hkl) (by omega) (by omega)
    have hne := (v2Obs_liveExpr_ctor_s1 hL).1
    rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact ⟨liveExprIn_mono_on hLeXs7 (heapClosed_reach HXs _) (TwoZoneReach.root (by
        have hpos := v2Obs_bagOfArrPrefix_pos hklt (by simp at hkl; exact hkl) hne
        simp only [rcSupp, bagAdd]; omega)) hL,
      hLiftTyXs7 _ _ hTy⟩
  · have hke : k = nv.toNat := by omega
    subst hke
    have hget : vv1[nv.toNat]'hkl = vi := List.getElem_set_self hkl
    rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [hVFidsL, hVDomL, hnvEq, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨liveExprIn_mono_on hLe57 (heapClosed_reach H5 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hvi0, ↓reduceIte, bagSingle]; omega)) hViL5,
      v2ObsLctxFvarTy_mono hLe57 hLctx5 hLh5R hViTy5⟩

private theorem bmi2_cln_vnm0_dec {Γc : Env}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng0 ngStart ng nindices
      levels recNm mC nMin tmpFv capp cur nbu nv xsH xsNum viTy : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs' lctxXs : List (BitVec 64)}
    {H0 H4 : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {pfxNm : LkName} {lkenv4 : LkEnv} {F : Mem 64 → Prop} {m4 : Mem 64}
    {kCont : Mem 64 → Prop}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hviNe : viTy ≠ 0#64) (hxs'L : xs'.length = 32)
    (hngU : ng.toNat ≤ ngStart.toNat + 32) (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe04 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H4)
    (hSlot4 : v2ObsEnvSlotsMatch H4 ed0 lkenv4) (hAllCd4 : v2ObsLctxAllCdecl H4 lctxXs)
    (hFr4 : v2ObsLctxFreshAt pfxNm ng H4 lctxXs) (hNd4 : v2ObsLctxNoDup H4 lctxXs)
    (hRdy4 : v2ObsTcCachesReadyAt pfxNm ng H4 envRaw ed0 lctxXs td)
    (hPre4' : v2IndTcPre st rt pool envRaw stRaw xsH xsNum te H4 ext ed0 td lctxXs
      (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m4)
    (hBreak : ∀ (ln' ng' : BitVec 64) (te' : BitVec 32) (xs'' : List (BitVec 64))
      (H' : LkHeapMap) (m' : Mem 64),
      xs''.length = 32 → ng'.toNat ≤ ngStart.toNat + 33 → ng0.toNat ≤ ng'.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
      v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxXs →
      v2ObsLctxFreshAt pfxNm ng' H' lctxXs → v2ObsLctxNoDup H' lctxXs →
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxXs td →
      v2IndTcPre st rt pool envRaw stRaw xsH ln' te' H' ext ed0 td lctxXs
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs'' F)) m' →
      kCont m') :
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, viTy, ()) (fun _ m5 => kCont m5) m4 := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))
  refine ⟨_, v2_pos_dec_extra_step hDec hviNe hPre4' fun _ H5 m5 hLe45 hPre5 => ?_,
    fun _ _ h => h⟩
  have hLe05 := LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
    (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe04 (fun _ hx => TwoZoneReach.root hx) p hp))
  have hXsR4 : xsH ≠ 1#64 → HeapReach H4 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr xsH) Riter)))) xsH := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hPre4'.2.2.2.2.2.2.2.1 hne)
  exact hBreak xsNum ng te xs' H5 m5 hxs'L (by omega) hngGe hLe05
    (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr xsH) Riter))
      hPre4'.2.2.2.1 hPre5.2.2.2.2.2.2.2.2.1.1.1 (hLe45.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot4)
    (v2Obs_lctxAllCdecl_mono hLe45 hPre4'.2.2.2.2.2.2.2.1 hXsR4 hAllCd4)
    (v2ObsLctxFreshAt_mono hLe45 hPre5.2.2.2.2.2.2.2.2.1.1.1 hPre4'.2.2.2.2.2.2.2.1 hXsR4
      (Nat.le_refl _) hFr4)
    (v2ObsLctxNoDup_mono hLe45 hPre5.2.2.2.2.2.2.2.2.1.1.1 hPre4'.2.2.2.2.2.2.2.1 hXsR4 hNd4)
    (v2Obs_tcCachesReadyAt_mono (R := Riter) hPre4'.2.2.2.2.1 hPre4'.2.2.2.2.2.2.2.1
      hPre5.2.2.2.2.2.2.2.2.1.1.1 hLe45 (Nat.le_refl _) hRdy4) hPre5

/-! ## 1. `v2IndBuildMinorIhCln` Walker (`bmi2_ihCln_inert_walk`) -/

private theorem bmi2_ihCln_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {vC : VInductCtor}
    {parFids minFids bFids vFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs vDomEs : List LkExpr} {ihBs : List UInt8}
    {recArgs recIdxs : List VExpr} {r t j : Nat}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng0 ngStart ng nindices
      levels recNm mC nMin tmpFv ihStr cur nbu capp nv uI xsH xsNum uTy nXs lh ln viTy :
      BitVec 64} {te rc2 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxXs lctxN : List (BitVec 64)}
    {H0 HXs H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {viTyE : LkExpr} {F : Mem 64 → Prop}
    {onNext onBreak : BitVec 64 → BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hbuL : bu.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32) (hnXsLe : nXs.toNat ≤ 32) (hnvLt : nv.toNat < 64) (hnvEq : nv.toNat = t)
    (hngB : ngStart.toNat + 33 ≤ ng0.toNat + 20000) (hng0B : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngSGe : ng0.toNat ≤ ngStart.toNat) (hngGe : ngStart.toNat ≤ ng.toNat)
    (hngU : ng.toNat + (if rc2 = 0#32 then 1 else 0) ≤ ngStart.toNat + 33)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLeXs : LkHeapLeOn (HeapReach HXs (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs H)
    (hLctxXs : LiveLctxChainMemSafe HXs lctxXs xsH) (hSubXs : ∀ p ∈ lctxXs, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4) (hAllCdXs : v2ObsLctxAllCdecl HXs lctxXs)
    (hFrXs : v2ObsLctxFreshAt pfxNm ngStart HXs lctxXs) (hNdXs : v2ObsLctxNoDup HXs lctxXs)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIh0 : LiveStrIn H0 ihStr ihBs)
    (hIhR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hrLt : r < nbu.toNat) (hnbuEq : nbu.toNat = vC.fields.length) (hnbuLe : nbu.toNat ≤ 64)
    (hBFidsL : bFids.length = vC.fields.length) (hBDomL : bDomEs.length = vC.fields.length)
    (hVFidsL : vFids.length = t) (hVDomL : vDomEs.length = t)
    (huIEq : uI = bu[r]'(by omega))
    (hBuXs : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length), LiveExprIn HXs (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy HXs lctxXs (bFids[k]'hkf) (bDomEs[k]'hkd))
    (hVvXs : ∀ k (_hk : k < nv.toNat) (hkl : k < vv.length) (hkf : k < vFids.length)
        (hkd : k < vDomEs.length), LiveExprIn HXs (vv[k]'hkl) (.fvar (vFids[k]'hkf)) ∧
      v2ObsLctxFvarTy HXs lctxXs (vFids[k]'hkf) (vDomEs[k]'hkd))
    (hViErr : rc2 ≠ 0#32 → viTy = 0#64) (hViOk : rc2 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      viTy ≠ 0#64 ∧ LiveExprIn H viTy viTyE ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt viTyE
        (((vd.ihBase vC.fields.length r recArgs 0 recIdxs).liftN t 0).liftN j
          (vC.fields.length + t)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
        (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr xsH)
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hBreak : ∀ (ln' ng' : BitVec 64) (te' rc' : BitVec 32) (xs' : List (BitVec 64))
      (H' : LkHeapMap) (m' : Mem 64),
      rc' ≠ 0#32 → xs'.length = 32 → ng'.toNat ≤ ngStart.toNat + 33 → ng0.toNat ≤ ng'.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
      v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxXs →
      v2ObsLctxFreshAt pfxNm ng' H' lctxXs → v2ObsLctxNoDup H' lctxXs →
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxXs td →
      v2IndTcPre st rt pool envRaw stRaw xsH ln' te' H' ext ed0 td lctxXs
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m' →
      onBreak nv rc' m')
    (hNext :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      ∀ (nv' lh' ln' ng' : BitVec 64) (te' rc' : BitVec 32)
        (vv' xs' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (m' : Mem 64),
        vv'.length = 64 → xs'.length = 32 →
        ng'.toNat ≤ ngStart.toNat + 33 → ng0.toNat ≤ ng'.toNat →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
        (∀ p ∈ lctxXs, p ∈ lctxN') →
        v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxN' td →
        (rc' ≠ 0#32 → nv' = nv ∧ lh' = xsH ∧ lctxN' = lctxXs) →
        (rc' = 0#32 → nv' = nv + 1#64 ∧
          ∃ fidNew, lctxN' = lh' :: lctxXs ∧
            (∀ fid' ty', v2ObsLctxFvarTy HXs lctxXs fid' ty' → fid' ≠ fidNew) ∧
            (∀ f ty, v2ObsLctxFvarTy HXs lctxXs f ty → v2ObsLctxFvarTy H' lctxN' f ty) ∧
            (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
                (hkd : k < bDomEs.length),
              LiveExprIn H' (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
              v2ObsLctxFvarTy H' lctxN' (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
            (∀ k (_hk : k < nv'.toNat) (hkl : k < vv'.length)
                (hkf : k < (vFids ++ [fidNew]).length) (hkd : k < (vDomEs ++ [viTyE]).length),
              LiveExprIn H' (vv'[k]'hkl) (.fvar ((vFids ++ [fidNew])[k]'hkf)) ∧
              v2ObsLctxFvarTy H' lctxN' ((vFids ++ [fidNew])[k]'hkf) ((vDomEs ++ [viTyE])[k]'hkd)) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt viTyE
              (((vd.ihBase vC.fields.length r recArgs 0 recIdxs).liftN t 0).liftN j
                (vC.fields.length + t)) ∧
            LkHeapLeOn (HeapReach HXs (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
              (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                  (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) HXs H') →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext ed0 td lctxN'
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv'.toNat vv') (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv' xs' F)) m' →
        onNext nv' rc' m') :
    v2IndBuildMinorIhCln Γc st rt ihStr uI xsH xsNum nv uTy nXs onNext onBreak viTy rc2 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Riter := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))
  let RxsE := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH) Riter)
  unfold v2IndBuildMinorIhCln
  refine v2Obs_bm_decOpt_step hDec hPre fun H1 m1 hLe1 hPre1 => ?_
  let Fxs := cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
    array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ F
  have hPre1Xs : v2IndTcPre st rt pool envRaw stRaw lh ln te H1 ext ed0 td lctxN
      (bagAdd (v2BagOfArrPrefix nXs.toNat xs) (bagAdd (v2BagOfOptPtr viTy)
        (bagAdd (v2BagOfOptPtr xsH) Riter))) (array64 (st + 4144#64) xs ⋆ Fxs) m1 := by
    have hEqF : v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F) =
        (array64 (st + 4144#64) xs ⋆ Fxs) := by
      funext mx; apply propext; dsimp only [Fxs]; unfold v2IndPosExtraMem v2RecBuildExtraMem
      constructor <;> intro hm <;> fperm hm
    exact hEqF ▸ hPre1
  refine v2Obs_bm_decArr_step hDecArr (by omega) (by omega) hPre1Xs fun xs' H2 m2 hxs'L hLe2
    hPre2Xs => ?_
  have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh ln te H2 ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr viTy) Riter))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F)) m2 := by
    have hEqF : (array64 (st + 4144#64) xs' ⋆ Fxs) =
        v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs' F) := by
      funext mx; apply propext; dsimp only [Fxs]; unfold v2IndPosExtraMem v2RecBuildExtraMem
      constructor <;> intro hm <;> fperm hm
    exact v2_pos_tcPre_rebag (fun q => by simp only [Riter, Rkeep0, bagAdd]; omega) (hEqF ▸ hPre2Xs)
  have hLeH2 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr xsH) Riter)))))) H H2 :=
    LkHeapLeOn.trans (hLe1.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLe2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe1.anti fun p' hp' => heapReach_mono_roots
            (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hp')
          (fun _ hx => TwoZoneReach.root hx) p hp))
  have hXsR : xsH ≠ 1#64 → HeapReach HXs (rcSupp RxsE) xsH := fun hne =>
    heapReach_mono_roots (fun q hq => by
      simp only [RxsE, Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hLctxXs hne)
  have hLeXs2 : LkHeapLeOn (HeapReach HXs (rcSupp RxsE)) HXs H2 :=
    LkHeapLeOn.trans hLeXs (hLeH2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HXs _) hLeXs (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLctxXs_H : LiveLctxChainMemSafe H lctxXs xsH := by
    cases hLctxXs with
    | nil => exact .nil
    | cons h1 hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLeXs (heapClosed_reach HXs _)
        (hXsR (fun h => by subst h; exact absurd hc.2.1 (by decide))) (.cons h1 hc hent htl)
  have hLctxXs_2 : LiveLctxChainMemSafe H2 lctxXs xsH := by
    cases hLctxXs with
    | nil => exact .nil
    | cons h1 hc hent htl =>
      exact liveLctxChainMemSafe_mono_on hLeXs2 (heapClosed_reach HXs _)
        (hXsR (fun h => by subst h; exact absurd hc.2.1 (by decide))) (.cons h1 hc hent htl)
  refine v2Obs_bm_restore_lctx_step hDec hLctxXs_2 hPre2 fun H3 m3 hLe23 hPre3 => ?_
  have hLeH3 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr xsH) Riter)))))) H H3 :=
    LkHeapLeOn.trans hLeH2 (hLe23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH2 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H3 :=
    LkHeapLeOn.trans hLe0 (hLeH3.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLeXs3 : LkHeapLeOn (HeapReach HXs (rcSupp RxsE)) HXs H3 :=
    LkHeapLeOn.trans hLeXs2 (hLe23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RxsE, Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HXs _) hLeXs2 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hSlot3 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr viTy)
    (bagAdd (v2BagOfOptPtr xsH) Riter))) hPre.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1
    (hLeH3.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
  have hAllCd3 := v2Obs_lctxAllCdecl_mono hLeXs3 hLctxXs hXsR hAllCdXs
  have hFr3 := v2ObsLctxFreshAt_mono hLeXs3 hPre3.2.2.2.2.2.2.2.2.1.1.1 hLctxXs hXsR hngGe hFrXs
  have hNd3 := v2ObsLctxNoDup_mono hLeXs3 hPre3.2.2.2.2.2.2.2.2.1.1.1 hLctxXs hXsR hNdXs
  have hRdy3 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr viTy) Riter)
    hPre.2.2.2.2.1 hLctxXs_H hPre3.2.2.2.2.2.2.2.2.1.1.1
    (hLeH3.anti fun q hq => heapReach_mono_roots
      (fun x hx => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) (Nat.le_refl _)
    (v2Obs_tcCachesReadyAt_sub hSubXs (Nat.le_refl _) hRdy)
  by_cases hrc2 : rc2 = 0#32
  · rw [ite_eq_left hrc2]
    obtain ⟨hviNe, hviL, hviTr⟩ := hViOk hrc2
    have hviL3 := liveExprIn_mono_on hLeH3 (heapClosed_reach H _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hviNe, ↓reduceIte, bagSingle]; omega)) hviL
    obtain ⟨huILXs, huITyXs⟩ := hBuXs r hrLt (by omega) (by omega) (by omega)
    rw [← huIEq] at huILXs
    have huINe : uI ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 huILXs).1
    have huIRXs : HeapReach HXs (rcSupp RxsE) uI := TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos hrLt (by
        omega : r < bu.length) (by rw [← huIEq]; exact huINe)
      rw [← huIEq] at hpos; simp only [RxsE, Riter, rcSupp, bagAdd]; omega)
    have huIL3 := liveExprIn_mono_on hLeXs3 (heapClosed_reach HXs _) huIRXs huILXs
    have huITy3 := v2ObsLctxFvarTy_mono hLeXs3 hLctxXs hXsR huITyXs
    have huIMem3 : v2FvarInLctx H3 lctxXs (bFids[r]'(by omega)) := by
      obtain ⟨p, dp, np, ip, fp, up, tp, idx, un', bi', hp, hcP, hcD, hIdx, hFp, hUn, hTy⟩ := huITy3
      exact ⟨p, dp, np, hp, hcP, Or.inl ⟨ip, fp, up, tp, idx, un', _, bi', hcD, hIdx, hFp, hUn,
        hTy⟩⟩
    obtain ⟨fidP, hfidL3, hedFid3, hGetFid3⟩ := v2_fvar_id_get (rt := rt) huIL3
    have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hPre3.2.2.2.2.2.2.2.2.2.2.2)
      hPre3.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun f mx => f = fidP ∧ mx = m3) hGet
      (hGetFid3 m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun f mx ⟨hf, hmx⟩ => ?_
    cases hf; cases hmx
    have huIR3 : HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
        (bagAdd (v2BagOfOptPtr viTy) Riter))))) uI := TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos hrLt (by
        omega : r < bu.length) (by rw [← huIEq]; exact huINe)
      rw [← huIEq] at hpos; simp only [Riter, rcSupp, bagAdd]; omega)
    refine ⟨_, v2_rec_lctx_find_decl_step hFindD hPre3 hfidL3 (TwoZoneReach.step huIR3 hedFid3)
      huIMem3 fun dp _ hdpEnt hdpR => ?_, fun _ _ h => h⟩
    refine ⟨_, hUserNm (dp, ()) m3 _ _ (v2_ldecl_user_name_of_entry hLh3 hdpEnt
      fun unP un hunL hedUn => ?_), fun _ _ h => h⟩
    have hih3 := liveStrIn_mono_on hLe03
      (heapReach_mono_roots (fun q hq => by
        simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIhR0)
      hIh0
    have hihR3 : HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr xsH)
        (bagAdd (v2BagOfOptPtr viTy) Riter))))) ihStr :=
      heapReach_mono_roots (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe03.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) ihStr hIhR0)
    refine ⟨_, v2_rec_name_append_after_step hAppAft hPre3 hunL
      (TwoZoneReach.step (heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hdpR) hedUn)
      hih3 hihR3 fun vnm H4 m4 hLe34 hvnmL hPre4 => ?_, fun _ _ h => h⟩
    have hLe04 := LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Riter, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hLeXs4 := LkHeapLeOn.trans hLeXs3 (hLe34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RxsE, Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach HXs _) hLeXs3 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hXsR3 : xsH ≠ 1#64 → HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr viTy) Riter))))) xsH := fun hne =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre3.2.2.2.2.2.2.2.1 hne)
    have hSlot4 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr xsH)
      (bagAdd (v2BagOfOptPtr viTy) Riter))) hPre3.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1.1.1
      (hLe34.anti fun q hq => heapReach_mono_roots
        (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot3
    have hAllCd4 := v2Obs_lctxAllCdecl_mono hLe34 hPre3.2.2.2.2.2.2.2.1 hXsR3 hAllCd3
    have hFr4 := v2ObsLctxFreshAt_mono hLe34 hPre4.2.2.2.2.2.2.2.2.1.1.1 hPre3.2.2.2.2.2.2.2.1
      hXsR3 (Nat.le_refl _) hFr3
    have hNd4 := v2ObsLctxNoDup_mono hLe34 hPre4.2.2.2.2.2.2.2.2.1.1.1 hPre3.2.2.2.2.2.2.2.1
      hXsR3 hNd3
    have hRdy4 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr viTy) Riter)
      hPre3.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1.1.1 hLe34 (Nat.le_refl _) hRdy3
    have hviL4 := liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hviNe, ↓reduceIte, bagSingle]; omega)) hviL3
    dsimp only; by_cases hvnm0 : vnm = 0#64
    · rw [ite_eq_left hvnm0]
      exact bmi2_cln_vnm0_dec (ngStart := ngStart) hDec hviNe (hxs'L.trans hxsL)
        (by simp only [hrc2, ↓reduceIte] at hngU; omega) (by omega) hLe04 hSlot4 hAllCd4 hFr4 hNd4
        hRdy4 (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr viTy) Riter) (fun q => by
          subst hvnm0; simp only [Riter, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte,
            bagEmpty]; omega) hPre4)
        (fun ln' ng' te' xs'' H' m' => hBreak ln' ng' te' 15#32 xs'' H' m' (by decide))
    · rw [ite_eq_right hvnm0]
      have hPfx4 := liveNameIn_mono_on hLe04 (heapClosed_reach H0 _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx0
        simp only [RkeepE0, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]
        omega)) hPfx0
      have hPre4' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr vnm) (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr capp)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nv.toNat vv)
            (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest))))))))
        (fun q => by simp only [Riter, Rkeep0, bagAdd]; omega) hPre4
      refine v2Obs_bm_mkCdeclExact_step hMkCd hst192 (by rw [ite_eq_left hrc2] at hngU; omega)
        hPfx4 hSlot4 hAllCd4 hFr4 hNd4 hRdy4 (hvnmL hvnm0) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hvnm0, ↓reduceIte, bagSingle]; omega))
        hviL4 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hviNe, ↓reduceIte, bagSingle]; omega))
        hPre4' fun vi lh5 ln5 ng5 H5 lctxN5 m5 hLe45 hng5 hSlot5 hAllCd5 hFr5 hNd5 hRdy5
          h0f hne5 hPre5 => ?_
      refine ⟨_, v2_pos_dec_extra_step hDec hvnm0
        (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr vnm)
          (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr vi) Riter)))
          (fun q => by simp only [Riter, Rkeep0, bagAdd]; omega) hPre5)
        fun _ H6 m6 hLe56 hPre6 => ?_, fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hviNe hPre6 fun _ H7 m7 hLe67 hPre7 => ?_,
        fun _ _ h => h⟩
      let R5 := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh5)
        (bagAdd (v2BagOfOptPtr vi) Riter)))
      have hLe56' : LkHeapLeOn (HeapReach H5 (rcSupp R5)) H5 H6 := hLe56.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [R5, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hLe57 : LkHeapLeOn (HeapReach H5 (rcSupp R5)) H5 H7 := LkHeapLeOn.trans hLe56'
        (hLe67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [R5, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H5 _) hLe56'
            (fun _ hx => TwoZoneReach.root hx) p hp))
      have hLe07 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H7 := by
        have h05 := LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe04 (fun _ hx => TwoZoneReach.root hx)
            p hp))
        exact LkHeapLeOn.trans h05 (hLe57.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [R5, Riter, RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) h05 (fun _ hx => TwoZoneReach.root hx) p
            hp))
      have hLh5R : lh5 ≠ 1#64 → HeapReach H5 (rcSupp R5) lh5 := fun hne => heapReach_mono_roots
        (fun q hq => by simp only [R5, rcSupp, bagAdd] at hq ⊢; omega)
        (v2Obs_bm_lctx_lh_reach hPre5.2.2.2.2.2.2.2.1 hne)
      have hSlot7 := v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh5)
        (bagAdd (v2BagOfOptPtr vi) Riter))) hPre5.2.2.2.1 hPre7.2.2.2.2.2.2.2.2.1.1.1
        (hLe57.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [R5, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot5
      have hAllCd7 := v2Obs_lctxAllCdecl_mono hLe57 hPre5.2.2.2.2.2.2.2.1 hLh5R hAllCd5
      have hFr7 := v2ObsLctxFreshAt_mono hLe57 hPre7.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1
        hLh5R (Nat.le_refl _) hFr5
      have hNd7 := v2ObsLctxNoDup_mono hLe57 hPre7.2.2.2.2.2.2.2.2.1.1.1 hPre5.2.2.2.2.2.2.2.1
        hLh5R hNd5
      have hRdy7 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr vi) Riter)
        hPre5.2.2.2.2.1 hPre5.2.2.2.2.2.2.2.1 hPre7.2.2.2.2.2.2.2.2.1.1.1 hLe57 (Nat.le_refl _)
          hRdy5
      have hng5Bd : ng5.toNat ≤ ngStart.toNat + 33 := by
        rw [ite_eq_left hrc2] at hngU; rcases hng5 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hng5Ge : ng0.toNat ≤ ng5.toNat := by
        rcases hng5 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hvi0 : vi = 0#64
      · subst hvi0; rw [ite_eq_left rfl]; obtain ⟨hlh5Eq, hlctx5Eq⟩ := h0f rfl
        exact hBreak ln5 ng5 te 15#32 xs' H7 m7 (by decide) (hxs'L.trans hxsL) hng5Bd hng5Ge hLe07
          hSlot7 (hlctx5Eq ▸ hAllCd7) (hlctx5Eq ▸ hFr7) (hlctx5Eq ▸ hNd7) (hlctx5Eq ▸ hRdy7)
          (hlh5Eq ▸ hlctx5Eq ▸ v2_pos_tcPre_rebag (R2 := Riter) (fun q => by
            simp only [Riter, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre7)
      · rw [ite_eq_right hvi0]
        obtain ⟨_, hViL5, hPush5, _, hViTy5, hNotOld5⟩ := hne5 hvi0
        let fidNew : LkName := .num pfxNm ng.toNat
        have hvvLt : nv.toNat < vv.length := by omega
        have hnv1 : (nv + 1#64).toNat = nv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        let vv1 := vv.set nv.toNat vi
        refine bmi2_vv_write_pre hvvLt hnv1 hPre7 fun m8 hPre8 => ?_
        have hLeXs5 : LkHeapLeOn (HeapReach HXs (rcSupp RxsE)) HXs H5 :=
          LkHeapLeOn.trans hLeXs4 (hLe45.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RxsE, Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach HXs _) hLeXs4
              (fun _ hx => TwoZoneReach.root hx) p hp))
        have hLiftXs5 : ∀ p, HeapReach HXs (rcSupp RxsE) p →
            HeapReach H5 (rcSupp R5) p := fun p hp =>
          heapReach_mono_roots (fun q hq => by simp only [R5, rcSupp, bagAdd] at hq ⊢; omega)
            (v2Obs_p5_lift_lctx_push (R1 := bagAdd ed0.bag Riter)
              (R2 := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr vi) Riter)))
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              hPre4'.2.2.2.2.2.2.2.1 hPush5 hPre5.2.2.2.2.2.2.2.1
              (hLe45.anti fun q hq => heapReach_mono_roots
                (fun x hx => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq) p
              (heapReach_mono_roots (fun q hq => by
                simp only [RxsE, Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach HXs _) hLeXs4
                  (fun _ hx => TwoZoneReach.root hx) p hp)))
        have hLeXs7 : LkHeapLeOn (HeapReach HXs (rcSupp RxsE)) HXs H7 :=
          LkHeapLeOn.trans hLeXs5 (hLe57.anti hLiftXs5)
        have hLiftTyXs7 : ∀ f ty, v2ObsLctxFvarTy HXs lctxXs f ty →
            v2ObsLctxFvarTy H7 lctxN5 f ty := fun f ty hty =>
          v2ObsLctxFvarTy_mono hLe57 hPre5.2.2.2.2.2.2.2.1 hLh5R
            (v2Obs_p5_lctxFvarTy_push hLe45 hPre4'.2.2.2.2.2.2.2.1
              (fun hne => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (v2Obs_bm_lctx_lh_reach hPre4'.2.2.2.2.2.2.2.1 hne)) hPush5
              (v2ObsLctxFvarTy_mono hLeXs4 hLctxXs hXsR hty))
        exact hNext (nv + 1#64) lh5 ln5 ng5 te 0#32 vv1 xs' lctxN5 H7 m8 (by simp [vv1, hvvL])
          (hxs'L.trans hxsL) hng5Bd hng5Ge hLe07 (fun p hp => by
            rw [hPush5]; exact List.mem_cons_of_mem _ hp)
          hSlot7 hAllCd7 hFr7 hNd7 hRdy7 (fun h => absurd rfl h)
          (fun _ => ⟨rfl, fidNew, hPush5,
            fun fid' ty' h0 => hNotOld5 fid' ty' (v2ObsLctxFvarTy_mono hLeXs4 hLctxXs hXsR h0),
            hLiftTyXs7,
            fun k hk hkl hkf hkd =>
              let ⟨hL, hTy⟩ := hBuXs k hk hkl hkf hkd
              let hne := (v2Obs_liveExpr_ctor_s1 hL).1
              ⟨liveExprIn_mono_on hLeXs7 (heapClosed_reach HXs _) (TwoZoneReach.root (by
                  have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
                  simp only [RxsE, Riter, rcSupp, bagAdd]; omega)) hL,
               hLiftTyXs7 _ _ hTy⟩,
            bmi2_cln_vv_upd (td := td) (ed0 := ed0) (xsH := xsH) (lh5 := lh5) (nv := nv)
              (vi := vi) (capp := capp) (cur := cur) (nbu := nbu) (lh0 := lh0) (ngPfx := ngPfx)
              (bu := bu) (vv := vv) (rest := rest) hPre5.2.2.2.2.2.2.2.1 hvi0 hVFidsL hVDomL
              hnvEq hnv1 hLeXs7 hLe57 hLh5R hLiftTyXs7 hViL5 hViTy5 hVvXs,
            hviTr, hLeXs7⟩) hPre8
  · rw [ite_eq_right hrc2]
    have hPre3' := v2_pos_tcPre_rebag (R2 := Riter) (fun q => by
      rw [hViErr hrc2]; simp only [Riter, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
      omega) hPre3
    exact hNext nv xsH xsNum ng te rc2 vv xs' lctxXs H3 m3 hvvL (hxs'L.trans hxsL)
      (by rw [ite_eq_right hrc2] at hngU; omega) (by omega) hLe03 (fun _ h => h)
      hSlot3 hAllCd3 hFr3 hNd3 hRdy3 (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => absurd h hrc2) hPre3'

/-! ## 2. `v2IndBuildMinorIhVal` & `v2IndBuildMinorIhAfterXs` Walkers -/

private theorem bmi2_decHalves_step {Γc : Env} {st rt pool envRaw stRaw lh ln a b : BitVec 64}
    {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {R : Bag}
    {F K : Mem 64 → Prop} {m : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hNotBoth : ¬ (a ≠ 0#64 ∧ b ≠ 0#64))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr a) (bagAdd (v2BagOfOptPtr b) R)) F m)
    (hK : ∀ H' m',
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R))))) H H' →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed td lctxN R F m' → K m') :
    v2IndDecHalves Γc rt a b K m := by
  unfold v2IndDecHalves
  by_cases ha : a ≠ 0#64 ∧ b = 0#64
  · rw [ite_eq_left ha]
    have hb0 : b = 0#64 := ha.2; subst hb0
    have hPre' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr a) R)
      (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre
    refine ⟨_, v2_pos_dec_extra_step hDec ha.1 hPre' fun _ H1 m1 hle1 hPre1 => ?_, fun _ _ h => h⟩
    rw [ite_eq_right (fun h => h.1 rfl)]
    exact hK H1 m1 hle1 hPre1
  · rw [ite_eq_right ha]; dsimp only
    by_cases hb : b ≠ 0#64 ∧ a = 0#64
    · rw [ite_eq_left hb]
      have ha0 : a = 0#64 := hb.2; subst ha0
      have hPre' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr b) R)
        (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre
      exact ⟨_, v2_pos_dec_extra_step hDec hb.1 hPre' fun _ H1 m1 hle1 hPre1 => hK H1 m1 hle1 hPre1,
        fun _ _ h => h⟩
    · rw [ite_eq_right hb]
      have ha0 : a = 0#64 := Classical.byContradiction fun hne =>
        ha ⟨hne, Classical.byContradiction fun hbn => hNotBoth ⟨hne, hbn⟩⟩
      have hb0 : b = 0#64 := Classical.byContradiction fun hbn => hb ⟨hbn, ha0⟩
      subst ha0; subst hb0
      exact hK H m (LkHeapLeOn.refl _ H) (v2_pos_tcPre_rebag (fun q => by
        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre)

private theorem bmi2_ihVal_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {vC : VInductCtor}
    {parFids minFids bFids vFids xsFids : List LkName} {mCFid pfxNm : LkName}
    {xsDomEs recIdxEs : List LkExpr} {recArgs recIdxs : List VExpr} {r t j : Nat}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng nindices
      levels recNm mC nMin tmpFv cur nbu capp nv uI xsH uTy nXs lh ln : BitVec 64}
    {te rc1 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {afterCln : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {m : Mem 64}
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hniLe : nindices.toNat ≤ 16) (hIdxEq : nindices.toNat = indices.length)
    (huiL : ui.length = 16) (hbuL : bu.length = 64) (hxsL : xs.length = 32)
    (hnXsLe : nXs.toNat ≤ 32) (hrLt : r < nbu.toNat) (hnbuEq : nbu.toNat = vC.fields.length)
    (hnbuLe : nbu.toNat ≤ 64)
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hBFidsL : bFids.length = vC.fields.length) (hVFidsL : vFids.length = t)
    (hTakeMin : j ≤ (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length)
    (hTakeRec : t ≤ ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).recFieldsOf vC).length)
    (huIEq : uI = bu[r]'(by omega))
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hOk : rc1 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let Δxs := v2ObsPushLams Δvt xsFids xsVs
      nXs.toNat = recArgs.length ∧ xsFids.length = recArgs.length ∧
      xsDomEs.length = recArgs.length ∧ recIdxEs.length = recIdxs.length ∧
      recIdxEs.length = nindices.toNat ∧
      (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids ++ xsFids).Nodup ∧
      v2ObsLctxNoDup H lctxN ∧
      LiveExprIn H uI (.fvar (bFids[r]'(by omega))) ∧
      (∀ q (_hq : q < nindices.toNat) (hql : q < ui.length) (hqi : q < recIdxEs.length),
        LiveExprIn H (ui[q]'hql) (recIdxEs[q]'hqi) ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))))))
          (ui[q]'hql)) ∧
      (∀ a (_ha : a < nXs.toNat) (hal : a < xs.length) (haf : a < xsFids.length)
          (had : a < xsDomEs.length),
        LiveExprIn H (xs[a]'hal) (.fvar (xsFids[a]'haf)) ∧
        v2ObsLctxFvarTy H lctxN (xsFids[a]'haf) (xsDomEs[a]'had)) ∧
      (∀ a (_h1 : a < xsFids.length) (h2 : a < xsDomEs.length) (h3 : a < xsVs.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δvt (xsFids.take a) (xsVs.take a)) (xsDomEs[a]'h2) (xsVs[a]'h3)) ∧
      (∀ q (h1 : q < recIdxEs.length) (h2 : q < recIdxs.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δxs (recIdxEs[q]'h1)
          (((((vd.shiftRec (recIdxs[q]'h2)).liftN 1 (r + recArgs.length)).liftN
            (vC.fields.length - r) recArgs.length).liftN t recArgs.length).liftN j
              (vC.fields.length + t + recArgs.length))))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hCln :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      ∀ (viTy : BitVec 64) (rc2 : BitVec 32) (H' : LkHeapMap) (viTyE : LkExpr) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))))))) H H' →
        v2ObsEnvSlotsMatch H' ed0 lkenv4 →
        v2ObsTcCachesReadyAt pfxNm ng H' envRaw ed0 lctxN td →
        (rc2 ≠ 0#32 → viTy = 0#64) →
        (rc2 = 0#32 → rc1 = 0#32 ∧ viTy ≠ 0#64 ∧ LiveExprIn H' viTy viTyE ∧
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt viTyE
            (((vd.ihBase vC.fields.length r recArgs 0 recIdxs).liftN t 0).liftN j
              (vC.fields.length + t))) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed0 td lctxN
          (bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
            (bagAdd (v2BagOfOptPtr viTy) (bagAdd (v2BagOfOptPtr xsH)
              (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                  (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m' →
        afterCln viTy rc2 m') :
    v2IndBuildMinorIhVal Γc st rt uI nXs afterCln rc1 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rmid := bagAdd (v2BagOfOptPtr uTy) (bagAdd (v2BagOfArrPrefix nXs.toNat xs)
    (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))))
  let Rall := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
  unfold v2IndBuildMinorIhVal
  by_cases hrc1 : rc1 = 0#32
  · rw [ite_eq_left hrc1]
    obtain ⟨hnXsEq, hxfL, hxdL, hriL, hriNi, hAllNd, hNdH, huIL, huiLive, hXsLive, hXsTr,
      hIdxTr⟩ := hOk hrc1
    have hMcH := liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hMcR0) hMc0
    have hMcNe : mC ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hMcH).1
    have hMcRH : HeapReach H (rcSupp Rall) mC :=
      heapReach_mono_roots (fun q hq => by
        simp only [Rall, Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe0.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) mC hMcR0)
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨mC, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm0
      fperm hm0, ?_⟩
    refine v2Obs_bm_inc_opt_step hInc hMcNe (liveExprIn_liveObjAtH hMcH) hMcRH hPre
      fun H1 m1 hLe01 hPre1 => ?_
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨mC, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm1
      fperm hm1,
      ⟨nindices, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1; fperm hm1, ?_⟩⟩
    have hMcH1 := liveExprIn_mono_on hLe01 (heapClosed_reach H _) hMcRH hMcH
    refine ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 2480#64) (argPtrs := ui) (fnE :=
      .fvar mCFid)
      (argEs := recIdxEs) hMkAppN hMcNe (by omega) (by omega) (by omega) hPre1 hMcH1
      (fun k hk hkl hka =>
        let ⟨hL, hR⟩ := huiLive k hk hkl hka
        ⟨liveExprIn_mono_on hLe01 (heapClosed_reach H _) hR hL,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hx =>
           TwoZoneReach.root hx) _ hR⟩)
      (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2352#64) ti ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
        array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
        td.mem (H1, ext) stRaw rt pool envRaw ⋆ ed0.mem (H1, ext) envRaw)
      (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    constructor <;> intro hm <;> fperm hm)
      (fun uc0 H2 m2 hLe12 hUc0L hPre2 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe02 := LkHeapLeOn.trans hLe01 (hLe12.anti fun p hp =>
      heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01 (fun _ hx => TwoZoneReach.root hx) p hp)
    have huINe : uI ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 huIL).1
    have huIRH : HeapReach H (rcSupp Rall) uI := TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos hrLt (by
        omega : r < bu.length) (by rw [← huIEq]; exact huINe)
      rw [← huIEq] at hpos; simp only [Rall, Rmid, rcSupp, bagAdd]; omega)
    have huIL2 := liveExprIn_mono_on hLe02 (heapClosed_reach H _) huIRH huIL
    have huIR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr uc0) Rmid))))) uI :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hx => TwoZoneReach.root hx)
          uI huIRH)
    refine v2Obs_bm_inc_opt_step hInc huINe (liveExprIn_liveObjAtH huIL2) huIR2 hPre2
      fun H3 m3 hLe23 hPre3 => ?_
    have hLe03 := LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have huIL3 := liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) huIR2 huIL2
    refine ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 4144#64) (argPtrs := xs)
      (fnE := .fvar (bFids[r]'(by omega))) (argEs := xsFids.map LkExpr.fvar) hMkAppN huINe
      (by omega) (by simp [hxfL, hnXsEq]) (by omega) hPre3 huIL3
      (fun k hk hkl hka => by
        obtain ⟨hL, _⟩ := hXsLive k hk hkl (by omega) (by omega)
        have hne := (v2Obs_liveExpr_ctor_s1 hL).1
        have hR : HeapReach H (rcSupp Rall) (xs[k]'hkl) := TwoZoneReach.root (by
          have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
          simp only [Rall, Rmid, rcSupp, bagAdd]; omega)
        rw [List.getElem_map]
        exact ⟨liveExprIn_mono_on hLe03 (heapClosed_reach H _) hR hL,
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03
              (fun _ hx => TwoZoneReach.root hx) _ hR)⟩)
      (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
        array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ F ⋆
        td.mem (H3, ext) stRaw rt pool envRaw ⋆ ed0.mem (H3, ext) envRaw)
      (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                    constructor <;> intro hm <;> fperm hm)
      (fun ua H4 m4 hLe34 hUaL hPre4 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe04 := LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hOnUc2 : ∀ (uc2 : BitVec 64) (H5 : LkHeapMap) (m5 : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp Rall)) H H5 →
        (uc2 ≠ 0#64 → LiveExprIn H5 uc2 (.app (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs)
          (v2Obs_lkMkAppN (.fvar (bFids[r]'(by omega))) (xsFids.map LkExpr.fvar)))) →
        (uc2 = 0#64 → ¬ (uc0 ≠ 0#64 ∧ ua ≠ 0#64) →
          v2IndTcPre st rt pool envRaw stRaw lh ln te H5 ext ed0 td lctxN
            (bagAdd (v2BagOfOptPtr uc0) (bagAdd (v2BagOfOptPtr ua) Rmid))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m5) →
        ((uc2 ≠ 0#64 ∨ (uc0 ≠ 0#64 ∧ ua ≠ 0#64)) →
          v2IndTcPre st rt pool envRaw stRaw lh ln te H5 ext ed0 td lctxN
            (bagAdd (v2BagOfOptPtr uc2) Rmid)
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m5) →
        (if uc2 = 0#64 then v2IndDecHalves Γc rt uc0 ua (afterCln 0#64 15#32) m5
         else v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
           (rt, st + 168#64, nXs, st + 4144#64, uc2, 0#32, ()) (fun vi_ty mV6 =>
             v2Call Γc "lk_dec" [i64, i64] [i32] (rt, uc2, ()) (fun _ mV7 =>
               afterCln vi_ty (if vi_ty = 0#64 then 15#32 else 0#32) mV7) mV6) m5) := by
      intro uc2 H5 m5 hLe05 hUc2L hPreFail hPreOk
      by_cases huc20 : uc2 = 0#64
      · rw [ite_eq_left huc20]
        by_cases hBoth : uc0 ≠ 0#64 ∧ ua ≠ 0#64
        · unfold v2IndDecHalves
          rw [ite_eq_right (fun h : uc0 ≠ 0#64 ∧ ua = 0#64 => hBoth.2 h.2)]
          dsimp only
          rw [ite_eq_right (fun h : ua ≠ 0#64 ∧ uc0 = 0#64 => hBoth.1 h.2)]
          have hP5 := hPreOk (Or.inr hBoth)
          have hP5' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
            (bagAdd (v2BagOfArrPrefix nXs.toNat xs) (bagAdd (v2BagOfOptPtr 0#64)
              (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv)
                  (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))))))
            (fun q => by
              subst huc20; simp only [Rmid, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]
              omega) hP5
          exact hCln 0#64 15#32 H5 (.bvar 0) m5 hLe05
            (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
              hPre.2.2.2.1 hP5.2.2.2.2.2.2.2.2.1.1.1 (hLe05.anti fun q hq => heapReach_mono_roots
                (fun x hx => by simp only [Rall, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot)
            (v2Obs_tcCachesReadyAt_mono (R := Rmid) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
              hP5.2.2.2.2.2.2.2.2.1.1.1 hLe05 (Nat.le_refl _) hRdy)
            (fun _ => rfl) (fun h => absurd h (by decide)) hP5'
        · refine bmi2_decHalves_step hDec hBoth (hPreFail huc20 hBoth) fun H6 m6 hLe56 hPre6 => ?_
          have hLe06 := LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05 (fun _ hx => TwoZoneReach.root hx)
              p hp)
          have hPre6' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
            (bagAdd (v2BagOfArrPrefix nXs.toNat xs) (bagAdd (v2BagOfOptPtr 0#64)
              (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv)
                  (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))))))
            (fun q => by
              simp only [Rmid, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
            hPre6
          exact hCln 0#64 15#32 H6 (.bvar 0) m6 hLe06
            (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
              hPre.2.2.2.1 hPre6.2.2.2.2.2.2.2.2.1.1.1 (hLe06.anti fun q hq => heapReach_mono_roots
                (fun x hx => by simp only [Rall, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot)
            (v2Obs_tcCachesReadyAt_mono (R := Rmid) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
              hPre6.2.2.2.2.2.2.2.2.1.1.1 hLe06 (Nat.le_refl _) hRdy)
            (fun _ => rfl) (fun h => absurd h (by decide)) hPre6'
      · rw [ite_eq_right huc20]
        have hP5 := hPreOk (Or.inl huc20)
        have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rall) lh := fun hne =>
          heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
            (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
        have hNd5 := v2ObsLctxNoDup_mono hLe05 hP5.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
          hLhR hNdH
        let uc2E := LkExpr.app (v2Obs_lkMkAppN (.fvar mCFid) recIdxEs)
          (v2Obs_lkMkAppN (.fvar (bFids[r]'(by omega))) (xsFids.map LkExpr.fvar))
        refine ⟨_, v2Obs_p5_mkPi_val_step (fvsPtr := st + 4144#64) (fvPtrs := xs) (fids := xsFids)
          (domEs := xsDomEs) (bodyE := uc2E) hMkPi (by omega) (by omega) (by omega) (by omega) hP5
          hNd5 (hUc2L huc20) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, huc20, ↓reduceIte, bagSingle]; omega))
          (fun a ha hal haf had =>
            let ⟨hL, hTy⟩ := hXsLive a ha hal haf had
            have hne := (v2Obs_liveExpr_ctor_s1 hL).1
            have hR : HeapReach H (rcSupp Rall) (xs[a]'hal) := TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos ha hal hne
              simp only [Rall, Rmid, rcSupp, bagAdd]; omega)
            ⟨liveExprIn_mono_on hLe05 (heapClosed_reach H _) hR hL,
             v2ObsLctxFvarTy_mono hLe05 hPre.2.2.2.2.2.2.2.1 hLhR hTy,
             TwoZoneReach.root (by
               have hpos := v2Obs_bagOfArrPrefix_pos ha hal hne
               simp only [Rmid, rcSupp, bagAdd]; omega)⟩)
          (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
            cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
            cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
            array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
            array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ F ⋆
            td.mem (H5, ext) stRaw rt pool envRaw ⋆ ed0.mem (H5, ext) envRaw)
          (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                        constructor <;> intro hm <;> fperm hm)
          (fun viTy H6 m6 hLe56 hViL6 hPre6 => ?_), fun _ _ h => h⟩
        dsimp only
        have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc2)
          (bagAdd (v2BagOfOptPtr viTy) Rmid)) (fun q => by simp only [bagAdd]; omega) hPre6
        refine ⟨_, v2_pos_dec_extra_step hDec huc20 hPre6Sw fun _ H7 m7 hLe67 hPre7 => ?_,
          fun _ _ h => h⟩
        have hLe07 : LkHeapLeOn (HeapReach H (rcSupp Rall)) H H7 := by
          have h06 := LkHeapLeOn.trans hLe05 (hLe56.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
              (fun _ hx => TwoZoneReach.root hx) p hp))
          exact LkHeapLeOn.trans h06 (hLe67.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) h06 (fun _ hx => TwoZoneReach.root hx)
              p hp))
        have hSlot7 := v2Obs_envSlotsMatch_mono (R :=
          bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
          hPre.2.2.2.1 hPre7.2.2.2.2.2.2.2.2.1.1.1 (hLe07.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rall, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
        have hRdy7 := v2Obs_tcCachesReadyAt_mono (R := Rmid) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
          hPre7.2.2.2.2.2.2.2.2.1.1.1 hLe07 (Nat.le_refl _) hRdy
        have hPre7' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
          (bagAdd (v2BagOfArrPrefix nXs.toNat xs) (bagAdd (v2BagOfOptPtr viTy)
            (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nv.toNat vv)
                (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))))))
          (fun q => by simp only [Rmid, Rkeep0, bagAdd]; omega) hPre7
        by_cases hvi0 : viTy = 0#64
        · rw [ite_eq_left hvi0]
          exact hCln viTy 15#32 H7 (.bvar 0) m7 hLe07 hSlot7 hRdy7 (fun _ => hvi0)
            (fun h => absurd h (by decide)) hPre7'
        · rw [ite_eq_right hvi0]
          obtain ⟨dXs, hdXsL, hdXsDom, hViL6'⟩ := hViL6 hvi0
          have hViL7 := liveExprIn_mono_on hLe67 (heapClosed_reach H6 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, hvi0, ↓reduceIte, bagSingle]; omega)) hViL6'
          have hIhTr := v2Obs_ihBase_tr_real (dXs := dXs) (F := vC.fields.length) (r := r) (t := t)
            (j := j) vC (by omega) rfl hMinFL hParFL hBFidsL hVFidsL hxfL hxdL hriL hAllNd
            ⟨by omega, hdXsDom⟩ hXsTr hIdxTr hTakeMin hTakeRec
          exact hCln viTy 0#32 H7 (v2ObsMkPiReal xsFids dXs uc2E) m7 hLe07 hSlot7 hRdy7
            (fun h => absurd rfl h) (fun _ => ⟨hrc1, hvi0, hViL7, hIhTr⟩) hPre7'
    by_cases hBoth : uc0 ≠ 0#64 ∧ ua ≠ 0#64
    · rw [ite_eq_left hBoth]
      have hPre4Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc0)
        (bagAdd (v2BagOfOptPtr ua) Rmid)) (fun q => by simp only [bagAdd]; omega) hPre4
      have hUc0L4 := liveExprIn_mono_on (LkHeapLeOn.trans hLe23 (hLe34.anti fun p hp =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe23
            (fun _ hx => TwoZoneReach.root hx) p hp))) (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hBoth.1, ↓reduceIte, bagSingle]; omega))
        (hUc0L hBoth.1)
      refine ⟨_, v2_rec_expr_mk_app_step hMkApp hBoth.1 hBoth.2 hPre4Sw hUc0L4 (hUaL hBoth.2)
        fun uc2 H5 m5 hLe45 hUc2L hPre5 => ?_, fun _ _ h => h⟩
      exact hOnUc2 uc2 H5 m5 (LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp =>
        heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04 (fun _ hx => TwoZoneReach.root hx) p
          hp)) hUc2L (fun _ hnb => absurd hBoth hnb) (fun _ => hPre5)
    · rw [ite_eq_right hBoth]
      have hPre4Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uc0)
        (bagAdd (v2BagOfOptPtr ua) Rmid)) (fun q => by simp only [bagAdd]; omega) hPre4
      exact hOnUc2 0#64 H4 m4 hLe04 (fun h => absurd rfl h) (fun _ _ => hPre4Sw)
        (fun h => h.elim (fun h0 => absurd rfl h0) (fun hb => absurd hb hBoth))
  · rw [ite_eq_right hrc1]
    have hPre0 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
      (bagAdd (v2BagOfArrPrefix nXs.toNat xs) (bagAdd (v2BagOfOptPtr 0#64)
        (bagAdd (v2BagOfOptPtr xsH) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv)
            (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))))))))
      (fun q => by simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre
    exact hCln 0#64 rc1 H (.bvar 0) m (LkHeapLeOn.refl _ H) hSlot hRdy (fun _ => rfl)
      (fun h => absurd h hrc1) hPre0

private theorem bmi2_array64_dom_eq (a : BitVec 64) (xs1 ys1 : List (BitVec 64))
    (F0 : Mem 64 → Prop) (q' : BitVec 64) (mA : Mem 64)
    (hl : xs1.length = ys1.length) (hmA : (array64 a ys1 ⋆ F0) mA)
    (h0' : ∀ m0, (array64 a xs1 ⋆ F0) m0 → q' ∈ m0) : q' ∈ mA := by
  induction xs1 generalizing a ys1 F0 mA with
  | nil => cases ys1 with | nil => exact h0' mA hmA | cons _ _ => cases hl
  | cons x1 xs1 ih =>
    cases ys1 with
    | nil => cases hl
    | cons y1 ys1 =>
      exact v2Obs_cell64_dom_eq a x1 y1 (F := array64 (a + 8#64) ys1 ⋆ F0) mA
        (by simp only [array64] at hmA; fperm hmA) fun mB hmB =>
        ih (a + 8#64) ys1 (cell64 a x1 ⋆ F0) mB (Nat.succ.inj hl) (by fperm hmB)
          fun mC hmC => h0' mC (by simp only [array64]; fperm hmC)

private theorem bmi2_pre_ta_ui_split
    {st rt pool envRaw stRaw lhX lnX nparams indName indConst ngPfx ngX nindices
      levels recNm mC nMin tmpFv : BitVec 64} {teX : BitVec 32}
    {par taX ta' minors ti ui ui' bu uv vv xsX lctxNX : List (BitVec 64)}
    {HX : LkHeapMap} {extX : AllocMap} {ed0 : LkDecodeEnvData} {tdX : LkDecodeTcStateData}
    {R : Bag} {F : Mem 64 → Prop} {mX : Mem 64}
    (htaEq : ta'.length = taX.length) (huiEq : ui.length = ui'.length)
    (hPreX : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX R
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xsX F)) mX) :
    v2ExtFramedSplit extX 0#64 stRaw envRaw ed0 tdX
      (v2IndTcOuterMem st rt pool envRaw stRaw lhX lnX teX
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par ta'
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui' bu uv vv xsX F))) := by
  have hSpTa := v2Obs_pos_pre_ta_upd htaEq hPreX
  exact v2Obs_extSplit_dom_eq hSpTa fun q' my hmy h0 =>
    bmi2_array64_dom_eq (st + 2480#64) ui ui'
      (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teX ⋆
        sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta' ⋆
        cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2352#64) ti ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
        array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xsX ⋆ F) q' my huiEq
      (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hmy; fperm hmy)
      fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm0)

private theorem bmi2_ihLoop_recIdxTr
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {vC : VInductCtor}
    {parFids minFids bFids vFids xsFids : List LkName} {mCFid : LkName}
    {recIdxEs : List LkExpr} {recArgs recIdxs : List VExpr} {r t j : Nat}
    (hParFL : parFids.length = params.length)
    (hAppsTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let idxVs := recIdxs.map (fun idx =>
        ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
          recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids xsVs)
        (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar ++ recIdxEs))
        (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++ idxVs))) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
      (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
    let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
    let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
      ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
        (vC.fields.length + u))
    let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
    let xsVs := recArgs.mapIdx (fun a dom =>
      ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
        (vC.fields.length + t + a))
    ∀ q (h1 : q < recIdxEs.length) (h2 : q < recIdxs.length),
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids xsVs)
        (recIdxEs[q]'h1)
        (((((vd.shiftRec (recIdxs[q]'h2)).liftN 1 (r + recArgs.length)).liftN
          (vC.fields.length - r) recArgs.length).liftN t recArgs.length).liftN j
            (vC.fields.length + t + recArgs.length)) := by
  dsimp only; intro q h1 h2
  have ⟨_, hArgsTr⟩ := v2Obs_bm_trExprS_apps_inv hAppsTr
  have hTrQ := hArgsTr (params.length + q) (by simp [hParFL]; omega)
    (by simp [VExpr.bvars_length]; omega)
  have hEqL : (List.map LkExpr.fvar parFids ++ recIdxEs)[params.length + q]'(by
      simp [hParFL]; omega) = recIdxEs[q]'h1 := by
    rw [List.getElem_append_right (by simp [hParFL])]; congr 1; simp [hParFL]
  have hEqR : (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++
      recIdxs.map fun idx => (((((v2Obs_singleVd lps.length params
        ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).shiftRec idx).liftN 1
          (r + recArgs.length)).liftN (vC.fields.length - r) recArgs.length).liftN t
          recArgs.length).liftN j (vC.fields.length + t + recArgs.length))[params.length + q]'(by
      simp [VExpr.bvars_length]; omega) =
      (((((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl
        hasLEB isKB).shiftRec (recIdxs[q]'h2)).liftN 1 (r + recArgs.length)).liftN
          (vC.fields.length - r) recArgs.length).liftN t recArgs.length).liftN j
          (vC.fields.length + t + recArgs.length) := by
    rw [List.getElem_append_right (by simp [VExpr.bvars_length]), List.getElem_map]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; simp [VExpr.bvars_length]
  rw [hEqL, hEqR] at hTrQ; exact hTrQ

private theorem bmi2_validAppOut_step {Γc : Env}
    {lps parFids : List LkName} {lkIt : LkInductiveType}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ngX nindices
      levels recNm mC nMin tmpFv capp cur nbu nv lh lhX lnX uTyX nXs : BitVec 64} {teX : BitVec 32}
    {par taX minors ti ui bu uv vv xsX lctxNX : List (BitVec 64)}
    {H0 HX : LkHeapMap} {extX : AllocMap} {ed0 : LkDecodeEnvData} {tdX : LkDecodeTcStateData}
    {rest : Bag} {uTyEX : LkExpr} {F : Mem 64 → Prop} {mX : Mem 64}
    {kCont : BitVec 32 → Mem 64 → Prop}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hst2480 : st + 2480#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hparL : par.length = 16) (htaXL : taX.length = 32) (huiL : ui.length = 16)
    (hParFL : parFids.length = nparams.toNat)
    (huTyXNe : uTyX ≠ 0#64) (huTyXL : LiveExprIn HX uTyX uTyEX)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hLe0X : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 HX)
    (hPreX : v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
      (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nXs.toNat xsX)
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par taX
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xsX F)) mX)
    (hk : ∀ (uvRes : BitVec 32) (taV uiV : List (BitVec 64)) (mV : Mem 64),
      taV.length = 32 → uiV.length = 16 →
      v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
        (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nXs.toNat xsX)
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par taV
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti uiV bu uv vv xsX F)) mV →
      (uvRes = 1#32 → ∃ recIdxEs : List LkExpr, recIdxEs.length = nindices.toNat ∧
        uTyEX = v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar ++ recIdxEs) ∧
        (∀ q (_hq : q < nindices.toNat) (hql : q < uiV.length) (hqi : q < recIdxEs.length),
          LiveExprIn HX (uiV[q]'hql) (recIdxEs[q]'hqi) ∧
          HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
            (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nXs.toNat xsX)
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                  (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))))))
            (uiV[q]'hql))) →
      kCont uvRes mV) :
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32
      (st, uTyX, st + 2480#64, ()) kCont mX := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let Riter := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))
  let Rva := bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
    (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nXs.toNat xsX)
      (bagAdd (v2BagOfOptPtr lh) Riter)))))
  have hLift0X : ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach HX (rcSupp Rva) p :=
    fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rva, Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
        (hLe0X.anti fun q hq => heapReach_mono_roots
          (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq)
        (fun _ hx => TwoZoneReach.root hx) p hp)
  let Fva : Mem 64 → Prop :=
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) teX ⋆
    sfLocalCtxMem (st + 168#64) lhX lnX pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngX ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
    cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
    cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
    array64 (st + 2352#64) ti ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
    array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xsX ⋆ F ⋆
    tdX.mem (HX, extX) stRaw rt pool envRaw ⋆ ed0.mem (HX, extX) envRaw
  have hFrVa : ∀ (ta' ui' : List (BitVec 64)), ta'.length = 32 → ui'.length = 16 →
      LkExtFramed extX (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
        array64 (st + 2096#64) ta' ⋆ array64 (st + 2480#64) ui' ⋆ Fva) := by
    intro ta' ui' hta'L hui'L q c hq mx hmx
    exact v2ExtFramed_of_split (H := HX) (rt := rt) (pool := pool)
      (bmi2_pre_ta_ui_split (ta' := ta') (ui' := ui') (by omega) (by omega) hPreX) q c hq mx (by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; dsimp only [Fva] at hmx
        fperm hmx)
  have hmVa : (LkTwoZoneExtInv rt HX LkPersistMap.empty extX ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) par ⋆ array64 (st + 2096#64) taX ⋆
      array64 (st + 2480#64) ui ⋆ Fva) mX := by
    have hm := hPreX.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
    dsimp only [Fva]; fperm hm
  refine v2Call1_mono (v2Obs_validAppOut_walk hPosHelp hEqvH hst2480 hnpLe hniLe hparL htaXL
    huiL hParFL hPreX.2.2.2.2.2.2.2.2.1 huTyXL (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, huTyXNe, ↓reduceIte, bagSingle]; omega))
    (liveExprIn_mono_on hLe0X (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hIcR0) hIc0) (hLift0X _ hIcR0)
    (liveNameIn_mono_on hLe0X (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hIndNmR0) hIndNm0) (hLift0X _ hIndNmR0)
    (fun k hk hkl =>
      ⟨liveExprIn_mono_on hLe0X (heapClosed_reach H0 _)
         (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
           (hPar0 k hk hkl (by omega)).2) (hPar0 k hk hkl (by omega)).1,
       hLift0X _ (hPar0 k hk hkl (by omega)).2⟩)
    hFrVa hmVa) fun uvRes mV ⟨_, taV, uiV, htaVL, huiVL, hmV, hUv1⟩ => ?_
  have hSpUi := bmi2_pre_ta_ui_split (ta' := taV) (ui' := uiV) (by omega) (by omega) hPreX
  exact hk uvRes taV uiV mV htaVL huiVL
    ⟨hPreX.1, hPreX.2.1, hPreX.2.2.1, hPreX.2.2.2.1, hPreX.2.2.2.2.1,
     hPreX.2.2.2.2.2.1, hPreX.2.2.2.2.2.2.1, hPreX.2.2.2.2.2.2.2.1,
     hPreX.2.2.2.2.2.2.2.2.1, hSpUi,
     fun q c hq mx hmx => v2ExtFramed_of_split (H := HX) (rt := rt) (pool := pool)
       hSpUi q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
     by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        dsimp only [Fva] at hmV; fperm hmV⟩
    fun h1 => let ⟨recIdxEs, hriNi, huTyEq, _, huiLive⟩ := hUv1 h1
      ⟨recIdxEs, hriNi, huTyEq, huiLive⟩

/-! ## 3. Stage-C Master IH-Loop Walker (`v2Obs_bm_ihLoop_inert_walk`) -/

private theorem bmi2_ihLoop_step {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {vC : VInductCtor}
    {parFids minFids bFids vFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs vDomEs : List LkExpr} {ihBs : List UInt8}
    {recArgs recIdxs : List VExpr} {r t j : Nat}
    {st rt pool envRaw stRaw lh0 nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cur nbu capp nv uI lh ln : BitVec 64}
    {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop}
    {onNext onBreak : BitVec 64 → BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc) (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hngB : ng.toNat + 33 ≤ ng0.toNat + 20000) (hng0B : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat) (hrLt : r < nbu.toNat)
    (hnbuEq : nbu.toNat = vC.fields.length) (hnbuLe : nbu.toNat ≤ 64)
    (hnvLt : nv.toNat < 64) (hnvEq : nv.toNat = t) (hParFL : parFids.length = params.length)
    (hMinFL : minFids.length = j) (hBFidsL : bFids.length = vC.fields.length)
    (hBDomL : bDomEs.length = vC.fields.length) (hVFidsL : vFids.length = t)
    (hVDomL : vDomEs.length = t) (hRecIdxsL : recIdxs.length = indices.length)
    (hTakeMin : j ≤ (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length)
    (hTakeRec : t ≤ ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).recFieldsOf vC).length)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids).Nodup)
    (hAllIn : ∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids,
      ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr : v2ObsLctxFreshAt pfxNm ng H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid)) (hMcR0 : HeapReach H0 (rcSupp
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hIh0 : LiveStrIn H0 ihStr ihBs) (hIhR0 : HeapReach H0 (rcSupp
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl)) (huIEq : uI = bu[r]'(by omega))
    (hBuH : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length), LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd))
    (hVvH : ∀ k (_hk : k < nv.toNat) (hkl : k < vv.length) (hkf : k < vFids.length)
        (hkd : k < vDomEs.length), LiveExprIn H (vv[k]'hkl) (.fvar (vFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (vFids[k]'hkf) (vDomEs[k]'hkd))
    (hDomClean : v2ObsPiSpineInert lkenv4 (bDomEs[r]'(by omega)) = true ∧
      v2ObsExprClean (bDomEs[r]'(by omega)) = true ∧
      (bDomEs[r]'(by omega)).structLooseBVarRange = 0)
    (hDomTrVt :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      let xsVs := recArgs.mapIdx (fun a dom =>
        ((((vd.shiftRec dom).liftN 1 (r + a)).liftN (vC.fields.length - r) a).liftN t a).liftN j
          (vC.fields.length + t + a))
      let idxVs := recIdxs.map (fun idx =>
        ((((vd.shiftRec idx).liftN 1 (r + recArgs.length)).liftN (vC.fields.length - r)
          recArgs.length).liftN t recArgs.length).liftN j (vC.fields.length + t + recArgs.length))
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt (bDomEs[r]'(by omega))
        (VExpr.foralls xsVs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length (1 + j + vC.fields.length + t + recArgs.length) ++ idxVs))))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hBreak : ∀ (ln' ng' : BitVec 64) (te' rc' : BitVec 32) (ta' ui' xs' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      rc' ≠ 0#32 → ta'.length = 32 → ui'.length = 16 → xs'.length = 32 →
      ng'.toNat ≤ ng.toNat + 33 → ng0.toNat ≤ ng'.toNat →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
      v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxN →
      v2ObsLctxFreshAt pfxNm ng' H' lctxN → v2ObsLctxNoDup H' lctxN →
      v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxN td' →
      v2IndTcPre st rt pool envRaw stRaw lh ln' te' H' ext' ed0 td' lctxN
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui' bu uv vv xs' F)) m' →
      onBreak nv rc' m')
    (hNext :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
        (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let ihsL := (vd.recFieldsOf vC).take t |>.mapIdx (fun u entry =>
        ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN u 0).liftN j
          (vC.fields.length + u))
      let Δvt := v2ObsPushLams (v2ObsPushLams Δcur bFids shiftedFieldsL) vFids ihsL
      ∀ (nv' lh' ln' ng' : BitVec 64) (te' rc' : BitVec 32)
        (ta' ui' vv' xs' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        ta'.length = 32 → ui'.length = 16 → vv'.length = 64 → xs'.length = 32 →
        ng'.toNat ≤ ng.toNat + 33 → ng0.toNat ≤ ng'.toNat →
        LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H' →
        (∀ p ∈ lctxN, p ∈ lctxN') →
        v2ObsEnvSlotsMatch H' ed0 lkenv4 → v2ObsLctxAllCdecl H' lctxN' →
        v2ObsLctxFreshAt pfxNm ng' H' lctxN' → v2ObsLctxNoDup H' lctxN' →
        v2ObsTcCachesReadyAt pfxNm ng' H' envRaw ed0 lctxN' td' →
        (rc' ≠ 0#32 → nv' = nv ∧ lh' = lh ∧ lctxN' = lctxN) →
        (rc' = 0#32 → nv' = nv + 1#64 ∧
          ∃ fidNew viTyE, lctxN' = lh' :: lctxN ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fidNew) ∧
            (∀ f ty, v2ObsLctxFvarTy H lctxN f ty → v2ObsLctxFvarTy H' lctxN' f ty) ∧
            (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
                (hkd : k < bDomEs.length),
              LiveExprIn H' (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
              v2ObsLctxFvarTy H' lctxN' (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
            (∀ k (_hk : k < nv'.toNat) (hkl : k < vv'.length)
                (hkf : k < (vFids ++ [fidNew]).length) (hkd : k < (vDomEs ++ [viTyE]).length),
              LiveExprIn H' (vv'[k]'hkl) (.fvar ((vFids ++ [fidNew])[k]'hkf)) ∧
              v2ObsLctxFvarTy H' lctxN' ((vFids ++ [fidNew])[k]'hkf) ((vDomEs ++ [viTyE])[k]'hkd)) ∧
            TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt viTyE
              (((vd.ihBase vC.fields.length r recArgs 0 recIdxs).liftN t 0).liftN j
                (vC.fields.length + t)) ∧
            LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
                (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                  (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H H') →
        v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed0 td' lctxN'
          (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfArrPrefix nv'.toNat vv') (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices par ta'
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui' bu uv vv' xs' F)) m' →
        onNext nv' rc' m') :
    v2Call1 Γc "lk_v2_ind_tc_infer" [i64, i64] i64 (st, uI, ()) (fun uInf m1 =>
      if uInf = 0#64 then v2Rd32 (st + 164#64) (fun te1 => onBreak nv te1) m1
      else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, uInf, ()) (fun uTy m2 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, uInf, ()) (fun _ m3 =>
          if uTy = 0#64 then v2Rd32 (st + 164#64) (fun te2 => onBreak nv te2) m3
          else v2Rd64 (st + 168#64) (fun xsH =>
            v2Rd64 (st + 176#64) (fun xsNum =>
              v2Call0 Γc "lk_inc" [i64] (xsH, ()) (fun m4 =>
                ∃ kxs, v2IndBuildXsLoop Γc st rt
                  (v2IndBuildMinorIhAfterXs Γc st rt ihStr uI xsH xsNum nv onNext onBreak)
                  kxs uTy 0#64 m4))) m3) m2) m1) m := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Riter := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))
  let RiterE := bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) Riter)
  obtain ⟨huIL, huITy⟩ := hBuH r hrLt (by omega) (by omega) (by omega)
  rw [← huIEq] at huIL
  have huINe : uI ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 huIL).1
  have huIR : HeapReach H (rcSupp RiterE) uI := TwoZoneReach.root (by
    have hpos := v2Obs_bagOfArrPrefix_pos hrLt (by omega : r < bu.length)
      (by rw [← huIEq]; exact huINe)
    rw [← huIEq] at hpos; simp only [RiterE, Riter, rcSupp, bagAdd]; omega)
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun uInf m1 => ∃ te1 H1 ext1 td1,
      v2IndTcPost st rt pool envRaw stRaw lh ln uInf te1 H H1 ext ext1 ed0 td1 lctxN Riter
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m1 ∧
      v2ObsTcCachesReadyAt pfxNm ng H1 envRaw ed0 lctxN td1 ∧
      (uInf = 0#64 → te1 ≠ 0#32) ∧
      (uInf ≠ 0#64 → te1 = 0#32 ∧ ∃ rE, LiveExprIn H1 uInf rE ∧
        (bDomEs[r]'(by omega)).eqv rE = true)) (hInfer ng)
    ⟨envRaw, stRaw, lh, ln, te, H, ext, ed0, td, lctxN, Riter, bFids[r]'(by omega),
     bDomEs[r]'(by omega),
     v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
       (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F),
     hPre, huIL, hNd, huITy, hFr, hRdy, huIR,
     fun uInf te1 H1 ext1 td1 m1 hPost1 hRdy1 h0i hnei =>
       ⟨te1, H1, ext1, td1, hPost1, hRdy1, h0i, hnei⟩⟩)
    fun uInf m1 ⟨te1, H1, ext1, td1, hPost1, hRdy1, h0i, hnei⟩ => ?_
  have hPre1 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost1
  have hLe01 := LkHeapLeOn.trans hLe0 (hPost1.1.2.anti fun p hp => heapReach_mono_roots
    (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
    (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p hp))
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp RiterE) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [RiterE, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
  have hSlot1 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Riter)
    hPre.2.2.2.1 hPre1.2.2.2.2.2.2.2.2.1.1.1 hPost1.1.2 hSlot
  have hAllCd1 := v2Obs_lctxAllCdecl_mono hPost1.1.2 hPre.2.2.2.2.2.2.2.1 hLhR0 hAllCd
  have hFr1 := v2ObsLctxFreshAt_mono hPost1.1.2 hPre1.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
    hLhR0 (Nat.le_refl _) hFr
  have hNd1 := v2ObsLctxNoDup_mono hPost1.1.2 hPre1.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
    hLhR0 hNd
  by_cases huInf0 : uInf = 0#64
  · subst huInf0; rw [ite_eq_left rfl]
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨te1, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1,
      hBreak ln ng te1 te1 ta ui xs H1 ext1 td1 m1 (h0i rfl) htaL huiL hxsL (by omega) hngGe hLe01
        hSlot1 hAllCd1 hFr1 hNd1 hRdy1
        (v2_pos_tcPre_rebag (fun q => by
          simp only [Riter, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre1)⟩
  · rw [ite_eq_right huInf0]; obtain ⟨rfl, infE, hInfL1, hEqvInf⟩ := hnei huInf0
    have hInfLc : infE.structLooseBVarRange = 0 := by
      rw [← v2Obs_eqv_bvarRange hEqvInf]; exact hDomClean.2.2
    have hInfInOn := v2Obs_eqv_piSpineInert hEqvInf hDomClean.1
    have hInfCl := v2Obs_eqv_exprClean hEqvInf hDomClean.2.1
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun uTy m2 => ∃ te2 H2 ext2 td2,
        v2IndTcPost st rt pool envRaw stRaw lh ln uTy te2 H1 H2 ext1 ext2 ed0 td2 lctxN
          (bagAdd (v2BagOfOptPtr uInf) Riter)
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m2 ∧
        v2ObsTcCachesReadyAt pfxNm ng H2 envRaw ed0 lctxN td2 ∧ (uTy = 0#64 → te2 ≠ 0#32) ∧
        (uTy ≠ 0#64 → te2 = 0#32 ∧ ∃ rE, LiveExprIn H2 uTy rE ∧ infE.eqv rE = true)) (hWhnf ng)
      ⟨envRaw, stRaw, lh, ln, 0#32, H1, ext1, ed0, td1, lctxN,
       bagAdd (v2BagOfOptPtr uInf) Riter, infE,
       v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
         (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F),
       hPre1, hInfL1, v2Obs_piSpineInert_to_whnfInert hSlot1 hInfInOn hInfLc, hAllCd1, hRdy1,
       TwoZoneReach.root (by
         simp only [rcSupp, bagAdd, v2BagOfOptPtr, huInf0, ↓reduceIte, bagSingle]; omega),
       fun uTy te2 H2 ext2 td2 m2 hPost2 hRdy2 h0w hnew =>
         ⟨te2, H2, ext2, td2, hPost2, hRdy2, h0w, hnew⟩⟩)
      fun uTy m2 ⟨te2, H2, ext2, td2, hPost2, hRdy2, h0w, hnew⟩ => ?_
    refine ⟨_, v2_pos_dec_extra_step hDec huInf0
      (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uInf) (bagAdd (v2BagOfOptPtr uTy) Riter))
        (fun q => by simp only [bagAdd]; omega)
        (v2Obs_tcPost_to_tcPre hPre1.1 hPre1.2.1 hPre1.2.2.1 hPost2))
      fun _ H3 m3 hLe23 hPre3 => ?_, fun _ _ h => h⟩
    have hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp RiterE)) H1 H3 := LkHeapLeOn.trans
      (hPost2.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RiterE, rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLe23.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RiterE, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H1 _) (hPost2.1.2.anti fun p' hp' =>
          heapReach_mono_roots (fun q hq => by simp only [RiterE, rcSupp, bagAdd] at hq ⊢; omega)
            hp') (fun _ hx => TwoZoneReach.root hx) p hp))
    have hLeH3 := LkHeapLeOn.trans hPost1.1.2 (hLe13.anti fun p hp => heapReach_mono_leOn_sub
      (heapClosed_reach H _) hPost1.1.2 (fun _ hx => TwoZoneReach.root hx) p hp)
    have hLe03 := LkHeapLeOn.trans hLe0 (hLeH3.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hSlot3 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Riter)
      hPre.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1 hLeH3 hSlot
    have hAllCd3 := v2Obs_lctxAllCdecl_mono hLeH3 hPre.2.2.2.2.2.2.2.1 hLhR0 hAllCd
    have hFr3 := v2ObsLctxFreshAt_mono hLeH3 hPre3.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
      hLhR0 (Nat.le_refl _) hFr
    have hNd3 := v2ObsLctxNoDup_mono hLeH3 hPre3.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
      hLhR0 hNd
    have hRdy3 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr uTy) Riter)
      hPost2.2.2.1 hPost2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.2.1.1.1 hLe23 (Nat.le_refl _) hRdy2
    by_cases huTy0 : uTy = 0#64
    · subst huTy0; rw [ite_eq_left rfl]
      have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨te2, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3,
        hBreak ln ng te2 te2 ta ui xs H3 ext2 td2 m3 (h0w rfl) htaL huiL hxsL (by omega) hngGe hLe03
          hSlot3 hAllCd3 hFr3 hNd3 hRdy3
          (v2_pos_tcPre_rebag (fun q => by
            simp only [Riter, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre3)⟩
    · rw [ite_eq_right huTy0]
      obtain ⟨rfl, uTyE, hUTyL2, hEqvTy⟩ := hnew huTy0
      have hUTyL3 := liveExprIn_mono_on hLe23 (heapClosed_reach H2 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, huTy0, ↓reduceIte, bagSingle]; omega)) hUTyL2
      have hm3L : ∃ R, (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ R) m3 := by
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm3
        rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
          show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
          show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm3
        exact ⟨_, by fperm hm3⟩
      obtain ⟨_, hm3L'⟩ := hm3L
      refine ⟨lh, _, by fperm hm3L', ⟨ln, _, by fperm hm3L', ?_⟩⟩
      have hLhInfo := v2_pos_lctx_live_info hPre3.2.2.2.2.2.2.2.1
      refine v2Obs_bm_inc_opt_step hInc hLhInfo.1 hLhInfo.2.1 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hLhInfo.1, ↓reduceIte, bagSingle]; omega))
        hPre3 fun H4 m4 hLe34 hPre4 => ?_
      have hLeH4 := LkHeapLeOn.trans hLeH3 (hLe34.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH3 (fun _ hx => TwoZoneReach.root hx) p
          hp))
      have hLe04 := LkHeapLeOn.trans hLe0 (hLeH4.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Riter, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
          hp))
      have hSlot4 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) Riter)
        hPre.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1.1.1 hLeH4 hSlot
      have hAllCd4 := v2Obs_lctxAllCdecl_mono hLeH4 hPre.2.2.2.2.2.2.2.1 hLhR0 hAllCd
      have hFr4 := v2ObsLctxFreshAt_mono hLeH4 hPre4.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
        hLhR0 (Nat.le_refl _) hFr
      have hNd4 := v2ObsLctxNoDup_mono hLeH4 hPre4.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
        hLhR0 hNd
      have hRdy4 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr uTy) Riter)
        hPre3.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hPre4.2.2.2.2.2.2.2.2.1.1.1 hLe34 (Nat.le_refl _)
          hRdy3
      refine ⟨recArgs.length, v2Obs_bm_xsLoop_inert_walk (vC := vC) (parFids := parFids)
        (minFids := minFids) (bFids := bFids) (vFids := vFids) (mCFid := mCFid) (pfxNm := pfxNm)
        (recArgs := recArgs) (recIdxs := recIdxs) (r := r) (t := t) (j := j) (ngStart := ng)
        (lctxXs0 := lctxN) (HXs0 := H) hTag hGet hDec hInst hMkLoc hWhnf hst192
        hngB hng0B hPfx0
        (fun uTyX nXs lhX lnX ngX teX rcX taX xsX lctxNX HX extX tdX xsFids xsDomEs uTyEX mX
          htaXL hxsXL hnXs32 hngXGe hngXU hLe0X hLeHX hSubXsX hSlotX hAllCdX hFrX hNdX hRdyX hXsOk
          hPreX => ?_)
        recArgs.length uTy 0#64 lh ln ng 0#32 ta xs lctxN H4 ext2 td2 uTyE [] [] m4
        (by simp) (by simp) (by simp) htaL hxsL rfl rfl (Nat.le_refl _) (by simp)
        (by simpa using hAllNd) (fun f hf => by
          simp only [List.append_nil] at hf; obtain ⟨ty0, hty0⟩ := hAllIn f hf
          exact ⟨ty0, v2ObsLctxFvarTy_mono hLeH4 hPre.2.2.2.2.2.2.2.1 hLhR0 hty0⟩)
        hLe04 hLeH4 (fun _ h => h) hSlot4 hAllCd4 hFr4 hNd4 hRdy4 huTy0
        (liveExprIn_mono_on hLe34 (heapClosed_reach H3 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, huTy0, ↓reduceIte, bagSingle]; omega)) hUTyL3)
        (by rw [← v2Obs_eqv_bvarRange hEqvTy]; exact hInfLc)
        (v2Obs_eqv_piSpineInert hEqvTy hInfInOn) (v2Obs_eqv_exprClean hEqvTy hInfCl)
        (by simpa [v2ObsPushLams] using v2Obs_eqv_trExprS hEqvTy (v2Obs_eqv_trExprS hEqvInf
          hDomTrVt))
        (fun _ ha => by simp at ha) (fun _ h1 => by simp at h1)
        (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr uTy)
          (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat xs) (bagAdd (v2BagOfOptPtr lh) Riter)))
          (fun q => by
            have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
            simp only [h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre4)⟩
      unfold v2IndBuildMinorIhAfterXs
      let Δvt := v2ObsPushLams (v2ObsPushLams (v2ObsPushLams ((v2ObsPushLams .empty parFids
        (params.map vd.shiftRec)).pushLam (some mCFid) (vd.motiveBase vIt)) minFids
        (vd.minorTele.take j)) bFids (vC.fields.mapIdx (fun i fi =>
        ((vd.shiftRec fi).liftN 1 i).liftN j i))) vFids ((vd.recFieldsOf vC).take t |>.mapIdx
        (fun u entry => ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1
          entry.2.2.2).liftN u 0).liftN j (vC.fields.length + u)))
      let xsVs := recArgs.mapIdx (fun a dom => ((((vd.shiftRec dom).liftN 1 (r + a)).liftN
        (vC.fields.length - r) a).liftN t a).liftN j (vC.fields.length + t + a))
      have hCallValCln : ∀ (rc1 : BitVec 32) (taV uiV : List (BitVec 64)) (recIdxEs : List LkExpr)
          (mV : Mem 64), taV.length = 32 → uiV.length = 16 →
          (rc1 = 0#32 → rcX = 0#32 ∧ recIdxEs.length = recIdxs.length ∧
            recIdxEs.length = nindices.toNat ∧
            (∀ q (_hq : q < nindices.toNat) (hql : q < uiV.length) (hqi : q < recIdxEs.length),
              LiveExprIn HX (uiV[q]'hql) (recIdxEs[q]'hqi) ∧
              HeapReach HX (rcSupp (bagAdd tdX.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lhX)
                (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nXs.toNat xsX)
                  (bagAdd (v2BagOfOptPtr lh) Riter))))))) (uiV[q]'hql)) ∧
            (∀ q (h1 : q < recIdxEs.length) (h2 : q < recIdxs.length),
              TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δvt xsFids xsVs)
                (recIdxEs[q]'h1)
                (((((vd.shiftRec (recIdxs[q]'h2)).liftN 1 (r + recArgs.length)).liftN
                  (vC.fields.length - r) recArgs.length).liftN t recArgs.length).liftN j
                    (vC.fields.length + t + recArgs.length)))) →
          v2IndTcPre st rt pool envRaw stRaw lhX lnX teX HX extX ed0 tdX lctxNX
            (bagAdd (v2BagOfOptPtr uTyX) (bagAdd (v2BagOfArrPrefix nXs.toNat xsX)
              (bagAdd (v2BagOfOptPtr lh) Riter)))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngX nindices par taV
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti uiV bu uv vv xsX F)) mV →
          v2IndBuildMinorIhVal Γc st rt uI nXs
            (v2IndBuildMinorIhCln Γc st rt ihStr uI lh ln nv uTyX nXs onNext onBreak) rc1 mV :=
        fun rc1 taV uiV recIdxEs mV htaVL huiVL hRc1Ok hPreV =>
        bmi2_ihVal_inert_walk (vC := vC) (parFids := parFids) (minFids := minFids)
          (bFids := bFids) (vFids := vFids) (xsFids := xsFids) (mCFid := mCFid) (pfxNm := pfxNm)
          (xsDomEs := xsDomEs) (recIdxEs := recIdxEs) (recArgs := recArgs) (recIdxs := recIdxs)
          (r := r) (t := t) (j := j) hInc hDec hMkAppN hMkApp hMkPi hniLe hIdxEq
          huiVL hbuL hxsXL hnXs32 hrLt hnbuEq hnbuLe hParFL hMinFL hBFidsL hVFidsL hTakeMin hTakeRec
          huIEq hMc0 hMcR0 hLe0X hSlotX hRdyX (fun h10 => by
            obtain ⟨hrcX0, hriL, hriNi, huiLv, hIdxTr⟩ := hRc1Ok h10
            obtain ⟨_, hnXsE, hxfL, hxdL, hAllNdX, _, _, _, hXsLv, hXsTr⟩ := hXsOk hrcX0
            exact ⟨hnXsE, hxfL, hxdL, hriL, hriNi, hAllNdX, hNdX,
              liveExprIn_mono_on hLeHX (heapClosed_reach H _) huIR huIL, huiLv, hXsLv, hXsTr,
              hIdxTr⟩) hPreV
          fun viTy rc2 H' viTyE m' hLeXV hSlot' hRdy' hViErr hViOk hPre' =>
            bmi2_ihCln_inert_walk (vC := vC) (parFids := parFids) (minFids := minFids)
              (bFids := bFids) (vFids := vFids) (mCFid := mCFid) (pfxNm := pfxNm)
              (bDomEs := bDomEs) (vDomEs := vDomEs) (ihBs := ihBs) (recArgs := recArgs)
              (recIdxs := recIdxs) (r := r) (t := t) (j := j) (ngStart := ng)
              (HXs := H) (lctxXs := lctxN) hGet hDec hDecArr hFindD hUserNm hAppAft hMkCd hst192
              hbuL hvvL hxsXL hnXs32 hnvLt hnvEq hngB hng0B hngGe hngXGe
              (by by_cases hrc20 : rc2 = 0#32
                  · subst hrc20; rw [ite_eq_left (hRc1Ok (hViOk rfl).1).1] at hngXU
                    rw [ite_eq_left rfl]; exact hngXU
                  · rw [ite_eq_right hrc20]; by_cases hrx : rcX = 0#32
                    · rw [ite_eq_left hrx] at hngXU; omega
                    · rw [ite_eq_right hrx] at hngXU; exact hngXU)
              (LkHeapLeOn.trans hLe0X (hLeXV.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0X
                  (fun _ hx => TwoZoneReach.root hx) p hp)))
              (LkHeapLeOn.trans hLeHX (hLeXV.anti fun p hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeHX
                  (fun _ hx => TwoZoneReach.root hx) p hp)))
              hPre.2.2.2.2.2.2.2.1 hSubXsX hSlot' hAllCd hFr hNd hRdy' hPfx0 hIh0 hIhR0 hrLt hnbuEq
              hnbuLe hBFidsL hBDomL hVFidsL hVDomL huIEq hBuH hVvH hViErr
              (fun h0 => let ⟨_, h1, h2, h3⟩ := hViOk h0; ⟨h1, h2, h3⟩) hPre'
              (fun ln' ng' te' rc' xs' HF mF hrc' hxs'L hng'U hng'Ge hLe0F hSlotF hAllCdF hFrF hNdF
                hRdyF hPreF => hBreak ln' ng' te' rc' taV uiV xs' HF extX tdX mF hrc' htaVL huiVL
                  hxs'L hng'U hng'Ge hLe0F hSlotF hAllCdF hFrF hNdF hRdyF hPreF)
              (fun nv' lh' ln' ng' te' rc' vv' xs' lctxN' HF mF hvv'L hxs'L hng'U hng'Ge hLe0F
                hSubF hSlotF hAllCdF hFrF hNdF hRdyF hErrF hOkF hPreF =>
                hNext nv' lh' ln' ng' te' rc' taV uiV vv' xs' lctxN' HF extX tdX mF htaVL huiVL
                  hvv'L hxs'L hng'U hng'Ge hLe0F hSubF hSlotF hAllCdF hFrF hNdF hRdyF hErrF
                  (fun hrc0 =>
                    let ⟨hnv', fidNew, hPush', hNotO, hLiftT, hBu', hVv', hTr', hLeX'⟩ := hOkF hrc0
                    ⟨hnv', fidNew, viTyE, hPush', hNotO, hLiftT, hBu', hVv', hTr', hLeX'⟩) hPreF)
      by_cases hrcX0 : rcX = 0#32
      · rw [ite_eq_left hrcX0]
        obtain ⟨huTyXNe, hnXsE, hxfL, hxdL, _, huTyXL, _, huTyXTr, _, _⟩ := hXsOk hrcX0
        refine bmi2_validAppOut_step hPosHelp hEqvH hst2480 hnpLe hniLe hparL htaXL huiL
          (by omega) huTyXNe huTyXL hIc0 hIcR0 hIndNm0 hIndNmR0 hPar0 hLe0X hPreX
          fun uvRes taV uiV mV htaVL huiVL hPreV hUv1 => ?_
        by_cases huv1 : uvRes ≠ 1#32
        · rw [ite_eq_left huv1]
          have hNe0 : (if uvRes = 2#32 then (15#32 : BitVec 32) else 13#32) ≠ 0#32 := by
            split <;> decide
          exact hCallValCln (if uvRes = 2#32 then 15#32 else 13#32) taV uiV [] mV htaVL huiVL
            (fun h => absurd h hNe0) hPreV
        · rw [ite_eq_right huv1]
          have huvEq : uvRes = 1#32 := Classical.not_not.mp huv1
          obtain ⟨recIdxEs, hriNi, huTyEq, huiLive⟩ := hUv1 huvEq
          rw [huTyEq] at huTyXTr
          exact hCallValCln 0#32 taV uiV recIdxEs mV htaVL huiVL (fun _ =>
            ⟨hrcX0, by omega, hriNi, huiLive,
              bmi2_ihLoop_recIdxTr (vC := vC) (minFids := minFids) (bFids := bFids)
                (vFids := vFids) (xsFids := xsFids) (mCFid := mCFid) (recArgs := recArgs)
                (r := r) (t := t) (j := j) hParFL huTyXTr⟩) hPreV
      · rw [ite_eq_right hrcX0]
        exact hCallValCln rcX taX ui [] mX htaXL huiL (fun h => absurd h hrcX0) hPreX

public section

/-- **Stage-C Master IH-Loop Walker (`v2Obs_bm_ihLoop_inert_walk`):**
constructively walks `v2IndBuildMinorIhLoop` over all `nu = (vd.recFieldsOf vC).length` recursive
fields directly into `v2Obs_bm_tail_inert_walk`, with **ZERO `hFieldBr` and ZERO semantic TC
hypotheses**! -/
theorem v2Obs_bm_ihLoop_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs idxEs : List LkExpr} {ihBs : List UInt8} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu capp : BitVec 64}
    {par minors lctx0 : List (BitVec 64)} {H0 : LkHeapMap} {ed0 : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hng0B : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hVCGet : vCtors[j]? = some vC) (hCnmV : lkNameToVName c0.name = vC.name)
    (hLpsNd : lps.Nodup)
    (hEnvCl : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB |>.addIndTypes env).Closed)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hnbuEq : nbu.toNat = vC.fields.length) (hnbuLe : nbu.toNat ≤ 64)
    (hBFidsL : bFids.length = vC.fields.length) (hBDomL : bDomEs.length = vC.fields.length)
    (hnuEq : nu.toNat = ((v2Obs_singleVd lps.length params
      ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).recFieldsOf vC).length)
    (hnuLe : nu.toNat ≤ 64) (hIdxLen : idxEs.length = vC.indices.length)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid))
    (hMcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hIh0 : LiveStrIn H0 ihStr ihBs)
    (hIhR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hBDomClean : ∀ k (hk : k < bDomEs.length),
      v2ObsPiSpineInert lkenv4 (bDomEs[k]'hk) = true ∧
      v2ObsExprClean (bDomEs[k]'hk) = true ∧ (bDomEs[k]'hk).structLooseBVarRange = 0)
    (hBDomTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      ∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3))
    (hIdxTrBu :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      ∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        (idxEs[q]'h1).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu (idxEs[q]'h1)
          (((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN j vC.fields.length))
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
      (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
    let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
    let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
    let ihsAll := (vd.recFieldsOf vC).mapIdx (fun t entry =>
      ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).liftN j
        (vC.fields.length + t))
    ∀ (rem : Nat) (uiIdx nv lh ln ng : BitVec 64) (te rc : BitVec 32)
      (ta ti ui bu uv vv xs lctxN : List (BitVec 64)) (H : LkHeapMap) (ext : AllocMap)
      (td : LkDecodeTcStateData) (vFids : List LkName) (vDomEs : List LkExpr) (m : Mem 64),
      rem = nu.toNat - uiIdx.toNat → uiIdx.toNat ≤ nu.toNat →
      (rc = 0#32 → nv = uiIdx) → nv.toNat ≤ 64 →
      ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
      uv.length = 64 → vv.length = 64 → xs.length = 32 →
      ng0.toNat ≤ ng.toNat → ng.toNat + rem * 33 + 1 ≤ ng0.toNat + 20000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
      (∀ p ∈ lctx0, p ∈ lctxN) →
      v2ObsEnvSlotsMatch H ed0 lkenv4 → v2ObsLctxAllCdecl H lctxN →
      v2ObsLctxFreshAt pfxNm ng H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td →
      (rc = 0#32 →
        vFids.length = nv.toNat ∧ vDomEs.length = nv.toNat ∧
        (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids).Nodup ∧
        (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids,
          ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) ∧
        capp ≠ 0#64 ∧
        LiveExprIn H capp (.app (v2Obs_lkMkAppN (.fvar mCFid) idxEs)
          (v2Obs_lkMkAppN (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
            (parFids.map LkExpr.fvar)) (bFids.map LkExpr.fvar))) ∧
        (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
            (hkd : k < bDomEs.length),
          LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
          v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
        (∀ k (_hk : k < nv.toNat) (hkl : k < vv.length) (hkf : k < vFids.length)
            (hkd : k < vDomEs.length),
          LiveExprIn H (vv[k]'hkl) (.fvar (vFids[k]'hkf)) ∧
          v2ObsLctxFvarTy H lctxN (vFids[k]'hkf) (vDomEs[k]'hkd)) ∧
        (∀ u (hu : u < nu.toNat) (hul : u < uv.length),
          let entry := (vd.recFieldsOf vC)[u]'(by dsimp only [vd, vIt]; omega)
          ∃ hlt : entry.1 < bu.length, uv[u]'hul = bu[entry.1]'hlt) ∧
        (∀ t (_h1 : t < vFids.length) (h2 : t < vDomEs.length) (h3 : t < ihsAll.length),
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δbu (vFids.take t) (ihsAll.take t)) (vDomEs[t]'h2) (ihsAll[t]'h3))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nv.toNat vv) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m →
      v2IndBuildMinorIhLoop Γc st rt ihStr nu
        (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q) rem uiIdx nv rc m := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
    (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
  let ihsAll := (vd.recFieldsOf vC).mapIdx (fun t entry =>
    ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1 entry.2.2.2).liftN t 0).liftN j
      (vC.fields.length + t))
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  intro rem; induction rem with
  | zero =>
    intro uiIdx nv lh ln ng te rc ta ti ui bu uv vv xs lctxN H ext td vFids vDomEs m
      hrem huiLe hnvEq hnvLe htaL htiL huiL hbuL huvL hvvL hxsL hngGe hngU hLe0 hSub0
      hSlot hAllCd hFr hNd hRdy hOk hPre
    have hNotRun : ¬ (uiIdx.ult nu = true ∧ rc = 0#32) := fun ⟨hlt, _⟩ => by
      have h1 : uiIdx.toNat < nu.toNat := by simpa [BitVec.ult] using hlt
      omega
    refine ⟨hNotRun, v2Obs_bm_tail_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
      (minFids := minFids) (bFids := bFids) (vFids := vFids) (bDomEs := bDomEs) (vDomEs := vDomEs)
      (idxEs := idxEs) hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL
      hxsL hnbuLe hnvLe (by omega) hng0B hngGe hLe0 hLctx0 hSub0 hSlot hAllCd0 hFr0 hNd0
      (fun _ => hNd) hRdy hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
      (fun hrc0 => by
        have hnvUi := hnvEq hrc0
        have hnvNu : nv.toNat = nu.toNat := by rw [hnvUi]; omega
        obtain ⟨hvfL, hvdL, hAllNd, _, hcappNe, hcappL, hBuL, hVvL, _, hVTr⟩ := hOk hrc0
        refine ⟨hVCGet, hCnmV, hLpsNd, hElim, hParFL, hMinFL, hnbuEq, hBFidsL, hBDomL,
          by omega, by omega, by omega, hIdxLen, hAllNd, hcappNe, hcappL, hBuL, hVvL, hBDomTr,
          hVTr, fun q h1 h2 => ?_⟩
        obtain ⟨hbvrQ, htrQ⟩ := hIdxTrBu q h1 h2
        have hW := v2Obs_trExprS_weakTop hEnvCl (Δbase := Δbu) (midFids := vFids) (midVs := ihsAll)
          (by simp only [ihsAll, List.length_mapIdx, vd, vIt]; omega) (fun f hf entry hent => by
            simp only [v2ObsPushLams_entries, Δbu, Δcur, VLCtx.pushLam, VLCtx.empty,
              List.append_nil, List.mem_append, List.mem_cons, List.mem_map] at hent
            intro heq
            have hDisj : f ∉ parFids ++ [mCFid] ++ minFids ++ bFids :=
              fun hm => (List.nodup_append.mp hAllNd).2.2 f hm f hf rfl
            rcases hent with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩ | hmc | ⟨p, hp, hpe⟩
            · rw [← hpe] at heq; cases heq
              exact hDisj (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1])
            · rw [← hpe] at heq; cases heq
              exact hDisj (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1])
            · rw [hmc] at heq; cases heq; exact hDisj (by simp)
            · rw [← hpe] at heq; cases heq
              exact hDisj (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1]))
          (List.nodup_append.mp hAllNd).2.1 hbvrQ htrQ
        have hLih : ihsAll.length = (vd.recFieldsOf vC).length := by simp [ihsAll]
        rw [hLih, v2Obs_bm_liftN_comm] at hW; exact hW) hPre hQ⟩
  | succ rem ih =>
    intro uiIdx nv lh ln ng te rc ta ti ui bu uv vv xs lctxN H ext td vFids vDomEs m
      hrem huiLe hnvEq hnvLe htaL htiL huiL hbuL huvL hvvL hxsL hngGe hngU hLe0 hSub0
      hSlot hAllCd hFr hNd hRdy hOk hPre
    unfold v2IndBuildMinorIhLoop
    by_cases hRun : uiIdx.ult nu = true ∧ rc = 0#32
    · rw [ite_eq_left hRun]
      obtain ⟨hUlt, hrc0⟩ := hRun
      have huiLt : uiIdx.toNat < nu.toNat := by simpa [BitVec.ult] using hUlt
      have hnvUi : nv = uiIdx := hnvEq hrc0
      have hnvUiN : nv.toNat = uiIdx.toNat := congrArg BitVec.toNat hnvUi
      obtain ⟨hvfL, hvdL, hAllNd, hAllIn, hcappNe, hcappL, hBuH, hVvH, hUvMap, hVTr⟩ := hOk hrc0
      let entry := (vd.recFieldsOf vC)[uiIdx.toNat]'(by simp only [vd, vIt] at *; omega)
      obtain ⟨hrLtF, _, hParse⟩ := v2Obs_recFieldsOf_mem_spec
        (List.getElem_mem (by
          simp only [vd, vIt] at *; omega : uiIdx.toNat < (vd.recFieldsOf vC).length))
      obtain ⟨htj0, hRecIdxsL, hFieldEq⟩ := v2Obs_bm_parseRecField_spec hParse
      have hEntryEq : entry = (entry.1, entry.2.1, 0, entry.2.2.2) :=
        Prod.ext rfl (Prod.ext rfl (Prod.ext htj0 rfl))
      have ⟨hbuLtE, huvEq⟩ := hUvMap uiIdx.toNat huiLt (by omega)
      have hAddrUv : st + 3120#64 + uiIdx * 8#64 =
          st + 3120#64 + BitVec.ofNat 64 (uiIdx.toNat * 8) :=
        congrArg (st + 3120#64 + ·) (bmi2_bv64_mul8 uiIdx)
      have huvLt : uiIdx.toNat < uv.length := by omega
      obtain ⟨Ruv, hUv1, _⟩ := v2Obs_array64_split_idx uv (st + 3120#64) uiIdx.toNat huvLt 0#64
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      let Rrd : Mem 64 → Prop :=
        Ruv ⋆ LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw ⋆
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
        cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
        array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
        array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F
      refine ⟨uv[uiIdx.toNat]'huvLt, Rrd, ?_, ?_⟩
      · unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm0
        rw [hUv1] at hm0; rw [hAddrUv]; dsimp only [Rrd]; fperm hm0
      -- Lift `bDomEs[entry.1]` from `Δ_r` to `Δvt` via `v2Obs_trExprS_weakTop` × 2!
      have hErLt : entry.1 < vC.fields.length := hrLtF
      have hDomCleanR := hBDomClean entry.1 (by omega)
      have hDomTrVt :
          let ihsL := (vd.recFieldsOf vC).take uiIdx.toNat |>.mapIdx (fun u e =>
            ((vd.ihBase vC.fields.length e.1 e.2.1 e.2.2.1 e.2.2.2).liftN u 0).liftN j
              (vC.fields.length + u))
          let Δvt := v2ObsPushLams Δbu vFids ihsL
          let xsVs := entry.2.1.mapIdx (fun a dom =>
            ((((vd.shiftRec dom).liftN 1 (entry.1 + a)).liftN (vC.fields.length - entry.1) a).liftN
              uiIdx.toNat a).liftN j (vC.fields.length + uiIdx.toNat + a))
          let idxVs := entry.2.2.2.map (fun idx =>
            ((((vd.shiftRec idx).liftN 1 (entry.1 + entry.2.1.length)).liftN
              (vC.fields.length - entry.1) entry.2.1.length).liftN uiIdx.toNat
              entry.2.1.length).liftN j (vC.fields.length + uiIdx.toNat + entry.2.1.length))
          TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δvt (bDomEs[entry.1]'(by omega))
            (VExpr.foralls xsVs (VExpr.apps (.const vIt.name vd.indLvlsInRec)
              (VExpr.bvars params.length (1 + j + vC.fields.length + uiIdx.toNat +
                entry.2.1.length) ++ idxVs))) := by
        dsimp only
        have h0 := hBDomTr entry.1 (by omega) (by omega) (by simp; exact hErLt)
        have hDropLen : (bFids.drop entry.1).length = (shiftedFieldsL.drop entry.1).length := by
          simp [shiftedFieldsL, hBFidsL]
        have hNdPre : (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup :=
          (List.nodup_append.mp hAllNd).1
        have hNdB : bFids.Nodup := (List.nodup_append.mp hNdPre).2.1
        have hW1 := v2Obs_trExprS_weakTop hEnvCl hDropLen (fun f hf entry' hent' => by
          intro heq
          have hfInDrop : f ∈ bFids.drop entry.1 := hf
          have hSplitB : bFids = bFids.take entry.1 ++ bFids.drop entry.1 :=
            (List.take_append_drop entry.1 bFids).symm
          have hNdSp : (bFids.take entry.1 ++ bFids.drop entry.1).Nodup := hSplitB ▸ hNdB
          have hNotTk : f ∉ bFids.take entry.1 :=
            fun hm => (List.nodup_append.mp hNdSp).2.2 f hm f hfInDrop rfl
          have hNotOut : f ∉ parFids ++ [mCFid] ++ minFids :=
            fun hm => (List.nodup_append.mp hNdPre).2.2 f hm f (List.mem_of_mem_drop hfInDrop) rfl
          simp only [v2ObsPushLams_entries, VLCtx.pushLam, VLCtx.empty, List.append_nil,
            List.mem_append, List.mem_cons, List.mem_map] at hent'
          rcases hent' with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩ | hmc | ⟨p, hp, hpe⟩
          · rw [← hpe] at heq; cases heq
            exact hNotTk (List.of_mem_zip (List.mem_reverse.mp hp)).1
          · rw [← hpe] at heq; cases heq
            exact hNotOut (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1])
          · rw [hmc] at heq; cases heq; exact hNotOut (by simp)
          · rw [← hpe] at heq; cases heq
            exact hNotOut (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1]))
          (hNdB.sublist (List.drop_sublist _ _)) hDomCleanR.2.2 h0
        have hRej : v2ObsPushLams (v2ObsPushLams Δcur (bFids.take entry.1)
            (shiftedFieldsL.take entry.1)) (bFids.drop entry.1) (shiftedFieldsL.drop entry.1) =
            Δbu := by
          rw [← v2ObsPushLams_append Δcur (by simp [shiftedFieldsL, hBFidsL]),
            List.take_append_drop, List.take_append_drop]
        rw [hRej] at hW1
        let ihsL := (vd.recFieldsOf vC).take uiIdx.toNat |>.mapIdx (fun u e =>
          ((vd.ihBase vC.fields.length e.1 e.2.1 e.2.2.1 e.2.2.2).liftN u 0).liftN j
            (vC.fields.length + u))
        have hIhsLL : ihsL.length = uiIdx.toNat := by
          simp only [ihsL, List.length_mapIdx, List.length_take]; simp only [vd, vIt] at *; omega
        have hW2 := v2Obs_trExprS_weakTop hEnvCl (Δbase := Δbu) (midFids := vFids) (midVs := ihsL)
          (by omega) (fun f hf entry' hent' => by
            intro heq
            have hDisj : f ∉ parFids ++ [mCFid] ++ minFids ++ bFids :=
              fun hm => (List.nodup_append.mp hAllNd).2.2 f hm f hf rfl
            simp only [v2ObsPushLams_entries, Δbu, Δcur, VLCtx.pushLam, VLCtx.empty,
              List.append_nil, List.mem_append, List.mem_cons, List.mem_map] at hent'
            rcases hent' with ⟨p, hp, hpe⟩ | ⟨p, hp, hpe⟩ | hmc | ⟨p, hp, hpe⟩
            · rw [← hpe] at heq; cases heq
              exact hDisj (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1])
            · rw [← hpe] at heq; cases heq
              exact hDisj (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1])
            · rw [hmc] at heq; cases heq; exact hDisj (by simp)
            · rw [← hpe] at heq; cases heq
              exact hDisj (by simp [(List.of_mem_zip (List.mem_reverse.mp hp)).1]))
          (List.nodup_append.mp hAllNd).2.1 hDomCleanR.2.2 hW1
        have hDropSL : (shiftedFieldsL.drop entry.1).length = vC.fields.length - entry.1 := by
          simp [shiftedFieldsL]
        rw [hDropSL, hIhsLL] at hW2
        have hShAt : shiftedFieldsL[entry.1]'(by simp [shiftedFieldsL]; exact hErLt) =
            ((vd.shiftRec (vC.fields[entry.1]'hErLt)).liftN 1 entry.1).liftN j entry.1 := by
          simp [shiftedFieldsL]
        rw [hShAt, hFieldEq] at hW2
        rw [v2Obs_liftN_recField_to_vt hErLt] at hW2
        exact hW2
      have hUi1 : (uiIdx + 1#64).toNat = uiIdx.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact bmi2_ihLoop_step (vC := vC) (parFids := parFids) (minFids := minFids) (bFids := bFids)
        (vFids := vFids) (mCFid := mCFid) (pfxNm := pfxNm) (bDomEs := bDomEs) (vDomEs := vDomEs)
        (ihBs := ihBs) (recArgs := entry.2.1) (recIdxs := entry.2.2.2) (r := entry.1)
        (t := uiIdx.toNat) (j := j) hPosHelp hEqvH hTag hGet hInc hDec
        hDecArr hInst hMkAppN hMkApp hMkPi hFindD hUserNm hAppAft hMkCd hMkLoc hWhnf hInfer
        hst192 hst2480 hnpLe hniLe hParEq hIdxEq hparL htaL huiL hbuL hvvL hxsL
        (by omega) hng0B hngGe (by omega) hnbuEq hnbuLe (by omega) hnvUiN hParFL hMinFL hBFidsL
        hBDomL (hvfL.trans hnvUiN) (hvdL.trans hnvUiN) hRecIdxsL (Nat.le_of_lt hjm)
        (by simp only [vd, vIt] at *; omega) hAllNd hAllIn hLe0 hSlot hAllCd
        hFr hNd hRdy hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 huvEq hBuH hVvH
        hDomCleanR hDomTrVt hPre
        (fun ln' ng' te' rc' ta' ui' xs' H' ext' td' m' hrc' hta'L hui'L hxs'L hng'U hng'Ge hLe0'
          hSlot' hAllCd' hFr' hNd' hRdy' hPre' =>
          v2Obs_bm_tail_inert_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
            (bFids := bFids) (vFids := vFids) (bDomEs := bDomEs) (vDomEs := vDomEs)
            (idxEs := idxEs) hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 hta'L htiL hui'L hbuL
            huvL hvvL hxs'L hnbuLe hnvLe (by omega) hng0B hng'Ge hLe0' hLctx0 hSub0 hSlot' hAllCd0
            hFr0 hNd0 (fun h => absurd h hrc') hRdy' hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
            (fun h => absurd h hrc') hPre' hQ)
        (fun nv' lh' ln' ng' te' rc' ta' ui' vv' xs' lctxN' H' ext' td' m' hta'L hui'L hvv'L hxs'L
          hng'U hng'Ge hLe0' hSub' hSlot' hAllCd' hFr' hNd' hRdy' hErr' hOk' hPre' => by
          by_cases hrc'0 : rc' = 0#32
          · subst hrc'0
            obtain ⟨hnv', fidNew, viTyE, hPush', hNotO, hLiftT, hBu', hVv', hTr', hLeX'⟩ :=
              hOk' rfl
            rw [hnvUi] at hnv'
            have hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids := by
              intro hmem; obtain ⟨ty0, hty0⟩ := hAllIn fidNew hmem
              exact hNotO fidNew ty0 hty0 rfl
            have hAllNd' : (parFids ++ [mCFid] ++ minFids ++ bFids ++ (vFids ++ [fidNew])).Nodup :=
              by
              have hP : (parFids ++ [mCFid] ++ minFids ++ bFids ++ (vFids ++ [fidNew])).Perm
                  (fidNew :: (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids)) := by
                have h1 : parFids ++ [mCFid] ++ minFids ++ bFids ++ (vFids ++ [fidNew]) =
                    (parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids) ++ [fidNew] := by
                  simp [List.append_assoc]
                rw [h1]; exact List.perm_append_singleton fidNew _
              exact hP.nodup_iff.mpr (List.nodup_cons.mpr ⟨hFidNotOld, hAllNd⟩)
            refine ih (uiIdx + 1#64) nv' lh' ln' ng' te' 0#32 ta' ti ui' bu uv vv' xs' lctxN' H'
              ext' td' (vFids ++ [fidNew]) (vDomEs ++ [viTyE]) m' (by omega) (by omega)
              (fun _ => hnv') (by rw [hnv', hUi1]; omega) hta'L htiL hui'L hbuL huvL hvv'L hxs'L
              hng'Ge (by omega) hLe0' (fun p hp => hSub' p (hSub0 p hp)) hSlot' hAllCd' hFr' hNd'
              hRdy' (fun _ => ⟨by simp [hvfL, hnvUiN, hnv', hUi1],
                by simp [hvdL, hnvUiN, hnv', hUi1], hAllNd',
                fun f hf => by
                  by_cases hfn : f = fidNew
                  · subst hfn
                    obtain ⟨_, hty⟩ := hVv' uiIdx.toNat (by rw [hnv', hUi1]; omega) (by omega)
                      (by simp [hvfL, hnvUiN]) (by simp [hvdL, hnvUiN])
                    have hGetF : (vFids ++ [f])[uiIdx.toNat]'(by simp [hvfL, hnvUiN]) = f := by
                      rw [List.getElem_append_right (by omega)]; simp [hvfL, hnvUiN]
                    have hGetD' : (vDomEs ++ [viTyE])[uiIdx.toNat]'(by simp [hvdL,
                      hnvUiN]) = viTyE := by
                      rw [List.getElem_append_right (by omega)]; simp [hvdL, hnvUiN]
                    rw [hGetF, hGetD'] at hty
                    exact ⟨viTyE, hty⟩
                  · have hfOld : f ∈ parFids ++ [mCFid] ++ minFids ++ bFids ++ vFids := by
                      simp only [List.mem_append, List.mem_singleton] at hf ⊢
                      rcases hf with ((((h1 | h2) | h3) | h4) | (h5 | h6))
                      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
                      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
                      · exact Or.inl (Or.inl (Or.inr h3))
                      · exact Or.inl (Or.inr h4)
                      · exact Or.inr h5
                      · exact absurd h6 hfn
                    obtain ⟨ty0, hty0⟩ := hAllIn f hfOld
                    exact ⟨ty0, hLiftT f ty0 hty0⟩,
                hcappNe, liveExprIn_mono_on hLeX' (heapClosed_reach H _) (TwoZoneReach.root (by
                  simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcappNe, ↓reduceIte, bagSingle]; omega))
                  hcappL,
                hBu', hVv', hUvMap, fun k h1 h2 h3 => by
                  by_cases hklt : k < uiIdx.toNat
                  · rw [List.take_append_of_le_length (by omega),
                      List.getElem_append_left (by omega)]
                    exact hVTr k (by omega) (by omega) h3
                  · have hke : k = uiIdx.toNat := by
                      simp only [List.length_append, List.length_singleton, hvfL] at h1; omega
                    subst hke
                    have hTkV : (vFids ++ [fidNew]).take uiIdx.toNat = vFids := by
                      rw [List.take_append_of_le_length (by omega),
                        List.take_of_length_le (by omega)]
                    have hGetD : (vDomEs ++ [viTyE])[uiIdx.toNat]'h2 = viTyE := by
                      rw [List.getElem_append_right (by omega)]; simp [hvdL, hnvUiN]
                    have hTkIh : ihsAll.take uiIdx.toNat =
                        ((vd.recFieldsOf vC).take uiIdx.toNat).mapIdx (fun u e =>
                          ((vd.ihBase vC.fields.length e.1 e.2.1 e.2.2.1 e.2.2.2).liftN u 0).liftN j
                            (vC.fields.length + u)) := by
                      apply List.ext_getElem (by simp [ihsAll])
                      intro a ha1 ha2; simp [ihsAll]
                    have hAtIh : ihsAll[uiIdx.toNat]'h3 =
                        ((vd.ihBase vC.fields.length entry.1 entry.2.1 0 entry.2.2.2).liftN
                          uiIdx.toNat 0).liftN j (vC.fields.length + uiIdx.toNat) := by
                      simp only [ihsAll, List.getElem_mapIdx]
                      change ((vd.ihBase vC.fields.length entry.1 entry.2.1 entry.2.2.1
                        entry.2.2.2).liftN uiIdx.toNat 0).liftN j (vC.fields.length + uiIdx.toNat) =
                          _
                      rw [htj0]
                    rw [hTkV, hGetD, hTkIh, hAtIh]; exact hTr'⟩) hPre'
          · obtain ⟨hnv', _, hlctxEq⟩ := hErr' hrc'0
            exact ih (uiIdx + 1#64) nv' lh' ln' ng' te' rc' ta' ti ui' bu uv vv' xs' lctxN' H'
              ext' td' vFids vDomEs m' (by omega) (by omega) (fun h => absurd h hrc'0)
              (by rw [hnv']; exact hnvLe) hta'L htiL hui'L hbuL huvL hvv'L hxs'L hng'Ge (by omega)
              hLe0' (hlctxEq ▸ hSub0) hSlot' hAllCd' hFr' hNd' hRdy' (fun h =>
                absurd h hrc'0) hPre')
    · rw [ite_eq_right hRun]
      have hrcNe : rc ≠ 0#32 := fun h0 => hRun ⟨by simp [BitVec.ult]; omega, h0⟩
      exact v2Obs_bm_tail_inert_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := bFids) (vFids := vFids) (bDomEs := bDomEs) (vDomEs := vDomEs) (idxEs := idxEs)
        hDec hDecArr hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe
        hnvLe (by omega) hng0B hngGe hLe0 hLctx0 hSub0 hSlot hAllCd0 hFr0 hNd0
        (fun h => absurd h hrcNe) hRdy hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
        (fun h => absurd h hrcNe) hPre hQ

end

#assert_std3 v2Obs_bm_ihLoop_inert_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh2
