/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorIh2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — `lk_v2_ind_build_minor` Stage B (`AfterTele` & `AfterVid`)
  (`SingleFile/UnivV2IndObsFieldBridgeMinorB`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_bm_afterTele_inert_walk`:**
   walks `v2IndBuildMinorAfterTele` → `v2IndBuildMinorAfterVid` (`v2Obs_validAppOut_walk` on
   `st + 2352#64`, `mk_app_n` × 3, `lk_expr_mk_const`, `lk_expr_mk_app`), preserving
   `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt`, and handing off directly
   to `v2Obs_bm_ihLoop_inert_walk` with **ZERO `hFieldBr` and ZERO semantic TC hypotheses**!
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
    throwError "SingleFile.UnivV2IndObsFieldBridgeMinorB leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorB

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
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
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
open UnivV2IndObsFieldBridgeMinorIh2
open scoped LeanQbe.T.FC

private theorem bmb_liveLevels_obj {H : LkHeapMap} {p : BitVec 64} {us : List LkLevel}
    (h : LiveLevelsIn H p us) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  cases us with
  | nil =>
    have hp : p = 1#64 := h; subst hp; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | cons _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    exact ⟨hc.1, Or.inr (Or.inr (by
      rcases hc.2.2 with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp))⟩

private theorem bmb_liveName_obj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 ∧ LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    have hp : p = 1#64 := h; subst hp; exact ⟨by decide, Or.inr (Or.inl (by decide))⟩
  | str _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    exact ⟨hc.1, Or.inr (Or.inr (by
      rcases hc.2.2 with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp))⟩
  | num _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    exact ⟨hc.1, Or.inr (Or.inr (by
      rcases hc.2.2 with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
      · exact ⟨o, ho⟩
      · cases hp))⟩

private theorem bmb_afterVid_errExit {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs idxEs : List LkExpr} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu capp : BitVec 64}
    {te rc2 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 Hx : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {mx : Mem 64}
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hst192 : st + 192#64 ≠ 0#64)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32) (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 1 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat) (hrcNe : rc2 ≠ 0#32)
    (hLeX : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 Hx)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSub0 : ∀ p ∈ lctx0, p ∈ lctxN)
    (hSlotX : v2ObsEnvSlotsMatch Hx ed0 lkenv4) (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hRdyX : v2ObsTcCachesReadyAt pfxNm ng Hx envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hPreX : v2IndTcPre st rt pool envRaw stRaw lh ln te Hx ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) mx)
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
      (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q) kih 0#64 0#64 rc2 mx := by
  refine ⟨0, fun h => hrcNe h.2, ?_⟩
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  have hPreX' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr capp) (bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat vv)
      (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))) (fun q => by
        have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
        simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPreX
  exact v2Obs_bm_tail_inert_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
    (bFids := bFids) (vFids := []) (bDomEs := bDomEs) (vDomEs := []) (idxEs := idxEs) hDec hDecArr
    hAnon hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe (by decide) hngLe
    hngB hngGe hLeX hLctx0 hSub0 hSlotX hAllCd0 hFr0 hNd0 (fun h => absurd h hrcNe) hRdyX hPfx0
    hIndNm0 hIndNmR0 hCnm0 hCnmR0 (fun h => absurd h hrcNe) hPreX' hQ

private theorem bmb_mkAppN_bu_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices
      levels recNm mC nMin tmpFv fnPtr nbu : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {fnE : LkExpr} {argEs : List LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : BitVec 64 → Mem 64 → Prop}
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hfnNe : fnPtr ≠ 0#64) (hnLe : bu.length * 8 < 2 ^ 64)
    (haLen : argEs.length = nbu.toNat) (hbuLen : nbu.toNat ≤ bu.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr fnPtr) R)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hFnL : LiveExprIn H fnPtr fnE)
    (hArgs : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hka : k < argEs.length),
      LiveExprIn H (bu[k]'hkl) (argEs[k]'hka) ∧
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) R))))
        (bu[k]'hkl))
    (hk : ∀ (out : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        R))))) H H' →
      (out ≠ 0#64 → LiveExprIn H' out (v2Obs_lkMkAppN fnE argEs)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr out) R)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m' →
      kCont out m') :
    v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64 (rt, fnPtr, nbu, st + 2608#64, ())
      kCont m :=
  ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 2608#64) (argPtrs := bu) (fnE := fnE)
    (argEs := argEs) hMkAppN hfnNe hbuLen haLen hnLe hPre hFnL hArgs
    (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
      cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
      cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
      array64 (st + 2352#64) ti ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 3120#64) uv ⋆
      array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw)
    (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  constructor <;> intro hm <;> fperm hm)
    hk, fun _ _ h => h⟩

private theorem bmb_mkAppN_par_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices
      levels recNm mC nMin tmpFv fnPtr : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {fnE : LkExpr} {argEs : List LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : BitVec 64 → Mem 64 → Prop}
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hfnNe : fnPtr ≠ 0#64) (hnLe : par.length * 8 < 2 ^ 64)
    (haLen : argEs.length = nparams.toNat) (hparLen : nparams.toNat ≤ par.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr fnPtr) R)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hFnL : LiveExprIn H fnPtr fnE)
    (hArgs : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hka : k < argEs.length),
      LiveExprIn H (par[k]'hkl) (argEs[k]'hka) ∧
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) R))))
        (par[k]'hkl))
    (hk : ∀ (out : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        R))))) H H' →
      (out ≠ 0#64 → LiveExprIn H' out (v2Obs_lkMkAppN fnE argEs)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr out) R)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m' →
      kCont out m') :
    v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
      (rt, fnPtr, nparams, st + 272#64, ()) kCont m :=
  ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 272#64) (argPtrs := par) (fnE := fnE)
    (argEs := argEs) hMkAppN hfnNe hparLen haLen hnLe hPre hFnL hArgs
    (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 2096#64) ta ⋆
      v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw)
    (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                  constructor <;> intro hm <;> fperm hm)
    hk, fun _ _ h => h⟩

private theorem bmb_mkAppN_ti_step {Γc : Env}
    {st rt pool envRaw stRaw lh ln nparams indName indConst ngPfx ng nindices
      levels recNm mC nMin tmpFv fnPtr : BitVec 64} {te : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {R : Bag} {fnE : LkExpr} {argEs : List LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : BitVec 64 → Mem 64 → Prop}
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hfnNe : fnPtr ≠ 0#64) (hnLe : ti.length * 8 < 2 ^ 64)
    (haLen : argEs.length = nindices.toNat) (htiLen : nindices.toNat ≤ ti.length)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr fnPtr) R)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hFnL : LiveExprIn H fnPtr fnE)
    (hArgs : ∀ k (_hk : k < nindices.toNat) (hkl : k < ti.length) (hka : k < argEs.length),
      LiveExprIn H (ti[k]'hkl) (argEs[k]'hka) ∧
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) R))))
        (ti[k]'hkl))
    (hk : ∀ (out : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        R))))) H H' →
      (out ≠ 0#64 → LiveExprIn H' out (v2Obs_lkMkAppN fnE argEs)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H' ext ed0 td lctxN
        (bagAdd (v2BagOfOptPtr out) R)
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m' →
      kCont out m') :
    v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
      (rt, fnPtr, nindices, st + 2352#64, ()) kCont m :=
  ⟨_, v2Obs_p5_mkAppN_val_step (argsPtr := st + 2352#64) (argPtrs := ti) (fnE := fnE)
    (argEs := argEs) hMkAppN hfnNe htiLen haLen hnLe hPre hFnL
    (fun k hk hkl hka => let ⟨hL, hR⟩ := hArgs k hk hkl hka
      ⟨hL, heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hR⟩)
    (Frest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
      cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
      cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
      array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
      array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw)
    (fun mx => by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  constructor <;> intro hm <;> fperm hm)
    hk, fun _ _ h => h⟩

private theorem bmb_afterVid_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs idxEs : List LkExpr} {ihBs : List UInt8} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu : BitVec 64} {te rc1 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hniLe : nindices.toNat ≤ 16) (hParEq : nparams.toNat = params.length)
    (hIdxEq : nindices.toNat = indices.length) (hparL : par.length = 16) (htaL : ta.length = 32)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64) (huvL : uv.length = 64)
    (hvvL : vv.length = 64) (hxsL : xs.length = 32) (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 2113 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat) (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp
      (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSub0 : ∀ p ∈ lctx0, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4) (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hAllCd : v2ObsLctxAllCdecl H lctxN) (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0)
    (hNd0 : v2ObsLctxNoDup H0 lctx0) (hFr : v2ObsLctxFreshAt pfxNm ng H lctxN)
    (hNd : v2ObsLctxNoDup H lctxN) (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name) (hCnmR0 : HeapReach H0 (rcSupp
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
    (hMc0 : LiveExprIn H0 mC (.fvar mCFid)) (hMcR0 : HeapReach H0 (rcSupp
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC)
    (hIh0 : LiveStrIn H0 ihStr ihBs) (hIhR0 : HeapReach H0 (rcSupp
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hParFL : parFids.length = params.length)
    (hOk : rc1 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      vCtors[j]? = some vC ∧ lkNameToVName c0.name = vC.name ∧ lps.Nodup ∧
      (vd.addIndTypes env).Closed ∧
      ((hasLEB = false ∧ lpsRec = lps) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
      minFids.length = j ∧ nbu.toNat = vC.fields.length ∧
      bFids.length = vC.fields.length ∧ bDomEs.length = vC.fields.length ∧
      nu.toNat = (vd.recFieldsOf vC).length ∧ nu.toNat ≤ 64 ∧
      idxEs.length = vC.indices.length ∧ idxEs.length = nindices.toNat ∧
      (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup ∧
      (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) ∧
      (∀ q (_hq : q < nindices.toNat) (hql : q < ti.length) (hqi : q < idxEs.length),
        LiveExprIn H (ti[q]'hql) (idxEs[q]'hqi) ∧
        HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
            (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) (ti[q]'hql)) ∧
      (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
          (hkd : k < bDomEs.length),
        LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
      (∀ u (hu : u < (vd.recFieldsOf vC).length) (hul : u < uv.length),
        let entry := (vd.recFieldsOf vC)[u]'hu
        ∃ hlt : entry.1 < bu.length, uv[u]'hul = bu[entry.1]'hlt) ∧
      (∀ k (hk : k < bDomEs.length),
        v2ObsPiSpineInert lkenv4 (bDomEs[k]'hk) = true ∧
        v2ObsExprClean (bDomEs[k]'hk) = true ∧ (bDomEs[k]'hk).structLooseBVarRange = 0) ∧
      (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) ∧
      (∀ q (h1 : q < idxEs.length) (h2 : q < vC.indices.length),
        (idxEs[q]'h1).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu (idxEs[q]'h1)
          (((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN j
            vC.fields.length)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    v2IndBuildMinorAfterVid Γc st rt cnm nbu
      (fun capp rc2 mC_mem => ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
        (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu capp Q) kih 0#64 0#64 rc2 mC_mem)
      rc1 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rmid := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)
  let Rall := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
  unfold v2IndBuildMinorAfterVid
  by_cases hrc : rc1 = 0#32
  · rw [ite_eq_left hrc]
    obtain ⟨hVCGet, hCnmV, hLpsNd, hEnvCl, hElim, hMinFL, hnbuEq, hBFidsL, hBDomL, hnuEq, hnuLe,
      hIdxLen, hIdxNi, hAllNd, hAllIn, hTiLive, hBuLive, hUvMap, hBDomCl, hBDomTr, hIdxTr⟩ :=
      hOk hrc
    have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
    have hMcNe : mC ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hMc0).1
    have hMcL := liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hMcR0) hMc0
    have hMcR : HeapReach H (rcSupp Rall) mC :=
      heapReach_mono_roots (fun q hq => by
        simp only [Rall, Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe0.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) mC hMcR0)
    refine ⟨mC, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm0
      fperm hm0, ?_⟩
    refine v2Obs_bm_inc_opt_step hInc hMcNe (liveExprIn_liveObjAtH hMcL) hMcR hPre
      fun H1 m1 hLe1 hPre1 => ?_
    have hLe01 := LkHeapLeOn.trans hLe0 (hLe1.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨mC, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm1
      fperm hm1,
      ⟨nindices, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1; fperm hm1, ?_⟩⟩
    refine bmb_mkAppN_ti_step (fnE := .fvar mCFid) (argEs := idxEs) hMkAppN hMcNe (by omega)
      hIdxNi (by omega) hPre1 (liveExprIn_mono_on hLe1 (heapClosed_reach H _) hMcR hMcL)
      (fun q hq hql hqi => let ⟨hL, hR⟩ := hTiLive q hq hql hqi
        ⟨liveExprIn_mono_on hLe1 (heapClosed_reach H _) hR hL,
         heapReach_mono_leOn_sub (heapClosed_reach H _) hLe1 (fun _ hx => TwoZoneReach.root hx) _
           hR⟩)
      fun ca0 H2 m2 hLe2 hCa0L hPre2 => ?_
    dsimp only
    have hLeH2 := LkHeapLeOn.trans hLe1 (hLe2.anti fun p hp =>
      heapReach_mono_leOn_sub (heapClosed_reach H _) hLe1 (fun _ hx => TwoZoneReach.root hx) p hp)
    have hLe02 := LkHeapLeOn.trans hLe01 (hLe2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hCnmL2 := liveNameIn_mono_on hLe02 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hCnmR0) hCnm0
    obtain ⟨hCnmNe, hCnmObj2⟩ := bmb_liveName_obj hCnmL2
    have hCnmR2 : HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ca0) Rmid))))) cnm :=
      heapReach_mono_roots (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe02.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) cnm hCnmR0)
    refine v2Obs_bm_inc_opt_step hInc hCnmNe hCnmObj2 hCnmR2 hPre2 fun H3 m3 hLe3 hPre3 => ?_
    have hLe03 := LkHeapLeOn.trans hLe02 (hLe3.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
    have hLvL3 := liveLevelsIn_mono_on hLe03 (heapClosed_reach H0 _)
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hLvR0) hLv0
    obtain ⟨hLvNe, hLvObj3⟩ := bmb_liveLevels_obj hLvL3
    have hLvR3 : HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cnm) (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) levels :=
      heapReach_mono_roots (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe03.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) levels hLvR0)
    refine ⟨levels, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm3
      fperm hm3, ?_⟩
    refine v2Obs_bm_inc_opt_step hInc hLvNe hLvObj3 hLvR3 hPre3 fun H4 m4 hLe4 hPre4 => ?_
    have hLe04 := LkHeapLeOn.trans hLe03 (hLe4.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hx => TwoZoneReach.root hx) p
        hp))
    have hm4 := hPre4.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨levels, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm4
      fperm hm4, ?_⟩
    have hPre4Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cnm)
      (bagAdd (v2BagOfOptPtr levels) (bagAdd (v2BagOfOptPtr ca0) Rmid)))
      (fun q => by simp only [Rmid, Rkeep0, bagAdd]; omega) hPre4
    refine ⟨_, v2_rec_expr_mk_const_step hMkC hCnmNe hLvNe hPre4Sw
      (liveNameIn_mono_on hLe04 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hCnmR0) hCnm0)
      (liveLevelsIn_mono_on hLe04 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLvR0) hLv0) hLvDb (fun in0 H5 m5 hLe5 hIn0L hPre5 => ?_), fun _ _ h => h⟩
    dsimp only
    have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) H2 H5 :=
      LkHeapLeOn.trans hLe3 (LkHeapLeOn.trans (hLe4.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3 (fun _ hx => TwoZoneReach.root hx) p
          hp))
        (hLe5.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H3 _)
          (hLe4.anti fun p' hp' => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
          (fun _ hx => TwoZoneReach.root hx) p
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe3 (fun _ hx => TwoZoneReach.root hx)
            p hp)))
    have hOnIntro : ∀ (intro : BitVec 64) (H7 : LkHeapMap) (m7 : Mem 64),
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) H2 H7 →
        (intro ≠ 0#64 → LiveExprIn H7 intro (v2Obs_lkMkAppN (v2Obs_lkMkAppN
          (.const c0.name (lps.map LkLevel.param)) (parFids.map LkExpr.fvar))
          (bFids.map LkExpr.fvar))) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H7 ext ed0 td lctxN
          (bagAdd (v2BagOfOptPtr intro) (bagAdd (v2BagOfOptPtr ca0) Rmid))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m7 →
        (if ca0 = 0#64 ∨ intro = 0#64 then
          v2IndDecOpt Γc rt ca0 (v2IndDecOpt Γc rt intro (fun m' =>
            ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
              (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu 0#64 Q) kih 0#64 0#64 15#32 m')) m7
         else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ()) (fun cap m8 =>
            ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
              (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu cap Q) kih 0#64 0#64
              (if cap = 0#64 then 15#32 else 0#32) m8) m7) := by
      intro intro H7 m7 hLe27 hIntroL hPre7
      have hLeH7 : LkHeapLeOn (HeapReach H (rcSupp Rall)) H H7 :=
        LkHeapLeOn.trans hLeH2 (hLe27.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH2 (fun _ hx => TwoZoneReach.root hx)
            p hp))
      have hLe07 := LkHeapLeOn.trans hLe0 (hLeH7.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rall, Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
          hp))
      by_cases hci : ca0 = 0#64 ∨ intro = 0#64
      · rw [ite_eq_left hci]
        refine v2Obs_bm_decOpt_step hDec (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ca0)
          (bagAdd (v2BagOfOptPtr intro) Rmid)) (fun q => by simp only [Rmid, bagAdd]; omega) hPre7)
          fun H8 m8 hLe8 hPre8 => v2Obs_bm_decOpt_step hDec hPre8 fun H9 m9 hLe9 hPre9 => ?_
        have hLeH9 : LkHeapLeOn (HeapReach H (rcSupp Rall)) H H9 := by
          have hH8 := LkHeapLeOn.trans hLeH7 (hLe8.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH7
              (fun _ hx => TwoZoneReach.root hx) p hp))
          exact LkHeapLeOn.trans hH8 (hLe9.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hH8
              (fun _ hx => TwoZoneReach.root hx) p hp))
        have hLe09 := LkHeapLeOn.trans hLe0 (hLeH9.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rall, Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx)
            p hp))
        exact bmb_afterVid_errExit (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
          (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs) (capp := 0#64) hDec hDecArr hAnon
          hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe (by omega) hngB
          hngGe (by decide) hLe09 hLctx0 hSub0
          (v2Obs_envSlotsMatch_mono (R := bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
            hPre.2.2.2.1 hPre9.2.2.2.2.2.2.2.2.1.1.1 (hLeH9.anti fun q hq => heapReach_mono_roots
              (fun x hx => by simp only [Rall, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot)
          hAllCd0 hFr0 hNd0
          (v2Obs_tcCachesReadyAt_mono (R := Rmid) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
            hPre9.2.2.2.2.2.2.2.2.1.1.1 hLeH9 (Nat.le_refl _) hRdy)
          hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0 (v2_pos_tcPre_rebag (fun q => by
            simp only [Rmid, Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre9) hQ
      · rw [ite_eq_right hci]; obtain ⟨hcaNe, hintNe⟩ := not_or.mp hci
        refine ⟨_, v2_rec_expr_mk_app_step hMkApp hcaNe hintNe
          (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ca0)
            (bagAdd (v2BagOfOptPtr intro) Rmid)) (fun q => by
              simp only [Rmid, bagAdd]; omega) hPre7)
          (liveExprIn_mono_on hLe27 (heapClosed_reach H2 _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcaNe, ↓reduceIte, bagSingle]; omega))
            (hCa0L hcaNe))
          (hIntroL hintNe) fun cap H8 m8 hLe8 hCapL hPre8 => ?_, fun _ _ h => h⟩
        have hLeH8 := LkHeapLeOn.trans hLeH7 (hLe8.anti fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH7 (fun _ hx => TwoZoneReach.root hx)
            p hp)
        have hLe08 := LkHeapLeOn.trans hLe0 (hLeH8.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rall, Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx)
            p hp))
        have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rall) lh := fun hne =>
          heapReach_mono_roots (fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega)
            (v2Obs_bm_lctx_lh_reach hPre.2.2.2.2.2.2.2.1 hne)
        have hSlot8 := v2Obs_envSlotsMatch_mono (R :=
          bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
          hPre.2.2.2.1 hPre8.2.2.2.2.2.2.2.2.1.1.1 (hLeH8.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rall, rcSupp, bagAdd] at hx ⊢; omega) hq) hSlot
        have hAllCd8 := v2Obs_lctxAllCdecl_mono hLeH8 hPre.2.2.2.2.2.2.2.1 hLhR hAllCd
        have hFr8 := v2ObsLctxFreshAt_mono hLeH8 hPre8.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
          hLhR (Nat.le_refl _) hFr
        have hNd8 := v2ObsLctxNoDup_mono hLeH8 hPre8.2.2.2.2.2.2.2.2.1.1.1 hPre.2.2.2.2.2.2.2.1
          hLhR hNd
        have hRdy8 := v2Obs_tcCachesReadyAt_mono (R := Rmid) hPre.2.2.2.2.1 hPre.2.2.2.2.2.2.2.1
          hPre8.2.2.2.2.2.2.2.2.1.1.1 hLeH8 (Nat.le_refl _) hRdy
        dsimp only
        by_cases hcap0 : cap = 0#64
        · rw [ite_eq_left hcap0]
          exact bmb_afterVid_errExit (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
            (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs) (capp := cap) hDec hDecArr hAnon
            hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe (by omega) hngB
            hngGe (by decide) hLe08 hLctx0 hSub0 hSlot8 hAllCd0 hFr0 hNd0 hRdy8 hPfx0 hIndNm0
            hIndNmR0 hCnm0 hCnmR0 hPre8 hQ
        · rw [ite_eq_right hcap0]
          have hPre8' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cap)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat vv)
              (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)))) (fun q => by
                have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
                simp only [Rmid, Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre8
          exact ⟨nu.toNat, v2Obs_bm_ihLoop_inert_walk (c0 := c0) (vC := vC) (parFids := parFids)
            (minFids := minFids) (bFids := bFids) (mCFid := mCFid) (pfxNm := pfxNm)
            (bDomEs := bDomEs) (idxEs := idxEs) (ihBs := ihBs) hPosHelp hEqvH hTag hGet hInc hDec
            hDecArr hAnon hRepPfx hInst hMkAppN hMkApp hMkPi hFindD hUserNm hAppAft hMkCd hMkLoc
            hWhnf hInfer hst192 hst2480 hnpLe hniLe hParEq hIdxEq hparL hngB hVCGet hCnmV hLpsNd
            hEnvCl hElim hParFL hMinFL hnbuEq hnbuLe hBFidsL hBDomL hnuEq hnuLe hIdxLen hLctx0
            hAllCd0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hMc0 hMcR0 hIh0 hIhR0
            hPar0 hBDomCl hBDomTr hIdxTr hQ nu.toNat 0#64 0#64 lh ln ng te 0#32 ta ti ui bu uv vv
            xs lctxN H8 ext td [] [] m8 (by simp) (Nat.zero_le _) (fun _ => rfl) (by decide) htaL
            htiL huiL hbuL huvL hvvL hxsL hngGe (by omega) hLe08 hSub0 hSlot8 hAllCd8 hFr8 hNd8
            hRdy8 (fun _ => ⟨rfl, rfl, by simpa using hAllNd,
              fun f hf => by
                simp only [List.append_nil] at hf
                obtain ⟨ty0, hty0⟩ := hAllIn f hf
                exact ⟨ty0, v2ObsLctxFvarTy_mono hLeH8 hPre.2.2.2.2.2.2.2.1 hLhR hty0⟩,
              hcap0, hCapL hcap0,
              fun k hk hkl hkf hkd =>
                let ⟨hL, hTy⟩ := hBuLive k hk hkl hkf hkd
                let hne := (v2Obs_liveExpr_ctor_s1 hL).1
                ⟨liveExprIn_mono_on hLeH8 (heapClosed_reach H _) (TwoZoneReach.root (by
                    have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
                    simp only [Rall, Rmid, rcSupp, bagAdd]; omega)) hL,
                 v2ObsLctxFvarTy_mono hLeH8 hPre.2.2.2.2.2.2.2.1 hLhR hTy⟩,
              fun _ hk => by simp at hk, fun u hu hul => hUvMap u (by omega) hul,
              fun _ h1 => by cases h1⟩) hPre8'⟩
    let kIntro (intro : BitVec 64) (m7 : Mem 64) : Prop :=
      if ca0 = 0#64 ∨ intro = 0#64 then
        v2IndDecOpt Γc rt ca0 (v2IndDecOpt Γc rt intro (fun m' =>
          ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
            (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu 0#64 Q) kih 0#64 0#64 15#32 m')) m7
      else v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ()) (fun cap m8 =>
        ∃ kih, v2IndBuildMinorIhLoop Γc st rt ihStr nu
          (v2IndBuildMinorTail Γc st rt cnm lh0 ln0 cur nbu cap Q) kih 0#64 0#64
          (if cap = 0#64 then 15#32 else 0#32) m8) m7
    have hOnIn1 : ∀ (in1 : BitVec 64) (H6 : LkHeapMap) (m6 : Mem 64),
        LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ca0) Rmid)))))) H2 H6 →
        (in1 ≠ 0#64 → LiveExprIn H6 in1 (v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar))) →
        v2IndTcPre st rt pool envRaw stRaw lh ln te H6 ext ed0 td lctxN
          (bagAdd (v2BagOfOptPtr in1) (bagAdd (v2BagOfOptPtr ca0) Rmid))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m6 →
        (if in1 ≠ 0#64 then
          v2Call1 Γc "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
            (rt, in1, nbu, st + 2608#64, ()) kIntro m6
         else kIntro 0#64 m6) := by
      intro in1 H6 m6 hLe26 hIn1L hPre6
      by_cases hi1 : in1 ≠ 0#64
      · rw [ite_eq_left hi1]
        have hLeH6 := LkHeapLeOn.trans hLeH2 (hLe26.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH2 (fun _ hx => TwoZoneReach.root hx)
            p hp))
        exact bmb_mkAppN_bu_step (fnE := v2Obs_lkMkAppN (.const c0.name (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar)) (argEs := bFids.map LkExpr.fvar) hMkAppN hi1 (by omega)
          (by simp [hBFidsL, hnbuEq]) (by omega) hPre6 (hIn1L hi1)
          (fun k hk hkl hka => by
            obtain ⟨hL, _⟩ := hBuLive k hk hkl (by omega) (by omega)
            have hne := (v2Obs_liveExpr_ctor_s1 hL).1
            have hR : HeapReach H (rcSupp Rall) (bu[k]'hkl) := TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos hk hkl hne
              simp only [Rall, Rmid, rcSupp, bagAdd]; omega)
            rw [List.getElem_map]
            exact ⟨liveExprIn_mono_on hLeH6 (heapClosed_reach H _) hR hL,
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (heapReach_mono_leOn_sub (heapClosed_reach H _) hLeH6
                  (fun _ hx => TwoZoneReach.root hx) _ hR)⟩)
          (fun intro H7 m7 hLe7 hIntroL hPre7 =>
            hOnIntro intro H7 m7 (LkHeapLeOn.trans hLe26 (hLe7.anti fun p hp =>
              heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe26
                (fun _ hx => TwoZoneReach.root hx) p hp)) hIntroL hPre7)
      · rw [ite_eq_right hi1]
        have hi10 : in1 = 0#64 := Classical.not_not.mp hi1
        exact hOnIntro 0#64 H6 m6 hLe26 (fun h => absurd rfl h) (hi10 ▸ hPre6)
    by_cases hi0 : in0 ≠ 0#64
    · rw [ite_eq_left hi0]
      have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm5; fperm hm5,
        ?_⟩
      have hLe05 := LkHeapLeOn.trans hLe02 (hLe25.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx)
          p hp))
      exact bmb_mkAppN_par_step (fnE := .const c0.name (lps.map LkLevel.param))
        (argEs := parFids.map LkExpr.fvar) hMkAppN hi0 (by omega) (by simp [hParFL, hParEq])
        (by omega) hPre5 (hIn0L hi0)
        (fun k hk hkl hka => by
          obtain ⟨hL, hR⟩ := hPar0 k hk hkl (by omega)
          rw [List.getElem_map]
          exact ⟨liveExprIn_mono_on hLe05 (heapClosed_reach H0 _)
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hR) hL,
            heapReach_mono_roots (fun q hq => by
              simp only [Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
                (hLe05.anti fun q hq => heapReach_mono_roots
                  (fun x hx => by simp only [rcSupp, bagAdd] at hx ⊢; omega) hq)
                (fun _ hx => TwoZoneReach.root hx) _ hR)⟩)
        (fun in1 H6 m6 hLe6 hIn1L hPre6 =>
          hOnIn1 in1 H6 m6 (LkHeapLeOn.trans hLe25 (hLe6.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe25
              (fun _ hx => TwoZoneReach.root hx) p hp)) hIn1L hPre6)
    · rw [ite_eq_right hi0]
      have hi00 : in0 = 0#64 := Classical.not_not.mp hi0
      exact hOnIn1 0#64 H5 m5 hLe25 (fun h => absurd rfl h) (hi00 ▸ hPre5)
  · rw [ite_eq_right hrc]
    exact bmb_afterVid_errExit (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
      (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs) (capp := 0#64) hDec hDecArr hAnon
      hRepPfx hMkCd hMkPi hst192 htaL htiL huiL hbuL huvL hvvL hxsL hnbuLe (by omega) hngB hngGe
      hrc hLe0 hLctx0 hSub0 hSlot hAllCd0 hFr0 hNd0 hRdy hPfx0 hIndNm0 hIndNmR0 hCnm0 hCnmR0
      (v2_pos_tcPre_rebag (fun q => by
        simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre) hQ

public section

/-- **Stage-B Master Walker (`v2Obs_bm_afterTele_inert_walk`):**
constructively walks `v2IndBuildMinorAfterTele` → `v2IndBuildMinorAfterVid` →
`v2Obs_bm_ihLoop_inert_walk` → `v2Obs_bm_tail_inert_walk`, preserving `v2ObsEnvSlotsMatch`,
`v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt` with **ZERO `hFieldBr`**! -/
theorem v2Obs_bm_afterTele_inert_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids bFids : List LkName} {mCFid pfxNm : LkName}
    {bDomEs : List LkExpr} {ihBs : List UInt8} {curE : LkExpr} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 lh ln nparams indName indConst ngPfx ng0 ng nindices
      levels recNm mC nMin tmpFv ihStr cnm cur nbu nu : BitVec 64} {te rc0 : BitVec 32}
    {par ta minors ti ui bu uv vv xs lctx0 lctxN : List (BitVec 64)}
    {H0 H : LkHeapMap} {ext : AllocMap} {ed0 : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFindD : Γc.Has "lk_lctx_find_decl" lkLctxFindDeclSpec)
    (hUserNm : Γc.Has "lk_ldecl_user_name" (lkLdeclFieldSpec 2#32))
    (hAppAft : Γc.Has "lk_name_append_after" v2NameAppendAfterSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForExactSpec)
    (hWhnf : ∀ ngC, Γc.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfInertAtSpec pfxNm ngC rt pool))
    (hInfer : ∀ ngC, Γc.Has "lk_v2_ind_tc_infer" (v2ObsInferFvarAtSpec pfxNm ngC rt pool))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64) (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (htaL : ta.length = 32) (htiL : ti.length = 16)
    (huiL : ui.length = 16) (hbuL : bu.length = 64) (huvL : uv.length = 64)
    (hvvL : vv.length = 64) (hxsL : xs.length = 32) (hnbuLe : nbu.toNat ≤ 64)
    (hngLe : ng.toNat + 2113 ≤ ng0.toNat + 20000) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hngGe : ng0.toNat ≤ ng.toNat)
    (hLe0 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0) (hSub0 : ∀ p ∈ lctx0, p ∈ lctxN)
    (hSlot : v2ObsEnvSlotsMatch H ed0 lkenv4) (hAllCd0 : v2ObsLctxAllCdecl H0 lctx0)
    (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hFr : v2ObsLctxFreshAt pfxNm ng H lctxN) (hNd : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ng H envRaw ed0 lctxN td)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm) (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indName)
    (hIc0 : LiveExprIn H0 indConst (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) indConst)
    (hCnm0 : LiveNameIn H0 cnm c0.name)
    (hCnmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) cnm)
    (hLv0 : LiveLevelsIn H0 levels (lps.map LkLevel.param))
    (hLvDb : ∀ u ∈ lps.map LkLevel.param, u.DepthBounded)
    (hLvR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))) levels)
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
    (hParFL : parFids.length = params.length)
    (hOk : rc0 = 0#32 →
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let Δbu := v2ObsPushLams Δcur bFids shiftedFieldsL
      let retV := VExpr.apps (.const vIt.name vd.indLvlsInRec)
        (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
          vC.indices.map (fun idx =>
            ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))
      vCtors[j]? = some vC ∧ lkNameToVName c0.name = vC.name ∧ lps.Nodup ∧
      (vd.addIndTypes env).Closed ∧
      ((hasLEB = false ∧ lpsRec = lps) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps)) ∧
      minFids.length = j ∧ nbu.toNat = vC.fields.length ∧
      bFids.length = vC.fields.length ∧ bDomEs.length = vC.fields.length ∧
      nu.toNat = (vd.recFieldsOf vC).length ∧ nu.toNat ≤ 64 ∧
      (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup ∧
      (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) ∧
      cur ≠ 0#64 ∧ LiveExprIn H cur curE ∧ curE.structLooseBVarRange = 0 ∧
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec Δbu curE retV ∧
      (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
          (hkd : k < bDomEs.length),
        LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
        v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) ∧
      (∀ u (hu : u < (vd.recFieldsOf vC).length) (hul : u < uv.length),
        let entry := (vd.recFieldsOf vC)[u]'hu
        ∃ hlt : entry.1 < bu.length, uv[u]'hul = bu[entry.1]'hlt) ∧
      (∀ k (hk : k < bDomEs.length),
        v2ObsPiSpineInert lkenv4 (bDomEs[k]'hk) = true ∧
        v2ObsExprClean (bDomEs[k]'hk) = true ∧ (bDomEs[k]'hk).structLooseBVarRange = 0) ∧
      (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
          (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m)
    (hQ : v2Obs_bmMinorInertQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q cur nbu nu rc0 m := by
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let Rmid := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0)
  let Rall := bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh) Rmid))
  unfold v2IndBuildMinorAfterTele
  by_cases hrc : rc0 = 0#32
  · rw [ite_eq_left hrc]
    obtain ⟨hVCGet, hCnmV, hLpsNd, hEnvCl, hElim, hMinFL, hnbuEq, hBFidsL, hBDomL, hnuEq, hnuLe,
      hAllNd, hAllIn, hcurNe, hcurL, hcurLc, hcurTr, hBuLive, hUvMap, hBDomCl, hBDomTr⟩ := hOk hrc
    have hLift0 : ∀ p, HeapReach H0 (rcSupp Rkeep0) p → HeapReach H (rcSupp Rall) p := fun p hp =>
      heapReach_mono_roots (fun q hq => by
        simp only [Rall, Rmid, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _)
          (hLe0.anti fun q hq => heapReach_mono_roots
            (fun x hx => by simp only [Rkeep0, rcSupp, bagAdd] at hx ⊢; omega) hq)
          (fun _ hx => TwoZoneReach.root hx) p hp)
    let Fva : Mem 64 → Prop :=
      cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆ cell64 (st + 240#64) mC ⋆
      cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆ array64 (st + 528#64) minors ⋆
      array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆ array64 (st + 3120#64) uv ⋆
      array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed0.mem (H, ext) envRaw
    have hSpTiOf : ∀ (ta' ti' : List (BitVec 64)), ta'.length = 32 → ti'.length = 16 →
        v2ExtFramedSplit ext 0#64 stRaw envRaw ed0 td
          (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta'
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti' ui bu uv vv xs F))) := by
      intro ta' ti' hta'L hti'L
      have hSpTa := v2Obs_pos_pre_ta_upd (by rw [hta'L, htaL]) hPre
      exact v2Obs_extSplit_dom_eq hSpTa fun q' my hmy h0 =>
        v2_extFramed_array64_len (ext := AllocMap.insert AllocMap.empty q' 1)
          (arr := st + 2352#64) (xs := ti) (ys := ti')
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ sfNameGenMem (st + 192#64) ngPfx ng ⋆
            cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
            array64 (st + 2096#64) ta' ⋆ cell64 (st + 96#64) levels ⋆ cell64 (st + 128#64) recNm ⋆
            cell64 (st + 240#64) mC ⋆ cell64 (st + 248#64) nMin ⋆ cell64 (st + 264#64) tmpFv ⋆
            array64 (st + 528#64) minors ⋆ array64 (st + 2480#64) ui ⋆ array64 (st + 2608#64) bu ⋆
            array64 (st + 3120#64) uv ⋆ array64 (st + 3632#64) vv ⋆ array64 (st + 4144#64) xs ⋆ F)
          (by omega)
          (fun q'' _ hq'' m0 hm0 => by
            simp only [AllocMap.insert] at hq''; split at hq''
            · subst ‹q'' = q'›
              exact h0 m0 (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm0)
            · simp [AllocMap.empty] at hq'')
          q' 1 (by simp [AllocMap.insert]) my
          (by unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hmy; fperm hmy)
    have hFrVa : ∀ (ta' ti' : List (BitVec 64)), ta'.length = 32 → ti'.length = 16 →
        LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
          cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par ⋆
          array64 (st + 2096#64) ta' ⋆ array64 (st + 2352#64) ti' ⋆ Fva) := fun ta' ti' hta'L hti'L
        q c hq mx hmx =>
      v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) (hSpTiOf ta' ti' hta'L hti'L)
        q c hq mx (by
          unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; dsimp only [Fva] at hmx
          fperm hmx)
    have hmVa : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        array64 (st + 2352#64) ti ⋆ Fva) m := by
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm
      dsimp only [Fva]; fperm hm
    refine v2Call1_mono (v2Obs_validAppOut_walk hPosHelp hEqvH hst2352 hnpLe hniLe hparL htaL
      htiL (by omega) hPre.2.2.2.2.2.2.2.2.1 hcurL (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, hcurNe, ↓reduceIte, bagSingle]; omega))
      (liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hIcR0) hIc0) (hLift0 _ hIcR0)
      (liveNameIn_mono_on hLe0 (heapClosed_reach H0 _)
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hIndNmR0) hIndNm0) (hLift0 _ hIndNmR0)
      (fun k hk hkl =>
        ⟨liveExprIn_mono_on hLe0 (heapClosed_reach H0 _)
           (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
             (hPar0 k hk hkl (by omega)).2) (hPar0 k hk hkl (by omega)).1,
         hLift0 _ (hPar0 k hk hkl (by omega)).2⟩)
      hFrVa hmVa) fun vid m1 ⟨_, ta1, ti1, hta1L, hti1L, hm1, hVid1⟩ => ?_
    have hPre1 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN Rmid
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta1
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti1 ui bu uv vv xs F)) m1 := by
      have hSpTi := hSpTiOf ta1 ti1 hta1L hti1L
      exact ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1,
        hPre.2.2.2.2.2.1, hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1,
        hPre.2.2.2.2.2.2.2.2.1, hSpTi,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool)
          hSpTi q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
           dsimp only [Fva] at hm1; fperm hm1⟩
    by_cases hvid1 : vid ≠ 1#32
    · rw [ite_eq_left hvid1]
      have hNe0 : (if vid = 2#32 then (15#32 : BitVec 32) else 13#32) ≠ 0#32 := by split <;> decide
      exact bmb_afterVid_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := bFids) (bDomEs := bDomEs) (idxEs := []) (ihBs := ihBs) hPosHelp hEqvH hTag hGet
        hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi hFindD hUserNm hAppAft
        hMkCd hMkLoc hWhnf hInfer hst192 hst2480 hnpLe hniLe hParEq hIdxEq hparL hta1L hti1L huiL
        hbuL huvL hvvL hxsL hnbuLe hngLe hngB hngGe hLe0 hLctx0 hSub0 hSlot hAllCd0 hAllCd hFr0
        hNd0 hFr hNd hRdy hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0
        hMcR0 hIh0 hIhR0 hPar0 hParFL (fun h => absurd h hNe0) hPre1 hQ
    · rw [ite_eq_right hvid1]
      have hvidEq : vid = 1#32 := Classical.not_not.mp hvid1
      obtain ⟨idxEs, hIdxNi, hCurEq, _, hTiLive⟩ := hVid1 hvidEq
      rw [hCurEq] at hcurTr hcurLc
      have ⟨hArgsL, hArgsTr⟩ := v2Obs_bm_trExprS_apps_inv hcurTr
      have hIdxLen : idxEs.length = vC.indices.length := by
        simp only [List.length_append, List.length_map, VExpr.bvars_length, hParFL] at hArgsL
        omega
      have hAppBv : ∀ (f : LkExpr) (xs : List LkExpr),
          (v2Obs_lkMkAppN f xs).structLooseBVarRange = 0 →
          ∀ x ∈ xs, x.structLooseBVarRange = 0 := by
        intro f xs; induction xs generalizing f with
        | nil => intro _ _ hx; cases hx
        | cons a rest iha =>
          intro h0 x hx
          rcases List.mem_cons.mp hx with hxa | htl
          · subst hxa
            have hFA : ∀ (g : LkExpr) (ys : List LkExpr),
                (v2Obs_lkMkAppN g ys).structLooseBVarRange = 0 → g.structLooseBVarRange = 0 := by
              intro g ys; induction ys generalizing g with
              | nil => exact id
              | cons y ys ihy =>
                intro h; have h1 := ihy (.app g y) h
                exact (Nat.max_eq_zero_iff.mp h1).1
            exact (Nat.max_eq_zero_iff.mp (hFA (.app f x) rest h0)).2
          · exact iha (.app f a) h0 x htl
      exact bmb_afterVid_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := bFids) (bDomEs := bDomEs) (idxEs := idxEs) (ihBs := ihBs) hPosHelp hEqvH hTag
        hGet hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi hFindD hUserNm
        hAppAft hMkCd hMkLoc hWhnf hInfer hst192 hst2480 hnpLe hniLe hParEq hIdxEq hparL hta1L
        hti1L huiL hbuL huvL hvvL hxsL hnbuLe hngLe hngB hngGe hLe0 hLctx0 hSub0 hSlot hAllCd0
        hAllCd hFr0 hNd0 hFr hNd hRdy hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb
        hLvR0 hMc0 hMcR0 hIh0 hIhR0 hPar0 hParFL
        (fun _ => ⟨hVCGet, hCnmV, hLpsNd, hEnvCl, hElim, hMinFL, hnbuEq, hBFidsL, hBDomL, hnuEq,
          hnuLe, hIdxLen, hIdxNi, hAllNd, hAllIn, hTiLive, hBuLive, hUvMap, hBDomCl, hBDomTr,
          fun q h1 h2 =>
            ⟨hAppBv _ _ hcurLc _ (List.mem_append_right _ (List.getElem_mem h1)), by
              have hTrQ := hArgsTr (params.length + q)
                (by simp [hParFL]; omega)
                (by simp [VExpr.bvars_length]; omega)
              have hEqL : (List.map LkExpr.fvar parFids ++ idxEs)[params.length + q]'(by
                  simp [hParFL]; omega) = idxEs[q]'h1 := by
                rw [List.getElem_append_right (by simp [hParFL])]
                congr 1; simp [hParFL]
              let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
              let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
              have hEqR : (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
                  vC.indices.map fun idx =>
                    ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j
                      vC.fields.length)[params.length + q]'(by
                  simp [VExpr.bvars_length]; omega) =
                  ((vd.shiftRec (vC.indices[q]'h2)).liftN 1 vC.fields.length).liftN j
                    vC.fields.length := by
                rw [List.getElem_append_right (by simp [VExpr.bvars_length]), List.getElem_map]
                congr 1; congr 1; congr 1; simp [VExpr.bvars_length]
              rw [hEqL, hEqR] at hTrQ; exact hTrQ⟩⟩) hPre1 hQ
  · rw [ite_eq_right hrc]
    exact bmb_afterVid_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
      (bFids := bFids) (bDomEs := bDomEs) (idxEs := []) (ihBs := ihBs) hPosHelp hEqvH hTag hGet
      hInc hDec hDecArr hAnon hRepPfx hInst hMkAppN hMkC hMkApp hMkPi hFindD hUserNm hAppAft hMkCd
      hMkLoc hWhnf hInfer hst192 hst2480 hnpLe hniLe hParEq hIdxEq hparL htaL htiL huiL hbuL huvL
      hvvL hxsL hnbuLe hngLe hngB hngGe hLe0 hLctx0 hSub0 hSlot hAllCd0 hAllCd hFr0 hNd0 hFr hNd
      hRdy hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hIh0 hIhR0
      hPar0 hParFL (fun h => absurd h hrc) hPre hQ

end

#assert_std3 v2Obs_bm_afterTele_inert_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinorB
