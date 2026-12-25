/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorStage
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — Compiled `v2ObsBuildMinorSpec` & `20/20` Pass-5 Discharge
(`SingleFile/UnivV2IndObsFinalCloseBuildMinor`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_buildMinor_of_canon` (`hS5Sem` 1 → 0!):**
   constructively walks ALL 4 stages of compiled `v2IndBuildMinorSpec` (`v2IndBuildTeleLoop`,
   `v2IndBuildMinorAfterTele`/`AfterVid`, `v2IndBuildMinorIhLoop`, `v2IndBuildMinorTail`/
   `Finish`) directly inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`!
2. **`v2Obs_buildMinor_of_canon_noFields` (`0`-hyp specialization):**
   discharges `v2ObsBuildMinorSpec` directly on `sfV2IndCanonPreEnv` with ZERO field hypotheses
   whenever `∀ vC ∈ vCtors, vC.fields = []` (e.g., `False`, `True`, `Unit`, `Bool`).
3. **`v2Obs_pass5Callees_fullyClosed_of_canon` (`20/20` = `100%` Pass-5, ZERO `hS5Sem`!):**
   plugs BOTH `v2Obs_buildRule_of_canon` AND `v2Obs_buildMinor_of_canon` into
   `v2Obs_pass5Callees_of_canon`!
4. **`v2Obs_pass5Callees_noFields_of_canon` (`0`-hyp `20/20` Pass-5 specialization).**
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
    throwError "SingleFile.UnivV2IndObsFinalCloseBuildMinor leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor



open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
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
open UnivV2SoundStepLeafCloseInd
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFullyClosedLctx UnivV2IndObsFullyClosedTcEasy UnivV2IndObsFinalClosePass5Rule
open UnivV2IndObsFinalCloseBuildMinorTr UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorTail UnivV2IndObsFinalCloseBuildMinorStage
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Pure Helper Lemmas -/

/-! ## 1. Stage A — Field Loop & Parameter Loop Walkers (`v2IndBuildTeleLoop`) -/

private def bmTeleFieldsInv (Γc : Env)
    (env : Spec.VEnv) (lps lpsRec : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isKB hasLEB : Bool) (lkenv4 : LkEnv) (vC : VInductCtor)
    (parFids minFids : List LkName) (mCFid pfxNm : LkName) (j : Nat)
    (st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64)
    (par minors : List (BitVec 64)) (H0 : LkHeapMap) (ed0 : LkDecodeEnvData)
    (rest : Bag) (F : Mem 64 → Prop) (Q : Post [i64]) (rem : Nat) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let retV := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
      vC.indices.map (fun idx =>
        ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))
  ∀ (cur nbu nu i lh ln ng : BitVec 64) (te : BitVec 32)
    (ta ti ui bu uv vv xs lctxN : List (BitVec 64))
    (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
    (curE : LkExpr) (bFids : List LkName) (bDomEs : List LkExpr) (m : Mem 64),
    rem = vC.fields.length - nbu.toNat →
    nbu.toNat ≤ vC.fields.length →
    nbu.toNat + v2ForallArity curE ≤ 64 →
    i.toNat = nparams.toNat + nbu.toNat →
    bFids.length = nbu.toNat → bDomEs.length = nbu.toNat →
    nu.toNat = ((vC.fields.take nbu.toNat).zipIdx 0).countP
      (fun p => vd.hasIndOcc p.1 && (vd.parseRecField p.2 p.1).isSome) →
    ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
    uv.length = 64 → vv.length = 64 → xs.length = 32 →
    ng0.toNat ≤ ng.toNat → ng.toNat + (64 - nbu.toNat) * 257 + 1 ≤ ng0.toNat + 20000 →
    (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup →
    (∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE) →
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
    v2ObsLctxFreshAt pfxNm ng H lctxN → v2ObsLctxNoDup H lctxN →
    cur ≠ 0#64 → LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec
      (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) curE
      (VExpr.foralls (shiftedFieldsL.drop nbu.toNat) retV) →
    (∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length),
      LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd)) →
    (∀ r (_hr : r < nu.toNat) (hrl : r < uv.length),
      ∃ k, k < nbu.toNat ∧ ∃ (hkl : k < bu.length), uv[r]'hrl = bu[k]'hkl) →
    (∀ k (_h1 : k < bFids.length) (h2 : k < bDomEs.length) (h3 : k < shiftedFieldsL.length),
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams Δcur (bFids.take k) (shiftedFieldsL.take k))
        (bDomEs[k]'h2) (shiftedFieldsL[k]'h3)) →
    v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed0 td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
        (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng nindices par ta
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu uv vv xs F)) m →
    v2IndBuildTeleLoop Γc st rt
      (v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q) rem cur nbu nu i m


private theorem bm_teleFields_afterRec {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids : List LkName} {mCFid pfxNm : LkName} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64}
    {par minors lctx0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ed0 : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    {rem : Nat} {cur nbu i lh ng lh1 ln1 ng1 ng3 loc nu' : BitVec 64} {te3 : BitVec 32}
    {ta3 ti ui bu uv' vv xs lctxN lctxN1 : List (BitVec 64)}
    {H H1 H3 : LkHeapMap} {ext3 : AllocMap} {td td3 : LkDecodeTcStateData}
    {un : LkName} {dom bd : LkExpr} {bi : LkBinderInfo}
    {unP domP bdP : BitVec 64} {sc : List UInt8} {fidNew : LkName}
    {bFids : List LkName} {bDomEs : List LkExpr} {m4 : Mem 64}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hIhBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hParFL : parFids.length = params.length)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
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
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q)
    (ih : bmTeleFieldsInv Γc env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      vC parFids minFids mCFid pfxNm j st rt pool envRaw stRaw lh0 ln0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv ihStr cnm par minors H0 ed0 rest F Q rem)
    (hrem : rem + 1 = vC.fields.length - nbu.toNat) (hkLt : nbu.toNat < vC.fields.length)
    (hArPi : nbu.toNat + (1 + v2ForallArity bd) ≤ 64)
    (hiEq : i.toNat = nparams.toNat + nbu.toNat)
    (hbfL : bFids.length = nbu.toNat) (hbdL : bDomEs.length = nbu.toNat)
    (hta3L : ta3.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huv'L : uv'.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32)
    (hngLe : ng.toNat + (64 - nbu.toNat) * 257 + 1 ≤ ng0.toNat + 20000)
    (hng1Ge : ng0.toNat ≤ ng1.toNat) (hng1Le : ng1.toNat ≤ ng.toNat + 1)
    (hng3Ge : ng1.toNat ≤ ng3.toNat) (hng3Le : ng3.toNat ≤ ng1.toNat + 256)
    (hAllNd : (parFids ++ [mCFid] ++ minFids ++ bFids).Nodup)
    (hInLctx : ∀ f ∈ parFids ++ [mCFid] ++ minFids ++ bFids, ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE)
    (hCurNe : cur ≠ 0#64) (hloc0 : loc ≠ 0#64)
    (hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1)
    (hCurLc : (LkExpr.forallE un dom bd bi).structLooseBVarRange = 0)
    (hCurTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids (params.map vd.shiftRec)).pushLam
        (some mCFid) (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
      let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
      let retV := VExpr.apps (.const vIt.name vd.indLvlsInRec)
        (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
          vC.indices.map (fun idx =>
            ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) (.forallE un dom bd bi)
        (.forallE (shiftedFieldsL[nbu.toNat]'(by simp [shiftedFieldsL]; exact hkLt))
          (VExpr.foralls (shiftedFieldsL.drop (nbu.toNat + 1)) retV)))
    (hBuLive : ∀ k (_hk : k < nbu.toNat) (hkl : k < bu.length) (hkf : k < bFids.length)
        (hkd : k < bDomEs.length),
      LiveExprIn H (bu[k]'hkl) (.fvar (bFids[k]'hkf)) ∧
      v2ObsLctxFvarTy H lctxN (bFids[k]'hkf) (bDomEs[k]'hkd))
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
    (hcPi : LkTwoZoneCtor H LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (hBdL : LiveExprIn H bdP bd)
    (hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest)))))))) cur)
    (hLe1 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest))))))))) H H1)
    (hcPi1 : LkTwoZoneCtor H1 LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (eBd1 : TwoZoneEdge H1 LkPersistMap.empty cur bdP)
    (hLocL1 : LiveExprIn H1 loc (.fvar fidNew))
    (hPush1 : lctxN1 = lh1 :: lctxN)
    (hLocTy1 : v2ObsLctxFvarTy H1 lctxN1 fidNew dom)
    (hFresh1 : ∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fidNew)
    (hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) rest)))))))) H1 H3)
    (hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H3)
    (hLctxH : LiveLctxChainMemSafe H lctxN lh)
    (hLctx1 : LiveLctxChainMemSafe H1 lctxN1 lh1)
    (hLctx3 : LiveLctxChainMemSafe H3 lctxN1 lh1)
    (hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) rest))))))) lh1)
    (hFr3 : v2ObsLctxFreshAt pfxNm ng3 H3 lctxN1) (hNd3 : v2ObsLctxNoDup H3 lctxN1)
    (hnu'Eq :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      nu'.toNat = ((vC.fields.take (nbu + 1#64).toNat).zipIdx 0).countP
        (fun p => vd.hasIndOcc p.1 && (vd.parseRecField p.2 p.1).isSome))
    (hUvInBu' : ∀ r (_hr : r < nu'.toNat) (hrl : r < uv'.length),
      ∃ k, k < (nbu + 1#64).toNat ∧ ∃ (hkl : k < (bu.set nbu.toNat loc).length),
        uv'[r]'hrl = (bu.set nbu.toNat loc)[k]'hkl)
    (hPre4 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te3 H3 ext3 ed0 td3 lctxN1
      (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat (bu.set nbu.toNat loc))
          (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng3 nindices par ta3
        (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui (bu.set nbu.toNat loc)
          uv' vv xs F)) m4) :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bdP0 m9 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bdP0, loc, ()) (fun nxt m10 =>
        v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m11 =>
          if nxt = 0#64 then v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q 0#64
            (nbu + 1#64) nu' 15#32 m11
          else v2IndBuildTeleLoop Γc st rt
            (v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q) rem nxt (nbu + 1#64)
            nu' (i + 1#64) m11) m10) m9) m4 := by
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  let bu1 := bu.set nbu.toNat loc
  have hLh4 : LkLiveHeapInv rt H3 m4 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre4.2.2.2.2.2.2.2.2.2.2.2)
      hPre4.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hcPi3 := lkTwoZoneCtor_monoOn hLe13.to_lkHeapMonoOn (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
    simp only [bagSingle, ↓reduceIte]; omega)) hcPi1
  have ⟨eBd3, _, _, hGetBd3⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi3 (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m4) hGet
    (hGetBd3 (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
  cases hbEq; cases hmx
  have hBdL3 : LiveExprIn H3 bdP bd :=
    liveExprIn_mono_on hLe13 (heapClosed_reach H1 _)
      (TwoZoneReach.step (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle, ↓reduceIte]; omega)) eBd1)
      (liveExprIn_mono_on hLe1 (heapClosed_reach H _)
        (TwoZoneReach.step hCurR0 (by
          have ⟨e0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
          exact e0)) hBdL)
  have hLocR1 : HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) (bagAdd (v2BagOfOptPtr lh0) rest)))))))
          loc :=
    TwoZoneReach.root (by
      have hlt1 : nbu.toNat < bu1.length := by simp [bu1, hbuL]; omega
      have hgetL : bu1[nbu.toNat]'hlt1 = loc := List.getElem_set_self hlt1
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat)
        (by rw [hnbu1]; omega) hlt1 (by rw [hgetL]; exact hloc0)
      rw [hgetL] at hpos
      simp only [rcSupp, bagAdd]; omega)
  have hLocL3 : LiveExprIn H3 loc (.fvar fidNew) :=
    liveExprIn_mono_on hLe13 (heapClosed_reach H1 _) hLocR1 hLocL1
  refine ⟨_, v2Obs_p5_inst1_step hInst hPre4 hBdL3
    (TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)) eBd3)
    hLocL3 (TwoZoneReach.root (by
      have hlt1 : nbu.toNat < bu1.length := by simp [bu1, hbuL]; omega
      have hgetL : bu1[nbu.toNat]'hlt1 = loc := List.getElem_set_self hlt1
      have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat)
        (by rw [hnbu1]; omega) hlt1 (by rw [hgetL]; exact hloc0)
      rw [hgetL] at hpos; simp only [bu1] at hpos
      simp only [rcSupp, bagAdd]; omega))
    (fun nxt H5 m5 hLe5 hNxtL hPre5 => ?_), fun _ _ h => h⟩
  dsimp only
  have hPre5Sw := v2_pos_tcPre_rebag
    (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt)
      (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0)))
    (fun q => by simp only [Rkeep0, bu1, bagAdd]; omega) hPre5
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre5Sw fun _ H6 m6 hLe6 hPre6 => ?_,
    fun _ _ h => h⟩
  have hLe36 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td3.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0)))))) H3
        H6 :=
    LkHeapLeOn.trans
      (hLe5.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, bu1, rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLe6.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, bu1, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H3 _)
          (hLe5.anti fun p' hp' => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep0, bu1, rcSupp, bagAdd] at hq ⊢; omega) hp')
          (fun _ hx => TwoZoneReach.root hx) p hp))
  have hLe06 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H6 :=
    LkHeapLeOn.trans hLe03 (hLe36.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe03 (fun _ hx => TwoZoneReach.root hx) p
        hp))
  have hLh3R : lh1 ≠ 1#64 → HeapReach H3 (rcSupp (bagAdd td3.bag (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0))))) lh1
        :=
    fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hLctx3 hne)
  have hFr6 := v2ObsLctxFreshAt_mono hLe36 hPre6.2.2.2.2.2.2.2.2.1.1.1 hLctx3
    hLh3R (Nat.le_refl _) hFr3
  have hNd6 := v2ObsLctxNoDup_mono hLe36 hPre6.2.2.2.2.2.2.2.2.1.1.1 hLctx3
    hLh3R hNd3
  by_cases hnxt0 : nxt = 0#64
  · rw [ite_eq_left hnxt0]
    exact v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
      (bFids := bFids) (bDomEs := bDomEs) (curE := .bvar 0) hPosHelp hEqvH hInc hDec
      hDecArr hAnon hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe
      hniLe hParEq hIdxEq hparL hta3L htiL huiL (by simp [bu1, hbuL]) huv'L hvvL hxsL
      (by omega) (by omega) hngB (by omega) hLe06 hLctx0 hFr0 hNd0 hNd6 hPfx0 hIndNm0
      hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL
      (fun h => absurd h (by decide)) (hnxt0 ▸ hPre6) hQ
  · rw [ite_eq_right hnxt0]
    have hLiftTy06 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
        v2ObsLctxFvarTy H6 lctxN1 f tyE := fun f tyE hty =>
      v2ObsLctxFvarTy_mono hLe36 hLctx3 hLh3R
        (v2ObsLctxFvarTy_mono hLe13 hLctx1 hLh1R
          (v2Obs_p5_lctxFvarTy_push hLe1 hLctxH (fun hne =>
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (v2Obs_bm_lctx_lh_reach hLctxH hne)) hPush1 hty))
    have hFidNotOld : fidNew ∉ parFids ++ [mCFid] ++ minFids ++ bFids := by
      intro hmem; obtain ⟨tyE, hty⟩ := hInLctx fidNew hmem
      exact hFresh1 fidNew tyE hty rfl
    have hAllNd' : (parFids ++ [mCFid] ++ minFids ++ (bFids ++ [fidNew])).Nodup := by
      have hPerm : (parFids ++ [mCFid] ++ minFids ++ (bFids ++ [fidNew])).Perm
          (fidNew :: (parFids ++ [mCFid] ++ minFids ++ bFids)) := by
        have h1 : parFids ++ [mCFid] ++ minFids ++ (bFids ++ [fidNew]) =
            (parFids ++ [mCFid] ++ minFids ++ bFids) ++ [fidNew] := by simp [List.append_assoc]
        rw [h1]; exact List.perm_append_singleton fidNew _
      exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hFidNotOld, hAllNd⟩)
    have hFreshΔ : vLCtxFreshFVar (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat))
        fidNew := by
      have hNotP : fidNew ∉ parFids := fun h => hFidNotOld (by simp [h])
      have hNeMc : mCFid ≠ fidNew := fun h => hFidNotOld (by simp [h])
      have hNotM : fidNew ∉ minFids := fun h => hFidNotOld (by simp [h])
      have hNotB : fidNew ∉ bFids := fun h => hFidNotOld (by simp [h])
      refine v2Obs_bm_pushLams_fresh_of_notin (v2Obs_bm_pushLams_fresh_of_notin ?_ hNotM) hNotB
      intro entry hent
      rcases List.mem_cons.mp hent with rfl | hrest
      · intro h; cases h; exact hNeMc rfl
      · exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h) hNotP entry hrest
    cases hCurTr with
    | forallE hDomTr hBdTr =>
      have hBdLc : bd.structLooseBVarRange ≤ 1 := by
        simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc; omega
      have hNxtTr0 := trExprS_open_fvar hFreshΔ hBdLc hBdTr
      have hPushEq : (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)).pushLam
          (some fidNew) (shiftedFieldsL[nbu.toNat]'(by simp [shiftedFieldsL]; exact hkLt)) =
          v2ObsPushLams Δcur (bFids ++ [fidNew]) (shiftedFieldsL.take (nbu + 1#64).toNat) := by
        rw [hnbu1, List.take_succ_eq_append_getElem (by simp [shiftedFieldsL]; exact hkLt),
          v2ObsPushLams_append Δcur (by rw [hbfL, List.length_take_of_le (by
            simp [shiftedFieldsL]; omega)])]
        rfl
      rw [hPushEq] at hNxtTr0
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine ih nxt (nbu + 1#64) nu' (i + 1#64) lh1 ln1 ng3 te3 ta3 ti ui bu1 uv' vv xs
        lctxN1 H6 ext3 td3 (bd.instantiatePure 0 [.fvar fidNew] false)
        (bFids ++ [fidNew]) (bDomEs ++ [dom]) m6 (by omega) (by omega)
        (by rw [v2Obs_bm_forallArity_inst1]; omega) (by omega)
        (by simp [hbfL, hnbu1]) (by simp [hbdL, hnbu1]) hnu'Eq hta3L htiL huiL
        (by simp [bu1, hbuL]) huv'L hvvL hxsL (by omega) (by omega) hAllNd'
        (fun f hf => by
          by_cases hfn : f = fidNew
          · subst hfn
            exact ⟨dom, v2ObsLctxFvarTy_mono hLe36 hLctx3 hLh3R
              (v2ObsLctxFvarTy_mono hLe13 hLctx1 hLh1R hLocTy1)⟩
          · have hfOld : f ∈ parFids ++ [mCFid] ++ minFids ++ bFids := by
              simp only [List.mem_append, List.mem_singleton] at hf ⊢
              rcases hf with (((h1 | h2) | h3) | (h4 | h5))
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr h2))
              · exact Or.inl (Or.inr h3)
              · exact Or.inr h4
              · exact absurd h5 hfn
            obtain ⟨tyE, hty⟩ := hInLctx f hfOld
            exact ⟨tyE, hLiftTy06 f tyE hty⟩)
        hLe06 hFr6 hNd6 hnxt0
        (liveExprIn_mono_on hLe6 (heapClosed_reach H5 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnxt0]
            simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL hnxt0))
        (Nat.le_zero.mp (v2Obs_bm_inst1_fvar_bvarRange fidNew bd 0 hBdLc))
        (by rw [← hnbu1] at hNxtTr0; exact hNxtTr0)
        (fun k hk hkl hkf hkd => by
          by_cases hklt : k < nbu.toNat
          · have hget : bu1[k]'hkl = bu[k]'(by simp [bu1] at hkl; exact hkl) :=
              List.getElem_set_ne (by omega) hkl
            obtain ⟨hL, hTy⟩ := hBuLive k hklt (by simp [bu1] at hkl; exact hkl)
              (by omega) (by omega)
            have hne := (v2Obs_liveExpr_ctor_s1 hL).1
            have hR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
                  (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
                    (bagAdd (v2BagOfOptPtr lh0) rest)))))))) (bu[k]'(by simp [bu1] at hkl; exact
                      hkl)) :=
              TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos hklt (by simp [bu1] at hkl; exact hkl) hne
                simp only [rcSupp, bagAdd]; omega)
            have hR1 : HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
                (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
                  (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
                    (bagAdd (v2BagOfOptPtr lh0) rest))))))) (bu[k]'(by simp [bu1] at hkl; exact
                      hkl)) :=
              TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat)
                  (by omega) hkl (by rw [hget]; exact hne)
                rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)
            have hR3 : HeapReach H3 (rcSupp (bagAdd td3.bag (bagAdd ed0.bag
                (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
                  Rkeep0)))))
                (bu[k]'(by simp [bu1] at hkl; exact hkl)) :=
              TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat)
                  (by omega) hkl (by rw [hget]; exact hne)
                rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)
            rw [hget, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact ⟨liveExprIn_mono_on hLe36 (heapClosed_reach H3 _) hR3
              (liveExprIn_mono_on hLe13 (heapClosed_reach H1 _) hR1
                (liveExprIn_mono_on hLe1 (heapClosed_reach H _) hR0 hL)),
              hLiftTy06 _ _ hTy⟩
          · have hke : k = nbu.toNat := by omega
            subst hke
            have hget : bu1[nbu.toNat]'hkl = loc := List.getElem_set_self hkl
            rw [hget, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [hbfL, hbdL, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨liveExprIn_mono_on hLe36 (heapClosed_reach H3 _)
              (TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (nbu + 1#64).toNat)
                  (by omega) hkl (by rw [hget]; exact hloc0)
                rw [hget] at hpos; simp only [rcSupp, bagAdd]; omega)) hLocL3,
              v2ObsLctxFvarTy_mono hLe36 hLctx3 hLh3R
                (v2ObsLctxFvarTy_mono hLe13 hLctx1 hLh1R hLocTy1)⟩)
        hUvInBu'
        (fun k h1 h2 h3 => by
          by_cases hklt : k < nbu.toNat
          · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
            exact hBDomTr k (by omega) (by omega) h3
          · have hke : k = nbu.toNat := by
              simp only [List.length_append, List.length_singleton, hbfL] at h1; omega
            subst hke
            have hTkB : (bFids ++ [fidNew]).take nbu.toNat = bFids := by
              rw [List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)]
            have hGetD : (bDomEs ++ [dom])[nbu.toNat]'h2 = dom := by
              rw [List.getElem_append_right (by omega)]
              simp [hbdL]
            rw [hTkB, hGetD]; exact hDomTr)
        hPre6


private theorem bm_teleFields_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids : List LkName} {mCFid pfxNm : LkName} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64}
    {par minors lctx0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ed0 : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hIhBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hIhEx : ∃ ihBs, LiveStrIn H0 ihStr ihBs ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hC0Get : lkIt.ctors[j]? = some c0)
    (hVCGet : vCtors[j]? = some vC) (hCnmV : lkNameToVName c0.name = vC.name)
    (hLpsNd : lps.Nodup)
    (hCtorTr0 :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC))
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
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
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    ∀ rem, bmTeleFieldsInv Γc env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      vC parFids minFids mCFid pfxNm j st rt pool envRaw stRaw lh0 ln0 nparams indName indConst
      ngPfx ng0 nindices levels recNm mC nMin tmpFv ihStr cnm par minors H0 ed0 rest F Q rem := by
  dsimp only [bmTeleFieldsInv]
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let Δcur := v2ObsPushLams ((v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid)
    (vd.motiveBase vIt)) minFids (vd.minorTele.take j)
  let shiftedFieldsL := vC.fields.mapIdx (fun i fi => ((vd.shiftRec fi).liftN 1 i).liftN j i)
  let retV := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
      vC.indices.map (fun idx =>
        ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length))
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  intro rem; induction rem with
  | zero =>
    intro cur nbu nu i lh ln ng te ta ti ui bu uv vv xs lctxN H ext td curE bFids bDomEs m
      hrem hnbuLe hArB hiEq hbfL hbdL hnuEq htaL htiL huiL hbuL huvL hvvL hxsL hngGe hngLe hAllNd
      _ hLe0 _ hNdL hCurNe hCurL _ hCurTr hBuLive hUvInBu hBDomTr hPre
    have hnbuEq : nbu.toNat = vC.fields.length := by omega
    have hDropNil : shiftedFieldsL.drop nbu.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [shiftedFieldsL, hnbuEq])
    have hTakeAll : shiftedFieldsL.take nbu.toNat = shiftedFieldsL :=
      List.take_of_length_le (by simp [shiftedFieldsL, hnbuEq])
    rw [hDropNil, hTakeAll] at hCurTr
    change TrExprS (vd.addIndTypes env) lkenv4 lpsRec (v2ObsPushLams Δcur bFids shiftedFieldsL)
      curE retV at hCurTr
    have hNotPi : ∀ un dom bd bi, curE ≠ .forallE un dom bd bi := by
      intro un dom bd bi heq; subst heq
      generalize hRetEq : retV = rV at hCurTr
      cases hCurTr with
      | forallE _ _ =>
        have hApp : ∀ (f : VExpr) (xs : List VExpr) (d b : VExpr),
            (∀ d' b', f ≠ .forallE d' b') → VExpr.apps f xs ≠ .forallE d b := by
          intro f xs d b hf; induction xs generalizing f with
          | nil => exact hf d b
          | cons a as ih => exact ih (.app f a) (fun _ _ h => by cases h)
        exact hApp _ _ _ _ (fun _ _ h => by cases h) hRetEq
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨tg, htgNe7, hTagS⟩ := v2Obs_bm_liveExpr_ne_forallE_tag hLh hCurL hNotPi
    dsimp only [v2IndBuildTeleLoop]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun t mx => t = tg ∧ mx = m) hTag hTagS)
      fun t mx ⟨htEq, hmx⟩ => ?_
    cases htEq; cases hmx
    refine ⟨htgNe7, v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids :=
      minFids)
      (bFids := bFids) (bDomEs := bDomEs) (curE := curE) hPosHelp hEqvH hInc hDec hDecArr hAnon
      hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL
      htaL htiL huiL hbuL huvL hvvL hxsL (by omega) (by omega) hngB hngGe hLe0 hLctx0 hFr0 hNd0
      hNdL hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL
      (fun _ => ⟨hCurNe, hCurL, Or.inr ⟨hIhEx, hC0Get, hVCGet, hCnmV, hLpsNd, hCtorTr0, hElim,
        hMinFL, hnbuEq, by omega, by omega, by
          have hNuR : nu.toNat = (vd.recFieldsOf vC).length := by
            rw [hnuEq, hnbuEq, List.take_length]
            exact (v2Obs_bm_recFieldsOf_go_len vd 0 vC.fields).symm
          exact hNuR, hAllNd, hBuLive, hUvInBu, hBDomTr, hCurTr⟩⟩) hPre hQ⟩
  | succ rem ih =>
    intro cur nbu nu i lh ln ng te ta ti ui bu uv vv xs lctxN H ext td curE bFids bDomEs m
      hrem hnbuLe hArB hiEq hbfL hbdL hnuEq htaL htiL huiL hbuL huvL hvvL hxsL hngGe hngLe hAllNd
      hInLctx hLe0 hFrL hNdL hCurNe hCurL hCurLc hCurTr hBuLive hUvInBu hBDomTr hPre
    have hkLt : nbu.toNat < vC.fields.length := by omega
    have hShDrop : shiftedFieldsL.drop nbu.toNat =
        shiftedFieldsL[nbu.toNat]'(by simp [shiftedFieldsL]; exact hkLt) ::
          shiftedFieldsL.drop (nbu.toNat + 1) :=
      List.drop_eq_getElem_cons (by simp [shiftedFieldsL]; exact hkLt)
    rw [hShDrop] at hCurTr
    change TrExprS (vd.addIndTypes env) lkenv4 lpsRec
      (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) curE
      (.forallE (shiftedFieldsL[nbu.toNat]'(by simp [shiftedFieldsL]; exact hkLt))
        (VExpr.foralls (shiftedFieldsL.drop (nbu.toNat + 1)) retV)) at hCurTr
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    dsimp only [v2IndBuildTeleLoop]
    by_cases hIsPi : ∃ un dom bd bi, curE = .forallE un dom bd bi
    · obtain ⟨un, dom, bd, bi, rfl⟩ := hIsPi
      rcases hCurL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
      obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcPi
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun tg mx => tg = 7#32 ∧ mx = m) hTag
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcPi.2.1]; decide)]
            refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
        fun tg mx ⟨htg, hmx⟩ => ?_
      cases htg; cases hmx; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm), ?_⟩
      dsimp only
      have hNotUlt : ¬ (i.ult nparams = true) := by simp [BitVec.ult]; omega
      rw [ite_eq_right hNotUlt]
      -- mk_local_for(st, cur)
      have hPreNg := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest))))
        (fun q => by simp only [bagAdd]; omega) hPre
      have hPfxH : LiveNameIn H ngPfx pfxNm :=
        liveNameIn_mono_on hLe0 (heapClosed_reach H0 _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx0
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
          simp only [bagSingle, ↓reduceIte]; omega)) hPfx0
      refine ⟨_, v2Obs_p5_mkLocalFor_step hMkLoc hst192 (by omega) hPfxH hFrL hNdL
        ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega))
        hPreNg (fun loc H1 lh1 ln1 ng1 lctxN1 m1 hLe1 hng1 hFr1 hNd1 hLoc0 hLocNe hPre1 => ?_),
        fun _ _ h => h⟩
      dsimp only
      have hLe01 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H1 :=
        LkHeapLeOn.trans hLe0 (hLe1.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) p
            hp))
      have hng1Ge : ng0.toNat ≤ ng1.toNat := by
        rcases hng1 with rfl | rfl
        · exact hngGe
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hng1Le : ng1.toNat ≤ ng.toNat + 1 := by
        rcases hng1 with rfl | rfl
        · omega
        · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hArPi : nbu.toNat + (1 + v2ForallArity bd) ≤ 64 := by
        simpa [v2ForallArity] using hArB
      by_cases hloc0 : loc = 0#64
      · rw [ite_eq_left hloc0]
        have hPre1' := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu) Rkeep0))
          (fun q => by
            subst hloc0; simp only [Rkeep0, bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
          hPre1
        exact v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids :=
          minFids)
          (bFids := bFids) (bDomEs := bDomEs) (curE := .forallE un dom bd bi) hPosHelp hEqvH hInc
          hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe
          hniLe hParEq hIdxEq hparL htaL htiL huiL hbuL huvL hvvL hxsL (by omega) (by omega) hngB
          hng1Ge hLe01 hLctx0 hFr0 hNd0 hNd1 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0
          hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL (fun h => absurd h (by decide)) hPre1' hQ
      · rw [ite_eq_right hloc0]
        obtain ⟨fidNew, hLocL1, hPush1, _, hLocTy1, hFresh1⟩ := hLocNe hloc0
        -- store bu[nbu] := loc
        have hBuLt : nbu.toNat < bu.length := by omega
        have hAddrBu : st + 2608#64 + nbu * 8#64 =
            st + 2608#64 + BitVec.ofNat 64 (nbu.toNat * 8) :=
          congrArg (st + 2608#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
        obtain ⟨Rbu, hBu1, hBu2⟩ := v2Obs_array64_split_idx bu (st + 2608#64) nbu.toNat hBuLt loc
        have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨bu[nbu.toNat]'hBuLt, _,
          by rw [hAddrBu]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
               v2RecBuildExtraMem at hm1; rw [hBu1] at hm1; fperm hm1, fun m2 hm2 => ?_⟩
        rw [hAddrBu] at hm2
        let bu1 := bu.set nbu.toNat loc
        have hnbu1 : (nbu + 1#64).toNat = nbu.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hBagBu1 : bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
            Rkeep0) = bagAdd (v2BagOfOptPtr loc) (bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix nbu.toNat bu)
              (bagAdd (v2BagOfOptPtr lh0) rest)))) := by
          rw [hnbu1, v2Obs_p5_bagArr_set_append hBuLt]
          funext q; simp only [Rkeep0, bagAdd]; omega
        have hPre2 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed0 td lctxN1
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) Rkeep0))
            (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices par ta
              (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F)) m2 :=
          v2_rec_build_tcPre_upd (bu2 := bu1) rfl rfl rfl (by simp [bu1, hbuL]) rfl rfl rfl
            (v2_pos_tcPre_rebag (fun q => (congrFun hBagBu1 q).symm) hPre1)
            hPre1.2.2.2.2.2.2.2.1 (hBagBu1 ▸ hPre1.2.2.2.2.2.2.2.2.1)
            (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                dsimp only [bu1]; rw [hBu2]; fperm hm2)
        have hLh2 : LkLiveHeapInv rt H1 m2 :=
          lkTwoZoneExt_to_liveHeapInv (by fperm hPre2.2.2.2.2.2.2.2.2.2.2.2)
            hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
        have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix nbu.toNat bu) (bagAdd (v2BagOfOptPtr lh0) rest)))))))) cur
                :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
            simp only [bagSingle, ↓reduceIte]; omega)
        have hcPi1 := lkTwoZoneCtor_monoOn hLe1.to_lkHeapMonoOn hCurR0 hcPi
        have ⟨eDom0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 1) (by simp) (by simp)
        have ⟨eDom1, _, _, hGetDom1⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k := 1) (by simp) (by
          simp)
        have ⟨eBd1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi1 (k := 2) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun d mx => d = domP ∧ mx = m2) hGet
          (hGetDom1 (by decide) m2 hLh2 _ _ ⟨rfl, rfl⟩)) fun d mx ⟨hdEq, hmx⟩ => ?_
        cases hdEq; cases hmx
        have hDomL1 : LiveExprIn H1 domP dom :=
          liveExprIn_mono_on hLe1 (heapClosed_reach H _) (TwoZoneReach.step hCurR0 eDom0) hDomL
        -- call lk_v2_ind_is_rec_arg(st, domP) via hIhBr.1
        have hPre2Pos : v2IndPosPre st rt pool envRaw stRaw lh1 ln1 te nparams indName indConst
            ngPfx ng1 nindices par ta H1 ext ed0 td lctxN1
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
              (bagAdd (v2BagOfOptPtr lh0) rest)))
            pfxNm lkIt.name (.const lkIt.name (lps.map LkLevel.param))
            (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti ui bu1 uv vv xs F) m2 := by
          refine ⟨hst192, by omega, hnpLe, hniLe, hparL, htaL,
            liveNameIn_mono_on hLe01 (heapClosed_reach H0 _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx0
              simp only [RkeepE0, Rkeep0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hne]
              simp only [bagSingle, ↓reduceIte]; omega)) hPfx0,
            liveNameIn_mono_on hLe01 (heapClosed_reach H0 _)
              (heapReach_mono_roots (fun q hq => by
                simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0) hIndNm0,
            heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root
                hx) indName
                (heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0)),
            liveExprIn_mono_on hLe01 (heapClosed_reach H0 _)
              (heapReach_mono_roots (fun q hq => by
                simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIcR0) hIc0,
            heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root
                hx) indConst
                (heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hIcR0)),
            fun k hk hkl => let ⟨hL, hR⟩ := hPar0 k hk hkl (by omega)
              ⟨.fvar (parFids[k]'(by omega)),
               liveExprIn_mono_on hLe01 (heapClosed_reach H0 _)
                 (heapReach_mono_roots (fun q hq => by
                   simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               heapReach_mono_roots (fun q hq => by
                 simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
                 (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx =>
                   TwoZoneReach.root hx) _
                   (heapReach_mono_roots (fun q hq => by
                     simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hR))⟩,
            v2_pos_tcPre_rebag (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre2⟩
        have hDomR1 : HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) (bagAdd (v2BagOfOptPtr lh0)
                rest))))))) domP :=
          TwoZoneReach.step (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
            simp only [bagSingle, ↓reduceIte]; omega)) eDom1
        have hDomTr1 : TrExprS (vd.addIndTypes env) lkenv4 lpsRec
            (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat)) dom
            (((vd.shiftRec (vC.fields[nbu.toNat]'hkLt)).liftN 1 nbu.toNat).liftN j nbu.toNat) := by
          cases hCurTr with | forallE hd _ => simpa [shiftedFieldsL] using hd
        refine v2Call1_mono (hIhBr.1 j c0 vC nbu.toNat lkenv4 lpsRec
            (v2ObsPushLams Δcur bFids (shiftedFieldsL.take nbu.toNat))
            hC0Get hVCGet hCnmV hLpsNd hElim hCtorTr0 hkLt hPre2Pos hDomL1 hDomTr1 hDomR1)
          fun isr m3 ⟨te3, ng3, ta3, H3, ext3, td3, _, hng3Ge, hIsrIff, hta3L, hng3Le, hPres3,
            hPre3⟩ => ?_
        have hLe13 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) (bagAdd (v2BagOfOptPtr lh0)
                rest)))))))) H1 H3 :=
          hPres3.2
        have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H3 :=
          LkHeapLeOn.trans hLe01 (hLe13.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe01 (fun _ hx => TwoZoneReach.root
              hx) p hp))
        have hLh1R : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1) (bagAdd (v2BagOfOptPtr lh0)
                rest))))))) lh1 :=
          fun hne => heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (v2Obs_bm_lctx_lh_reach hPre1.2.2.2.2.2.2.2.1 hne)
        have hFr3 := v2ObsLctxFreshAt_mono hLe13 hPre3.2.2.2.2.2.2.2.2.1.1.1 hPre1.2.2.2.2.2.2.2.1
          hLh1R hng3Ge hFr1
        have hNd3 := v2ObsLctxNoDup_mono hLe13 hPre3.2.2.2.2.2.2.2.2.1.1.1 hPre1.2.2.2.2.2.2.2.1
          hLh1R hNd1
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨te3, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3, ?_⟩
        dsimp only
        by_cases hte3 : te3 ≠ 0#32
        · rw [ite_eq_left hte3]
          have hPre3' := v2_pos_tcPre_rebag
            (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
              Rkeep0))
            (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre3
          exact v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids)
            (minFids := minFids)
            (bFids := bFids) (bDomEs := bDomEs) (curE := .forallE un dom bd bi) hPosHelp hEqvH hInc
            hDec hDecArr hAnon hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe
            hniLe hParEq hIdxEq hparL hta3L htiL huiL (by simp [bu1, hbuL]) huvL hvvL hxsL
            (by omega) (by omega) hngB (by omega) hLe03 hLctx0 hFr0 hNd0 hNd3 hPfx0 hIndNm0
            hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL
            (fun h => absurd h hte3) hPre3' hQ
        · rw [ite_eq_right hte3]
          have hte30 : te3 = 0#32 := Classical.not_not.mp hte3
          have hPre3' := v2_pos_tcPre_rebag
            (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (nbu + 1#64).toNat bu1)
              Rkeep0))
            (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre3
          have hCountStep : ((vC.fields.take (nbu + 1#64).toNat).zipIdx 0).countP
              (fun p => vd.hasIndOcc p.1 && (vd.parseRecField p.2 p.1).isSome) =
              nu.toNat + if vd.hasIndOcc (vC.fields[nbu.toNat]'hkLt) = true ∧
                (vd.parseRecField nbu.toNat (vC.fields[nbu.toNat]'hkLt)).isSome = true
                then 1 else 0 := by
            rw [hnbu1, v2Obs_bm_countP_take_succ vd vC.fields nbu.toNat hkLt, ← hnuEq]
          by_cases hisr : isr ≠ 0#32
          · rw [ite_eq_left hisr]
            have hnuLe : nu.toNat ≤ nbu.toNat := by
              rw [hnuEq]; exact Nat.le_trans (List.countP_le_length)
                (by simp [List.length_take_of_le (Nat.le_of_lt hkLt)])
            have hUvLt : nu.toNat < uv.length := by omega
            have hAddrUv : st + 3120#64 + nu * 8#64 =
                st + 3120#64 + BitVec.ofNat 64 (nu.toNat * 8) :=
              congrArg (st + 3120#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
            obtain ⟨Ruv, hUv1, hUv2⟩ := v2Obs_array64_split_idx uv (st + 3120#64) nu.toNat hUvLt loc
            have hm3' := hPre3'.2.2.2.2.2.2.2.2.2.2.2
            refine ⟨uv[nu.toNat]'hUvLt, _,
              by rw [hAddrUv]; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                   v2RecBuildExtraMem at hm3'; rw [hUv1] at hm3'; fperm hm3', fun m4 hm4 => ?_⟩
            rw [hAddrUv] at hm4
            let uv1 := uv.set nu.toNat loc
            have hnu1 : (nu + 1#64).toNat = nu.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hPre4 := v2_rec_build_tcPre_upd (uv2 := uv1) rfl rfl rfl rfl
              (by simp [uv1, huvL]) rfl rfl hPre3' hPre3'.2.2.2.2.2.2.2.1
              hPre3'.2.2.2.2.2.2.2.2.1
              (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  dsimp only [uv1]; rw [hUv2]; fperm hm4)
            have hRecTrue := (hIsrIff hte30).mp hisr
            exact bm_teleFields_afterRec hPosHelp hEqvH hGet hInc hDec hDecArr hAnon hRepPfx hMkCd
              hMkPi
              hMkAppN hMkC hMkApp hInst hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL
              hngB hParFL hLctx0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0
              hLvDb hLvR0 hMc0 hMcR0 hPar0 hQ ih hrem hkLt hArPi hiEq hbfL hbdL hta3L htiL
              huiL hbuL (by simp [uv1, huvL]) hvvL hxsL hngLe hng1Ge hng1Le hng3Ge hng3Le
              hAllNd hInLctx hCurNe hloc0 hnbu1 hCurLc hCurTr hBuLive hBDomTr hcPi hBdL hCurR0
              hLe1 hcPi1 eBd1 hLocL1 hPush1 hLocTy1 hFresh1 hLe13 hLe03
              hPre.2.2.2.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hLh1R hFr3 hNd3
              (by dsimp only; rw [hCountStep, ite_eq_left hRecTrue, hnu1])
              (fun r hr hrl => by
                by_cases hlt : r < nu.toNat
                · obtain ⟨k, hk, hkl, heq⟩ := hUvInBu r hlt (by simp [uv1] at hrl; exact hrl)
                  refine ⟨k, by omega, by simp; omega, ?_⟩
                  rw [List.getElem_set_ne (by omega) hrl, heq,
                    List.getElem_set_ne (by omega) (by simp; omega)]
                · have hreq : r = nu.toNat := by omega
                  subst hreq
                  refine ⟨nbu.toNat, by omega, by simp [hbuL]; omega, ?_⟩
                  simp [uv1, List.getElem_set_self])
              hPre4
          · rw [ite_eq_right hisr]
            have hRecFalse : ¬ (vd.hasIndOcc (vC.fields[nbu.toNat]'hkLt) = true ∧
                (vd.parseRecField nbu.toNat (vC.fields[nbu.toNat]'hkLt)).isSome = true) :=
              fun hc => hisr ((hIsrIff hte30).mpr hc)
            exact bm_teleFields_afterRec hPosHelp hEqvH hGet hInc hDec hDecArr hAnon hRepPfx hMkCd
              hMkPi
              hMkAppN hMkC hMkApp hInst hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL
              hngB hParFL hLctx0 hFr0 hNd0 hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0
              hLvDb hLvR0 hMc0 hMcR0 hPar0 hQ ih hrem hkLt hArPi hiEq hbfL hbdL hta3L htiL
              huiL hbuL huvL hvvL hxsL hngLe hng1Ge hng1Le hng3Ge hng3Le
              hAllNd hInLctx hCurNe hloc0 hnbu1 hCurLc hCurTr hBuLive hBDomTr hcPi hBdL hCurR0
              hLe1 hcPi1 eBd1 hLocL1 hPush1 hLocTy1 hFresh1 hLe13 hLe03
              hPre.2.2.2.2.2.2.2.1 hPre1.2.2.2.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hLh1R hFr3 hNd3
              (by dsimp only; rw [hCountStep, ite_eq_right hRecFalse]; omega)
              (fun r hr hrl =>
                let ⟨k, hk, hkl, heq⟩ := hUvInBu r hr hrl
                ⟨k, by omega, by simp; omega, by
                  rw [heq, List.getElem_set_ne (by omega) (by simp; omega)]⟩)
              hPre3'
    · have hNotPi : ∀ un dom bd bi, curE ≠ .forallE un dom bd bi :=
        fun un dom bd bi h => hIsPi ⟨un, dom, bd, bi, h⟩
      obtain ⟨tg, htgNe7, hTagS⟩ := v2Obs_bm_liveExpr_ne_forallE_tag hLh hCurL hNotPi
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun t mx => t = tg ∧ mx = m) hTag hTagS)
        fun t mx ⟨htEq, hmx⟩ => ?_
      cases htEq; cases hmx; rw [ite_eq_left htgNe7]
      exact v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := bFids) (bDomEs := bDomEs) (curE := curE) hPosHelp hEqvH hInc hDec hDecArr hAnon
        hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL
        htaL htiL huiL hbuL huvL hvvL hxsL (by omega) (by omega) hngB hngGe hLe0 hLctx0 hFr0 hNd0
        hNdL hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL
        (fun _ => ⟨hCurNe, hCurL, Or.inl ⟨_, _, _, hCurTr⟩⟩) hPre hQ


private theorem bm_teleParams_walk {Γc : Env}
    {env : Spec.VEnv} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {lkenv4 : LkEnv} {c0 : LkConstructor} {vC : VInductCtor}
    {parFids minFids : List LkName} {mCFid pfxNm : LkName} {j : Nat}
    {hjm : j < (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB).minorTele.length}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ng0 nindices
      levels recNm mC nMin tmpFv ihStr cnm : BitVec 64}
    {par minors ta0 ti0 ui0 bu0 uv0 vv0 xs0 lctx0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post [i64]}
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hIhBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hparL : par.length = 16) (hta0L : ta0.length = 32) (hti0L : ti0.length = 16)
    (hui0L : ui0.length = 16) (hbu0L : bu0.length = 64) (huv0L : uv0.length = 64)
    (hvv0L : vv0.length = 64) (hxs0L : xs0.length = 32)
    (hngB : ng0.toNat + 20000 ≤ 0xFFFFFFFF)
    (hIhEx : ∃ ihBs, LiveStrIn H0 ihStr ihBs ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) ihStr)
    (hC0Get : lkIt.ctors[j]? = some c0)
    (hVCGet : vCtors[j]? = some vC) (hCnmV : lkNameToVName c0.name = vC.name)
    (hLpsNd : lps.Nodup)
    (hCtorTr0 :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      TrExprS (vd.addIndTypes env) lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC))
    (hEnvCl : ((v2Obs_singleVd lps.length params
      ⟨lkNameToVName lkIt.name, indices, vCtors⟩ resLvl hasLEB isKB).addIndTypes env).Closed)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (hParFL : parFids.length = params.length) (hMinFL : minFids.length = j)
    (hAllNd0 : (parFids ++ [mCFid] ++ minFids).Nodup)
    (hInLctx0 : ∀ f ∈ parFids ++ [mCFid] ++ minFids, ∃ tyE, v2ObsLctxFvarTy H0 lctx0 f tyE)
    (hLctx0 : LiveLctxChainMemSafe H0 lctx0 lh0)
    (hFr0 : v2ObsLctxFreshAt pfxNm ng0 H0 lctx0) (hNd0 : v2ObsLctxNoDup H0 lctx0)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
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
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H0 (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) (par[k]'hkl))
    (hQ : v2Obs_bmMinorQ env lps lpsRec lkIt params indices resLvl vCtors isKB hasLEB lkenv4
      parFids minFids mCFid pfxNm j hjm st rt pool envRaw stRaw lh0 nparams indName
      indConst ngPfx ng0 nindices levels recNm mC nMin tmpFv par minors lctx0 H0 ed0 rest F Q) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    let paramsRec := params.map vd.shiftRec
    let fieldsRec := vC.fields.map vd.shiftRec
    let retBase := VExpr.apps (.const vIt.name vd.indLvlsInRec)
      (VExpr.bvars params.length vC.fields.length ++ vC.indices.map vd.shiftRec)
    ∀ (remP : Nat) (cur i : BitVec 64) (H : LkHeapMap) (curE : LkExpr) (m : Mem 64),
      remP = nparams.toNat - i.toNat → i.toNat ≤ nparams.toNat →
      i.toNat + v2ForallArity curE ≤ nparams.toNat + 64 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H →
      cur ≠ 0#64 → LiveExprIn H cur curE → curE.structLooseBVarRange = 0 →
      TrExprS (vd.addIndTypes env) lkenv4 lpsRec
        (v2ObsPushLams .empty (parFids.take i.toNat) (paramsRec.take i.toNat)) curE
        (VExpr.foralls (paramsRec.drop i.toNat ++ fieldsRec) retBase) →
      v2IndTcPre st rt pool envRaw stRaw lh0 ln0 0#32 H ext0 ed0 td0 lctx0
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx)
          rest)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng0 nindices par ta0
          (v2RecBuildExtraMem st levels recNm mC nMin tmpFv minors ti0 ui0 bu0 uv0 vv0 xs0 F)) m →
      v2IndBuildTeleLoop Γc st rt
        (v2IndBuildMinorAfterTele Γc st rt cnm ihStr lh0 ln0 Q) (remP + vC.fields.length)
        cur 0#64 0#64 i m := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  let paramsRec := params.map vd.shiftRec
  let fieldsRec := vC.fields.map vd.shiftRec
  let retBase := VExpr.apps (.const vIt.name vd.indLvlsInRec)
    (VExpr.bvars params.length vC.fields.length ++ vC.indices.map vd.shiftRec)
  let Rkeep0 := bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)
  let RkeepE0 := bagAdd ed0.bag Rkeep0
  have hLh0R0 : lh0 ≠ 1#64 → HeapReach H0 (rcSupp RkeepE0) lh0 := fun hne =>
    heapReach_mono_roots (fun q hq => by simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
      (v2Obs_bm_lctx_lh_reach hLctx0 hne)
  intro remP; induction remP with
  | zero =>
    intro cur i H curE m hremP hiLe hArB hLe0 hCurNe hCurL hCurLc hCurTr hPre
    have hiEq : i.toNat = nparams.toNat := by omega
    have hDropP : paramsRec.drop i.toNat = [] :=
      List.drop_eq_nil_of_le (by simp [paramsRec, hiEq, hParEq])
    have hTakePF : parFids.take i.toNat = parFids :=
      List.take_of_length_le (by omega)
    have hTakePV : paramsRec.take i.toNat = paramsRec :=
      List.take_of_length_le (by simp [paramsRec, hiEq, hParEq])
    rw [hDropP, List.nil_append, hTakePF, hTakePV] at hCurTr
    -- Lift TrExprS from Δ_par to Δcur via v2Obs_trExprS_weakMid (twice: [mCFid] then minFids)
    have hMcNotPar : mCFid ∉ parFids := fun h => by
      have h1 : (parFids ++ [mCFid] ++ minFids) = parFids ++ (mCFid :: minFids) := by
        simp [List.append_assoc]
      rw [h1, List.nodup_append] at hAllNd0
      exact hAllNd0.2.2 mCFid h mCFid List.mem_cons_self rfl
    have hWk1 := v2Obs_trExprS_weakMid (Δbase := v2ObsPushLams .empty parFids paramsRec)
      (midFids := [mCFid]) (topFids := []) (midVs := [vd.motiveBase vIt]) (topVs := [])
      hEnvCl rfl rfl
      (fun f hf entry hent => by
        simp only [List.mem_singleton] at hf; subst hf
        exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h) hMcNotPar entry hent)
      (fun _ _ h => by cases h) (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) hCurLc hCurTr
    have hMinNd : minFids.Nodup := by
      rw [List.nodup_append] at hAllNd0; exact hAllNd0.2.1
    have hMinDisj : ∀ f ∈ minFids, f ∉ parFids ++ [mCFid] := fun f hf hmem => by
      rw [List.nodup_append] at hAllNd0; exact hAllNd0.2.2 f hmem f hf rfl
    have hWk2 := v2Obs_trExprS_weakMid
      (Δbase := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt))
      (midFids := minFids) (topFids := []) (midVs := vd.minorTele.take j) (topVs := [])
      hEnvCl (by rw [hMinFL, List.length_take_of_le (Nat.le_of_lt hjm)]) rfl
      (by
        intro f hf entry hent
        simp only [VLCtx.pushLam, List.mem_cons] at hent
        rcases hent with rfl | hrest
        · intro hc; cases hc; exact hMinDisj mCFid hf (by simp)
        · exact v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h)
            (fun h => hMinDisj f hf (by simp [h])) entry hrest)
      (fun _ _ h => by cases h) hMinNd hCurLc hWk1
    simp only [v2ObsPushLams, List.length_singleton, List.length_nil] at hWk2
    rw [List.length_take_of_le (Nat.le_of_lt hjm)] at hWk2
    rw [v2Obs_liftN_foralls, v2Obs_liftN_foralls] at hWk2
    have hFieldsEq : ((fieldsRec.mapIdx (fun k x => x.liftN 1 (0 + k))).mapIdx
        (fun k x => x.liftN j (0 + k))) =
        vC.fields.mapIdx (fun k fi => ((vd.shiftRec fi).liftN 1 k).liftN j k) := by
      apply List.ext_getElem (by simp [fieldsRec])
      intro k h1 h2; simp [fieldsRec]
    have hRetEq : (retBase.liftN 1 (0 + fieldsRec.length)).liftN j
        (0 + (fieldsRec.mapIdx (fun k x => x.liftN 1 (0 + k))).length) =
        VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length (vC.fields.length + 1 + j) ++
            vC.indices.map (fun idx =>
              ((vd.shiftRec idx).liftN 1 vC.fields.length).liftN j vC.fields.length)) := by
      simp only [retBase, fieldsRec, List.length_mapIdx, List.length_map, Nat.zero_add]
      rw [v2Obs_bm_liftN_apps, v2Obs_bm_liftN_apps, List.map_append, List.map_append,
        v2Obs_bm_bvars_liftN_ge params.length vC.fields.length 1 vC.fields.length (Nat.le_refl _),
        v2Obs_bm_bvars_liftN_ge params.length (vC.fields.length + 1) j vC.fields.length (by omega)]
      simp only [VExpr.liftN, List.map_map, Function.comp_def]
    rw [hFieldsEq, hRetEq] at hWk2
    have hPre0 := v2_pos_tcPre_rebag
      (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat bu0)
        Rkeep0))
      (fun q => by
        have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
        simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre
    rw [Nat.zero_add]
    exact bm_teleFields_walk hPosHelp hEqvH hTag hGet hInc hDec hDecArr hAnon hRepPfx hMkCd hMkPi
      hMkAppN hMkC hMkApp hMkLoc hInst hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL hngB
      hIhEx hC0Get hVCGet hCnmV hLpsNd hCtorTr0 hElim hParFL hMinFL hLctx0 hFr0 hNd0 hPfx0
      hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hQ
      vC.fields.length cur 0#64 0#64 i lh0 ln0 ng0 0#32 ta0 ti0 ui0 bu0 uv0 vv0 xs0 lctx0 H ext0
      td0 curE [] [] m (by simp) (by simp) (by simp; omega) (by simp [hiEq]) rfl rfl (by simp)
      hta0L hti0L hui0L hbu0L huv0L hvv0L hxs0L (Nat.le_refl _)
      (Nat.add_le_add_left (by decide : (64 - (0#64 : BitVec 64).toNat) * 257 + 1 ≤ 20000)
        ng0.toNat)
      (by simpa using hAllNd0)
      (fun f hf => let ⟨tyE, hty⟩ := hInLctx0 f (by simpa using hf)
        ⟨tyE, v2ObsLctxFvarTy_mono hLe0 hLctx0 hLh0R0 hty⟩)
      hLe0
      (v2ObsLctxFreshAt_mono hLe0 hPre0.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 (Nat.le_refl _) hFr0)
      (v2ObsLctxNoDup_mono hLe0 hPre0.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0)
      hCurNe hCurL hCurLc (by simpa [v2ObsPushLams] using hWk2)
      (fun _ hk => by simp at hk) (fun _ hr => by simp at hr) (fun _ h1 => by simp at h1) hPre0
  | succ remP ih =>
    intro cur i H curE m hremP hiLe hArB hLe0 hCurNe hCurL hCurLc hCurTr hPre
    have hiLt : i.toNat < nparams.toNat := by omega
    have hPDrop : paramsRec.drop i.toNat =
        paramsRec[i.toNat]'(by simp [paramsRec]; omega) :: paramsRec.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by simp [paramsRec]; omega)
    rw [hPDrop, List.cons_append] at hCurTr
    change TrExprS (vd.addIndTypes env) lkenv4 lpsRec
      (v2ObsPushLams .empty (parFids.take i.toNat) (paramsRec.take i.toNat)) curE
      (.forallE (paramsRec[i.toNat]'(by simp [paramsRec]; omega))
        (VExpr.foralls (paramsRec.drop (i.toNat + 1) ++ fieldsRec) retBase)) at hCurTr
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    have hStepAdd : remP + 1 + vC.fields.length = (remP + vC.fields.length) + 1 := by omega
    rw [hStepAdd]; dsimp only [v2IndBuildTeleLoop]
    by_cases hIsPi : ∃ un dom bd bi, curE = .forallE un dom bd bi
    · obtain ⟨un, dom, bd, bi, rfl⟩ := hIsPi
      rcases hCurL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
      obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcPi
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun tg mx => tg = 7#32 ∧ mx = m) hTag
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcPi.2.1]; decide)]
            refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
        fun tg mx ⟨htg, hmx⟩ => ?_
      cases htg; cases hmx; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, (by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm), ?_⟩
      dsimp only
      have hUlt : i.ult nparams = true := by simp [BitVec.ult, hiLt]
      rw [ite_eq_left hUlt]
      have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun b mx => b = bdP ∧ mx = m) hGet
        (hGetBd (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun b mx ⟨hbEq, hmx⟩ => ?_
      cases hbEq; cases hmx
      have hParLt : i.toNat < par.length := by omega
      have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 272#64 + ·) (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul])
      obtain ⟨Rp, hP1, _⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hParLt 0#64
      refine ⟨par[i.toNat]'hParLt, _, by
        have hm' := hm; unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm'
        rw [hAddrP]; rw [hP1] at hm'; fperm hm', ?_⟩
      obtain ⟨hParL0, hParR0⟩ := hPar0 i.toNat hiLt hParLt (by omega)
      have hParR0E : HeapReach H0 (rcSupp RkeepE0) (par[i.toNat]'hParLt) :=
        heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, rcSupp, bagAdd] at hq ⊢; omega) hParR0
      have hParLH : LiveExprIn H (par[i.toNat]'hParLt) (.fvar (parFids[i.toNat]'(by omega))) :=
        liveExprIn_mono_on hLe0 (heapClosed_reach H0 _) hParR0E hParL0
      have hParRH : HeapReach H (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
          (bagAdd (v2BagOfOptPtr cur) Rkeep0))))) (par[i.toNat]'hParLt) :=
        heapReach_mono_roots (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx) _
            hParR0E)
      refine ⟨_, v2Obs_p5_inst1_step hInst hPre hBdL
        (TwoZoneReach.step (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
          simp only [bagSingle, ↓reduceIte]; omega)) eBd)
        hParLH hParRH (fun nxt H1 m1 hLe1 hNxtL hPre1 => ?_), fun _ _ h => h⟩
      dsimp only
      have hPre1Sw := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr nxt) Rkeep0))
        (fun q => by simp only [Rkeep0, bagAdd]; omega) hPre1
      refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre1Sw fun _ H2 m2 hLe2 hPre2 => ?_,
        fun _ _ h => h⟩
      have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp RkeepE0)) H0 H2 :=
        LkHeapLeOn.trans hLe0 (LkHeapLeOn.trans
          (hLe1.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root hx)
              p hp))
          (hLe2.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [Rkeep0, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe1.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hx => TwoZoneReach.root hx) p
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe0 (fun _ hx => TwoZoneReach.root
                hx) p hp))))
      by_cases hnxt0 : nxt = 0#64
      · rw [ite_eq_left hnxt0]
        have hPre2' := v2_pos_tcPre_rebag
          (R2 := bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat bu0)
            Rkeep0))
          (fun q => by
            subst hnxt0; have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
            simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre2
        exact v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids :=
          minFids)
          (bFids := []) (bDomEs := []) (curE := .bvar 0) hPosHelp hEqvH hInc hDec hDecArr hAnon
          hRepPfx hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq
          hparL hta0L hti0L hui0L hbu0L huv0L hvv0L hxs0L (by decide) (by omega) hngB (Nat.le_refl
            _)
          hLe02 hLctx0 hFr0 hNd0
          (v2ObsLctxNoDup_mono hLe02 hPre2'.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0)
          hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL
          (fun h => absurd h (by decide)) hPre2' hQ
      · rw [ite_eq_right hnxt0]
        have hParNd : parFids.Nodup := by
          rw [List.nodup_append, List.nodup_append] at hAllNd0; exact hAllNd0.1.1
        have hNotTake : parFids[i.toNat]'(by omega) ∉ parFids.take i.toNat :=
          v2Obs_bm_nodup_not_mem_take hParNd (by omega)
        have hFreshP : vLCtxFreshFVar (v2ObsPushLams .empty (parFids.take i.toNat)
            (paramsRec.take i.toNat)) (parFids[i.toNat]'(by omega)) :=
          v2Obs_bm_pushLams_fresh_of_notin (fun _ h => by cases h) hNotTake
        cases hCurTr with
        | forallE _ hBdTr =>
          have hBdLc : bd.structLooseBVarRange ≤ 1 := by
            simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hCurLc; omega
          have hNxtTr0 := trExprS_open_fvar hFreshP hBdLc hBdTr
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hPushEq : (v2ObsPushLams .empty (parFids.take i.toNat) (paramsRec.take
            i.toNat)).pushLam
              (some (parFids[i.toNat]'(by omega))) (paramsRec[i.toNat]'(by simp [paramsRec]; omega))
                =
              v2ObsPushLams .empty (parFids.take (i + 1#64).toNat) (paramsRec.take (i + 1#64).toNat)
                := by
            rw [hi1, List.take_succ_eq_append_getElem (by omega),
              List.take_succ_eq_append_getElem (by simp [paramsRec]; omega),
              v2ObsPushLams_append .empty (by
                rw [List.length_take_of_le (by omega), List.length_take_of_le (by
                  simp [paramsRec]; omega)])]
            rfl
          rw [hPushEq] at hNxtTr0
          exact ih nxt (i + 1#64) H2 (bd.instantiatePure 0 [.fvar (parFids[i.toNat]'(by omega))]
            false)
            m2 (by omega) (by omega) (by
              rw [v2Obs_bm_forallArity_inst1]; simp [v2ForallArity] at hArB; omega) hLe02 hnxt0
            (liveExprIn_mono_on hLe2 (heapClosed_reach H1 _)
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnxt0]
                simp only [bagSingle, ↓reduceIte]; omega)) (hNxtL hnxt0))
            (Nat.le_zero.mp (v2Obs_bm_inst1_fvar_bvarRange _ bd 0 hBdLc))
            (by rw [← hi1] at hNxtTr0; exact hNxtTr0) hPre2
    · have hNotPi : ∀ un dom bd bi, curE ≠ .forallE un dom bd bi :=
        fun un dom bd bi h => hIsPi ⟨un, dom, bd, bi, h⟩
      obtain ⟨tg, htgNe7, hTagS⟩ := v2Obs_bm_liveExpr_ne_forallE_tag hLh hCurL hNotPi
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun t mx => t = tg ∧ mx = m) hTag hTagS)
        fun t mx ⟨htEq, hmx⟩ => ?_
      cases htEq; cases hmx; rw [ite_eq_left htgNe7]
      have hPre0 := v2_pos_tcPre_rebag
        (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat bu0)
          Rkeep0))
        (fun q => by
          have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
          simp only [Rkeep0, h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre
      exact v2Obs_bm_afterTele_walk (c0 := c0) (vC := vC) (parFids := parFids) (minFids := minFids)
        (bFids := []) (bDomEs := []) (curE := curE) hPosHelp hEqvH hInc hDec hDecArr hAnon hRepPfx
        hMkCd hMkPi hMkAppN hMkC hMkApp hIhBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL hta0L
        hti0L hui0L hbu0L huv0L hvv0L hxs0L (by decide) (by omega) hngB (Nat.le_refl _) hLe0
        hLctx0 hFr0 hNd0
        (v2ObsLctxNoDup_mono hLe0 hPre0.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLh0R0 hNd0)
        hPfx0 hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 hCnmR0 hLv0 hLvDb hLvR0 hMc0 hMcR0 hPar0 hParFL
        (fun _ => ⟨hCurNe, hCurL, Or.inl ⟨_, _, _, hCurTr⟩⟩) hPre0 hQ

/-! ## 4. Abstract `Γc` Entry Wrapper & Compiled `v2ObsBuildMinorSpec` Discharge -/

private theorem bm_canon_has_exprEqv
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_expr_eqv" lkExprEqvHeapSpec := by
  have hSig : (UnivTcBudgetStepSoundL1.sfTcReachL1Fns.map Fn.sig).contains
      ("lk_expr_eqv", [i64, i64, i64, i64], [i32]) = true := by t_kernel_rfl
  obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
  cases f with
  | mk fn fa fr fb =>
    dsimp only [Fn.sig] at hEq
    rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hL1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_eqv" lkExprEqvHeapSpec :=
      fun xs m Q X hs => UnivV2Layer1bGlue.sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 ro
        (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf
        ((UnivMpzBoundLeEnv.sfMpzBoundLe_lift_asm
          (UnivTcFullAssemblyWpBase.sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec).hExprEqvHeap)
          xs m Q X hs)
    intro xs m Q X hs
    have h0 := hL1 xs m Q X hs
    have hBoth : "lk_expr_eqv" ∈ lkSfRtLiveMod.fns.map Fn.name ∧
        sfCanonΓL1 lkSfRtLiveMod ro "lk_expr_eqv" [i64, i64, i64, i64] [i32] xs m Q
          (fun _ _ _ _ => False) := by
      unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
      have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns _ _ _ xs m Q X
        (fun _ _ _ _ => False) h0
      have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
          (fns.map Fn.name) := by
        simpa only [List.append_nil] using
          envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
      exact ⟨hDom _ _ _ xs m Q _ h1, h1⟩
    exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 _ _ _ xs m Q X
      (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec _ _ _ xs m Q X (Or.inl hBoth))

private theorem bm_buildMinor_walk {Γc : Env}
    {env : Spec.VEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {rt pool : BitVec 64}
    (hBmSound : Γc.Has "lk_v2_ind_build_minor" (v2IndBuildMinorSpec Γc))
    (hPosHelp : V2IndObsPosHelperCallees Γc)
    (hS3Eqv : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γc.Has "lk_inc" lkIncSpec) (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hAnon : Γc.Has "lk_name_anon" lkNameAnonSpec)
    (hRepPfx : Γc.Has "lk_name_replace_prefix" v2NameReplacePfxSpec)
    (hInst : Γc.Has "lk_expr_instantiate1" v2ExprInst1Spec)
    (hMkC : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hMkApp : Γc.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hCnm : Γc.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γc.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec)
    (hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec)
    (hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec)
    (hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec)
    (hFieldBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool Γc) :
    Γc.Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) := by
  intro ⟨st, cnstr, ihStr, ⟨⟩⟩ m Q X hS
  obtain ⟨envRaw, stRaw, lh0, ln0, nparams, indName, indConst, ngPfx, ng0, nindices, levels, recNm,
     mC, nMin, tmpFv, te0, par, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, lctx0, H0, ext0, ed0,
     td0, rest, indNm, pfxNm, mCFid, indConstE, lvlUs, c0, vC, ihBs, lkenv4, lpsRec, parFids,
     minFids, Δcur, j, hjm, F, hBody⟩ := hS
  obtain ⟨hst192, hst2352, _, hnpLe, hniLe, hParEq, hIdxEq, hparL, hta0L, _, hti0L, hui0L, hbu0L,
     huv0L, hvv0L, hxs0L, hngB, hArGe, hArLe, hC0Get, hVCGet, hCnmV, hLpsNd, hEnvCl, hCtorTr0,
     hElim, hIndNmEq, hIcEq, hLvEq, hParFL, hMinFL, hAllNd0, hInLctx0, hΔcurEq, hCnstrR,
     hCnstrReach, hIh0, hIhR0, hIndNm0, hIndNmR0, hIc0, hIcR0, hLv0, hLvDb, hLvR0, hMc0, hMcR0,
     hPfx0, hFr0, hNd0, hPar0, _, hPre0, hQ⟩ := hBody
  subst hIndNmEq; subst hIcEq; subst hLvEq; subst hΔcurEq
  refine hBmSound (st, cnstr, ihStr, ()) m Q X ?_
  dsimp only [v2IndBuildMinorSpec]
  have hm0 := hPre0.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨rt, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, ?_⟩
  refine v2Obs_bm_wr_te_tcPre (te' := 0#32) hPre0 fun m1 hPre1 => ?_
  rcases hCnstrR with ⟨cnmP, ctyP, hcCnstr, hCnm0, hCty0⟩
  have hLh1 : LkLiveHeapInv rt H0 m1 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre1.2.2.2.2.2.2.2.2.2.2.2)
      hPre1.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨eCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCnstr (k := 0) (by simp) (by simp)
  have ⟨eCty, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCnstr (k := 1) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun c mx => c = cnmP ∧ mx = m1) hCnm
    (hGetCnm m1 hLh1 _ _ ⟨rfl, rfl⟩))
    fun c mx ⟨hcEq, hmx⟩ => ?_
  cases hcEq; cases hmx
  have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  have hm1L : ∃ R, (cell64 (st + 168#64) lh0 ⋆ cell64 (st + 176#64) ln0 ⋆ R) m1 := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm1
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm1
    exact ⟨_, by fperm hm1⟩
  obtain ⟨_, hm1L'⟩ := hm1L
  refine ⟨lh0, _, by fperm hm1L', ⟨ln0, _, by fperm hm1L', ?_⟩⟩
  have hLh0Info := v2_pos_lctx_live_info hPre1.2.2.2.2.2.2.2.1
  have hLh0R : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lh0 :=
    TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLh0Info.1]
      simp only [bagSingle, ↓reduceIte]; omega)
  refine v2Obs_bm_inc_opt_step hInc hLh0Info.1 hLh0Info.2.1 hLh0R hPre1 fun H2 m2 hLe02 hPre2 => ?_
  have hLh2 : LkLiveHeapInv rt H2 m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre2.2.2.2.2.2.2.2.2.2.2.2)
      hPre2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hcCnstr2 := lkTwoZoneCtor_monoOn hLe02.to_lkHeapMonoOn
    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hCnstrReach)
    hcCnstr
  have ⟨eCty2, _, hGetCty2, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCnstr2 (k := 1) (by simp) (by
    simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun t mx => t = ctyP ∧ mx = m2) hCty
    (hGetCty2 m2 hLh2 _ _ ⟨rfl, rfl⟩))
    fun t mx ⟨htEq, hmx⟩ => ?_
  cases htEq; cases hmx
  have hCtyNe : ctyP ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hCty0).1
  have hCtyL2 : LiveExprIn H2 ctyP c0.type :=
    liveExprIn_mono_on hLe02 (heapClosed_reach H0 _)
      (TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hCnstrReach) eCty) hCty0
  have hCtyR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr lh0) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) ctyP :=
    TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx)
        cnstr
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hCnstrReach))) eCty2
  refine v2Obs_bm_inc_opt_step hInc hCtyNe (liveExprIn_liveObjAtH hCtyL2) hCtyR2 hPre2 fun H3 m3
    hLe23 hPre3 => ?_
  have hLe03 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh0)
      (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H3 :=
    LkHeapLeOn.trans
      (hLe02.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLe23.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02 (fun _ hx => TwoZoneReach.root hx) p
          (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)))
  have hCtorSh := v2Obs_bm_ctorType_shiftRec hEnvCl hElim hCtorTr0
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  have hCtorEq : vd.shiftRec (vd.ctorTypeExpr vIt vC) =
      VExpr.foralls (params.map vd.shiftRec ++ vC.fields.map vd.shiftRec)
        (VExpr.apps (.const vIt.name vd.indLvlsInRec)
          (VExpr.bvars params.length vC.fields.length ++ vC.indices.map vd.shiftRec)) := by
    unfold VInductDecl.ctorTypeExpr
    rw [v2Obs_bm_foralls_shiftRec, List.map_append, v2Obs_bm_apps_shiftRec, List.map_append,
      v2Obs_bm_bvars_shiftRec, v2Obs_bm_ctor_const_shiftRec]; rfl
  dsimp only at hCtorSh; rw [hCtorEq] at hCtorSh
  refine ⟨nparams.toNat + vC.fields.length, ?_⟩
  exact bm_teleParams_walk hPosHelp hS3Eqv hTag hGet hInc hDec hDecArr hAnon hRepPfx hMkCd hMkPi
    hMkAppN hMkC hMkApp hMkLoc hInst hFieldBr hst192 hst2352 hnpLe hniLe hParEq hIdxEq hparL hta0L
    hti0L hui0L hbu0L huv0L hvv0L hxs0L hngB ⟨ihBs, hIh0, hIhR0⟩ hC0Get hVCGet hCnmV hLpsNd
    hCtorTr0 hEnvCl hElim hParFL hMinFL hAllNd0 hInLctx0 hPre0.2.2.2.2.2.2.2.1 hFr0 hNd0 hPfx0
    hIndNm0 hIndNmR0 hIc0 hIcR0 hCnm0 (TwoZoneReach.step hCnstrReach eCnm) hLv0 hLvDb hLvR0 hMc0
    hMcR0 hPar0 hQ nparams.toNat ctyP 0#64 H3 c0.type m3 (by simp) (by simp) (by simp; exact hArLe)
    hLe03 hCtyNe
    (liveExprIn_mono_on hLe03 (heapClosed_reach H0 _)
      (TwoZoneReach.step (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
        hCnstrReach) eCty) hCty0)
    (Nat.le_zero.mp (v2Obs_bm_trExprS_bvarRange hCtorSh))
    (by simpa [v2ObsPushLams] using hCtorSh) hPre3

attribute [local irreducible] sfV2IndCanonPreEnv

public section

/-- **Compiled `v2ObsBuildMinorSpec` Discharge (`v2Obs_buildMinor_of_canon`, `hS5Sem` 1 → 0!):**
constructively walks ALL 4 stages of compiled `v2IndBuildMinorSpec` directly on
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2Obs_buildMinor_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {rt pool : BitVec 64}
    (hFieldBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) := by
  have hBmSound := v2Obs_canon_has_buildMinor_sound L1Mod L2PlainMod semL2Plain ro
  have hPosHelp := v2Obs_posHelperCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hS3Eqv := bm_canon_has_exprEqv deps api hL2Sub ro hL1Le hB128
  obtain ⟨hRt, hEL, hDC, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  obtain ⟨hDecArr, _⟩ := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hMkLoc := v2Obs_mkLocalForVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hMkAppN := v2Obs_mkAppNVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hMkCd := v2Obs_lctxMkCdeclVal_of_canon deps api hL2Sub ro hL1Le hB128
  have hMkPi := v2Obs_lctxMkPiVal_of_canon deps api hL2Sub ro hL1Le hB128
  rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, hAnon, _, _, _, _, hRepPfx, _⟩
  rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _⟩
  rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _⟩
  exact bm_buildMinor_walk hBmSound hPosHelp hS3Eqv hTag hGet hInc hDec hDecArr hAnon hRepPfx
    hInst hMkC hMkApp hCnm hCty hMkLoc hMkAppN hMkCd hMkPi hFieldBr

/-- **`0`-Hypothesis `v2ObsBuildMinorSpec` Discharge for 0-Field Inductives
(`v2Obs_buildMinor_of_canon_noFields`):** whenever `∀ vC ∈ vCtors, vC.fields = []` (e.g., `False`,
`True`, `Unit`, `Bool`, `Empty`, `PUnit`), `V2ObsBuildMinorFieldBridge` holds vacuously with ZERO
field hypotheses! -/
theorem v2Obs_buildMinor_of_canon_noFields
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {rt pool : BitVec 64}
    (hNoFields : ∀ vC ∈ vCtors, vC.fields = []) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool) :=
  v2Obs_buildMinor_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    ⟨fun _ _ vC _ _ _ _ _ hget _ _ _ _ hk => by
        rw [hNoFields vC (List.mem_of_getElem? hget)] at hk
        exact False.elim (Nat.not_lt_zero _ hk),
     fun _ _ _ vC _ _ _ _ _ _ _ _ _ _ _ hget hpos => by
        simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
          hNoFields vC (List.mem_of_getElem? hget)] at hpos⟩

/-- **100% (`20/20`) Compiled Pass-5 Callees Discharge
(`v2Obs_pass5Callees_fullyClosed_of_canon`):**
plugs BOTH `v2Obs_buildRule_of_canon` (`0` hyps!) AND `v2Obs_buildMinor_of_canon` directly into
`v2Obs_pass5Callees_of_canon` — closing `hS5Sem` from `2 → 0`! -/
theorem v2Obs_pass5Callees_fullyClosed_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hFieldBr : V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB
      rt pool (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) :
    V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
  v2Obs_pass5Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    (v2Obs_buildRule_of_canon deps api hL2Sub ro rt pool hL1Le hB128)
    (v2Obs_buildMinor_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hFieldBr)

/-- **`0`-Hypothesis `20/20` Pass-5 Discharge for 0-Field Inductives
(`v2Obs_pass5Callees_noFields_of_canon`):** discharges ALL `20/20` (`100%`!) `V2IndObsPass5Callees`
directly on `sfV2IndCanonPreEnv` with ZERO `hS5Sem` and ZERO field hypotheses! -/
theorem v2Obs_pass5Callees_noFields_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {vCtors : List VInductCtor} {isKB hasLEB : Bool}
    (hNoFields : ∀ vC ∈ vCtors, vC.fields = []) :
    V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
  v2Obs_pass5Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    (v2Obs_buildRule_of_canon deps api hL2Sub ro rt pool hL1Le hB128)
    (v2Obs_buildMinor_of_canon_noFields deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hNoFields)

end

#assert_std3 v2Obs_buildMinor_of_canon
#assert_std3 v2Obs_buildMinor_of_canon_noFields
#assert_std3 v2Obs_pass5Callees_fullyClosed_of_canon
#assert_std3 v2Obs_pass5Callees_noFields_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor
