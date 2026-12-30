/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePass5b
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Stage-5 Pass-5a Motive Builder (`0` `hFieldBr`, `0` `hSync`)
  (`SingleFile/UnivV2IndObsLiveCorePass5a`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2LiveCore_pass5a_motive_walk`:**
   constructively walks `v2IndDeclRecAfterIdx` → `v2IndDeclRecMotive` → `v2IndDeclRecOnCty2`
   directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` using
   `v2Obs_lctxMkCdeclExact_of_canon` (`v2Obs_bm_mkCdeclExact_step`) for `mMaj` and `mC`, threading
   `v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and `v2ObsTcCachesReadyAt` straight into
   `v2ObsWire_pass5b_minorsLoop_walk` (`v2Obs_buildMinorInert_of_canon`, ZERO `hFieldBr`!) and
   `v2ObsWire_pass5c_of_canon`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsLiveCorePass5a leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePass5a

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundRec UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsDischargePass5a
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open UnivV2IndObsFieldBridgeMinorIh
open UnivV2IndObsWireBase UnivV2IndObsWirePass5b
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

public section

/-- Stage-5 Pass-5a/5b/5c post-state continuation extending `V2IndObsWirePass5After` with
`v2ObsEnvSlotsMatch HF ed lkenv4` so Pass 5d (`v2LiveCore_declRecAfterRecTy_of_canon`) can
thread `V2LiveCoreEnvAt rt st lkenv5 m5` all the way out of `lk_v2_ind_declare_rec`! -/
@[expose] def V2LiveCorePass5After (Γc : Env) (env : Spec.VEnv) (lkenv4 : LkEnv)
    (st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn
      lparams origTy ctors elimLvl nAdd : BitVec 64)
    (isK' hasLE' : BitVec 32)
    (par idxArr added rulesArr : List (BitVec 64))
    (ed : LkDecodeEnvData) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (isKB hasLEB : Bool) (pfxNm : LkName) (F : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  ∀ (lhF lnF ngF mCF nMinF tmpFvF mMajF recTy : BitVec 64) (teF : BitVec 32)
    (taF minorsF tiF uiF buF uvF vvF xsF lctxNF : List (BitVec 64))
    (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData)
    (RbaseF : Bag) (recTyE : LkExpr) (mCFid : LkName) (mF : Mem 64),
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    let RkeepF := v2ObsRecRkeep lhF ngPfx RbaseF
    nMinF.toNat = lkIt.ctors.length →
    taF.length = 32 → minorsF.length = 64 → tiF.length = 16 → uiF.length = 16 →
    buF.length = 64 → uvF.length = 64 → vvF.length = 64 → xsF.length = 32 →
    ngF.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
    LiveLpsIn HF lparams lps → HeapReach HF (rcSupp RkeepF) lparams →
    LiveNameIn HF indName lkIt.name → HeapReach HF (rcSupp RkeepF) indName →
    LiveExprIn HF ic (.const lkIt.name (lps.map LkLevel.param)) →
    HeapReach HF (rcSupp RkeepF) ic →
    LkListRealizes HF LkPersistMap.empty (LkConstructor.Realizes HF LkPersistMap.empty)
      lkIt.ctors ctors → HeapReach HF (rcSupp RkeepF) ctors →
    LiveNameIn HF ngPfx pfxNm →
    LiveNameIn HF rn (LkName.str lkIt.name "rec".toUTF8.toList) →
    HeapReach HF (rcSupp RkeepF) rn →
    LiveLevelsIn HF lv (lps.map LkLevel.param) → HeapReach HF (rcSupp RkeepF) lv →
    LiveExprIn HF mCF (.fvar mCFid) → HeapReach HF (rcSupp RkeepF) mCF →
    (∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn HF (par[k]'hkl) (.fvar fid) ∧
        HeapReach HF (rcSupp RkeepF) (par[k]'hkl)) →
    (∀ k (_hk : k < nMinF.toNat) (hkl : k < minorsF.length),
      ∃ fid, LiveExprIn HF (minorsF[k]'hkl) (.fvar fid) ∧
        HeapReach HF (rcSupp RkeepF) (minorsF[k]'hkl)) →
    recTy ≠ 0#64 → LiveExprIn HF recTy recTyE →
    ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn HF elimLvl .zero ∧
      TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
     (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn HF elimLvl (.param uNm) ∧
      HeapReach HF (rcSupp RkeepF) elimLvl ∧
      TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt))) →
    v2IndTcPre st rt pool envRaw stRaw lhF lnF teF HF extF ed tdF lctxNF
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) RbaseF))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngF nindices par taF
        (v2RecBuildExtraMem st lv rn mCF nMinF tmpFvF minorsF tiF uiF buF uvF vvF xsF
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMajF nAdd
            idxArr added rulesArr F))) mF →
    V2IndObsEnvTableAligned mF ed lkenv4 →
    v2ObsEnvSlotsMatch HF ed lkenv4 →
    v2IndDeclRecAfterRecTy Γc st rt Q recTy mF

end

private theorem wp5a_lkMkAppN_append (f : LkExpr) (xs ys : List LkExpr) :
    v2Obs_lkMkAppN (v2Obs_lkMkAppN f xs) ys = v2Obs_lkMkAppN f (xs ++ ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [v2Obs_lkMkAppN, ih]

private theorem wp5a_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) :
    lh ≠ 1#64 → HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := fun hne => by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

private theorem wp5a_leOn_incAtN {S : BitVec 64 → Prop} {H : LkHeapMap} {px : BitVec 64} :
    LkHeapLeOn S H (H.incAtN px 1) := fun q o _ hq => by
  unfold LkHeapMap.incAtN
  cases hpx : H px with
  | none => exact ⟨o, hq, rfl, rfl, rfl, rfl⟩
  | some op =>
    by_cases hqp : q = px
    · subst hqp; rw [hq] at hpx; cases hpx
      have hf : (lkIncRcN o.hdr 1).tag = o.hdr.tag ∧
          (lkIncRcN o.hdr 1).other = o.hdr.other ∧
          (lkIncRcN o.hdr 1).csSz = o.hdr.csSz := by
        unfold lkIncRcN; split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨{ hdr := lkIncRcN o.hdr 1, cap := o.cap, pay := o.pay },
        by simp [LkHeapMap.insert], rfl, hf.1, hf.2.1, hf.2.2⟩
    · exact ⟨o, by unfold LkHeapMap.insert; simp [hqp, hq], rfl, rfl, rfl, rfl⟩

private theorem wp5a_afterMinors_walk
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
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh lh3 lhI lnI nparams indName ic ngPfx ngI nindices lv rn
      lparams origTy ctors elimLvl mMaj nAdd cfv ihs nMinI : BitVec 64}
    {teI isK' hasLE' : BitVec 32}
    {par taI minorsI tiI uiI buI uvI vvI xsI idxArr added rulesArr lctxN lctxN3 lctxNI :
      List (BitVec 64)}
    {H H6 HI : LkHeapMap} {extI : AllocMap} {ed : LkDecodeEnvData} {tdI : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm majFid mCFid : LkName}
    {parFids idxFids minFidsI : List LkName} {parDomEs idxDomEs minDomEsI : List LkExpr}
    {elimU : LkLevel} {dCty1 dCty2 : List (LkName × LkExpr × LkBinderInfo)}
    {F : Mem 64 → Prop} {mI : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hctLe : lkIt.ctors.length ≤ 64) (hparL : par.length = 16) (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = indices.length) (hIdxDL : idxDomEs.length = indices.length)
    (hcfv0 : cfv ≠ 0#64) (hihs0 : ihs ≠ 0#64)
    (hnMinI : nMinI.toNat = lkIt.ctors.length)
    (hMfIL : minFidsI.length = vCtors.length) (hMdIL : minDomEsI.length = vCtors.length)
    (hNdI : (parFids ++ [mCFid] ++ minFidsI ++ idxFids ++ [majFid]).Nodup)
    (hNdLI : v2ObsLctxNoDup HI lctxNI)
    (hDC1 : dCty1.length = 1 ∧ ∀ (h0 : 0 < dCty1.length),
      (dCty1[0]'h0).2.1 = v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar))
    (hDC2 : dCty2.length = idxDomEs.length ∧
      ∀ k (hkd : k < dCty2.length) (hki : k < idxDomEs.length),
      (dCty2[k]'hkd).2.1 = idxDomEs[k]'hki)
    (htaI : taI.length = 32) (hminI : minorsI.length = 64) (htiI : tiI.length = 16)
    (huiI : uiI.length = 16) (hbuI : buI.length = 64) (huvI : uvI.length = 64)
    (hvvI : vvI.length = 64) (hxsI : xsI.length = 32)
    (hngI : ngI.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF)
    (hLe06E : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H6)
    (hLift06 : ∀ p, HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) p →
      HeapReach H6 (rcSupp (v2ObsRecRkeep lh3 ngPfx (bagAdd (v2BagOfOptPtr cfv) Rbase))) p)
    (hLiftTy06 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE → v2ObsLctxFvarTy H6 lctxN3 f tyE)
    (hLiftTy6I : ∀ f tyE, v2ObsLctxFvarTy H6 lctxN3 f tyE → v2ObsLctxFvarTy HI lctxNI f tyE)
    (hLe6I : LkHeapLeOn (HeapReach H6 (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh3 ngPfx
      (bagAdd (v2BagOfOptPtr cfv) Rbase))))) H6 HI)
    (hLift6I : ∀ p, HeapReach H6 (rcSupp (v2ObsRecRkeep lh3 ngPfx
      (bagAdd (v2BagOfOptPtr cfv) Rbase))) p →
      HeapReach HI (rcSupp (v2ObsRecRkeep lhI ngPfx (bagAdd (v2BagOfArrPrefix nMinI.toNat minorsI)
        (bagAdd (v2BagOfOptPtr cfv) Rbase)))) p)
    (hCfvL6 : LiveExprIn H6 cfv (.fvar mCFid))
    (hMcTy6 : v2ObsLctxFvarTy H6 lctxN3 mCFid
      (v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU))))
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMaj : LiveExprIn H mMaj (.fvar majFid))
    (hMajTy : v2ObsLctxFvarTy H lctxN majFid
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar)))
    (hMajR : HeapReach H (rcSupp Rbase) mMaj)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < nindices.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hMinI : ∀ j (_hj : j < nMinI.toNat) (hjl : j < minorsI.length) (hjf : j < minFidsI.length)
        (hjd : j < minDomEsI.length),
      LiveExprIn HI (minorsI[j]'hjl) (.fvar (minFidsI[j]'hjf)) ∧
      v2ObsLctxFvarTy HI lctxNI (minFidsI[j]'hjf) (minDomEsI[j]'hjd) ∧
      HeapReach HI (rcSupp (v2ObsRecRkeep lhI ngPfx (bagAdd (v2BagOfArrPrefix nMinI.toNat minorsI)
        (bagAdd (v2BagOfOptPtr cfv) Rbase)))) (minorsI[j]'hjl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hMinTrI :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let Δ2 := (v2ObsPushLams .empty parFids paramsRec).pushLam (some mCFid) (vd.motiveBase vIt)
      ∀ j (_hjf : j < minFidsI.length) (hjd : j < minDomEsI.length) (hjm : j < vd.minorTele.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams Δ2 (minFidsI.take j) (vd.minorTele.take j))
          (minDomEsI[j]'hjd) (vd.minorTele[j]'hjm))
    (hPreI : v2IndTcPre st rt pool envRaw stRaw lhI lnI teI HI extI ed tdI lctxNI
      (bagAdd (v2BagOfOptPtr ihs) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfArrPrefix nMinI.toNat minorsI) (bagAdd (v2BagOfOptPtr cfv) Rbase))))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngI nindices par taI
        (v2RecBuildExtraMem st lv rn cfv nMinI mMaj minorsI tiI uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) mI)
    (hAlI : V2IndObsEnvTableAligned mI ed lkenv4)
    (hSlotI : v2ObsEnvSlotsMatch HI ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2LiveCorePass5After (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, ihs, ())
      (fun _ mJ => v2IndDeclRecPass5c Γc st rt Q mJ) mI := by
  dsimp only
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec :=
    (v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128).1.2.2.2.2.2.2.1
  have hVCLen : vCtors.length = lkIt.ctors.length := by
    have h := congrArg List.length hSem4.1.2.2.2.2.2.1; simpa using h
  let Rkeep0 := v2ObsRecRkeep lh ngPfx Rbase
  let Rbase6 := bagAdd (v2BagOfOptPtr cfv) Rbase
  let Rkeep6 := v2ObsRecRkeep lh3 ngPfx Rbase6
  refine ⟨_, v2_pos_dec_extra_step hDec hihs0 hPreI fun _ HJ mJ hLeIJ hPreJ => ?_,
    fun _ _ h => h⟩
  let RfinJ := bagAdd (v2BagOfArrPrefix nMinI.toNat minorsI) Rbase6
  let RkeepJ := v2ObsRecRkeep lhI ngPfx RfinJ
  have hLeIJ_k : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd ed.bag RkeepJ))) HI HJ :=
    hLeIJ.anti fun p hp => heapReach_mono_roots
      (fun q hq => by
        simp only [RkeepJ, RfinJ, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLe6J_k : LkHeapLeOn (HeapReach H6 (rcSupp Rkeep6)) H6 HJ :=
    LkHeapLeOn.trans (hLe6I.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLeIJ_k.anti fun p hp => heapReach_mono_roots
        (fun q hq => by
          simp only [RkeepJ, RfinJ, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (hLift6I p hp))
  have hLe0J_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep0)) H HJ :=
    LkHeapLeOn.trans (hLe06E.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
      (hLe6J_k.anti fun p hp => hLift06 p hp)
  have hLift0J : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach HJ (rcSupp RkeepJ) p :=
    fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HI _)
      (hLeIJ_k.anti fun p' hp' => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
      (fun _ hq => TwoZoneReach.root hq) p (hLift6I p (hLift06 p hp))
  have hLiftTyIJ : ∀ f tyE, v2ObsLctxFvarTy HI lctxNI f tyE →
      v2ObsLctxFvarTy HJ lctxNI f tyE := fun f tyE hty =>
    v2ObsLctxFvarTy_mono hLeIJ_k hPreI.2.2.2.2.2.2.2.1 (fun hne =>
      heapReach_mono_roots (fun q hq => by
        simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (wp5a_lctx_lh_reach hPreI.2.2.2.2.2.2.2.1 hne)) hty
  have hLiftTy0J : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
      v2ObsLctxFvarTy HJ lctxNI f tyE := fun f tyE hty =>
    hLiftTyIJ f tyE (hLiftTy6I f tyE (hLiftTy06 f tyE hty))
  have hAlJ := v2Obs_al_of_tcPre hPreI hPreJ
    (hLeIJ_k.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAlI
  have hMcJ : LiveExprIn HJ cfv (.fvar mCFid) :=
    liveExprIn_mono_on hLe6J_k (heapClosed_reach H6 _) (TwoZoneReach.root (by
      simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hcfv0]; simp only [bagSingle, ↓reduceIte]; omega)) hCfvL6
  have hMcRJ : HeapReach HJ (rcSupp RfinJ) cfv := TwoZoneReach.root (by
    simp only [RfinJ, Rbase6, rcSupp, bagAdd, v2BagOfOptPtr]
    rw [ite_eq_right hcfv0]; simp only [bagSingle, ↓reduceIte]; omega)
  have hLiftR0J : ∀ p, HeapReach H (rcSupp Rbase) p → HeapReach HJ (rcSupp RfinJ) p :=
    fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [RfinJ, Rbase6, rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H _)
        (hLe0J_k.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
          simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp')
        (fun _ hq => TwoZoneReach.root hq) p hp)
  have hMinJ : ∀ j (hj : j < nMinI.toNat) (hjl : j < minorsI.length),
      LiveExprIn HJ (minorsI[j]'hjl) (.fvar (minFidsI[j]'(by omega))) ∧
      v2ObsLctxFvarTy HJ lctxNI (minFidsI[j]'(by omega)) (minDomEsI[j]'(by omega)) ∧
      HeapReach HJ (rcSupp RfinJ) (minorsI[j]'hjl) := fun j hj hjl => by
    obtain ⟨hL, hTy, hR⟩ := hMinI j hj hjl (by omega) (by omega)
    have hL' : LiveExprIn HJ (minorsI[j]'hjl) (.fvar (minFidsI[j]'(by omega))) :=
      liveExprIn_mono_on hLeIJ_k (heapClosed_reach HI _) (heapReach_mono_roots
        (fun q hq => by
          simp only [RkeepJ, RfinJ, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL
    have hne : minorsI[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hL').1
    exact ⟨hL', hLiftTyIJ _ _ hTy, TwoZoneReach.root (by
      have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
      simp only [RfinJ, rcSupp, bagAdd]; omega)⟩
  have hElimJ : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn HJ elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn HJ elimLvl (.param uNm) ∧ HeapReach HJ (rcSupp RkeepJ) elimLvl) := by
    rcases hElim with ⟨hF, hlE, huE, h1, hZ⟩ | ⟨hT, uNm, hnin, hlE, huE, hP, hR⟩
    · exact Or.inl ⟨hF, hlE, huE, h1, hZ⟩
    · exact Or.inr ⟨hT, uNm, hnin, hlE, huE, liveLevelIn_mono_on hLe0J_k
        (heapClosed_reach H _) hR hP, hLift0J elimLvl hR⟩
  have hNdLJ : v2ObsLctxNoDup HJ lctxNI :=
    v2ObsLctxNoDup_mono hLeIJ_k hPreJ.2.2.2.2.2.2.2.2.1.1.1 hPreI.2.2.2.2.2.2.2.1 (fun hne =>
      heapReach_mono_roots (fun q hq => by
        simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (wp5a_lctx_lh_reach hPreI.2.2.2.2.2.2.2.1 hne)) hNdLI
  refine v2ObsWire_pass5c_of_canon (Rbase := RfinJ) (lpsRec := lpsRec)
    (parFids := parFids) (idxFids := idxFids) (minFids := minFidsI)
    (mCFid := mCFid) (majFid := majFid)
    (parDomEs := parDomEs) (idxDomEs := idxDomEs) (minDomEs := minDomEsI) (elimU := elimU)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hSem4 hEnvIndCl hnpLe hniLe (by omega) hParEq hIdxEq (by omega)
    hparL hminI hidxL hParFL hParDL hIdxFL hIdxDL hMfIL hMdIL hNdI hNdLJ hDC1 hDC2
    hMcJ (hLiftTyIJ _ _ (hLiftTy6I _ _ hMcTy6)) hMcRJ
    (liveExprIn_mono_on hLe0J_k (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
      simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR) hMaj)
    (hLiftTy0J _ _ hMajTy) (hLiftR0J mMaj hMajR)
    (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hPar j hj hjl
      ⟨liveExprIn_mono_on hLe0J_k (heapClosed_reach H _) (heapReach_mono_roots
        (fun q hq => by
          simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
       hLiftTy0J _ _ hTy, hLiftR0J _ hR⟩)
    (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hIdx j hj hjl
      ⟨liveExprIn_mono_on hLe0J_k (heapClosed_reach H _) (heapReach_mono_roots
        (fun q hq => by
          simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
       hLiftTy0J _ _ hTy, hLiftR0J _ hR⟩)
    hMinJ hElimJ hParTr hIdxTr hMinTrI hPreJ hAlJ hErrQ
    fun tmpFv' recTy HK recTyE mK hLeJK hRecNe hRecL hElimK hPreK hAlK => ?_
  have hLeJK_k : LkHeapLeOn (HeapReach HJ (rcSupp RkeepJ)) HJ HK :=
    hLeJK.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  have hLe0K_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep0)) H HK :=
    LkHeapLeOn.trans hLe0J_k (hLeJK_k.anti fun p hp => hLift0J p hp)
  have hLift0K : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach HK (rcSupp RkeepJ) p :=
    fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HJ _) hLeJK_k
      (fun _ hq => TwoZoneReach.root hq) p (hLift0J p hp)
  have hMcRJK : HeapReach HJ (rcSupp RkeepJ) cfv := heapReach_mono_roots (fun q hq => by
    simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMcRJ
  exact hAfter lhI lnI ngI cfv nMinI tmpFv' mMaj recTy teI taI minorsI tiI uiI buI uvI
    vvI xsI lctxNI HK extI tdI RfinJ recTyE mCFid mK hnMinI htaI hminI htiI huiI hbuI
    huvI hvvI hxsI hngI
    (liveLpsIn_mono_on hLe0K_k (heapClosed_reach H _) hLpsR hLps) (hLift0K lparams hLpsR)
    (liveNameIn_mono_on hLe0K_k (heapClosed_reach H _) hIndNmR hIndNm)
    (hLift0K indName hIndNmR)
    (liveExprIn_mono_on hLe0K_k (heapClosed_reach H _) hIcR hIc) (hLift0K ic hIcR)
    (v2Obs_listRealizes_monoOn_s1
      (P := fun H => LkConstructor.Realizes H LkPersistMap.empty) hLe0K_k
      (heapClosed_reach H _)
      (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe0K_k (heapClosed_reach H _) hq)
      hCtorsR hCtors) (hLift0K ctors hCtorsR)
    (liveNameIn_mono_on hLe0K_k (heapClosed_reach H _) (TwoZoneReach.root (by
      have hne := v2_pos_liveName_ne_zero hPfx
      simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
      rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
    (liveNameIn_mono_on hLe0K_k (heapClosed_reach H _) hRnR hRn) (hLift0K rn hRnR)
    (liveLevelsIn_mono_on hLe0K_k (heapClosed_reach H _) hLvR hLv) (hLift0K lv hLvR)
    (liveExprIn_mono_on hLeJK_k (heapClosed_reach HJ _) hMcRJK hMcJ)
    (heapReach_mono_leOn_sub (heapClosed_reach HJ _) hLeJK_k
      (fun _ hq => TwoZoneReach.root hq) cfv hMcRJK)
    (fun j hj hjl => let ⟨hL, _, hR⟩ := hPar j hj hjl
      ⟨parFids[j]'(by omega), liveExprIn_mono_on hLe0K_k (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
       hLift0K _ (heapReach_mono_roots (fun q hq => by
         simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)⟩)
    (fun j hj hjl => let ⟨hL, _, hR⟩ := hMinJ j hj hjl
      ⟨minFidsI[j]'(by omega), liveExprIn_mono_on hLeJK_k (heapClosed_reach HJ _)
        (heapReach_mono_roots (fun q hq => by
          simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
       heapReach_mono_leOn_sub (heapClosed_reach HJ _) hLeJK_k
        (fun _ hq => TwoZoneReach.root hq) _ (heapReach_mono_roots (fun q hq => by
          simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)⟩)
    hRecNe hRecL hElimK hPreK hAlK
    (v2Obs_envSlotsMatch_mono (R := RkeepJ) hPreJ.2.2.2.1 hPreK.2.2.2.2.2.2.2.2.1.1.1 hLeJK
      (v2Obs_envSlotsMatch_mono (R := RkeepJ) hPreI.2.2.2.1 hPreJ.2.2.2.2.2.2.2.2.1.1.1
        (hLeIJ_k.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hSlotI))

private theorem wp5a_lctx_push_bundle {H H1 H2 H3 : LkHeapMap} {ed : LkDecodeEnvData}
    {lh lh' ngPfx : BitVec 64} {lctxN lctxN' : List (BitVec 64)} {Rbase Rbase' : Bag}
    (hSub : ∀ q, Rbase q ≤ Rbase' q)
    (hL1 : LiveLctxChainMemSafe H1 lctxN lh) (hPush : lctxN' = lh' :: lctxN)
    (hL2 : LiveLctxChainMemSafe H2 lctxN' lh')
    (hLe01 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H1)
    (hLe12 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase))))
      H1 H2)
    (hLe23 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh' ngPfx Rbase'))))
      H2 H3) :
    LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase)))) H H3 ∧
    (∀ p, HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) p →
      HeapReach H3 (rcSupp (v2ObsRecRkeep lh' ngPfx Rbase')) p) := by
  have hSwE : ∀ (x : BitVec 64) (Rb : Bag), bagAdd ed.bag (v2ObsRecRkeep x ngPfx Rb) =
      bagAdd (v2BagOfOptPtr x) (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rb)) :=
    fun x Rb => by funext q; simp only [v2ObsRecRkeep, bagAdd]; omega
  have hLift12E : ∀ p, HeapReach H1 (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh ngPfx Rbase))) p →
      HeapReach H2 (rcSupp (bagAdd ed.bag (v2ObsRecRkeep lh' ngPfx Rbase'))) p := fun p hp => by
    rw [hSwE lh' Rbase']
    exact v2Obs_p5_lift_lctx_push (fun q hq => by
      have := hSub q; simp only [rcSupp, bagAdd] at hq ⊢; omega)
      hL1 hPush hL2 (hSwE lh Rbase ▸ hLe12) p (hSwE lh Rbase ▸ hp)
  refine ⟨LkHeapLeOn.trans hLe01 (LkHeapLeOn.trans
    (hLe12.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01
      (fun _ hq => TwoZoneReach.root hq) p hp)
    (hLe23.anti fun p hp => hLift12E p (heapReach_mono_leOn_sub (heapClosed_reach H _)
      hLe01 (fun _ hq => TwoZoneReach.root hq) p hp))), fun p hp => ?_⟩
  have h01 := heapReach_mono_leOn_sub (heapClosed_reach H _)
    (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
    (fun _ hq => TwoZoneReach.root hq) p hp
  have h12 : HeapReach H2 (rcSupp (v2ObsRecRkeep lh' ngPfx Rbase')) p :=
    v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase')
      (fun q hq => by have := hSub q; simp only [rcSupp, bagAdd] at hq ⊢; omega) hL1 hPush hL2
      (hLe12.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) p h01
  exact heapReach_mono_leOn_sub (heapClosed_reach H2 _)
    (hLe23.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega)
    (fun _ hq => TwoZoneReach.root hq) p h12

private theorem wp5a_onCty2_walk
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
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn
      lparams origTy ctors elimLvl mMaj nAdd cty1 cty2 : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm majFid : LkName}
    {parFids idxFids : List LkName} {parDomEs idxDomEs : List LkExpr} {elimU : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true)
    (hNonZ : lkNameToVName lkIt.name ≠ vNameNatZero)
    (hNonS : lkNameToVName lkIt.name ≠ vNameNatSucc)
    (hNonStr : lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosAll :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = indices.length) (hIdxDL : idxDomEs.length = indices.length)
    (hNd0 : (parFids ++ idxFids ++ [majFid]).Nodup)
    (hngB : ngC.toNat + 1 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ngC H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMaj : LiveExprIn H mMaj (.fvar majFid))
    (hMajTy : v2ObsLctxFvarTy H lctxN majFid
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar)))
    (hMajR : HeapReach H (rcSupp Rbase) mMaj)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < nindices.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hCty2L : cty2 ≠ 0#64 → ∃ dCty1 dCty2 : List (LkName × LkExpr × LkBinderInfo),
      (dCty1.length = 1 ∧ ∀ (h0 : 0 < dCty1.length),
        (dCty1[0]'h0).2.1 = v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
          ((parFids ++ idxFids).map LkExpr.fvar)) ∧
      (dCty2.length = idxDomEs.length ∧ ∀ k (hkd : k < dCty2.length) (hki : k < idxDomEs.length),
        (dCty2[k]'hkd).2.1 = idxDomEs[k]'hki) ∧
      LiveExprIn H cty2
        (v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU))))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr cty2)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 mMaj minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2LiveCorePass5After (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    v2IndDeclRecOnCty2 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt Q cty1 cty2 m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hSafe := v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec :=
    (v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128).1.2.2.2.2.2.2.1
  have hMkStr : Γc.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec := hSafe.2.1
  have hMkNm : Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec := hSafe.2.2.1
  have hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec :=
    v2Obs_lctxMkCdeclExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  have hVCLen : vCtors.length = lkIt.ctors.length := by
    have h := congrArg List.length hSem4.1.2.2.2.2.2.1; simpa using h
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  let Rkeep0 := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE0 := bagAdd ed.bag Rkeep0
  let RkeepT0 := bagAdd td.bag RkeepE0
  let Ex (ngV mCV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par ta
      (v2RecBuildExtraMem st lv rn mCV 0#64 mMaj minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
          idxArr added rulesArr F))
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp RkeepE0) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by
      simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (wp5a_lctx_lh_reach hLctx0 hne)
  unfold v2IndDeclRecOnCty2
  refine v2Obs_p5_decOpt_step hDec hPre fun H1 m1 hLe01 hPre1 => ?_
  have hLe01T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H1 :=
    hLe01.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                      omega) hp
  have hLe01E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H1 :=
    hLe01T.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepT0, rcSupp, bagAdd] at hq ⊢; omega) hp
  by_cases hc2 : cty2 = 0#64
  · rw [ite_eq_left hc2]; exact hErrQ 15#32 m1 h15
  · rw [ite_eq_right hc2]
    obtain ⟨dCty1, dCty2, hDC1, hDC2, hC2L0⟩ := hCty2L hc2
    let cty2E := v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU))
    have hC2E1 : LiveExprIn H1 cty2 cty2E :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc2]
        simp only [bagSingle, ↓reduceIte]; omega)) hC2L0
    refine ⟨_, v2_rec_mk_short_name_step hMkNm (by decide) hPre1
      fun nmm H2 m2 hLe12 hNmmL hPre2 => ?_, fun _ _ h => h⟩
    have hLe02T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H2 :=
      LkHeapLeOn.trans hLe01T (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                        omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01T
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe02E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H2 :=
      hLe02T.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT0, rcSupp, bagAdd] at hq ⊢; omega) hp
    dsimp only
    by_cases hnmm0 : nmm = 0#64
    · rw [ite_eq_left hnmm0]
      have hPre2' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty2)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
        (fun q => by subst hnmm0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
        hPre2
      exact ⟨_, v2_pos_dec_extra_step hDec hc2 hPre2' fun _ _ m3 _ _ => hErrQ 15#32 m3 h15,
        fun _ _ h => h⟩
    · rw [ite_eq_right hnmm0]
      have hPfx2 : LiveNameIn H2 ngPfx pfxNm :=
        liveNameIn_mono_on hLe02E (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx
      have hC2E2 : LiveExprIn H2 cty2 cty2E :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc2]
          simp only [bagSingle, ↓reduceIte]; omega)) hC2E1
      have hPre2Ng := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr nmm) (bagAdd (v2BagOfOptPtr cty2) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre2
      have hWf2 : LkHeapWf H2 := hPre2Ng.2.2.2.2.2.2.2.2.1.1.1
      have hSlot2 := v2Obs_envSlotsMatch_mono (R := Rkeep0) hPre.2.2.2.1 hWf2 hLe02E hSlot
      have hCd2 := v2Obs_lctxAllCdecl_mono hLe02E hLctx0 hLhR0 hAllCd
      have hFr2 := v2ObsLctxFreshAt_mono hLe02E hWf2 hLctx0 hLhR0 (Nat.le_refl _) hFrL
      have hNd2 := v2ObsLctxNoDup_mono hLe02E hWf2 hLctx0 hLhR0 hNdL
      have hRdy2 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Rbase)
        hPre.2.2.2.2.1 hLctx0 hWf2 (hLe02T.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (Nat.le_refl _) hRdy
      refine v2Obs_bm_mkCdeclExact_step hMkCd hst192 (by omega) hPfx2 hSlot2 hCd2 hFr2 hNd2 hRdy2
        (hNmmL hnmm0) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnmm0]
          simp only [bagSingle, ↓reduceIte]; omega))
        hC2E2 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc2]
          simp only [bagSingle, ↓reduceIte]; omega))
        hPre2Ng fun cfv lh3 ln3 ng3 H3 lctxN3 m3 hLe23 hng3 hSlot3 hCd3 hFrL3 hNdL3 hRdy3
          _ hCfvNe hPre3 => ?_
      have hPre3Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr nmm)
        (bagAdd (v2BagOfOptPtr cty2) (bagAdd (v2BagOfOptPtr cfv)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
        (fun q => by simp only [bagAdd]; omega) hPre3
      refine ⟨_, v2_pos_dec_extra_step hDec hnmm0 hPre3Sw fun _ H4 m4 hLe34 hPre4 => ?_,
        fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hc2 hPre4 fun _ H5 m5 hLe45 hPre5 => ?_,
        fun _ _ h => h⟩
      by_cases hcfv0 : cfv = 0#64
      · rw [ite_eq_left hcfv0]; exact hErrQ 15#32 m5 h15
      · rw [ite_eq_right hcfv0]
        obtain ⟨_, hCfvL3, hPush3, _, hMcTy3, hFreshMc⟩ := hCfvNe hcfv0
        let mCFid : LkName := .num pfxNm ngC.toNat
        have hm5 := hPre5.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨0#64, _, (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm5; fperm hm5), fun m6 hm6 => ?_⟩
        let Rbase6 := bagAdd (v2BagOfOptPtr cfv) Rbase
        let Rkeep6 := v2ObsRecRkeep lh3 ngPfx Rbase6
        have hPre5Reb := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase6)
          (fun q => by simp only [Rbase6, bagAdd]; omega) hPre5
        have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh3 ln3 teC H5 ext ed td lctxN3
            (bagAdd (v2BagOfOptPtr ngPfx) Rbase6) (Ex ng3 cfv) m6 :=
          v2_rec_full_tcPre_upd (mC2 := cfv) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hPre5Reb hPre5Reb.2.2.2.2.2.2.2.1 hPre5Reb.2.2.2.2.2.2.2.2.1
            (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem; fperm hm6)
        refine ⟨_, v2_rec_mk_short_str_step hMkStr (by decide) hPre6
          fun ihs H6 m7 hLe56 hIhsL hPre7 => ?_, fun _ _ h => h⟩
        dsimp only
        by_cases hihs0 : ihs = 0#64
        · rw [ite_eq_left hihs0]; exact hErrQ 15#32 m7 h15
        · rw [ite_eq_right hihs0]
          have hLe23E : LkHeapLeOn (HeapReach H2 (rcSupp RkeepE0)) H2 H3 :=
            hLe23.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
          have hLe36T : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep6))))
              H3 H6 := by
            have h1 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd td.bag (bagAdd ed.bag Rkeep6))))
                H3 H4 :=
              hLe34.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
            have h2 := LkHeapLeOn.trans h1 (hLe45.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H3 _) h1
                (fun _ hq => TwoZoneReach.root hq) p hp))
            exact LkHeapLeOn.trans h2 (hLe56.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H3 _) h2
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hLe36E : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd ed.bag Rkeep6))) H3 H6 :=
            hLe36T.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
          have hBun06 := wp5a_lctx_push_bundle
            (fun q => by simp only [Rbase6, bagAdd]; omega) hPre2.2.2.2.2.2.2.2.1 hPush3
            hPre3.2.2.2.2.2.2.2.1 hLe02E hLe23E hLe36E
          have hLe06E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H6 := hBun06.1
          have hLift06 : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach H6 (rcSupp Rkeep6) p :=
            hBun06.2
          have hLhR3 : lh3 ≠ 1#64 → HeapReach H3 (rcSupp (bagAdd ed.bag Rkeep6)) lh3 := fun hne =>
            heapReach_mono_roots (fun q hq => by
              simp only [Rkeep6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (wp5a_lctx_lh_reach hPre3.2.2.2.2.2.2.2.1 hne)
          have hLiftTy06 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
              v2ObsLctxFvarTy H6 lctxN3 f tyE := fun f tyE hty => by
            have hty2 := v2ObsLctxFvarTy_mono hLe02E hLctx0 hLhR0 hty
            have hLhR2 : lh ≠ 1#64 → HeapReach H2 (rcSupp RkeepE0) lh := fun hne =>
              heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02E
                (fun _ hq => TwoZoneReach.root hq) lh (hLhR0 hne)
            have hty3 := v2Obs_p5_lctxFvarTy_push hLe23E hPre2.2.2.2.2.2.2.2.1 hLhR2 hPush3 hty2
            exact v2ObsLctxFvarTy_mono hLe36E hPre3.2.2.2.2.2.2.2.1 hLhR3 hty3
          have hMcTy6 : v2ObsLctxFvarTy H6 lctxN3 mCFid cty2E :=
            v2ObsLctxFvarTy_mono hLe36E hPre3.2.2.2.2.2.2.2.1 hLhR3 hMcTy3
          have hOldInLctx0 : ∀ f ∈ parFids ++ idxFids ++ [majFid],
              ∃ tyE, v2ObsLctxFvarTy H lctxN f tyE := by
            intro f hf
            simp only [List.mem_append, List.mem_singleton] at hf
            rcases hf with (hP | hI) | rfl
            · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
              exact ⟨parDomEs[k]'(by omega), (hPar k (by omega) (by omega)).2.1⟩
            · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hI
              exact ⟨idxDomEs[k]'(by omega), (hIdx k (by omega) (by omega)).2.1⟩
            · exact ⟨mtyE, hMajTy⟩
          have hMcNotOld : mCFid ∉ parFids ++ idxFids ++ [majFid] := fun hmem =>
            let ⟨tyE, hty⟩ := hOldInLctx0 mCFid hmem
            hFreshMc mCFid tyE (v2ObsLctxFvarTy_mono hLe02E hLctx0 hLhR0 hty) rfl
          have hNd6 : (parFids ++ [mCFid] ++ [] ++ idxFids ++ [majFid]).Nodup := by
            have hPerm : (parFids ++ [mCFid] ++ [] ++ idxFids ++ [majFid]).Perm
                (mCFid :: (parFids ++ idxFids ++ [majFid])) := by
              have h1 : parFids ++ [mCFid] ++ [] ++ idxFids ++ [majFid] =
                  parFids ++ mCFid :: (idxFids ++ [majFid]) := by simp [List.append_assoc]
              have h2 : parFids ++ idxFids ++ [majFid] =
                  parFids ++ (idxFids ++ [majFid]) := by simp [List.append_assoc]
              rw [h1, h2]; exact List.perm_middle
            exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hMcNotOld, hNd0⟩)
          have hAllInLctx6 : ∀ f ∈ parFids ++ [mCFid] ++ [] ++ idxFids ++ [majFid],
              ∃ tyE, v2ObsLctxFvarTy H6 lctxN3 f tyE := by
            intro f hf
            simp only [List.append_nil, List.mem_append, List.mem_singleton] at hf
            rcases hf with (((hP | rfl) | hI) | rfl)
            · obtain ⟨tyE, hty⟩ := hOldInLctx0 f (by simp [hP])
              exact ⟨tyE, hLiftTy06 f tyE hty⟩
            · exact ⟨cty2E, hMcTy6⟩
            · obtain ⟨tyE, hty⟩ := hOldInLctx0 f (by simp [hI])
              exact ⟨tyE, hLiftTy06 f tyE hty⟩
            · exact ⟨mtyE, hLiftTy06 _ mtyE hMajTy⟩
          have hCfvL6 : LiveExprIn H6 cfv (.fvar mCFid) :=
            liveExprIn_mono_on hLe36E (heapClosed_reach H3 _) (TwoZoneReach.root (by
              simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hcfv0]; simp only [bagSingle, ↓reduceIte]; omega)) hCfvL3
          have hAl7 := v2Obs_al_of_tcPre hPre hPre7
            (hLe06E.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
          have hPre7b := v2_pos_tcPre_rebag
            (R2 := bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr ihs)
              (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat minors) Rbase6)))
            (fun q => by
              have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
              simp only [h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre7
          have hNg3B : ng3.toNat + lkIt.ctors.length * 20000 +
              lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF := by
            rcases hng3 with rfl | rfl
            · omega
            · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
          have hLift6Ih : ∀ p, HeapReach H (rcSupp Rkeep0) p →
              HeapReach H6 (rcSupp (v2ObsRecRkeep lh3 ngPfx (bagAdd (v2BagOfOptPtr ihs)
                (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat minors) Rbase6)))) p :=
            fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [Rkeep6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) (hLift06 p hp)
          have hWf6 : LkHeapWf H6 := hPre7b.2.2.2.2.2.2.2.2.1.1.1
          have hSlot6 := v2Obs_envSlotsMatch_mono (R := Rkeep6) hPre3.2.2.2.1 hWf6 hLe36E hSlot3
          have hCd6 := v2Obs_lctxAllCdecl_mono hLe36E hPre3.2.2.2.2.2.2.2.1 hLhR3 hCd3
          have hFr6 := v2ObsLctxFreshAt_mono hLe36E hWf6 hPre3.2.2.2.2.2.2.2.1 hLhR3
            (Nat.le_refl _) hFrL3
          have hNd6L := v2ObsLctxNoDup_mono hLe36E hWf6 hPre3.2.2.2.2.2.2.2.1 hLhR3 hNdL3
          have hRdy6 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Rbase6)
            hPre3.2.2.2.2.1 hPre3.2.2.2.2.2.2.2.1 hWf6 (hLe36T.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (Nat.le_refl _) hRdy3
          have hm7 := hPre7b.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨ctors, _, (by
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm7; fperm hm7), lkIt.ctors.length, ?_⟩
          refine v2ObsWire_pass5b_minorsLoop_walk (Rbase := Rbase6) (lpsRec := lpsRec)
            (mCFid := mCFid) (majFid := majFid) (parFids := parFids) (idxFids := idxFids)
            (ihBs := v2ShortStrBytes 0x68695F#64 3) deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
            hSemA hSem4 hEnvIndCl hClean4 hNonZ hNonS hNonStr hPosAll hVCLen hst192 hst2352
            hst2480 hnpLe hniLe hParEq hIdxEq hParFL
            (hElim.imp (fun h => ⟨h.1, h.2.1⟩)
              (fun ⟨hT, uNm, hnin, hlE, _⟩ => ⟨hT, uNm, hnin, hlE⟩))
            hctLe hparL hArOk hErrQ lkIt.ctors.length ctors 0#64 ng3 lh3 ln3 teC ta minors
            ti ui bu uv vv xs lctxN3 H6 ext td lkIt.ctors [] [] m7 _ rfl (by simp) (by simp)
            rfl rfl hAllInLctx6 hNd6 (fun _ hjf => by simp at hjf) htaL hminL
            htiL huiL hbuL huvL hvvL hxsL hNg3B
            (v2Obs_listRealizes_monoOn_s1
              (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
              (hLe06E.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (heapClosed_reach H _)
              (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1
                (hLe06E.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
                (heapClosed_reach H _) hq) hCtorsR hCtors)
            (hLift6Ih ctors hCtorsR) (hIhsL hihs0) (TwoZoneReach.root (by
              simp only [v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hihs0]; simp only [bagSingle, ↓reduceIte]; omega))
            (liveNameIn_mono_on hLe06E (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hIndNmR)
              hIndNm)
            (hLift6Ih indName hIndNmR)
            (liveExprIn_mono_on hLe06E (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hIcR) hIc)
            (hLift6Ih ic hIcR)
            (liveLevelsIn_mono_on hLe06E (heapClosed_reach H _) (heapReach_mono_roots (fun q hq =>
              by simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hLvR)
              hLv)
            (hLift6Ih lv hLvR) hCfvL6 (TwoZoneReach.root (by
              simp only [Rbase6, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hcfv0]; simp only [bagSingle, ↓reduceIte]; omega))
            (liveNameIn_mono_on hLe06E (heapClosed_reach H _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
              rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
            hSlot6 hCd6 hFr6 hNd6L hRdy6
            (fun j hj hjl => let ⟨hL, _, hR⟩ := hPar j hj hjl
              ⟨liveExprIn_mono_on hLe06E (heapClosed_reach H _)
                (heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               hLift6Ih _ (heapReach_mono_roots (fun q hq => by
                 simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)⟩)
            (fun _ hj => by simp at hj) hPre7b hAl7
            fun nMinI ngI lhI lnI teI taI minorsI tiI uiI buI uvI vvI xsI lctxNI HI extI tdI
              minFidsI minDomEsI mI hnMinI hMfIL hMdIL hNdI _ hNdLI hLiftTy6I hMinTrI htaI hminI
              htiI huiI hbuI huvI hvvI hxsI hngI hLe6I hLift6I hMinI hPreI hAlI =>
              wp5a_afterMinors_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSem4
                hEnvIndCl hnpLe hniLe hParEq hIdxEq hctLe hparL hidxL hParFL hParDL hIdxFL hIdxDL
                hcfv0 hihs0 hnMinI hMfIL hMdIL hNdI hNdLI hDC1 hDC2 htaI hminI htiI huiI hbuI
                huvI hvvI hxsI hngI hLe06E hLift06 hLiftTy06 hLiftTy6I hLe6I hLift6I hCfvL6 hMcTy6
                hLps hLpsR hIndNm hIndNmR hIc hIcR hCtors hCtorsR hPfx hRn hRnR hLv hLvR hMaj
                hMajTy hMajR hPar hIdx hMinI hElim hParTr hIdxTr hMinTrI hPreI hAlI
                (v2Obs_envSlotsMatch_mono (R := Rkeep6) hPre7b.2.2.2.1 hPreI.2.2.2.2.2.2.2.2.1.1.1
                  (hLe6I.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
                  hSlot6)
                hErrQ hAfter

private theorem wp5a_afterCty0_walk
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
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn
      lparams origTy ctors elimLvl nAdd maj cty0 : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm majFid : LkName}
    {parFids idxFids : List LkName} {parDomEs idxDomEs : List LkExpr} {elimU : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true)
    (hNonZ : lkNameToVName lkIt.name ≠ vNameNatZero)
    (hNonS : lkNameToVName lkIt.name ≠ vNameNatSucc)
    (hNonStr : lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosAll :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = indices.length) (hIdxDL : idxDomEs.length = indices.length)
    (hNd0 : (parFids ++ idxFids ++ [majFid]).Nodup)
    (hngB : ngC.toNat + 1 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ngC H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMajL : LiveExprIn H maj (.fvar majFid))
    (hMajTy : v2ObsLctxFvarTy H lctxN majFid
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar)))
    (hMajR : HeapReach H (rcSupp Rbase) maj)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < nindices.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hCty0L : cty0 ≠ 0#64 → LiveExprIn H cty0 (.sort elimU))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cty0) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 maj minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices maj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2LiveCorePass5After (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let onCty1 : BitVec 64 → Mem 64 → Prop := fun cty1 m13 =>
      v2IndDecOpt Γc rt cty0 (fun m14 =>
        if cty1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
          v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
            (rt, st + 168#64, ni, st + 400#64, cty1, 0#32, ())
            (v2IndDeclRecOnCty2 Γc st rt Q cty1)) m14
        else v2IndDeclRecOnCty2 Γc st rt Q cty1 0#64 m14) m13
    if cty0 ≠ 0#64 then
      v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
        (rt, st + 168#64, 1#64, st + 264#64, cty0, 0#32, ()) onCty1 m
    else onCty1 0#64 m := by
  dsimp only
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hBase := v2Obs_pass5Callees_noFields_of_canon (env := env) (lkenv := lkenv) (rt := rt)
    (pool := pool) (lps := lps) (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (vCtors := []) (isKB := isKB) (hasLEB := hasLEB)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA (fun _ h => nomatch h)
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hBase.1.2.2.2.2.2.1
  have hMkPi : Γc.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec :=
    hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  let Rkeep := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE := bagAdd ed.bag Rkeep
  let RkeepT := bagAdd td.bag RkeepE
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp RkeepE) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by
      simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (wp5a_lctx_lh_reach hLctx0 hne)
  have hGoOnCty2 : ∀ (cty1 cty2 : BitVec 64) (HA : LkHeapMap) (mA : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp RkeepT)) H HA →
      (cty2 ≠ 0#64 → ∃ dCty1 dCty2 : List (LkName × LkExpr × LkBinderInfo),
        (dCty1.length = 1 ∧ ∀ (h0 : 0 < dCty1.length), (dCty1[0]'h0).2.1 = mtyE) ∧
        (dCty2.length = idxDomEs.length ∧ ∀ k (hkd : k < dCty2.length) (hki : k < idxDomEs.length),
          (dCty2[k]'hkd).2.1 = idxDomEs[k]'hki) ∧
        LiveExprIn HA cty2
          (v2ObsMkPiReal idxFids dCty2 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU)))) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC HA ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr cty2)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 maj minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices maj nAdd
              idxArr added rulesArr F))) mA →
      v2IndDeclRecOnCty2 Γc st rt Q cty1 cty2 mA := by
    intro cty1 cty2 HA mA hLe0AT hCty2L hPreA
    have hLe0A : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H HA :=
      hLe0AT.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLe0A_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H HA :=
      hLe0A.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLift0A : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach HA (rcSupp Rkeep) p :=
      fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _) hLe0A_k
        (fun _ hq => TwoZoneReach.root hq) p hp
    have hAlA := v2Obs_al_of_tcPre hPre hPreA
      (hLe0A.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
    have hWfA : LkHeapWf HA := hPreA.2.2.2.2.2.2.2.2.1.1.1
    exact wp5a_onCty2_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSem4 hEnvIndCl
      hClean4 hNonZ hNonS hNonStr hPosAll hst192 hst2352 hst2480 hnpLe hniLe hParEq hIdxEq hctLe
      hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL hidxL hParFL hParDL hIdxFL hIdxDL hNd0 hngB
      hArOk
      (liveLpsIn_mono_on hLe0A_k (heapClosed_reach H _) hLpsR hLps) (hLift0A _ hLpsR)
      (liveNameIn_mono_on hLe0A_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift0A _ hIndNmR)
      (liveExprIn_mono_on hLe0A_k (heapClosed_reach H _) hIcR hIc) (hLift0A _ hIcR)
      (v2Obs_listRealizes_monoOn_s1
        (P := fun H => LkConstructor.Realizes H LkPersistMap.empty) hLe0A_k (heapClosed_reach H _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe0A_k (heapClosed_reach H _) hq)
        hCtorsR hCtors) (hLift0A _ hCtorsR)
      (liveNameIn_mono_on hLe0A_k (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (v2Obs_envSlotsMatch_mono (R := Rkeep) hPre.2.2.2.1 hWfA hLe0A hSlot)
      (v2Obs_lctxAllCdecl_mono hLe0A hLctx0 hLhR0 hAllCd)
      (v2ObsLctxFreshAt_mono hLe0A hWfA hLctx0 hLhR0 (Nat.le_refl _) hFrL)
      (v2ObsLctxNoDup_mono hLe0A hWfA hLctx0 hLhR0 hNdL)
      (v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Rbase) hPre.2.2.2.2.1
        hLctx0 hWfA (hLe0AT.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT, RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (Nat.le_refl _) hRdy)
      (liveNameIn_mono_on hLe0A_k (heapClosed_reach H _) hRnR hRn) (hLift0A _ hRnR)
      (liveLevelsIn_mono_on hLe0A_k (heapClosed_reach H _) hLvR hLv) (hLift0A _ hLvR)
      (liveExprIn_mono_on hLe0A_k (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
        simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR) hMajL)
      (v2ObsLctxFvarTy_mono hLe0A hLctx0 hLhR0 hMajTy)
      (heapReach_mono_leOn_sub (heapClosed_reach H _)
        (hLe0A_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (fun _ hq => TwoZoneReach.root hq) maj hMajR)
      (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hPar j hj hjl
        ⟨liveExprIn_mono_on hLe0A_k (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         v2ObsLctxFvarTy_mono hLe0A hLctx0 hLhR0 hTy,
         heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe0A_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
      (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hIdx j hj hjl
        ⟨liveExprIn_mono_on hLe0A_k (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         v2ObsLctxFvarTy_mono hLe0A hLctx0 hLhR0 hTy,
         heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe0A_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
      (by rcases hElim with ⟨hF, hlE, huE, h1, hZ⟩ | ⟨hT, uNm, hnin, hlE, huE, hP, hR⟩
          · exact Or.inl ⟨hF, hlE, huE, h1, hZ⟩
          · exact Or.inr ⟨hT, uNm, hnin, hlE, huE, liveLevelIn_mono_on hLe0A_k
              (heapClosed_reach H _) hR hP, hLift0A _ hR⟩)
      hParTr hIdxTr hCty2L hPreA hAlA hErrQ hAfter
  by_cases hcty0 : cty0 = 0#64
  · rw [ite_eq_right (by simp [hcty0])]
    refine v2Obs_p5_decOpt_step hDec hPre fun H1 m1 hLe01 hPre1 => ?_
    rw [ite_eq_right (by decide)]
    have hLe01T : LkHeapLeOn (HeapReach H (rcSupp RkeepT)) H H1 :=
      hLe01.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT, RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                        omega) hp
    exact hGoOnCty2 0#64 0#64 H1 m1 hLe01T (fun h => absurd rfl h)
      (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64)
        (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
        (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre1)
  · rw [ite_eq_left hcty0]
    refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := [maj]) (fids := [majFid]) (domEs := [mtyE])
      (by simp) rfl rfl (by simp) hPre hNdL (hCty0L hcty0)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcty0]
        simp only [bagSingle, ↓reduceIte]; omega))
      (fun j hj _ _ _ => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact ⟨hMajL, hMajTy, heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hMajR⟩)
      (fun mx => by
        rw [array64_cons, array64_nil]
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
      fun cty1 H1 m1 hLe01 hCty1L hPre1 => ?_, fun _ _ h => h⟩
    have hLe01T : LkHeapLeOn (HeapReach H (rcSupp RkeepT)) H H1 :=
      hLe01.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT, RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                        omega) hp
    have hPre1Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty0)
      (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (fun q => by simp only [bagAdd]; omega) hPre1
    refine v2Obs_p5_decOpt_step hDec hPre1Sw fun H2 m2 hLe12 hPre2 => ?_
    have hLe02T : LkHeapLeOn (HeapReach H (rcSupp RkeepT)) H H2 :=
      LkHeapLeOn.trans hLe01T (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT, RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                        omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01T
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe02E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H2 :=
      hLe02T.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT, rcSupp, bagAdd] at hq ⊢; omega) hp
    by_cases hcty1 : cty1 = 0#64
    · rw [ite_eq_right (by simp [hcty1])]
      exact hGoOnCty2 cty1 0#64 H2 m2 hLe02T (fun h => absurd rfl h)
        (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty1)
          (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
          (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre2)
    · rw [ite_eq_left hcty1]
      have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nindices, _, (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
            v2RecBuildExtraMem v2RecFullExtraMem at hm2; fperm hm2), ?_⟩
      dsimp only
      obtain ⟨dCty1, hDC1L, hDC1Dom, hCty1L1⟩ := hCty1L hcty1
      have hC1E2 : LiveExprIn H2 cty1 (v2ObsMkPiReal [majFid] dCty1 (.sort elimU)) :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcty1]
          simp only [bagSingle, ↓reduceIte]; omega)) hCty1L1
      refine ⟨_, v2Obs_p5_mkPi_val_step hMkPi (fvPtrs := idxArr) (fids := idxFids)
        (domEs := idxDomEs) (by omega) (by omega) (by omega) (by omega) hPre2
        (v2ObsLctxNoDup_mono hLe02E hPre2.2.2.2.2.2.2.2.2.1.1.1 hLctx0 hLhR0 hNdL) hC1E2
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcty1]
          simp only [bagSingle, ↓reduceIte]; omega))
        (fun j hj hjl _ _ => let ⟨hL, hTy, hR⟩ := hIdx j hj hjl
          ⟨liveExprIn_mono_on hLe02E (heapClosed_reach H _)
            (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
           v2ObsLctxFvarTy_mono hLe02E hLctx0 hLhR0 hTy,
           heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe02E.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
        (fun mx => by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem
          exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
        fun cty2 H3 m3 hLe23 hCty2L hPre3 => ?_, fun _ _ h => h⟩
      have hLe03T : LkHeapLeOn (HeapReach H (rcSupp RkeepT)) H H3 :=
        LkHeapLeOn.trans hLe02T (hLe23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepT, RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                          omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02T
            (fun _ hq => TwoZoneReach.root hq) p hp))
      exact hGoOnCty2 cty1 cty2 H3 m3 hLe03T
        (fun hne => let ⟨dCty2, hDC2L, hDC2Dom, hC2L⟩ := hCty2L hne
          ⟨dCty1, dCty2,
           ⟨by simpa using hDC1L, fun h0 => hDC1Dom 0 h0 (by simp)⟩,
           ⟨by omega, hDC2Dom⟩, hC2L⟩)
        (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty1)
          (bagAdd (v2BagOfOptPtr cty2) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
          (fun q => by simp only [bagAdd]; omega) hPre3)

private theorem wp5a_onMty_walk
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
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd cur mty : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H H4 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm : LkName}
    {parFids idxFids : List LkName} {parDomEs idxDomEs : List LkExpr} {elimU : LkLevel}
    {F : Mem 64 → Prop} {m m4 : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true)
    (hNonZ : lkNameToVName lkIt.name ≠ vNameNatZero)
    (hNonS : lkNameToVName lkIt.name ≠ vNameNatSucc)
    (hNonStr : lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosAll :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = nindices.toNat) (hIdxDL : idxDomEs.length = nindices.toNat)
    (hParIdxNd : (parFids ++ idxFids).Nodup)
    (hngB : ngC.toNat + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ngC H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < nindices.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices 0#64 nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hLe04T : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (v2ObsRecRkeep lh ngPfx Rbase))))) H H4)
    (hMtyL : mty ≠ 0#64 → LiveExprIn H4 mty
      (v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
        ((parFids ++ idxFids).map LkExpr.fvar)))
    (hPre4 : v2IndTcPre st rt pool envRaw stRaw lh ln teC H4 ext ed td lctxN
      (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices 0#64 nAdd
            idxArr added rulesArr F))) m4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2LiveCorePass5After (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    v2IndDeclRecMotive (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt Q mty m4 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hBase := v2Obs_pass5Callees_noFields_of_canon (env := env) (lkenv := lkenv) (rt := rt)
    (pool := pool) (lps := lps) (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (vCtors := []) (isKB := isKB) (hasLEB := hasLEB)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA (fun _ h => nomatch h)
  have hInc : Γc.Has "lk_inc" lkIncSpec := hBase.1.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hBase.1.2.2.2.2.2.1
  have hMkNm : Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec :=
    hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMkSort : Γc.Has "lk_expr_mk_sort" v2ExprMkSortSpec :=
    hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMkCd : Γc.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclExactSpec :=
    v2Obs_lctxMkCdeclExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Rkeep0 := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE0 := bagAdd ed.bag Rkeep0
  let RkeepT0 := bagAdd td.bag RkeepE0
  let Ex (ngV tfV mMajV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par ta
      (v2RecBuildExtraMem st lv rn 0#64 0#64 tfV minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMajV nAdd
          idxArr added rulesArr F))
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp RkeepE0) lh := fun hne =>
    heapReach_mono_roots (fun q hq => by
      simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
      (wp5a_lctx_lh_reach hLctx0 hne)
  have hSubE0 : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach H (rcSupp RkeepE0) p :=
    fun _ => heapReach_mono_roots fun q hq => by
      simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega
  unfold v2IndDeclRecMotive
  by_cases hmty0 : mty = 0#64
  · rw [ite_eq_left hmty0]; exact hErrQ 15#32 m4 h15
  · rw [ite_eq_right hmty0]
    refine ⟨_, v2_rec_mk_short_name_step hMkNm (by decide) hPre4
      fun nmt H5 m5 hLe45 hNmtL hPre5 => ?_, fun _ _ h => h⟩
    have hLe05T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H5 :=
      LkHeapLeOn.trans hLe04T (hLe45.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04T
          (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe05 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H5 :=
      hLe05T.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepT0, rcSupp, bagAdd] at hq ⊢; omega) hp
    dsimp only
    by_cases hnmt0 : nmt = 0#64
    · rw [ite_eq_left hnmt0]
      have hPre5' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr mty)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
        (fun q => by
          subst hnmt0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega)
        hPre5
      exact ⟨_, v2_pos_dec_extra_step hDec hmty0 hPre5' fun _ _ m6 _ _ => hErrQ 15#32 m6 h15,
        fun _ _ h => h⟩
    · rw [ite_eq_right hnmt0]
      have hPfx5 : LiveNameIn H5 ngPfx pfxNm :=
        liveNameIn_mono_on hLe05 (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx
      have hMty5 : LiveExprIn H5 mty mtyE :=
        liveExprIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmty0]
          simp only [bagSingle, ↓reduceIte]; omega)) (hMtyL hmty0)
      have hPre5Ng := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr nmt) (bagAdd (v2BagOfOptPtr mty) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre5
      have hWf5 : LkHeapWf H5 := hPre5Ng.2.2.2.2.2.2.2.2.1.1.1
      have hSlot5 := v2Obs_envSlotsMatch_mono (R := Rkeep0) hPre.2.2.2.1 hWf5 hLe05 hSlot
      have hCd5 := v2Obs_lctxAllCdecl_mono hLe05 hLctx0 hLhR0 hAllCd
      have hFr5 := v2ObsLctxFreshAt_mono hLe05 hWf5 hLctx0 hLhR0 (Nat.le_refl _) hFrL
      have hNd5 := v2ObsLctxNoDup_mono hLe05 hWf5 hLctx0 hLhR0 hNdL
      have hRdy5 := v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Rbase)
        hPre.2.2.2.2.1 hLctx0 hWf5 (hLe05T.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (Nat.le_refl _) hRdy
      refine v2Obs_bm_mkCdeclExact_step hMkCd hst192 (by omega) hPfx5 hSlot5 hCd5 hFr5 hNd5 hRdy5
        (hNmtL hnmt0) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnmt0]
          simp only [bagSingle, ↓reduceIte]; omega))
        hMty5 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmty0]
          simp only [bagSingle, ↓reduceIte]; omega))
        hPre5Ng fun maj lh6 ln6 ng6 H6 lctxN6 m6 hLe56 hng6 hSlot6 hCd6 hFrL6 hNdL6 hRdy6
          _ hMajNe hPre6 => ?_
      have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr nmt)
        (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr maj)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))
        (fun q => by simp only [bagAdd]; omega) hPre6
      refine ⟨_, v2_pos_dec_extra_step hDec hnmt0 hPre6Sw fun _ H7 m7 hLe67 hPre7 => ?_,
        fun _ _ h => h⟩
      refine ⟨_, v2_pos_dec_extra_step hDec hmty0 hPre7 fun _ H8 m8 hLe78 hPre8 => ?_,
        fun _ _ h => h⟩
      by_cases hmaj0 : maj = 0#64
      · rw [ite_eq_left hmaj0]; exact hErrQ 15#32 m8 h15
      · rw [ite_eq_right hmaj0]
        obtain ⟨_, hMajL6, hPush6, _, hMajTy6, hFreshMaj⟩ := hMajNe hmaj0
        let majFid : LkName := .num pfxNm ngC.toNat
        let Rbase8 := bagAdd (v2BagOfOptPtr maj) Rbase
        let Rkeep8 := v2ObsRecRkeep lh6 ngPfx Rbase8
        let RkeepE8 := bagAdd ed.bag Rkeep8
        let RkeepT8 := bagAdd td.bag RkeepE8
        have hLe56E : LkHeapLeOn (HeapReach H5 (rcSupp RkeepE0)) H5 H6 :=
          hLe56.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hLe68T : LkHeapLeOn (HeapReach H6 (rcSupp RkeepT8)) H6 H8 :=
          LkHeapLeOn.trans (hLe67.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [RkeepT8, RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
            omega) hp)
            (hLe78.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [RkeepT8, RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
              omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H6 _)
                (hLe67.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [RkeepT8, RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd]
                    at hq ⊢; omega) (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe68E : LkHeapLeOn (HeapReach H6 (rcSupp RkeepE8)) H6 H8 :=
          hLe68T.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepT8, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hBun08 := wp5a_lctx_push_bundle (fun q => by simp only [Rbase8, bagAdd]; omega)
          hPre5.2.2.2.2.2.2.2.1 hPush6 hPre6.2.2.2.2.2.2.2.1 hLe05 hLe56E hLe68E
        have hLe08E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H8 := hBun08.1
        have hLift08 : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach H8 (rcSupp Rkeep8) p :=
          hBun08.2
        have hMajL8 : LiveExprIn H8 maj (.fvar majFid) :=
          liveExprIn_mono_on hLe68E (heapClosed_reach H6 _) (TwoZoneReach.root (by
            simp only [RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hmaj0]; simp only [bagSingle, ↓reduceIte]; omega)) hMajL6
        have hm8 := hPre8.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨0#64, _, (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm8; fperm hm8), fun m9 hm9 => ?_⟩
        have hPre8Reb := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase8)
          (fun q => by simp only [Rbase8, bagAdd]; omega) hPre8
        have hPre9 : v2IndTcPre st rt pool envRaw stRaw lh6 ln6 teC H8 ext ed td lctxN6
            (bagAdd (v2BagOfOptPtr ngPfx) Rbase8) (Ex ng6 tmpFv maj) m9 :=
          v2_rec_full_tcPre_upd (mMaj2 := maj) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hPre8Reb hPre8Reb.2.2.2.2.2.2.2.1 hPre8Reb.2.2.2.2.2.2.2.2.1
            (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem; fperm hm9)
        have hElInfo8 : elimLvl ≠ 0#64 ∧ LiveLevelIn H8 elimLvl elimU ∧
            elimU.DepthBounded ∧
            ((elimU = .zero ∧ isTaggedScalar elimLvl = true) ∨
             HeapReach H8 (rcSupp RkeepE8) elimLvl) := by
          rcases hElim with ⟨_, _, rfl, rfl, hElZ⟩ | ⟨_, uNm, _, _, rfl, hElP, hElR⟩
          · exact ⟨by decide, hElZ, Nat.zero_le _, Or.inl ⟨rfl, by decide⟩⟩
          · have hElP8 := liveLevelIn_mono_on hLe08E (heapClosed_reach H _)
              (hSubE0 _ hElR) hElP
            exact ⟨(v2_liveLevel_liveObj hElP8).1, hElP8, Nat.zero_le _,
              Or.inr (heapReach_mono_roots (fun q hq => by
                simp only [RkeepE8, rcSupp, bagAdd] at hq ⊢; omega) (hLift08 elimLvl hElR))⟩
        obtain ⟨hElNe, hElL8, hElDb, hElScOrR⟩ := hElInfo8
        have hm9' := hPre9.2.2.2.2.2.2.2.2.2.2.2
        unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          v2RecBuildExtraMem v2RecFullExtraMem at hm9'
        refine ⟨elimLvl, _, by fperm hm9', ?_⟩; dsimp only
        refine ⟨_, v2_pos_inc_step hInc hElNe hPre9 (v2_liveLevel_liveObj hElL8).2
          (hElScOrR.elim (fun h => Or.inr (Or.inl h.2)) (fun h => Or.inr (Or.inr
            (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) h))))
          fun m10 _ hPre10 => ?_, fun _ _ h => h⟩
        let H9 := H8.incAtN elimLvl 1
        have hLe89T : LkHeapLeOn (HeapReach H8 (rcSupp RkeepT8)) H8 H9 := wp5a_leOn_incAtN
        have hLe89E : LkHeapLeOn (HeapReach H8 (rcSupp RkeepE8)) H8 H9 := wp5a_leOn_incAtN
        have hm10 := hPre10.2.2.2.2.2.2.2.2.2.2.2
        unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          v2RecBuildExtraMem v2RecFullExtraMem at hm10
        refine ⟨elimLvl, _, by fperm hm10, ?_⟩; dsimp only
        have hElL9 : LiveLevelIn H9 elimLvl elimU := by
          rcases hElScOrR with ⟨hZ, _⟩ | hR8
          · rw [hZ] at hElL8 ⊢; exact hElL8
          · exact liveLevelIn_mono_on hLe89E (heapClosed_reach H8 _) hR8 hElL8
        refine ⟨_, v2_rec_expr_mk_sort_step hMkSort hElNe hPre10 hElL9 hElDb
          fun cty0 H10 m11 hLe910 hCty0L hPre11 => ?_, fun _ _ h => h⟩
        have hLe810T : LkHeapLeOn (HeapReach H8 (rcSupp RkeepT8)) H8 H10 :=
          LkHeapLeOn.trans hLe89T (hLe910.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepT8, RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H8 _) hLe89T
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe810 : LkHeapLeOn (HeapReach H8 (rcSupp RkeepE8)) H8 H10 :=
          hLe810T.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepT8, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hLe610T : LkHeapLeOn (HeapReach H6 (rcSupp RkeepT8)) H6 H10 :=
          LkHeapLeOn.trans hLe68T (hLe810T.anti fun p hp =>
            heapReach_mono_leOn_sub (heapClosed_reach H6 _) hLe68T
              (fun _ hq => TwoZoneReach.root hq) p hp)
        have hLe610 : LkHeapLeOn (HeapReach H6 (rcSupp RkeepE8)) H6 H10 :=
          hLe610T.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepT8, rcSupp, bagAdd] at hq ⊢; omega) hp
        have hLhR6 : lh6 ≠ 1#64 → HeapReach H6 (rcSupp RkeepE8) lh6 := fun hne =>
          heapReach_mono_roots (fun q hq => by
            simp only [RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (wp5a_lctx_lh_reach hPre6.2.2.2.2.2.2.2.1 hne)
        have hLiftTy010 : ∀ f tyE, v2ObsLctxFvarTy H lctxN f tyE →
            v2ObsLctxFvarTy H10 lctxN6 f tyE := fun f tyE hty => by
          have hty5 := v2ObsLctxFvarTy_mono hLe05 hLctx0 hLhR0 hty
          have hLhR5 : lh ≠ 1#64 → HeapReach H5 (rcSupp RkeepE0) lh := fun hne =>
            heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
              (fun _ hq => TwoZoneReach.root hq) lh (hLhR0 hne)
          have hty6 := v2Obs_p5_lctxFvarTy_push hLe56E hPre5.2.2.2.2.2.2.2.1 hLhR5 hPush6 hty5
          exact v2ObsLctxFvarTy_mono hLe610 hPre6.2.2.2.2.2.2.2.1 hLhR6 hty6
        have hMajNotOld : majFid ∉ parFids ++ idxFids := by
          intro hmem
          have hIn5 : ∃ tyE, v2ObsLctxFvarTy H5 lctxN majFid tyE := by
            rcases List.mem_append.mp hmem with hP | hI
            · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hP
              rw [← hEq]; exact ⟨parDomEs[k]'(by omega),
                v2ObsLctxFvarTy_mono hLe05 hLctx0 hLhR0 (hPar k (by omega) (by omega)).2.1⟩
            · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hI
              rw [← hEq]; exact ⟨idxDomEs[k]'(by omega),
                v2ObsLctxFvarTy_mono hLe05 hLctx0 hLhR0 (hIdx k (by omega) (by omega)).2.1⟩
          obtain ⟨tyE, hty5⟩ := hIn5
          exact hFreshMaj majFid tyE hty5 rfl
        have hNd10 : (parFids ++ idxFids ++ [majFid]).Nodup := by
          have hPerm : (parFids ++ idxFids ++ [majFid]).Perm
              (majFid :: (parFids ++ idxFids)) :=
            List.perm_append_singleton majFid (parFids ++ idxFids)
          exact hPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hMajNotOld, hParIdxNd⟩)
        have hm11 := hPre11.2.2.2.2.2.2.2.2.2.2.2
        unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
          v2RecBuildExtraMem v2RecFullExtraMem at hm11
        refine ⟨maj, _, by fperm hm11, ⟨tmpFv, _, by fperm hm11, fun m12 hm12 => ?_⟩⟩
        have hPre12 : v2IndTcPre st rt pool envRaw stRaw lh6 ln6 teC H10 ext ed td lctxN6
            (bagAdd (v2BagOfOptPtr cty0) (bagAdd (v2BagOfOptPtr ngPfx) Rbase8))
            (Ex ng6 maj maj) m12 :=
          v2_rec_full_tcPre_upd (tf2 := maj) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hPre11 hPre11.2.2.2.2.2.2.2.1 hPre11.2.2.2.2.2.2.2.2.1
            (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem; fperm hm12)
        have hLe010_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep0)) H H10 :=
          LkHeapLeOn.trans (hLe08E.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (hLe810.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepE8, rcSupp, bagAdd] at hq ⊢; omega)
              (hLift08 p hp))
        have hLift010 : ∀ p, HeapReach H (rcSupp Rkeep0) p →
            HeapReach H10 (rcSupp Rkeep8) p := fun p hp =>
          heapReach_mono_leOn_sub (heapClosed_reach H8 _)
            (hLe810.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [RkeepE8, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p (hLift08 p hp)
        have hAl12 := v2Obs_al_of_tcPre hPre hPre12
          (LkHeapLeOn.trans
            (hLe08E.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (hLe810.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepE8, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLe08E.anti fun p' hp' => heapReach_mono_roots
                  (fun q hq => by simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp')
                (fun _ hq => TwoZoneReach.root hq) p hp))) hAl
        have hNg6B : ng6.toNat + 1 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF := by
          rcases hng6 with rfl | rfl
          · omega
          · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
        have hWf10 : LkHeapWf H10 := hPre12.2.2.2.2.2.2.2.2.1.1.1
        dsimp only
        exact wp5a_afterCty0_walk (Rbase := Rbase8) (lpsRec := lpsRec)
          (majFid := majFid) (parFids := parFids) (idxFids := idxFids)
          (parDomEs := parDomEs) (idxDomEs := idxDomEs) (elimU := elimU)
          deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSem4 hEnvIndCl hClean4 hNonZ hNonS
          hNonStr hPosAll hst192 hst2352 hst2480 hnpLe hniLe hParEq hIdxEq hctLe
          hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL hidxL hParFL hParDL
          (by omega) (by omega) hNd10 hNg6B hArOk
          (liveLpsIn_mono_on hLe010_k (heapClosed_reach H _) hLpsR hLps) (hLift010 _ hLpsR)
          (liveNameIn_mono_on hLe010_k (heapClosed_reach H _) hIndNmR hIndNm)
          (hLift010 _ hIndNmR)
          (liveExprIn_mono_on hLe010_k (heapClosed_reach H _) hIcR hIc) (hLift010 _ hIcR)
          (v2Obs_listRealizes_monoOn_s1
            (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
            hLe010_k (heapClosed_reach H _)
            (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe010_k (heapClosed_reach H _) hq)
            hCtorsR hCtors) (hLift010 _ hCtorsR)
          (liveNameIn_mono_on hLe010_k (heapClosed_reach H _) (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
          (v2Obs_envSlotsMatch_mono (R := Rkeep8) hPre6.2.2.2.1 hWf10 hLe610 hSlot6)
          (v2Obs_lctxAllCdecl_mono hLe610 hPre6.2.2.2.2.2.2.2.1 hLhR6 hCd6)
          (v2ObsLctxFreshAt_mono hLe610 hWf10 hPre6.2.2.2.2.2.2.2.1 hLhR6 (Nat.le_refl _) hFrL6)
          (v2ObsLctxNoDup_mono hLe610 hWf10 hPre6.2.2.2.2.2.2.2.1 hLhR6 hNdL6)
          (v2Obs_tcCachesReadyAt_mono (R := bagAdd (v2BagOfOptPtr ngPfx) Rbase8) hPre6.2.2.2.2.1
            hPre6.2.2.2.2.2.2.2.1 hWf10 (hLe610T.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepT8, RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd]
                              at hq ⊢; omega) hp) (Nat.le_refl _) hRdy6)
          (liveNameIn_mono_on hLe010_k (heapClosed_reach H _) hRnR hRn) (hLift010 _ hRnR)
          (liveLevelsIn_mono_on hLe010_k (heapClosed_reach H _) hLvR hLv) (hLift010 _ hLvR)
          (liveExprIn_mono_on hLe810 (heapClosed_reach H8 _) (TwoZoneReach.root (by
            simp only [RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hmaj0]; simp only [bagSingle, ↓reduceIte]; omega)) hMajL8)
          (v2ObsLctxFvarTy_mono hLe610 hPre6.2.2.2.2.2.2.2.1 hLhR6 hMajTy6)
          (TwoZoneReach.root (by
            simp only [Rbase8, rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hmaj0]; simp only [bagSingle, ↓reduceIte]; omega))
          (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hPar j hj hjl
            ⟨liveExprIn_mono_on hLe010_k (heapClosed_reach H _) (heapReach_mono_roots
              (fun q hq => by
                simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
             hLiftTy010 _ _ hTy, heapReach_mono_roots (fun q hq => by
               simp only [Rbase8, rcSupp, bagAdd] at hq ⊢; omega) (heapReach_mono_leOn_sub
                (heapClosed_reach H _) (hLe010_k.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
          (fun j hj hjl => let ⟨hL, hTy, hR⟩ := hIdx j hj hjl
            ⟨liveExprIn_mono_on hLe010_k (heapClosed_reach H _) (heapReach_mono_roots
              (fun q hq => by
                simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
             hLiftTy010 _ _ hTy, heapReach_mono_roots (fun q hq => by
               simp only [Rbase8, rcSupp, bagAdd] at hq ⊢; omega) (heapReach_mono_leOn_sub
                (heapClosed_reach H _) (hLe010_k.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
          (by rcases hElim with ⟨hF, hlE, huE, h1, hZ⟩ | ⟨hT, uNm, hnin, hlE, huE, hP, hR⟩
              · exact Or.inl ⟨hF, hlE, huE, h1, hZ⟩
              · exact Or.inr ⟨hT, uNm, hnin, hlE, huE, liveLevelIn_mono_on hLe010_k
                  (heapClosed_reach H _) hR hP, hLift010 _ hR⟩)
          hParTr hIdxTr hCty0L hPre12 hAl12 hErrQ hAfter

public section

/-- **Zero-`hFieldBr` Pass-5a Motive Builder (`v2LiveCore_pass5a_motive_walk`):**
walks `v2IndDeclRecAfterIdx` → `v2IndDeclRecMotive` → `v2IndDeclRecOnCty2` →
`v2ObsWire_pass5b_minorsLoop_walk` → `v2ObsWire_pass5c_of_canon` directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2LiveCore_pass5a_motive_walk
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
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd cur idxK : BitVec 64}
    {teC rc isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm : LkName}
    {parFids idxFids : List LkName} {parDomEs idxDomEs : List LkExpr} {elimU : LkLevel}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed)
    (hClean4 : v2ObsCtorFieldsClean lkenv4 lkIt = true)
    (hNonZ : lkNameToVName lkIt.name ≠ vNameNatZero)
    (hNonS : lkNameToVName lkIt.name ≠ vNameNatSucc)
    (hNonStr : lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hPosAll :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      ∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParEq : nparams.toNat = params.length) (hIdxEq : nindices.toNat = indices.length)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
    (hParFL : parFids.length = params.length) (hParDL : parDomEs.length = params.length)
    (hIdxFL : idxFids.length = idxK.toNat) (hIdxDL : idxDomEs.length = idxK.toNat)
    (hParIdxNd : (parFids ++ idxFids).Nodup)
    (hngB : ngC.toNat + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hLps : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenv4) (hAllCd : v2ObsLctxAllCdecl H lctxN)
    (hFrL : v2ObsLctxFreshAt pfxNm ngC H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hRdy : v2ObsTcCachesReadyAt pfxNm ngC H envRaw ed lctxN td)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hPar : ∀ k (hk : k < nparams.toNat) (hkl : k < par.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (parFids[k]'(by omega)) (parDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (hk : k < idxK.toNat) (hkl : k < idxArr.length),
      LiveExprIn H (idxArr[k]'hkl) (.fvar (idxFids[k]'(by omega))) ∧
      v2ObsLctxFvarTy H lctxN (idxFids[k]'(by omega)) (idxDomEs[k]'(by omega)) ∧
      HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ lpsRec = lps ∧ elimU = .zero ∧ elimLvl = 1#64 ∧
        LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps ∧ elimU = .param uNm ∧
        LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hParTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      ∀ k (_hkf : k < parFids.length) (hkd : k < parDomEs.length) (hkp : k < paramsRec.length),
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams .empty (parFids.take k) (paramsRec.take k))
          (parDomEs[k]'hkd) (paramsRec[k]'hkp))
    (hIdxTr :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      let paramsRec := params.map vd.shiftRec
      let idxsRec := indices.map vd.shiftRec
      ∀ j (_hjf : j < idxFids.length) (hjd : j < idxDomEs.length) (hji : j < idxsRec.length),
        (idxDomEs[j]'hjd).structLooseBVarRange = 0 ∧
        TrExprS (vd.addIndTypes env) lkenv4 lpsRec
          (v2ObsPushLams (v2ObsPushLams .empty parFids paramsRec)
            (idxFids.take j) (idxsRec.take j))
          (idxDomEs[j]'hjd) (idxsRec[j]'hji))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2LiveCorePass5After (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    v2IndDeclRecAfterIdx (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      st rt Q cur idxK rc m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hBase := v2Obs_pass5Callees_noFields_of_canon (env := env) (lkenv := lkenv) (rt := rt)
    (pool := pool) (lps := lps) (lkIt := lkIt) (params := params) (indices := indices)
    (resLvl := resLvl) (vCtors := []) (isKB := isKB) (hasLEB := hasLEB)
    deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA (fun _ h => nomatch h)
  have hInc : Γc.Has "lk_inc" lkIncSpec := hBase.1.2.2.2.2.1
  have hDec : Γc.Has "lk_dec" lkDecExtCoreSpec := hBase.1.2.2.2.2.2.1
  have hMkAppN : Γc.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec :=
    hBase.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  let Rkeep0 := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE0 := bagAdd ed.bag Rkeep0
  let RkeepT0 := bagAdd td.bag RkeepE0
  let Ex (ngV tfV mMajV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par ta
      (v2RecBuildExtraMem st lv rn 0#64 0#64 tfV minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMajV nAdd
          idxArr added rulesArr F))
  let mty0E := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    (parFids.map LkExpr.fvar)
  let mtyE := v2Obs_lkMkAppN (.const lkIt.name (lps.map LkLevel.param))
    ((parFids ++ idxFids).map LkExpr.fvar)
  unfold v2IndDeclRecAfterIdx
  refine v2Obs_p5_decOpt_step hDec hPre fun H1 m1 hLe01 hPre1 => ?_
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]; exact hErrQ rc m1 hrc
  · rw [ite_eq_right hrc]
    have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      v2RecBuildExtraMem v2RecFullExtraMem at hm1
    refine ⟨nindices, _, by fperm hm1, ?_⟩
    dsimp only
    by_cases hidxNe : idxK ≠ nindices
    · rw [ite_eq_left hidxNe]; exact hErrQ 13#32 m1 h13
    · rw [ite_eq_right hidxNe]
      have hIdxEqK : idxK = nindices := Classical.not_not.mp hidxNe
      subst idxK
      have hSubE0 : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach H (rcSupp RkeepE0) p :=
        fun _ => heapReach_mono_roots fun q hq => by
          simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega
      have hLe01T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H1 :=
        hLe01.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hLe01E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H1 :=
        hLe01T.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepT0, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hIcNe : ic ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hIc).1
      refine ⟨ic, _, by fperm hm1, ?_⟩
      dsimp only
      have hIc1 : LiveExprIn H1 ic (.const lkIt.name (lps.map LkLevel.param)) :=
        liveExprIn_mono_on hLe01E (heapClosed_reach H _) (hSubE0 _ hIcR) hIc
      have hIcR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) ic :=
        heapReach_mono_roots (fun q hq => by
          simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01E
            (fun _ hq => TwoZoneReach.root hq) ic (hSubE0 _ hIcR))
      refine ⟨_, v2_pos_inc_step hInc hIcNe hPre1 (liveExprIn_liveObjAtH hIc1)
        (Or.inr (Or.inr hIcR1)) fun m2 _ hPre2 => ?_, fun _ _ h => h⟩
      let H2 := H1.incAtN ic 1
      have hLe02T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H2 :=
        LkHeapLeOn.trans hLe01T wp5a_leOn_incAtN
      have hLe02 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H2 :=
        LkHeapLeOn.trans hLe01E wp5a_leOn_incAtN
      have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
        v2RecBuildExtraMem v2RecFullExtraMem at hm2
      refine ⟨ic, _, by fperm hm2, ⟨nparams, _, by fperm hm2, ?_⟩⟩
      dsimp only
      have hIc2 : LiveExprIn H2 ic (.const lkIt.name (lps.map LkLevel.param)) :=
        liveExprIn_mono_on hLe02 (heapClosed_reach H _) (hSubE0 _ hIcR) hIc
      refine ⟨_, v2Obs_p5_mkAppN_val_step hMkAppN (argPtrs := par)
        (argEs := parFids.map LkExpr.fvar) hIcNe (by omega) (by simp [hParFL, hParEq]) (by omega)
        hPre2 hIc2
        (fun j hj hjl _ => let ⟨hL, _, hR⟩ := hPar j hj hjl
          ⟨by rw [List.getElem_map]
              exact liveExprIn_mono_on hLe02 (heapClosed_reach H _)
                (heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)
                hL,
           heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe02.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
        (fun mx => by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem
          exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
        fun mty0 H3 m3 hLe23 hMty0L hPre3 => ?_, fun _ _ h => h⟩
      have hLe03T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H3 :=
        LkHeapLeOn.trans hLe02T (hLe23.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02T
            (fun _ hq => TwoZoneReach.root hq) p hp))
      have hLe03 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H3 :=
        hLe03T.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepT0, rcSupp, bagAdd] at hq ⊢; omega) hp
      have hOnMty : ∀ (mty : BitVec 64) (H4 : LkHeapMap) (m4 : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H4 →
          (mty ≠ 0#64 → LiveExprIn H4 mty mtyE) →
          v2IndTcPre st rt pool envRaw stRaw lh ln teC H4 ext ed td lctxN
            (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
            (Ex ngC tmpFv 0#64) m4 →
          v2IndDeclRecMotive Γc st rt Q mty m4 := fun mty H4 m4 hLe04T hMtyL hPre4 =>
        wp5a_onMty_walk deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSem4 hEnvIndCl
          hClean4 hNonZ hNonS hNonStr hPosAll hst192 hst2352 hst2480
          hnpLe hniLe hParEq hIdxEq hctLe hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL hidxL
          hParFL hParDL hIdxFL hIdxDL hParIdxNd hngB hArOk hLps hLpsR hIndNm hIndNmR hIc hIcR
          hCtors hCtorsR hPfx hSlot hAllCd hFrL hNdL hRdy hRn hRnR hLv hLvR hPar hIdx hElim
          hParTr hIdxTr hPre hAl hLe04T hMtyL hPre4 hErrQ hAfter
      dsimp only
      by_cases hmty0 : mty0 = 0#64
      · rw [ite_eq_right (by simp [hmty0])]
        exact hOnMty 0#64 H3 m3 hLe03T (fun h => absurd rfl h)
          (v2_pos_tcPre_rebag (fun q => by rw [hmty0]) hPre3)
      · rw [ite_eq_left hmty0]
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨nindices, _, (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm3; fperm hm3), ?_⟩
        dsimp only
        refine ⟨_, v2Obs_p5_mkAppN_val_step hMkAppN (argPtrs := idxArr)
          (argEs := idxFids.map LkExpr.fvar) hmty0 (by omega) (by simp [hIdxFL]) (by omega)
          hPre3 (hMty0L hmty0)
          (fun j hj hjl _ => let ⟨hL, _, hR⟩ := hIdx j hj hjl
            ⟨by rw [List.getElem_map]
                exact liveExprIn_mono_on hLe03 (heapClosed_reach H _)
                  (heapReach_mono_roots (fun q hq => by
                    simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)
                  hL,
             heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLe03.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
                (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
          (fun mx => by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              v2RecFullExtraMem
            exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
          fun mty H4 m4 hLe34 hMtyL hPre4 => ?_, fun _ _ h => h⟩
        have hLe04T : LkHeapLeOn (HeapReach H (rcSupp RkeepT0)) H H4 :=
          LkHeapLeOn.trans hLe03T (hLe34.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepT0, RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03T
              (fun _ hq => TwoZoneReach.root hq) p hp))
        have hMtyEq : v2Obs_lkMkAppN mty0E (idxFids.map LkExpr.fvar) = mtyE := by
          dsimp only [mty0E, mtyE]; rw [wp5a_lkMkAppN_append, List.map_append]
        exact hOnMty mty H4 m4 hLe04T (fun hne => hMtyEq ▸ hMtyL hne) hPre4

end

#assert_std3 V2LiveCorePass5After
#assert_std3 v2LiveCore_pass5a_motive_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCorePass5a
