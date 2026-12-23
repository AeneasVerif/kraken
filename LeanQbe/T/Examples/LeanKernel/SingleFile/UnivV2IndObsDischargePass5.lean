/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Observation Discharge — Bridge 2 Master (`hPass5ac`)
(`SingleFile/UnivV2IndObsDischargePass5`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) full constructive
walk of **Stage-5 Passes 5a–5c** (`v2IndDeclareRecSpec` → `v2IndDeclRecAfterRecTy`),
discharging `V2IndObsStage5Callees.hPass5ac` directly from `V2IndObsSt4`!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsDischargePass5: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open SingleFile.Kernel SingleFile.SimpleInductV2
open FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundBuild UnivV2SimpleIndSoundRec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargePass5Base
open scoped LeanQbe.T.FC

/-! ## 1. `v2IndDeclRecOnCty2` → Pass 5b → Pass 5c → `v2IndDeclRecAfterRecTy` -/

private def V2ObsPass5After (Γc : Env) (env : Spec.VEnv) (lkenv4 : LkEnv)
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
    v2IndDeclRecAfterRecTy Γc st rt Q recTy mF

private theorem v2Obs_pass5a_onCty2_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn
      lparams origTy ctors elimLvl mMaj nAdd cty1 cty2 : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm majFid : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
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
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMaj : LiveExprIn H mMaj (.fvar majFid))
    (hMajR : HeapReach H (rcSupp Rbase) mMaj)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (_hk : k < nindices.toNat) (hkl : k < idxArr.length),
      ∃ fid, LiveExprIn H (idxArr[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hCty2L : cty2 ≠ 0#64 → ∃ c2E, LiveExprIn H cty2 c2E)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr cty2)
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 mMaj minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2ObsPass5After Γc env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    v2IndDeclRecOnCty2 Γc st rt Q cty1 cty2 m := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, _, _, _, _, hMkNm, hMkStr, hMkCd,
    _, _, _, _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, _, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Rkeep0 := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE0 := bagAdd ed.bag Rkeep0
  let Ex (ngV mCV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par ta
      (v2RecBuildExtraMem st lv rn mCV 0#64 mMaj minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMaj nAdd
          idxArr added rulesArr F))
  unfold v2IndDeclRecOnCty2
  refine v2Obs_p5_decOpt_step hDec hPre fun H1 m1 hLe01 hPre1 => ?_
  have hLe01E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H1 :=
    hLe01.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
  by_cases hc2 : cty2 = 0#64
  · rw [ite_eq_left hc2]; exact hErrQ 15#32 m1 h15
  · rw [ite_eq_right hc2]
    obtain ⟨c2E, hC2E0⟩ := hCty2L hc2
    have hC2E1 : LiveExprIn H1 cty2 c2E :=
      liveExprIn_mono_on hLe01 (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc2]
        simp only [bagSingle, ↓reduceIte]; omega)) hC2E0
    refine ⟨_, v2_rec_mk_short_name_step hMkNm (by decide) hPre1
      fun nmm H2 m2 hLe12 hNmmL hPre2 => ?_, fun _ _ h => h⟩
    have hLe02E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H2 :=
      LkHeapLeOn.trans hLe01E (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01E
          (fun _ hq => TwoZoneReach.root hq) p hp))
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
      have hC2E2 : LiveExprIn H2 cty2 c2E :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc2]
          simp only [bagSingle, ↓reduceIte]; omega)) hC2E1
      have hPre2Ng := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr nmm) (bagAdd (v2BagOfOptPtr cty2) Rbase)))
        (fun q => by simp only [bagAdd]; omega) hPre2
      refine ⟨_, v2_rec_lctx_mk_cdecl_step hMkCd hst192 (by omega) hPfx2 (hNmmL hnmm0)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnmm0]
          simp only [bagSingle, ↓reduceIte]; omega))
        hC2E2 (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc2]
          simp only [bagSingle, ↓reduceIte]; omega))
        hPre2Ng fun cfv H3 lh3 ln3 ng3 lctxN3 m3 hLe23 hng3 _ hCfvNe hPre3 => ?_,
        fun _ _ h => h⟩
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
        obtain ⟨mCFid, hCfvL3, hPush3, _⟩ := hCfvNe hcfv0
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
          have hSwE : ∀ (x : BitVec 64) (Rb : Bag), bagAdd ed.bag (v2ObsRecRkeep x ngPfx Rb) =
              bagAdd (v2BagOfOptPtr x) (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rb)) :=
            fun x Rb => by funext q; simp only [v2ObsRecRkeep, bagAdd]; omega
          have hLe23E : LkHeapLeOn (HeapReach H2 (rcSupp RkeepE0)) H2 H3 :=
            hLe23.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
          have hLift23E : ∀ p, HeapReach H2 (rcSupp RkeepE0) p →
              HeapReach H3 (rcSupp (bagAdd ed.bag Rkeep6)) p := fun p hp => by
            rw [hSwE lh3 Rbase6]
            have hLe23Sw : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh)
                (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) H2 H3 := by
              rw [← hSwE lh Rbase]; exact hLe23E
            have hpSw : HeapReach H2 (rcSupp (bagAdd (v2BagOfOptPtr lh)
                (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) p := by
              rw [← hSwE lh Rbase]; exact hp
            exact v2Obs_p5_lift_lctx_push (fun q hq => by
              simp only [Rbase6, rcSupp, bagAdd] at hq ⊢; omega)
              hPre2.2.2.2.2.2.2.2.1 hPush3 hPre3.2.2.2.2.2.2.2.1 hLe23Sw p hpSw
          have hLe36E : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd ed.bag Rkeep6))) H3 H6 := by
            have h1 : LkHeapLeOn (HeapReach H3 (rcSupp (bagAdd ed.bag Rkeep6))) H3 H4 :=
              hLe34.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
            have h2 := LkHeapLeOn.trans h1 (hLe45.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H3 _) h1
                (fun _ hq => TwoZoneReach.root hq) p hp))
            exact LkHeapLeOn.trans h2 (hLe56.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [Rkeep6, Rbase6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H3 _) h2
                (fun _ hq => TwoZoneReach.root hq) p hp))
          have hLe06E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H6 :=
            LkHeapLeOn.trans hLe02E (LkHeapLeOn.trans
              (hLe23E.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02E
                (fun _ hq => TwoZoneReach.root hq) p hp)
              (hLe36E.anti fun p hp => hLift23E p (heapReach_mono_leOn_sub (heapClosed_reach H _)
                hLe02E (fun _ hq => TwoZoneReach.root hq) p hp)))
          have hLift06 : ∀ p, HeapReach H (rcSupp Rkeep0) p →
              HeapReach H6 (rcSupp Rkeep6) p := fun p hp => by
            have h02 := heapReach_mono_leOn_sub (heapClosed_reach H _)
              (hLe02E.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp
            have h23 : HeapReach H3 (rcSupp Rkeep6) p :=
              v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase6)
                (fun q hq => by simp only [Rbase6, rcSupp, bagAdd] at hq ⊢; omega)
                hPre2.2.2.2.2.2.2.2.1 hPush3 hPre3.2.2.2.2.2.2.2.1
                (hLe23E.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp')
                p h02
            exact heapReach_mono_leOn_sub (heapClosed_reach H3 _)
              (hLe36E.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p h23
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
          have hm7 := hPre7b.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨ctors, _, (by
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm7; fperm hm7), lkIt.ctors.length, ?_⟩
          refine v2Obs_pass5b_minorsLoop_walk (Rbase := Rbase6) (mCFid := mCFid)
            (ihBs := v2ShortStrBytes 0x68695F#64 3) hCal hst192 hst2352 hst2480 hnpLe hniLe hctLe
            hparL hArOk hErrQ lkIt.ctors.length ctors 0#64 ng3 lh3 ln3 teC ta minors ti ui bu uv
            vv xs lctxN3 H6 ext td lkIt.ctors m7 _ rfl (by simp) (fun _ hc => hc) htaL hminL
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
            (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
              ⟨fid, liveExprIn_mono_on hLe06E (heapClosed_reach H _) (heapReach_mono_roots
                (fun q hq => by
                  simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               hLift6Ih _ (heapReach_mono_roots (fun q hq => by
                 simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)⟩)
            (fun _ hj => by simp at hj) hPre7b hAl7
            fun nMinI ngI lhI lnI teI taI minorsI tiI uiI buI uvI vvI xsI lctxNI HI extI tdI mI
              hnMinI htaI hminI htiI huiI hbuI huvI hvvI hxsI hngI hLe6I hLift6I hMinI hPreI hAlI =>
              ?_
          refine ⟨_, v2_pos_dec_extra_step hDec hihs0 hPreI fun _ HJ mJ hLeIJ hPreJ => ?_,
            fun _ _ h => h⟩
          let RfinJ := bagAdd (v2BagOfArrPrefix nMinI.toNat minorsI) Rbase6
          let RkeepJ := v2ObsRecRkeep lhI ngPfx RfinJ
          have hLeIJ_k : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd ed.bag RkeepJ))) HI HJ :=
            hLeIJ.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [RkeepJ, RfinJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
          have hLe6J_k : LkHeapLeOn (HeapReach H6 (rcSupp Rkeep6)) H6 HJ :=
            LkHeapLeOn.trans (hLe6I.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [Rkeep6, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (hLeIJ_k.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  simp only [RkeepJ, RfinJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
                (hLift6I p hp))
          have hLe0J_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep0)) H HJ :=
            LkHeapLeOn.trans (hLe06E.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp)
              (hLe6J_k.anti fun p hp => hLift06 p hp)
          have hLift0J : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach HJ (rcSupp RkeepJ) p :=
            fun p hp => heapReach_mono_leOn_sub (heapClosed_reach HI _)
              (hLeIJ_k.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p (hLift6I p (hLift06 p hp))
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
          have hMinJ : ∀ j (_hj : j < nMinI.toNat) (hjl : j < minorsI.length),
              ∃ fid, LiveExprIn HJ (minorsI[j]'hjl) (.fvar fid) ∧
                HeapReach HJ (rcSupp RfinJ) (minorsI[j]'hjl) := fun j hj hjl => by
            obtain ⟨fid, hL, hR⟩ := hMinI j hj hjl
            have hL' : LiveExprIn HJ (minorsI[j]'hjl) (.fvar fid) :=
              liveExprIn_mono_on hLeIJ_k (heapClosed_reach HI _) (heapReach_mono_roots
                (fun q hq => by
                  simp only [RkeepJ, RfinJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL
            have hne : minorsI[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hL').1
            exact ⟨fid, hL', TwoZoneReach.root (by
              have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
              simp only [RfinJ, rcSupp, bagAdd]; omega)⟩
          have hElimJ : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn HJ elimLvl .zero) ∨
              (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn HJ elimLvl (.param uNm) ∧
                HeapReach HJ (rcSupp RkeepJ) elimLvl) := by
            rcases hElim with ⟨hF, h1, hZ⟩ | ⟨hT, uNm, hnin, hP, hR⟩
            · exact Or.inl ⟨hF, h1, hZ⟩
            · exact Or.inr ⟨hT, uNm, hnin, liveLevelIn_mono_on hLe0J_k (heapClosed_reach H _)
                hR hP, hLift0J elimLvl hR⟩
          refine v2Obs_pass5c_recTy_walk (Rbase := RfinJ) (mCFid := mCFid) (majFid := majFid)
            hCal hSem4 hnpLe hniLe (by omega) hparL hminI hidxL hMcJ hMcRJ
            (liveExprIn_mono_on hLe0J_k (heapClosed_reach H _) (heapReach_mono_roots (fun q hq => by
              simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR) hMaj)
            (hLiftR0J mMaj hMajR)
            (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
              ⟨fid, liveExprIn_mono_on hLe0J_k (heapClosed_reach H _) (heapReach_mono_roots
                (fun q hq => by
                  simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               hLiftR0J _ hR⟩)
            (fun j hj hjl => let ⟨fid, hL, hR⟩ := hIdx j hj hjl
              ⟨fid, liveExprIn_mono_on hLe0J_k (heapClosed_reach H _) (heapReach_mono_roots
                (fun q hq => by
                  simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               hLiftR0J _ hR⟩)
            hMinJ hElimJ hPreJ hAlJ hErrQ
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
            (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
              ⟨fid, liveExprIn_mono_on hLe0K_k (heapClosed_reach H _) (heapReach_mono_roots
                (fun q hq => by
                  simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               hLift0K _ (heapReach_mono_roots (fun q hq => by
                 simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)⟩)
            (fun j hj hjl => let ⟨fid, hL, hR⟩ := hMinJ j hj hjl
              ⟨fid, liveExprIn_mono_on hLeJK_k (heapClosed_reach HJ _) (heapReach_mono_roots
                (fun q hq => by
                  simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
               heapReach_mono_leOn_sub (heapClosed_reach HJ _) hLeJK_k
                (fun _ hq => TwoZoneReach.root hq) _ (heapReach_mono_roots (fun q hq => by
                  simp only [RkeepJ, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR)⟩)
            hRecNe hRecL hElimK hPreK hAlK

/-! ## 2. Pass 5a Tail + Motive Builder (`v2IndDeclRecAfterIdx` → `Motive` → `OnCty2`) -/

private theorem v2Obs_pass5a_afterCty0_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn
      lparams origTy ctors elimLvl nAdd maj cty0 : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm majFid : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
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
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hMajL : LiveExprIn H maj (.fvar majFid))
    (hMajR : HeapReach H (rcSupp Rbase) maj)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (_hk : k < nindices.toNat) (hkl : k < idxArr.length),
      ∃ fid, LiveExprIn H (idxArr[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hCty0L : cty0 ≠ 0#64 → ∃ e0, LiveExprIn H cty0 e0)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cty0) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 maj minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices maj nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2ObsPass5After Γc env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    let onCty1 : BitVec 64 → Mem 64 → Prop := fun cty1 m13 =>
      v2IndDecOpt Γc rt cty0 (fun m14 =>
        if cty1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
          v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
            (rt, st + 168#64, ni, st + 400#64, cty1, 0#32, ())
            (v2IndDeclRecOnCty2 Γc st rt Q cty1)) m14
        else v2IndDeclRecOnCty2 Γc st rt Q cty1 0#64 m14) m13
    (if cty0 ≠ 0#64 then
      v2Call1 Γc "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
        (rt, st + 168#64, 1#64, st + 264#64, cty0, 0#32, ()) onCty1 m
    else onCty1 0#64 m) := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMkPi, _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, _, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  let Rkeep := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE := bagAdd ed.bag Rkeep
  have hGoOnCty2 : ∀ (cty1 cty2 : BitVec 64) (HA : LkHeapMap) (mA : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H HA →
      (cty2 ≠ 0#64 → ∃ c2E, LiveExprIn HA cty2 c2E) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC HA ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr cty2)
          (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 maj minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices maj nAdd
              idxArr added rulesArr F))) mA →
      v2IndDeclRecOnCty2 Γc st rt Q cty1 cty2 mA := by
    intro cty1 cty2 HA mA hLe0A hCty2L hPreA
    have hLe0A_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H HA :=
      hLe0A.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLift0A : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach HA (rcSupp Rkeep) p := fun p hp =>
      heapReach_mono_leOn_sub (heapClosed_reach H _) hLe0A_k
        (fun _ hq => TwoZoneReach.root hq) p hp
    have hAlA := v2Obs_al_of_tcPre hPre hPreA
      (hLe0A.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
    exact v2Obs_pass5a_onCty2_walk (Rbase := Rbase) (majFid := majFid) hCal hSem4
      hst192 hst2352 hst2480 hnpLe hniLe hctLe hparL htaL hminL htiL huiL hbuL huvL
      hvvL hxsL hidxL hngB hArOk
      (liveLpsIn_mono_on hLe0A_k (heapClosed_reach H _) hLpsR hLps) (hLift0A _ hLpsR)
      (liveNameIn_mono_on hLe0A_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift0A _ hIndNmR)
      (liveExprIn_mono_on hLe0A_k (heapClosed_reach H _) hIcR hIc) (hLift0A _ hIcR)
      (v2Obs_listRealizes_monoOn_s1
        (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLe0A_k (heapClosed_reach H _)
        (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe0A_k (heapClosed_reach H _) hq)
        hCtorsR hCtors) (hLift0A _ hCtorsR)
      (liveNameIn_mono_on hLe0A_k (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
        rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx)
      (liveNameIn_mono_on hLe0A_k (heapClosed_reach H _) hRnR hRn) (hLift0A _ hRnR)
      (liveLevelsIn_mono_on hLe0A_k (heapClosed_reach H _) hLvR hLv) (hLift0A _ hLvR)
      (liveExprIn_mono_on hLe0A_k (heapClosed_reach H _)
        (heapReach_mono_roots (fun q hq => by
          simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hMajR) hMajL)
      (heapReach_mono_leOn_sub (heapClosed_reach H _)
        (hLe0A_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (fun _ hq => TwoZoneReach.root hq) _ hMajR)
      (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
        ⟨fid, liveExprIn_mono_on hLe0A_k (heapClosed_reach H _)
          (heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe0A_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
      (fun j hj hjl => let ⟨fid, hL, hR⟩ := hIdx j hj hjl
        ⟨fid, liveExprIn_mono_on hLe0A_k (heapClosed_reach H _)
          (heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
         heapReach_mono_leOn_sub (heapClosed_reach H _)
          (hLe0A_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
      (by rcases hElim with ⟨hF, h1, hZ⟩ | ⟨hT, uNm, hnin, hP, hR⟩
          · exact Or.inl ⟨hF, h1, hZ⟩
          · exact Or.inr ⟨hT, uNm, hnin, liveLevelIn_mono_on hLe0A_k
              (heapClosed_reach H _) hR hP, hLift0A _ hR⟩)
      hCty2L hPreA hAlA hErrQ hAfter
  by_cases hcty0 : cty0 = 0#64
  · rw [ite_eq_right (by simp [hcty0])]
    refine v2Obs_p5_decOpt_step hDec hPre fun H1 m1 hLe01 hPre1 => ?_
    rw [ite_eq_right (by decide)]
    have hLe01E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H1 :=
      hLe01.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    exact hGoOnCty2 0#64 0#64 H1 m1 hLe01E (fun h => absurd rfl h)
      (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr 0#64)
        (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
        (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre1)
  · rw [ite_eq_left hcty0]
    obtain ⟨c0E, hC0E⟩ := hCty0L hcty0
    refine ⟨_, v2_rec_lctx_mk_bind_step (fn := "lk_lctx_mk_pi") hMkPi (fvPtrs := [maj])
      (by simp) (by simp) hPre hC0E
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcty0]
        simp only [bagSingle, ↓reduceIte]; omega))
      (fun j hj _ => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact ⟨majFid, hMajL, heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hMajR⟩)
      (fun mx => by
        rw [array64_cons, array64_nil]
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        exact ⟨fun h => by fperm h, fun h => by fperm h⟩)
      fun cty1 H1 m1 hLe01 hCty1L hPre1 => ?_, fun _ _ h => h⟩
    have hLe01E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H1 :=
      hLe01.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hPre1Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty0)
      (bagAdd (v2BagOfOptPtr cty1) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
      (fun q => by simp only [bagAdd]; omega) hPre1
    refine v2Obs_p5_decOpt_step hDec hPre1Sw fun H2 m2 hLe12 hPre2 => ?_
    have hLe02E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H2 :=
      LkHeapLeOn.trans hLe01E (hLe12.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01E
          (fun _ hq => TwoZoneReach.root hq) p hp))
    by_cases hcty1 : cty1 = 0#64
    · rw [ite_eq_right (by simp [hcty1])]
      exact hGoOnCty2 cty1 0#64 H2 m2 hLe02E (fun h => absurd rfl h)
        (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty1)
          (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
          (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre2)
    · rw [ite_eq_left hcty1]
      have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nindices, _, (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
            v2RecBuildExtraMem v2RecFullExtraMem at hm2; fperm hm2), ?_⟩
      dsimp only
      obtain ⟨c1E, hC1E1⟩ := hCty1L hcty1
      have hC1E2 : LiveExprIn H2 cty1 c1E :=
        liveExprIn_mono_on hLe12 (heapClosed_reach H1 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcty1]
          simp only [bagSingle, ↓reduceIte]; omega)) hC1E1
      refine ⟨_, v2_rec_lctx_mk_bind_step (fn := "lk_lctx_mk_pi") hMkPi
        (fvPtrs := idxArr) (by omega) (by omega) hPre2 hC1E2
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcty1]
          simp only [bagSingle, ↓reduceIte]; omega))
        (fun j hj hjl => let ⟨fid, hL, hR⟩ := hIdx j hj hjl
          ⟨fid, liveExprIn_mono_on hLe02E (heapClosed_reach H _)
            (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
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
      have hLe03E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H3 :=
        LkHeapLeOn.trans hLe02E (hLe23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02E
            (fun _ hq => TwoZoneReach.root hq) p hp))
      exact hGoOnCty2 cty1 cty2 H3 m3 hLe03E hCty2L
        (v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cty1)
          (bagAdd (v2BagOfOptPtr cty2) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))
          (fun q => by simp only [bagAdd]; omega) hPre3)

private theorem v2Obs_pass5a_motive_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw lh ln nparams indName ic ngPfx ngC nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd cur idxK : BitVec 64}
    {teC rc isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm : LkName}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (htaL : ta.length = 32) (hminL : minors.length = 64)
    (htiL : ti.length = 16) (huiL : ui.length = 16) (hbuL : bu.length = 64)
    (huvL : uv.length = 64) (hvvL : vv.length = 64) (hxsL : xs.length = 32)
    (hidxL : idxArr.length = 16)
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
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param))
    (hLvR : HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) lv)
    (hPar : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
      ∃ fid, LiveExprIn H (par[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (par[k]'hkl))
    (hIdx : ∀ k (_hk : k < idxK.toNat) (hkl : k < idxArr.length),
      ∃ fid, LiveExprIn H (idxArr[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (idxArr[k]'hkl))
    (hElim : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx Rbase)) elimLvl))
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
            idxArr added rulesArr F))) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : V2ObsPass5After Γc env lkenv4 st rt pool envRaw stRaw nparams indName ic ngPfx
      nindices lv rn lparams origTy ctors elimLvl nAdd isK' hasLE' par idxArr added rulesArr ed
      lps lkIt params indices resLvl vCtors isKB hasLEB pfxNm F Q) :
    v2IndDeclRecAfterIdx Γc st rt Q cur idxK rc m := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, _, _, _, hMkAppN, hMkNm, _, hMkCd,
    hMkSort, _, _, _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, hInc, hDec, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  let Rkeep0 := v2ObsRecRkeep lh ngPfx Rbase
  let RkeepE0 := bagAdd ed.bag Rkeep0
  let Ex (ngV tfV mMajV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName ic ngPfx ngV nindices par ta
      (v2RecBuildExtraMem st lv rn 0#64 0#64 tfV minors ti ui bu uv vv xs
        (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nindices mMajV nAdd
          idxArr added rulesArr F))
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
      have hIdxEq : idxK = nindices := Classical.not_not.mp hidxNe
      subst idxK
      have hSubE0 : ∀ p, HeapReach H (rcSupp Rkeep0) p → HeapReach H (rcSupp RkeepE0) p :=
        fun _ => heapReach_mono_roots fun q hq => by
          simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega
      have hLe01E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H1 :=
        hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hp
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
        (Or.inr (Or.inr hIcR1)) fun m2 hLe12 hPre2 => ?_, fun _ _ h => h⟩
      let H2 := H1.incAtN ic 1
      have hLe02 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H2 :=
        LkHeapLeOn.trans hLe01E (hLe12.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe01E
            (fun _ hq => TwoZoneReach.root hq) p hp))
      have hm2 := hPre2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
        v2RecBuildExtraMem v2RecFullExtraMem at hm2
      refine ⟨ic, _, by fperm hm2, ⟨nparams, _, by fperm hm2, ?_⟩⟩
      dsimp only
      have hIc2 : LiveExprIn H2 ic (.const lkIt.name (lps.map LkLevel.param)) :=
        liveExprIn_mono_on hLe02 (heapClosed_reach H _) (hSubE0 _ hIcR) hIc
      refine ⟨_, v2_rec_mk_app_n_step hMkAppN hIcNe (by omega) (by omega) hPre2 hIc2
        (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
          ⟨.fvar fid, liveExprIn_mono_on hLe02 (heapClosed_reach H _)
            (heapReach_mono_roots (fun q hq => by
              simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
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
      have hLe03 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H3 :=
        LkHeapLeOn.trans hLe02 (hLe23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
            (fun _ hq => TwoZoneReach.root hq) p hp))
      have hOnMty : ∀ (mty : BitVec 64) (H4 : LkHeapMap) (m4 : Mem 64),
          LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H4 →
          (mty ≠ 0#64 → ∃ mtyE, LiveExprIn H4 mty mtyE) →
          v2IndTcPre st rt pool envRaw stRaw lh ln teC H4 ext ed td lctxN
            (bagAdd (v2BagOfOptPtr mty) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
            (Ex ngC tmpFv 0#64) m4 →
          v2IndDeclRecMotive Γc st rt Q mty m4 := by
        intro mty H4 m4 hLe04 hMtyL hPre4
        unfold v2IndDeclRecMotive
        by_cases hmty0 : mty = 0#64
        · rw [ite_eq_left hmty0]; exact hErrQ 15#32 m4 h15
        · rw [ite_eq_right hmty0]
          obtain ⟨mtyE, hMtyE4⟩ := hMtyL hmty0
          refine ⟨_, v2_rec_mk_short_name_step hMkNm (by decide) hPre4
            fun nmt H5 m5 hLe45 hNmtL hPre5 => ?_, fun _ _ h => h⟩
          have hLe05 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H5 :=
            LkHeapLeOn.trans hLe04 (hLe45.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04
                (fun _ hq => TwoZoneReach.root hq) p hp))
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
                simp only [bagSingle, ↓reduceIte]; omega)) hMtyE4
            have hPre5Ng := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfOptPtr nmt) (bagAdd (v2BagOfOptPtr mty) Rbase)))
              (fun q => by simp only [bagAdd]; omega) hPre5
            refine ⟨_, v2_rec_lctx_mk_cdecl_step hMkCd hst192 (by omega) hPfx5 (hNmtL hnmt0)
              (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hnmt0]
                simp only [bagSingle, ↓reduceIte]; omega))
              hMty5 (TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hmty0]
                simp only [bagSingle, ↓reduceIte]; omega))
              hPre5Ng fun maj H6 lh6 ln6 ng6 lctxN6 m6 hLe56 hng6 _ hMajNe hPre6 => ?_,
              fun _ _ h => h⟩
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
              obtain ⟨majFid, hMajL6, hPush6, _⟩ := hMajNe hmaj0
              let Rbase8 := bagAdd (v2BagOfOptPtr maj) Rbase
              let Rkeep8 := v2ObsRecRkeep lh6 ngPfx Rbase8
              let RkeepE8 := bagAdd ed.bag Rkeep8
              have hSwE : ∀ (x : BitVec 64) (Rb : Bag), bagAdd ed.bag (v2ObsRecRkeep x ngPfx Rb) =
                  bagAdd (v2BagOfOptPtr x) (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rb)) :=
                fun x Rb => by funext q; simp only [v2ObsRecRkeep, bagAdd]; omega
              have hLe56E : LkHeapLeOn (HeapReach H5 (rcSupp RkeepE0)) H5 H6 :=
                hLe56.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
              have hLift56E : ∀ p, HeapReach H5 (rcSupp RkeepE0) p →
                  HeapReach H6 (rcSupp RkeepE8) p := fun p hp => by
                dsimp only [RkeepE8]; rw [hSwE lh6 Rbase8]
                have hLe56Sw : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rbase))))) H5 H6 := by
                  rw [← hSwE lh Rbase]; exact hLe56E
                have hpSw : HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr lh)
                    (bagAdd ed.bag (bagAdd (v2BagOfOptPtr ngPfx) Rbase)))) p := by
                  rw [← hSwE lh Rbase]; exact hp
                exact v2Obs_p5_lift_lctx_push (fun q hq => by
                  simp only [Rbase8, rcSupp, bagAdd] at hq ⊢; omega)
                  hPre5.2.2.2.2.2.2.2.1 hPush6 hPre6.2.2.2.2.2.2.2.1 hLe56Sw p hpSw
              have hLe68E : LkHeapLeOn (HeapReach H6 (rcSupp RkeepE8)) H6 H8 :=
                LkHeapLeOn.trans (hLe67.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                    omega) hp)
                  (hLe78.anti fun p hp => heapReach_mono_roots
                    (fun q hq => by
                      simp only [RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                      omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H6 _)
                      (hLe67.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                        simp only [RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                        omega) hp')
                      (fun _ hq => TwoZoneReach.root hq) p hp))
              have hLe08E : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H8 :=
                LkHeapLeOn.trans hLe05 (LkHeapLeOn.trans
                  (hLe56E.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
                    (fun _ hq => TwoZoneReach.root hq) p hp)
                  (hLe68E.anti fun p hp => hLift56E p (heapReach_mono_leOn_sub
                    (heapClosed_reach H _) hLe05 (fun _ hq => TwoZoneReach.root hq) p hp)))
              have hLift08 : ∀ p, HeapReach H (rcSupp Rkeep0) p →
                  HeapReach H8 (rcSupp Rkeep8) p := fun p hp => by
                have h05 := heapReach_mono_leOn_sub (heapClosed_reach H _)
                  (hLe05.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                    simp only [RkeepE0, rcSupp, bagAdd] at hq ⊢; omega) hp')
                  (fun _ hq => TwoZoneReach.root hq) p hp
                have h56 : HeapReach H6 (rcSupp Rkeep8) p :=
                  v2Obs_p5_lift_lctx_push (R2 := bagAdd (v2BagOfOptPtr ngPfx) Rbase8)
                    (fun q hq => by simp only [Rbase8, rcSupp, bagAdd] at hq ⊢; omega)
                    hPre5.2.2.2.2.2.2.2.1 hPush6 hPre6.2.2.2.2.2.2.2.1
                    (hLe56E.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                      simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                      omega) hp') p h05
                exact heapReach_mono_leOn_sub (heapClosed_reach H6 _)
                  (hLe68E.anti fun p' hp' => heapReach_mono_roots (fun q hq => by
                    simp only [RkeepE8, rcSupp, bagAdd] at hq ⊢; omega) hp')
                  (fun _ hq => TwoZoneReach.root hq) p h56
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
              have hElInfo8 : ∃ uEl : LkLevel, elimLvl ≠ 0#64 ∧ LiveLevelIn H8 elimLvl uEl ∧
                  uEl.DepthBounded ∧
                  ((uEl = .zero ∧ isTaggedScalar elimLvl = true) ∨
                   HeapReach H8 (rcSupp RkeepE8) elimLvl) := by
                rcases hElim with ⟨_, rfl, hElZ⟩ | ⟨_, uNm, _, hElP, hElR⟩
                · exact ⟨.zero, by decide, hElZ, Nat.zero_le _, Or.inl ⟨rfl, by decide⟩⟩
                · have hElP8 := liveLevelIn_mono_on hLe08E (heapClosed_reach H _)
                    (hSubE0 _ hElR) hElP
                  exact ⟨.param uNm, (v2_liveLevel_liveObj hElP8).1, hElP8, Nat.zero_le _,
                    Or.inr (heapReach_mono_roots (fun q hq => by
                      simp only [RkeepE8, rcSupp, bagAdd] at hq ⊢; omega) (hLift08 elimLvl hElR))⟩
              obtain ⟨uEl, hElNe, hElL8, hElDb, hElScOrR⟩ := hElInfo8
              have hm9' := hPre9.2.2.2.2.2.2.2.2.2.2.2
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm9'
              refine ⟨elimLvl, _, by fperm hm9', ?_⟩; dsimp only
              refine ⟨_, v2_pos_inc_step hInc hElNe hPre9 (v2_liveLevel_liveObj hElL8).2
                (hElScOrR.elim (fun h => Or.inr (Or.inl h.2)) (fun h => Or.inr (Or.inr
                  (heapReach_mono_roots (fun q hq => by
                    simp only [RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) h))))
                fun m10 hLe89 hPre10 => ?_, fun _ _ h => h⟩
              let H9 := H8.incAtN elimLvl 1
              have hLe89E : LkHeapLeOn (HeapReach H8 (rcSupp RkeepE8)) H8 H9 :=
                hLe89.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
              have hm10 := hPre10.2.2.2.2.2.2.2.2.2.2.2
              unfold Ex v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                v2RecBuildExtraMem v2RecFullExtraMem at hm10
              refine ⟨elimLvl, _, by fperm hm10, ?_⟩; dsimp only
              have hElL9 : LiveLevelIn H9 elimLvl uEl := by
                rcases hElScOrR with ⟨rfl, _⟩ | hR8
                · exact hElL8
                · exact liveLevelIn_mono_on hLe89E (heapClosed_reach H8 _) hR8 hElL8
              refine ⟨_, v2_rec_expr_mk_sort_step hMkSort hElNe hPre10 hElL9 hElDb
                fun cty0 H10 m11 hLe910 hCty0L hPre11 => ?_, fun _ _ h => h⟩
              have hLe810 : LkHeapLeOn (HeapReach H8 (rcSupp RkeepE8)) H8 H10 :=
                LkHeapLeOn.trans hLe89E (hLe910.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [RkeepE8, Rkeep8, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H8 _) hLe89E
                    (fun _ hq => TwoZoneReach.root hq) p hp))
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
              dsimp only
              exact v2Obs_pass5a_afterCty0_walk (Rbase := Rbase8) (majFid := majFid) hCal hSem4
                hst192 hst2352 hst2480 hnpLe hniLe hctLe hparL htaL hminL htiL huiL hbuL huvL
                hvvL hxsL hidxL hNg6B hArOk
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
                (liveNameIn_mono_on hLe010_k (heapClosed_reach H _) hRnR hRn) (hLift010 _ hRnR)
                (liveLevelsIn_mono_on hLe010_k (heapClosed_reach H _) hLvR hLv) (hLift010 _ hLvR)
                (liveExprIn_mono_on hLe810 (heapClosed_reach H8 _) (TwoZoneReach.root (by
                  simp only [RkeepE8, Rkeep8, Rbase8, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
                  rw [ite_eq_right hmaj0]; simp only [bagSingle, ↓reduceIte]; omega)) hMajL8)
                (TwoZoneReach.root (by
                  simp only [Rbase8, rcSupp, bagAdd, v2BagOfOptPtr]
                  rw [ite_eq_right hmaj0]; simp only [bagSingle, ↓reduceIte]; omega))
                (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
                  ⟨fid, liveExprIn_mono_on hLe010_k (heapClosed_reach H _)
                    (heapReach_mono_roots (fun q hq => by
                      simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
                   heapReach_mono_roots (fun q hq => by
                     simp only [Rbase8, rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H _)
                      (hLe010_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
                      (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
                (fun j hj hjl => let ⟨fid, hL, hR⟩ := hIdx j hj hjl
                  ⟨fid, liveExprIn_mono_on hLe010_k (heapClosed_reach H _)
                    (heapReach_mono_roots (fun q hq => by
                      simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
                   heapReach_mono_roots (fun q hq => by
                     simp only [Rbase8, rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H _)
                      (hLe010_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
                      (fun _ hq => TwoZoneReach.root hq) _ hR)⟩)
                (by rcases hElim with ⟨hF, h1, hZ⟩ | ⟨hT, uNm, hnin, hP, hR⟩
                    · exact Or.inl ⟨hF, h1, hZ⟩
                    · exact Or.inr ⟨hT, uNm, hnin, liveLevelIn_mono_on hLe010_k
                        (heapClosed_reach H _) hR hP, hLift010 _ hR⟩)
                (fun hc0 => ⟨.sort uEl, hCty0L hc0⟩) hPre12 hAl12 hErrQ hAfter
      dsimp only
      by_cases hmty0 : mty0 = 0#64
      · rw [ite_eq_right (by simp [hmty0])]
        exact hOnMty 0#64 H3 m3 hLe03 (fun h => absurd rfl h)
          (v2_pos_tcPre_rebag (fun q => by rw [hmty0]) hPre3)
      · rw [ite_eq_left hmty0]
        have hm3 := hPre3.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨nindices, _, (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm3; fperm hm3), ?_⟩
        dsimp only
        obtain ⟨mty0E, hMty0E3⟩ := hMty0L hmty0
        refine ⟨_, v2_rec_mk_app_n_step hMkAppN hmty0 (by omega) (by omega) hPre3 hMty0E3
          (fun j hj hjl => let ⟨fid, hL, hR⟩ := hIdx j hj hjl
            ⟨.fvar fid, liveExprIn_mono_on hLe03 (heapClosed_reach H _)
              (heapReach_mono_roots (fun q hq => by
                simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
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
        have hLe04 : LkHeapLeOn (HeapReach H (rcSupp RkeepE0)) H H4 :=
          LkHeapLeOn.trans hLe03 (hLe34.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE0, Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe03
              (fun _ hq => TwoZoneReach.root hq) p hp))
        exact hOnMty mty H4 m4 hLe04 hMtyL hPre4

/-! ## 3. Pass 5a Index Loop Walk (`v2IndDeclRecIdxLoop`) -/

private theorem v2Obs_pass5a_afterArg_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd cur i idxK' argFv ng' lh' ln' : BitVec 64}
    {teC isK' hasLE' : BitVec 32}
    {par ta minors ti ui bu uv vv xs idxArr' added rulesArr lctxN' : List (BitVec 64)}
    {H H' : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rbase Rkeep RkeepE : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm argFid : LkName}
    {unP domP bdP : BitVec 64} {bdE : LkExpr}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i32]} {k : Nat}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (htaL : ta.length = 32) (htiL : ti.length = 16) (huiL : ui.length = 16)
    (hbuL : bu.length = 64) (huvL : uv.length = 64) (hvvL : vv.length = 64)
    (hxsL : xs.length = 32) (hidxL' : idxArr'.length = 16)
    (hk : (nparams.toNat + nindices.toNat - i.toNat) + 1 ≤ k + 1)
    (hiLe' : i.toNat + 1 ≤ nparams.toNat + nindices.toNat)
    (hiPar' : i.toNat + 1 < nparams.toNat → idxK'.toNat = 0)
    (hiIdx' : nparams.toNat ≤ i.toNat + 1 → i.toNat + 1 = nparams.toNat + idxK'.toNat)
    (hngB' : ng'.toNat + (nindices.toNat - idxK'.toNat) + 2 +
      lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF)
    (hCurNe : cur ≠ 0#64)
    (hRkeepE : RkeepE = bagAdd ed.bag Rkeep)
    (hSubBase : ∀ q, rcSupp Rbase q → rcSupp Rkeep q)
    (hLe0' : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H')
    (hLift0' : ∀ p, HeapReach H (rcSupp Rkeep) p →
      HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
        (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) p)
    (hLps : LiveLpsIn H lparams lps) (hLpsR : HeapReach H (rcSupp Rkeep) lparams)
    (hIndNm : LiveNameIn H indName lkIt.name) (hIndNmR : HeapReach H (rcSupp Rkeep) indName)
    (hIc : LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp Rkeep) ic)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H (rcSupp Rkeep) ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPfxR : HeapReach H (rcSupp Rkeep) ngPfx)
    (hRn : LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList))
    (hRnR : HeapReach H (rcSupp Rkeep) rn)
    (hLv : LiveLevelsIn H lv (lps.map LkLevel.param)) (hLvR : HeapReach H (rcSupp Rkeep) lv)
    (hPar : ∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
      ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ HeapReach H (rcSupp Rkeep) (par[j]'hjl) ∧
        HeapReach H (rcSupp Rbase) (par[j]'hjl))
    (hElim : (hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp Rkeep) elimLvl))
    (hPi' : ∃ sc, LkTwoZoneCtor H' LkPersistMap.empty cur 7 [unP, domP, bdP] sc)
    (hBdL' : LiveExprIn H' bdP bdE)
    (hArgL' : LiveExprIn H' argFv (.fvar argFid))
    (hArgR' : HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
      (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) argFv)
    (hIdx' : ∀ j (_hj : j < idxK'.toNat) (hjl : j < idxArr'.length),
      ∃ fid, LiveExprIn H' (idxArr'[j]'hjl) (.fvar fid) ∧
        HeapReach H' (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))
          (idxArr'[j]'hjl))
    (hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase)))
      (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
        (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
            idxArr' added rulesArr F))) m2)
    (hAl' : V2IndObsEnvTableAligned m2 ed lkenv4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (ih : ∀ (cur i idxK ngC lh ln : BitVec 64) (teC : BitVec 32)
      (ta ti ui bu uv vv xs idxArr lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (curE : LkExpr) (m : Mem 64),
      (nparams.toNat + nindices.toNat - i.toNat) + 1 ≤ k →
      i.toNat ≤ nparams.toNat + nindices.toNat →
      (i.toNat < nparams.toNat → idxK.toNat = 0) →
      (nparams.toNat ≤ i.toNat → i.toNat = nparams.toNat + idxK.toNat) →
      ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
      uv.length = 64 → vv.length = 64 → xs.length = 32 → idxArr.length = 16 →
      ngC.toNat + (nindices.toNat - idxK.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      LiveLpsIn H lparams lps →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lparams →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ic →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
        lkIt.ctors ctors →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ctors →
      LiveNameIn H ngPfx pfxNm →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) rn →
      LiveLevelsIn H lv (lps.map LkLevel.param) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lv →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
        ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (par[j]'hjl)) →
      (∀ j (_hj : j < idxK.toNat) (hjl : j < idxArr.length),
        ∃ fid, LiveExprIn H (idxArr[j]'hjl) (.fvar fid) ∧
          HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase))
            (idxArr[j]'hjl)) →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
          Rbase))) elimLvl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
              idxArr added rulesArr F))) m →
      V2IndObsEnvTableAligned m ed lkenv4 →
      v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur i idxK m) :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, argFv, ())
        (fun inst m4 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
            if inst = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' 15#32 m5
            else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6 =>
              v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                if cur2 = 0#64 then
                  v2Rd32 (st + 164#64)
                    (fun te => v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' te) m7
                else v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur2
                  (i + 1#64) idxK' m7) m6) m5) m4) m3) m2 := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, hWhnf, _, hInst, _, _, _, _, _, _, _, _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, _, hDec, _, _, hGet, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hPi' with ⟨scPi', hcPi'⟩
  let Ridx' := bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase
  let Rkeep' := v2ObsRecRkeep lh' ngPfx Ridx'
  let RkeepE' := bagAdd ed.bag Rkeep'
  have hLh' : LkLiveHeapInv rt H' m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hPre'.2.2.2.2.2.2.2.2.2.2.2)
      hPre'.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨eBd', _, _, hGetBd'⟩ :=
    v2_ctor_obj_cell64 (rt := rt) hcPi' (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd mx => bd = bdP ∧ mx = m2) hGet
    (hGetBd' (by decide) m2 hLh' _ _ ⟨rfl, rfl⟩)) fun bd mx ⟨hbdEq, hmx⟩ => ?_
  cases hbdEq; cases hmx
  have hBdR' : HeapReach H' (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))))) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)) eBd'
  have hArgRa' : HeapReach H' (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))))) argFv :=
    heapReach_mono_roots (fun q hq => by
      simp only [Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hArgR'
  refine ⟨_, v2Obs_p5_inst1_step hInst hPre' hBdL' hBdR' hArgL' hArgRa'
    fun inst H4 m4 hLe'4 hInstL hPre4 => ?_, fun _ _ h => h⟩
  have hPre4Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
    (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))
    (fun q => by simp only [Ridx', bagAdd]; omega) hPre4
  refine ⟨_, v2_pos_dec_extra_step hDec hCurNe hPre4Sw fun _ H5 m5 hLe45 hPre5 => ?_,
    fun _ _ h => h⟩
  by_cases hinst0 : inst = 0#64
  · rw [ite_eq_left hinst0]
    unfold v2IndDeclRecAfterIdx v2IndDecOpt
    rw [ite_eq_right (by decide)]; dsimp only; rw [ite_eq_left (by decide)]
    exact hErrQ 15#32 m5 (by decide)
  · rw [ite_eq_right hinst0]
    have hInstL5 : LiveExprIn H5 inst (bdE.instantiatePure 0 [.fvar argFid] false) :=
      liveExprIn_mono_on hLe45 (heapClosed_reach H4 _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
        simp only [bagSingle, ↓reduceIte]; omega)) (hInstL hinst0)
    have hInstR5 : HeapReach H5 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))))) inst :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
        simp only [bagSingle, ↓reduceIte]; omega)
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun cur2 m6 => ∃ te6 H6 ext6 td6,
        v2IndTcPost st rt pool envRaw stRaw lh' ln' cur2 te6 H5 H6 ext ext6 ed td6 lctxN'
          (bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
          (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
            (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
                idxArr' added rulesArr F))) m6 ∧
        (cur2 = 0#64 → te6 ≠ 0#32) ∧
        (cur2 ≠ 0#64 → te6 = 0#32 ∧ ∃ c2E, LiveExprIn H6 cur2 c2E))
      hWhnf ⟨envRaw, stRaw, lh', ln', teC, H5, ext, ed, td, lctxN',
        bagAdd (v2BagOfOptPtr inst) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'),
        bdE.instantiatePure 0 [.fvar argFid] false,
        v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
              idxArr' added rulesArr F)),
        hPre5, hInstL5, hInstR5,
        fun cur2 te6 H6 ext6 td6 m6 hp h0 hne => ⟨te6, H6, ext6, td6, hp, h0, hne⟩⟩)
      fun cur2 m6 ⟨te6, H6, ext6, td6, hPost6, hc20, hc2Ne⟩ => ?_
    have hPre6 := v2Obs_tcPost_to_tcPre hPre5.1 hPre5.2.1 hPre5.2.2.1 hPost6
    have hPre6Sw := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr inst)
      (bagAdd (v2BagOfOptPtr cur2) (bagAdd (v2BagOfOptPtr ngPfx) Ridx')))
      (fun q => by simp only [bagAdd]; omega) hPre6
    refine ⟨_, v2_pos_dec_extra_step hDec hinst0 hPre6Sw fun _ H7 m7 hLe67 hPre7 => ?_,
      fun _ _ h => h⟩
    by_cases hcur2 : cur2 = 0#64
    · rw [ite_eq_left hcur2]
      exact ⟨te6, _, (by
          have hm7 := hPre7.2.2.2.2.2.2.2.2.2.2.2
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm7; fperm hm7),
        by dsimp only; unfold v2IndDeclRecAfterIdx v2IndDecOpt
           rw [ite_eq_right (by decide)]; dsimp only; rw [ite_eq_left (hc20 hcur2)]
           exact hErrQ te6 m7 (hc20 hcur2)⟩
    · rw [ite_eq_right hcur2]
      obtain ⟨_, cur2E, hCur2L6⟩ := hc2Ne hcur2
      have hLe'7 : LkHeapLeOn (HeapReach H' (rcSupp RkeepE')) H' H7 := by
        have h1 : LkHeapLeOn (HeapReach H' (rcSupp RkeepE')) H' H4 :=
          hLe'4.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
        have h2 := LkHeapLeOn.trans h1 (hLe45.anti fun p hp => heapReach_mono_roots
          (fun q hq => by
            simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H' _) h1
            (fun _ hq => TwoZoneReach.root hq) p hp))
        have h3 := LkHeapLeOn.trans h2 (hPost6.1.2.anti fun p hp => heapReach_mono_roots
          (fun q hq => by
            simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H' _) h2
            (fun _ hq => TwoZoneReach.root hq) p hp))
        exact LkHeapLeOn.trans h3 (hLe67.anti fun p hp => heapReach_mono_roots
          (fun q hq => by
            simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H' _) h3
            (fun _ hq => TwoZoneReach.root hq) p hp))
      have hLe07_k : LkHeapLeOn (HeapReach H (rcSupp Rkeep)) H H7 :=
        LkHeapLeOn.trans (hLe0'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by rw [hRkeepE]; simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hLe'7.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            (hLift0' p hp))
      have hLift07 : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach H7 (rcSupp Rkeep') p :=
        fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H' _)
          (hLe'7.anti fun p' hp' => heapReach_mono_roots
            (fun q hq => by simp only [RkeepE', rcSupp, bagAdd] at hq ⊢; omega) hp')
          (fun _ hq => TwoZoneReach.root hq) p (hLift0' p hp)
      have hAl7 := v2Obs_al_of_tcPre hPre' hPre7
        (hLe'7.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [RkeepE', rcSupp, bagAdd] at hq ⊢; omega) hp) hAl'
      have hI1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact ih cur2 (i + 1#64) idxK' ng' lh' ln' te6 ta ti ui bu uv vv xs idxArr' lctxN'
        H7 ext6 td6 cur2E m7 (by omega) (by omega) (fun h => hiPar' (by omega))
        (fun h => by rw [hI1]; exact hiIdx' (by omega))
        htaL htiL huiL hbuL huvL hvvL hxsL hidxL' hngB' hcur2
        (liveExprIn_mono_on hLe67 (heapClosed_reach H6 _) (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcur2]
          simp only [bagSingle, ↓reduceIte]; omega)) hCur2L6)
        (liveLpsIn_mono_on hLe07_k (heapClosed_reach H _) hLpsR hLps) (hLift07 _ hLpsR)
        (liveNameIn_mono_on hLe07_k (heapClosed_reach H _) hIndNmR hIndNm) (hLift07 _ hIndNmR)
        (liveExprIn_mono_on hLe07_k (heapClosed_reach H _) hIcR hIc) (hLift07 _ hIcR)
        (v2Obs_listRealizes_monoOn_s1
          (P := fun H => LkConstructor.Realizes H LkPersistMap.empty) hLe07_k
          (heapClosed_reach H _)
          (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe07_k (heapClosed_reach H _) hq)
          hCtorsR hCtors) (hLift07 _ hCtorsR)
        (liveNameIn_mono_on hLe07_k (heapClosed_reach H _) hPfxR hPfx)
        (liveNameIn_mono_on hLe07_k (heapClosed_reach H _) hRnR hRn) (hLift07 _ hRnR)
        (liveLevelsIn_mono_on hLe07_k (heapClosed_reach H _) hLvR hLv) (hLift07 _ hLvR)
        (fun j hj hjl => let ⟨fid, hL, hRK, hRB⟩ := hPar j hj hjl
          ⟨fid, liveExprIn_mono_on hLe07_k (heapClosed_reach H _) hRK hL,
           heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe07_k.anti fun p hp => heapReach_mono_roots hSubBase hp)
            (fun _ hq => TwoZoneReach.root hq) _ hRB⟩)
        (fun j hj hjl => let ⟨fid, hL, hR⟩ := hIdx' j hj hjl
          ⟨fid, liveExprIn_mono_on hLe'7 (heapClosed_reach H' _) (heapReach_mono_roots
            (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
            hR) hL,
           heapReach_mono_leOn_sub (heapClosed_reach H' _)
            (hLe'7.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [RkeepE', Rkeep', Ridx', v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
              hp)
            (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
        (by rcases hElim with ⟨hF, h1, hZ⟩ | ⟨hT, uNm, hnin, hP, hR⟩
            · exact Or.inl ⟨hF, h1, hZ⟩
            · exact Or.inr ⟨hT, uNm, hnin, liveLevelIn_mono_on hLe07_k
                (heapClosed_reach H _) hR hP, hLift07 _ hR⟩)
        hPre7 hAl7

private theorem v2Obs_pass5a_idxLoop_walk {Γc : Env}
    {env : Spec.VEnv} {lkenv lkenv4 : LkEnv}
    {st rt pool envRaw stRaw nparams indName ic ngPfx nindices lv rn tmpFv
      lparams origTy ctors elimLvl nAdd : BitVec 64}
    {isK' hasLE' : BitVec 32}
    {par minors added rulesArr : List (BitVec 64)}
    {ed : LkDecodeEnvData} {Rbase : Bag}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {pfxNm : LkName}
    {F : Mem 64 → Prop} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSem4 : V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLe : lkIt.ctors.length ≤ 64)
    (hparL : par.length = 16) (hminL : minors.length = 64)
    (hArOk : ∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : ∀ (lhF lnF ngF mCF nMinF tmpFvF mMajF recTy : BitVec 64) (teF : BitVec 32)
      (taF minorsF tiF uiF buF uvF vvF xsF idxArrF lctxNF : List (BitVec 64))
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
      idxArrF.length = 16 →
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
              idxArrF added rulesArr F))) mF →
      V2IndObsEnvTableAligned mF ed lkenv4 →
      v2IndDeclRecAfterRecTy Γc st rt Q recTy mF) :
    ∀ (k : Nat) (cur i idxK ngC lh ln : BitVec 64) (teC : BitVec 32)
      (ta ti ui bu uv vv xs idxArr lctxN : List (BitVec 64))
      (H : LkHeapMap) (ext : AllocMap) (td : LkDecodeTcStateData)
      (curE : LkExpr) (m : Mem 64),
      (nparams.toNat + nindices.toNat - i.toNat) + 1 ≤ k →
      i.toNat ≤ nparams.toNat + nindices.toNat →
      (i.toNat < nparams.toNat → idxK.toNat = 0) →
      (nparams.toNat ≤ i.toNat → i.toNat = nparams.toNat + idxK.toNat) →
      ta.length = 32 → ti.length = 16 → ui.length = 16 → bu.length = 64 →
      uv.length = 64 → vv.length = 64 → xs.length = 32 → idxArr.length = 16 →
      ngC.toNat + (nindices.toNat - idxK.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      LiveLpsIn H lparams lps →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lparams →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) indName →
      LiveExprIn H ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ic →
      LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
        lkIt.ctors ctors →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) ctors →
      LiveNameIn H ngPfx pfxNm →
      LiveNameIn H rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) rn →
      LiveLevelsIn H lv (lps.map LkLevel.param) →
      HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
        Rbase))) lv →
      (∀ j (_hj : j < nparams.toNat) (hjl : j < par.length),
        ∃ fid, LiveExprIn H (par[j]'hjl) (.fvar fid) ∧ HeapReach H (rcSupp Rbase) (par[j]'hjl)) →
      (∀ j (_hj : j < idxK.toNat) (hjl : j < idxArr.length),
        ∃ fid, LiveExprIn H (idxArr[j]'hjl) (.fvar fid) ∧
          HeapReach H (rcSupp (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase))
            (idxArr[j]'hjl)) →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn H elimLvl .zero) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H elimLvl (.param uNm) ∧
        HeapReach H (rcSupp (v2ObsRecRkeep lh ngPfx (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr)
          Rbase))) elimLvl)) →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase)))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK 0#64 nAdd
              idxArr added rulesArr F))) m →
      V2IndObsEnvTableAligned m ed lkenv4 →
      v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur i idxK m := by
  have hCal' := hCal
  rcases hCal' with ⟨hCal4, _, _, _, _, _, _, _, _, hWhnf, hMkLoc, hInst, _, _, _, _, _, _, _,
    _, _, _⟩
  rcases hCal4 with ⟨_, _, _, _, _, hDec, _, hTag, hGet, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro cur i idxK ngC lh ln teC ta ti ui bu uv vv xs idxArr lctxN H ext td curE m
      hk hiLe hiPar hiIdx htaL htiL huiL hbuL huvL hvvL hxsL hidxL hngB hCurNe hCurL
      hLps hLpsR hIndNm hIndNmR hIc hIcR hCtors hCtorsR hPfx hRn hRnR hLv hLvR hPar hIdx
      hElim hPre hAl
    let Ridx := bagAdd (v2BagOfArrPrefix idxK.toNat idxArr) Rbase
    let Rkeep := v2ObsRecRkeep lh ngPfx Ridx
    let RkeepE := bagAdd ed.bag Rkeep
    have hLh : LkLiveHeapInv rt H m :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hPre.2.2.2.2.2.2.2.2.2.2.2)
        hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
    obtain ⟨_, _, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hCurL
    obtain ⟨hdrC, _, htgC, _, _, hmHdrC⟩ := liveCtor_sep hLh hcCur
    unfold v2IndDeclRecIdxLoop
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun tag m1 => tag = BitVec.ofNat 32 tg ∧ m1 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcCur.2.1]; decide)]
          exact ⟨hdrC, _, by fperm hmHdrC,
            BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth, htgC]), rfl⟩))
      fun tag m1 ⟨htag, hm1⟩ => ?_
    cases htag; cases hm1
    have hRunDone : ∀ (rcD : BitVec 32),
        v2IndDeclRecAfterIdx Γc st rt Q cur idxK rcD m := fun rcD =>
      v2Obs_pass5a_motive_walk (Rbase := Ridx) hCal hSem4 hst192 hst2352 hst2480 hnpLe hniLe hctLe
        hparL htaL hminL htiL huiL hbuL huvL hvvL hxsL hidxL (by omega) hArOk hLps hLpsR hIndNm
        hIndNmR hIc hIcR hCtors hCtorsR hPfx hRn hRnR hLv hLvR
        (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
          ⟨fid, hL, heapReach_mono_roots (fun q hq => by
            simp only [Ridx, rcSupp, bagAdd] at hq ⊢; omega) hR⟩)
        hIdx hElim hPre hAl hErrQ
        (fun lhF lnF ngF mCF nMinF tmpFvF mMajF recTy teF taF minorsF tiF uiF buF uvF vvF xsF
          lctxNF HF extF tdF RbaseF recTyE mCFid mF hnMinF htaF hminF htiF huiF hbuF huvF hvvF
          hxsF =>
          hAfter lhF lnF ngF mCF nMinF tmpFvF mMajF recTy teF taF minorsF tiF uiF buF uvF vvF xsF
            idxArr lctxNF HF extF tdF RbaseF recTyE mCFid mF hnMinF htaF hminF htiF huiF hbuF
            huvF hvvF hxsF hidxL)
    by_cases htgNe : BitVec.ofNat 32 tg ≠ 7#32
    · rw [ite_eq_left htgNe]; exact hRunDone 0#32
    · rw [ite_eq_right htgNe]
      have htg7 : tg = 7 := by
        have hlt : tg < 256 := by rw [← htgC]; exact hdrC.tag.isLt
        have h1 := congrArg BitVec.toNat (Classical.not_not.mp htgNe)
        simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1
      obtain ⟨un, domE, bdE, bi, hCurEq⟩ := v2Obs_liveExprIn_tag7_s1 hCurL (htg7 ▸ hcCur)
      subst hCurEq
      rcases hCurL with ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
      have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
      -- Shared `afterArg` handler via `v2Obs_pass5a_afterArg_walk`:
      have hAfterArg : ∀ (idxK' argFv ng' lh' ln' : BitVec 64)
          (idxArr' lctxN' : List (BitVec 64)) (H' : LkHeapMap) (argFid : LkName) (m2 : Mem 64),
          (i.toNat + 1 ≤ nparams.toNat + nindices.toNat) →
          (i.toNat + 1 < nparams.toNat → idxK'.toNat = 0) →
          (nparams.toNat ≤ i.toNat + 1 → i.toNat + 1 = nparams.toNat + idxK'.toNat) →
          idxArr'.length = 16 →
          ng'.toNat + (nindices.toNat - idxK'.toNat) + 2 + lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF →
          LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H' →
          (∀ p, HeapReach H (rcSupp Rkeep) p →
            HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
              (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) p) →
          (∃ sc, LkTwoZoneCtor H' LkPersistMap.empty cur 7 [unP, domP, bdP] sc) →
          LiveExprIn H' bdP bdE →
          LiveExprIn H' argFv (.fvar argFid) →
          HeapReach H' (rcSupp (v2ObsRecRkeep lh' ngPfx
            (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))) argFv →
          (∀ j (_hj : j < idxK'.toNat) (hjl : j < idxArr'.length),
            ∃ fid, LiveExprIn H' (idxArr'[j]'hjl) (.fvar fid) ∧
              HeapReach H' (rcSupp (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase))
                (idxArr'[j]'hjl)) →
          v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx)
              (bagAdd (v2BagOfArrPrefix idxK'.toNat idxArr') Rbase)))
            (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
              (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
                (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' idxK' 0#64 nAdd
                  idxArr' added rulesArr F))) m2 →
          V2IndObsEnvTableAligned m2 ed lkenv4 →
          v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
            v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, argFv, ())
              (fun inst m4 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                  if inst = 0#64 then v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' 15#32 m5
                  else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur2 m6 =>
                    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                      if cur2 = 0#64 then
                        v2Rd32 (st + 164#64)
                          (fun te => v2IndDeclRecAfterIdx Γc st rt Q 0#64 idxK' te) m7
                      else v2IndDeclRecIdxLoop Γc st rt (v2IndDeclRecAfterIdx Γc st rt Q) k cur2
                        (i + 1#64) idxK' m7) m6) m5) m4) m3) m2 := by
        intro idxK' argFv ng' lh' ln' idxArr' lctxN' H' argFid m2
          hiLe' hiPar' hiIdx' hidxL' hngB' hLe0' hLift0' hPi' hBdL' hArgL' hArgR'
          hIdx' hPre' hAl'
        exact v2Obs_pass5a_afterArg_walk hCal hnpLe hniLe htaL htiL huiL hbuL huvL hvvL hxsL
          hidxL' hk hiLe' hiPar' hiIdx' hngB' hCurNe rfl
          (fun q hq => by
            simp only [Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
          hLe0' hLift0' hLps hLpsR hIndNm hIndNmR
          hIc hIcR hCtors hCtorsR hPfx (TwoZoneReach.root (by
            have hne := v2_pos_liveName_ne_zero hPfx
            simp only [Rkeep, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
            rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega))
          hRn hRnR hLv hLvR
          (fun j hj hjl => let ⟨fid, hL, hR⟩ := hPar j hj hjl
            ⟨fid, hL, heapReach_mono_roots (fun q hq => by
              simp only [Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR, hR⟩)
          hElim hPi' hBdL' hArgL' hArgR' hIdx' hPre' hAl' hErrQ ih
      -- Dispatch `i.ult nparams`:
      have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨nparams, _, (by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
            v2RecBuildExtraMem v2RecFullExtraMem at hm0; fperm hm0), ?_⟩
      dsimp only
      by_cases hultP : i.ult nparams = true
      · rw [ite_eq_left hultP]
        have hiLtP : i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hultP
        have hiLtArr : i.toNat < par.length := by omega
        have hSpP := array64_split_idx (a := st + 272#64) (xs := par) (i := i.toNat) hiLtArr
          (by omega) (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm0; fperm hm0)
        rw [show BitVec.ofNat 64 i.toNat = i from by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hSpP
        obtain ⟨pFid, hParL, hParR⟩ := hPar i.toNat hiLtP hiLtArr
        exact ⟨par[i.toNat]'hiLtArr, _, by fperm hSpP,
          hAfterArg idxK (par[i.toNat]'hiLtArr) ngC lh ln idxArr lctxN H pFid m
            (by omega) (fun _ => hiPar hiLtP) (fun h => by have := hiPar hiLtP; omega)
            hidxL hngB (LkHeapLeOn.refl _ H) (fun _ hp => hp) ⟨_, hcPi⟩ hBdL hParL
            (heapReach_mono_roots (fun q hq => by
              simp only [v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hParR)
            hIdx hPre hAl⟩
      · rw [ite_eq_right hultP]
        have hiGeP : nparams.toNat ≤ i.toNat := by
          simp only [BitVec.ult, decide_eq_true_eq, not_lt] at hultP; exact hultP
        refine ⟨nindices, _, (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm0; fperm hm0), ?_⟩
        dsimp only
        by_cases hultI : idxK.ult nindices = false
        · rw [ite_eq_left hultI]; exact hRunDone 13#32
        · rw [ite_eq_right hultI]
          have hIdxLt : idxK.toNat < nindices.toNat := by
            cases hb : idxK.ult nindices
            · exact absurd hb hultI
            · simpa [BitVec.ult, decide_eq_true_eq] using hb
          have hPreNg := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx)
            (bagAdd (v2BagOfOptPtr cur) Ridx)) (fun q => by simp only [Ridx, bagAdd]; omega) hPre
          refine ⟨_, v2Obs_p5_mkLocalFor_step hMkLoc hst192 (by omega) hPfx
            ⟨unP, domP, bdP, hcPi, hUnL, hDomL, hBdL⟩
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
              simp only [bagSingle, ↓reduceIte]; omega))
            hPreNg fun ifv H' lh' ln' ng' lctxN' m4 hLe04 hng' _ hIfvNe hPre4 => ?_,
            fun _ _ h => h⟩
          dsimp only
          by_cases hifv0 : ifv = 0#64
          · rw [ite_eq_left hifv0]
            have hPre4' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
              (bagAdd (v2BagOfOptPtr ngPfx) Ridx))
              (fun q => by
                subst hifv0; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hPre4
            exact v2Obs_p5_decOpt_step hDec hPre4' fun _ m5 _ _ => by
              rw [ite_eq_left (by decide)]; exact hErrQ 15#32 m5 (by decide)
          · rw [ite_eq_right hifv0]
            obtain ⟨ifvFid, hIfvL, hPush', _⟩ := hIfvNe hifv0
            have hIdxArrLt : idxK.toNat < idxArr.length := by omega
            have hOffIdx : BitVec.ofNat 64 (idxK.toNat * 8) = idxK * 8#64 := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : idxK.toNat * 8 < 2 ^ 64)]
            obtain ⟨RsI, hSI1, hSI2⟩ := v2Obs_array64_split_idx idxArr (st + 400#64) idxK.toNat
              hIdxArrLt ifv
            have hm4u := hPre4.2.2.2.2.2.2.2.2.2.2.2
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
              v2RecBuildExtraMem v2RecFullExtraMem at hm4u
            rw [hSI1, hOffIdx] at hm4u
            refine ⟨idxArr[idxK.toNat]'hIdxArrLt, _, by fperm hm4u, fun m5 hm5 => ?_⟩
            refine ⟨idxK, _, by fperm hm5, fun m6 hm6 => ?_⟩
            have hIdxK1 : (idxK + 1#64).toNat = idxK.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            let idxArr' := idxArr.set idxK.toNat ifv
            let Ridx' := bagAdd (v2BagOfArrPrefix (idxK + 1#64).toNat idxArr') Rbase
            let Rkeep' := v2ObsRecRkeep lh' ngPfx Ridx'
            have hBagEq : bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx') =
                bagAdd (v2BagOfOptPtr ifv) (bagAdd (v2BagOfOptPtr ngPfx)
                  (bagAdd (v2BagOfOptPtr cur) Ridx)) := by
              dsimp only [Ridx', Ridx, idxArr']
              rw [hIdxK1, v2Obs_p5_bagArr_set_append hIdxArrLt]
              funext q; simp only [bagAdd]; omega
            have hPre4Reb := v2_pos_tcPre_rebag
              (R2 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
              (fun q => (congrFun hBagEq q).symm) hPre4
            have hPre6 : v2IndTcPre st rt pool envRaw stRaw lh' ln' teC H' ext ed td lctxN'
                (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr ngPfx) Ridx'))
                (v2IndPosExtraMem st pool nparams indName ic ngPfx ng' nindices par ta
                  (v2RecBuildExtraMem st lv rn 0#64 0#64 tmpFv minors ti ui bu uv vv xs
                    (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' (idxK + 1#64)
                      0#64 nAdd idxArr' added rulesArr F))) m6 :=
              v2_rec_full_tcPre_upd (nIdx2 := idxK + 1#64) (idx2 := idxArr')
                rfl rfl rfl rfl rfl rfl rfl rfl (by simp [idxArr']) rfl rfl
                hPre4Reb hPre4Reb.2.2.2.2.2.2.2.1 hPre4Reb.2.2.2.2.2.2.2.2.1
                (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                      v2RecFullExtraMem; dsimp only [idxArr']; rw [hSI2, hOffIdx]; fperm hm6)
            have hLe04E : LkHeapLeOn (HeapReach H (rcSupp RkeepE)) H H' :=
              hLe04.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
            have hLift04 : ∀ p, HeapReach H (rcSupp Rkeep) p → HeapReach H' (rcSupp Rkeep') p :=
              v2Obs_p5_lift_lctx_push (fun q hq => by
                have hSub : v2BagOfArrPrefix idxK.toNat idxArr q ≤
                    v2BagOfArrPrefix (idxK + 1#64).toNat idxArr' q := by
                  dsimp only [idxArr']; rw [hIdxK1, v2Obs_p5_bagArr_set_append hIdxArrLt]
                  simp only [bagAdd]; omega
                simp only [Ridx', Ridx, rcSupp, bagAdd] at hq ⊢; omega)
                hPre.2.2.2.2.2.2.2.1 hPush' hPre6.2.2.2.2.2.2.2.1
                (hLe04E.anti fun p hp => heapReach_mono_roots (fun q hq => by
                  simp only [RkeepE, Rkeep, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
                (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
                  (bagAdd (v2BagOfOptPtr cur) Ridx)))))) cur := TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
              simp only [bagSingle, ↓reduceIte]; omega)
            have hAl6 := v2Obs_al_of_tcPre hPre hPre6
              (hLe04E.anti fun p hp => heapReach_mono_roots (fun q hq => by
                simp only [RkeepE, rcSupp, bagAdd] at hq ⊢; omega) hp) hAl
            have hNgB6 : ng'.toNat + (nindices.toNat - (idxK + 1#64).toNat) + 2 +
                lkIt.ctors.length * 40000 ≤ 0xFFFFFFFF := by
              rcases hng' with rfl | rfl
              · omega
              · rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]; omega
            have hIdxArrLen' : idxK.toNat < idxArr'.length := by simp [idxArr', hIdxArrLt]
            have hIdxSetSelf : idxArr'[idxK.toNat]'hIdxArrLen' = ifv :=
              List.getElem_set_self hIdxArrLen'
            exact hAfterArg (idxK + 1#64) ifv ng' lh' ln' idxArr' lctxN' H' ifvFid m6
              (by have := hiIdx hiGeP; omega) (fun h => by omega)
              (fun _ => by have := hiIdx hiGeP; omega) (by simp [idxArr', hidxL]) hNgB6 hLe04E
              hLift04 ⟨_, lkTwoZoneCtor_monoOn hLe04.to_lkHeapMonoOn hCurR0 hcPi⟩
              (liveExprIn_mono_on hLe04 (heapClosed_reach H _) (TwoZoneReach.step hCurR0 eBd) hBdL)
              hIfvL (TwoZoneReach.root (by
                have hpos := v2Obs_bagOfArrPrefix_pos (n := (idxK + 1#64).toNat)
                  (by omega) hIdxArrLen' (by rw [hIdxSetSelf]; exact hifv0)
                rw [hIdxSetSelf] at hpos
                simp only [v2ObsRecRkeep, rcSupp, bagAdd]; omega))
              (fun j hj hjl => by
                by_cases hjlt : j < idxK.toNat
                · have hget : idxArr'[j]'hjl = idxArr[j]'(by simp [idxArr'] at hjl; exact hjl) :=
                    List.getElem_set_ne (by omega) hjl
                  obtain ⟨fid, hL, hR⟩ := hIdx j hjlt (by simp [idxArr'] at hjl; exact hjl)
                  rw [hget]
                  exact ⟨fid, liveExprIn_mono_on hLe04E (heapClosed_reach H _)
                    (heapReach_mono_roots (fun q hq => by
                      simp only [RkeepE, Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                      omega) hR) hL,
                   heapReach_mono_roots (fun q hq => by
                     have hSub : v2BagOfArrPrefix idxK.toNat idxArr q ≤
                         v2BagOfArrPrefix (idxK + 1#64).toNat idxArr' q := by
                       dsimp only [idxArr']; rw [hIdxK1, v2Obs_p5_bagArr_set_append hIdxArrLt]
                       simp only [bagAdd]; omega
                     simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    (heapReach_mono_leOn_sub (heapClosed_reach H _)
                      (hLe04E.anti fun p hp => heapReach_mono_roots (fun q hq => by
                        simp only [RkeepE, Rkeep, Ridx, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢
                        omega) hp)
                      (fun _ hq => TwoZoneReach.root hq) _ hR)⟩
                · have hjeq : j = idxK.toNat := by omega
                  subst hjeq
                  have hget : idxArr'[idxK.toNat]'hjl = ifv := List.getElem_set_self hjl
                  rw [hget]
                  exact ⟨ifvFid, hIfvL, TwoZoneReach.root (by
                    have hpos := v2Obs_bagOfArrPrefix_pos (n := (idxK + 1#64).toNat)
                      (by omega) hjl (by rw [hget]; exact hifv0)
                    rw [hget] at hpos
                    simp only [rcSupp, bagAdd]; omega)⟩)
              hPre6 hAl6

public section

/-! ## 4. Master Bridge-2 Discharge (`v2Obs_pass5ac_walk` & `v2Obs_stage5Callees_of_pass5`) -/

/-- **Bridge 2 Master Discharge (`v2Obs_pass5ac_walk`) — ZERO `hSpecTriv`, ZERO assumed
`hPass5ac`**: constructively walks ALL of Stage-5 Passes 5a–5c (`v2IndDeclareRecSpec` →
`v2IndDeclRecIdxLoop` → `v2IndDeclRecAfterIdx` → `v2IndDeclRecMotive` → `v2IndDeclRecOnCty2` →
`v2IndDeclRecMinorsLoop` → `v2IndDeclRecPass5c` → `OnCapp` → `OnRt2` → `OnRt3` → `OnRt4` →
`OnRt5` → `OnRecTy`) from `V2IndObsSt4` directly into `v2IndDeclRecAfterRecTy`! -/
theorem v2Obs_pass5ac_walk {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop}
    {isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool}
    {m4 : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc)
    (hSt4 : V2IndObsSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
      isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
    (hErrQ : ∀ rc m', rc ≠ 0#32 → Q (rc, ()) m')
    (hAfter : ∀ (lkenv4 : LkEnv)
      (envRaw stRaw lh ln ngPfx ngC nparams indName ic nindices lv rn mC nMin tmpFv
        lparams origTy ctors elimLvl nIdxInit mMaj nAdd recTy : BitVec 64)
      (teC isK' hasLE' : BitVec 32)
      (par ta minors ti ui bu uv vv xs idxArr added rulesArr lctxN : List (BitVec 64))
      (HC : LkHeapMap) (extC : AllocMap) (envDataC : LkDecodeEnvData) (tdC : LkDecodeTcStateData)
      (Rbase : Bag) (pfxNm : LkName) (recTyE : LkExpr) (mCFid : LkName)
      (F : Mem 64 → Prop) (mC_mem : Mem 64),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let Rkeep := bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbase)
      V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
      st + 192#64 ≠ 0#64 → st + 2480#64 ≠ 0#64 →
      nparams.toNat ≤ 16 → nparams.toNat = params.length →
      nindices.toNat ≤ 16 → nindices.toNat = indices.length →
      nMin.toNat = lkIt.ctors.length → nMin.toNat ≤ 64 → nAdd.toNat < 68 →
      par.length = 16 → ta.length = 32 → minors.length = 64 → ti.length = 16 →
      ui.length = 16 → bu.length = 64 → uv.length = 64 → vv.length = 64 →
      xs.length = 32 → idxArr.length = 16 → added.length = 68 → rulesArr.length = 64 →
      ngC.toNat + lkIt.ctors.length * 20000 ≤ 0xFFFFFFFF →
      (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) →
      LiveLpsIn HC lparams lps → HeapReach HC (rcSupp Rkeep) lparams →
      LiveNameIn HC indName lkIt.name → HeapReach HC (rcSupp Rkeep) indName →
      LiveExprIn HC ic (.const lkIt.name (lps.map LkLevel.param)) →
      HeapReach HC (rcSupp Rkeep) ic →
      LkListRealizes HC LkPersistMap.empty (LkConstructor.Realizes HC LkPersistMap.empty)
        lkIt.ctors ctors → HeapReach HC (rcSupp Rkeep) ctors →
      LiveNameIn HC ngPfx pfxNm →
      rn ≠ 0#64 → LiveNameIn HC rn (LkName.str lkIt.name "rec".toUTF8.toList) →
      HeapReach HC (rcSupp Rkeep) rn →
      lv ≠ 0#64 → LiveLevelsIn HC lv (lps.map LkLevel.param) → HeapReach HC (rcSupp Rkeep) lv →
      LiveExprIn HC mC (.fvar mCFid) → HeapReach HC (rcSupp Rkeep) mC →
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par.length),
        ∃ fid, LiveExprIn HC (par[k]'hkl) (.fvar fid) ∧ HeapReach HC (rcSupp Rkeep) (par[k]'hkl)) →
      (∀ k (_hk : k < nMin.toNat) (hkl : k < minors.length),
        ∃ fid, LiveExprIn HC (minors[k]'hkl) (.fvar fid) ∧
          HeapReach HC (rcSupp Rkeep) (minors[k]'hkl)) →
      recTy ≠ 0#64 → LiveExprIn HC recTy recTyE →
      ((hasLEB = false ∧ elimLvl = 1#64 ∧ LiveLevelIn HC elimLvl .zero ∧
        TrExprS (vd.addIndTypes env) lkenv4 lps .empty recTyE (vd.recTypeExpr 0 vIt)) ∨
       (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn HC elimLvl (.param uNm) ∧
        HeapReach HC (rcSupp Rkeep) elimLvl ∧
        TrExprS (vd.addIndTypes env) lkenv4 (uNm :: lps) .empty recTyE (vd.recTypeExpr 0 vIt))) →
      ((isK' ≠ 0#32) ↔ isKB = true) → ((hasLE' ≠ 0#32) ↔ hasLEB = true) →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      V2IndObsHookGuard env lkenv lps nparams.toNat lkIt →
      v2IndTcPre st rt pool envRaw stRaw lh ln teC HC extC envDataC tdC lctxN
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr ngPfx) Rbase))
        (v2IndPosExtraMem st pool nparams indName ic ngPfx ngC nindices par ta
          (v2RecBuildExtraMem st lv rn mC nMin tmpFv minors ti ui bu uv vv xs
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK' hasLE' nIdxInit mMaj nAdd
              idxArr added rulesArr F))) mC_mem →
      V2IndObsEnvTableAligned mC_mem envDataC lkenv4 →
      v2IndDeclRecAfterRecTy Γc st rt Q recTy mC_mem) :
    v2IndDeclareRecSpec Γc (st, ()) m4 Q (fun _ _ _ _ => False) := by
  have hCal' := hCal
  rcases hCal' with ⟨_, _, _, _, _, _, _, _, _, hWhnf, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hSt4 with ⟨lkenv4, hSem4, envRaw, stRaw, lparams, nparams, indType, indName, origTy,
    ctors, nctors, ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', elimLvl', nAdd4,
    isNz, isImp', isK', hasPrj', hasEta', hasLE', isRec', tmpErr', par', ta', seen', added4,
    idx0, min0, H4, ext4, envData4, td4, lctxN', pfxNm, uRes, rest, F0, h⟩
  rcases h with ⟨hst192, hst2352, hst2480, hnpLe, hParLen, hncEq, hncLe, hniEq, hniLe, hnAdd4,
    hparL, htaL, _, hadd4L, hidx0L, hmin0L, hngLe, hArOk, hLps4, hLpsR4, hIndNm4, hIndNmR4,
    hOrig4, hOrigR4, hCtors4, hCtorsR4, hPfx4, hRnNe, hRn4, hLvNe, hLv4, hRlNe, _, _, hIcNe,
    hIc4, hParFv4, hElNe, hElLive4, _, _, hKIff, _, _, hLEIff, _, hKeq, hLEeq, hPre4, hAl4,
    hHook⟩
  -- Unpack `v2ObsRecScratchMem` (`ti0, ui0, bu0, uv0, vv0, xs0, ra0`) from `hPre4`!
  have hScr : ∃ (ti0 ui0 bu0 uv0 vv0 xs0 ra0 : List (BitVec 64)),
      ti0.length = 16 ∧ ui0.length = 16 ∧ bu0.length = 64 ∧ uv0.length = 64 ∧
      vv0.length = 64 ∧ xs0.length = 32 ∧ ra0.length = 64 ∧
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H4 ext4 envData4 td4 lctxN'
        (bagAdd (v2BagOfOptPtr ngPfx)
          (bagAdd (v2BagOfOptPtr elimLvl')
            (bagAdd (v2BagOfArrPrefix nparams.toNat par')
              (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
                (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))))
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2RecBuildExtraMem st lv' rn' 0#64 0#64 0#64 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl' isK' hasLE' 0#64 0#64 nAdd4
              idx0 added4 ra0
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
               cell64 (st + 112#64) rl' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
               cell64 (st + 208#64) nparams ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
               cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
               cell (t := i32) (st + 160#64) isRec' ⋆ array64 (st + 1584#64) seen' ⋆ F0)))) m4 := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, hm4⟩ := hPre4
    let Rrest := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
      cell (t := i32) (st + 164#64) tmpErr' ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
      cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) par' ⋆
      array64 (st + 2096#64) ta' ⋆ cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
      cell64 (st + 96#64) lv' ⋆ cell64 (st + 112#64) rl' ⋆ cell64 (st + 128#64) rn' ⋆
      cell (t := i32) (st + 136#64) isNz ⋆ cell64 (st + 208#64) nparams ⋆
      cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
      cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
      cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
      cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
      cell (t := i32) (st + 160#64) isRec' ⋆ cell64 (st + 224#64) 0#64 ⋆
      cell64 (st + 232#64) 0#64 ⋆ cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
      cell64 (st + 256#64) nAdd4 ⋆ cell64 (st + 264#64) 0#64 ⋆
      array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
      array64 (st + 1040#64) added4 ⋆ array64 (st + 1584#64) seen'
    have hmScr : (v2ObsRecScratchMem st F0 ⋆
        (LkTwoZoneExtInv rt H4 LkPersistMap.empty ext4 ⋆
         td4.mem (H4, ext4) stRaw rt pool envRaw ⋆ envData4.mem (H4, ext4) envRaw ⋆ Rrest)) m4 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
        v2ObsStage36TailMem at hm4
      dsimp only [Rrest]; fperm hm4
    obtain ⟨mS, mR, huS, hdS, ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0,
      hti, hui, hbu, huv, hvv, hxs, hra, hmS'⟩, hmR⟩ := sep_iff.mp hmScr
    let Fext := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
      cell64 (st + 112#64) rl' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
      cell64 (st + 208#64) nparams ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
      cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
      cell (t := i32) (st + 160#64) isRec' ⋆ array64 (st + 1584#64) seen' ⋆ F0
    have hBagEq : bagAdd td4.bag (bagAdd envData4.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr elimLvl')
          (bagAdd (v2BagOfArrPrefix nparams.toNat par') (bagAdd (v2BagOfOptPtr rn')
            (bagAdd (v2BagOfOptPtr rl') (bagAdd (v2BagOfOptPtr ic')
              (bagAdd (v2BagOfOptPtr lv') rest))))))))) =
        bagAdd td4.bag (bagAdd envData4.bag (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr elimLvl')
            (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)))) := by
      funext q; unfold v2CtOwnedBag; simp only [bagAdd]; omega
    have hImpMem : ∀ mx, v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2RecBuildExtraMem st lv' rn' 0#64 0#64 0#64 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl' isK' hasLE' 0#64 0#64 nAdd4
              idx0 added4 ra0 Fext))) mx →
        v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' tmpErr'
          (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
            (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) elimLvl' ⋆
               cell (t := i32) (st + 140#64) isImp' ⋆ cell (t := i32) (st + 144#64) isK' ⋆
               cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
               cell (t := i32) (st + 156#64) hasLE' ⋆ cell (t := i32) (st + 160#64) isRec' ⋆
               v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 nAdd4 0#64 idx0 min0 added4 seen' F0)))
          mx := fun mx hmx => by
      have h1 : ((array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
          array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
          array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
          array64 (st + 4400#64) ra0 ⋆ F0) ⋆ Rrest) mx := by
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem at hmx
        dsimp only [Fext, Rrest] at hmx ⊢; fperm hmx
      have h2 : (v2ObsRecScratchMem st F0 ⋆ Rrest) mx :=
        sep_mono (fun _ ha => ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0,
          hti, hui, hbu, huv, hvv, hxs, hra, ha⟩) h1
      unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem v2ObsStage36TailMem
      dsimp only [Rrest] at h2; fperm h2
    have hSp' : v2ExtFramedSplit ext4 0#64 stRaw envRaw envData4 td4 _ :=
      v2Obs_extSplit_dom_eq b10 fun q mx hmx h0 => h0 mx (hImpMem mx hmx)
    refine ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0, hti, hui, hbu, huv, hvv, hxs, hra,
      b1, b2, b3, b4, b5, b6, b7, b8, (by rw [hBagEq]; exact b9), hSp',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H4) (rt := rt) (pool := pool) hSp' q c hq
        mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), ?_⟩
    have hmFull := sep_iff.mpr ⟨mS, mR, huS, hdS, hmS', hmR⟩
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem v2RecFullExtraMem
    dsimp only [Rrest] at hmFull; fperm hmFull
  obtain ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0, hti0, hui0, hbu0, huv0, hvv0, hxs0, hra0,
    hPre4'⟩ := hScr
  let Rbase0 := bagAdd (v2BagOfOptPtr elimLvl') (bagAdd (v2BagOfArrPrefix nparams.toNat par')
    (bagAdd (v2BagOfOptPtr rn') (bagAdd (v2BagOfOptPtr rl')
      (bagAdd (v2BagOfOptPtr ic') (bagAdd (v2BagOfOptPtr lv') rest)))))
  let Fext := cell64 (st + 56#64) indType ⋆ cell64 (st + 88#64) nctors ⋆
    cell64 (st + 112#64) rl' ⋆ cell (t := i32) (st + 136#64) isNz ⋆
    cell64 (st + 208#64) nparams ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
    cell (t := i32) (st + 148#64) hasPrj' ⋆ cell (t := i32) (st + 152#64) hasEta' ⋆
    cell (t := i32) (st + 160#64) isRec' ⋆ array64 (st + 1584#64) seen' ⋆ F0
  let Rkeep0 := v2ObsRecRkeep lh' ngPfx Rbase0
  have hRkEq : bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr elimLvl')
      (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)) = Rkeep0 := by
    funext q; unfold v2CtOwnedBag; simp only [Rkeep0, Rbase0, v2ObsRecRkeep, bagAdd]; omega
  unfold v2IndDeclareRecSpec
  have hm4' := hPre4'.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨rt, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm4'; fperm hm4'),
    ⟨origTy, _, (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm4'; fperm hm4'), ?_⟩⟩
  dsimp only
  -- Initial `cur0 := lk_v2_ind_tc_whnf(st, origTy)`!
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun cur0 m1 => ∃ te1 H1 ext1 td1,
      v2IndTcPost st rt pool envRaw stRaw lh' ln' cur0 te1 H4 H1 ext4 ext1 envData4 td1 lctxN'
        (bagAdd (v2BagOfOptPtr ngPfx) Rbase0)
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2RecBuildExtraMem st lv' rn' 0#64 0#64 0#64 min0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl' isK' hasLE' 0#64 0#64 nAdd4
              idx0 added4 ra0 Fext))) m1 ∧
      (cur0 = 0#64 → te1 ≠ 0#32) ∧ (cur0 ≠ 0#64 → te1 = 0#32 ∧ ∃ c0E, LiveExprIn H1 cur0 c0E))
    hWhnf ⟨envRaw, stRaw, lh', ln', tmpErr', H4, ext4, envData4, td4, lctxN',
      bagAdd (v2BagOfOptPtr ngPfx) Rbase0, lkIt.type, _, hPre4', hOrig4,
      heapReach_mono_roots (fun q hq => by
        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) (hRkEq ▸ hOrigR4),
      fun cur0 te1 H1 ext1 td1 m1 hp h0 hne => ⟨te1, H1, ext1, td1, hp, h0, hne⟩⟩)
    fun cur0 m1 ⟨te1, H1, ext1, td1, hPost1, hc0, hcNe⟩ => ?_
  have hPre1 := v2Obs_tcPost_to_tcPre hPre4'.1 hPre4'.2.1 hPre4'.2.2.1 hPost1
  by_cases hcur0 : cur0 = 0#64
  · rw [ite_eq_left hcur0]
    exact ⟨te1, _, (by
        have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1), hErrQ te1 m1 (hc0 hcur0)⟩
  · rw [ite_eq_right hcur0]
    obtain ⟨_, cur0E, hCur0L⟩ := hcNe hcur0
    have hLe41 : LkHeapLeOn (HeapReach H4 (rcSupp (bagAdd envData4.bag Rkeep0))) H4 H1 :=
      hPost1.1.2.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLe41_k : LkHeapLeOn (HeapReach H4 (rcSupp Rkeep0)) H4 H1 :=
      hLe41.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hLift41 : ∀ p, HeapReach H4 (rcSupp Rkeep0) p →
        HeapReach H1 (rcSupp (v2ObsRecRkeep lh' ngPfx
          (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat idx0) Rbase0))) p := fun p hp =>
      heapReach_mono_roots (fun q hq => by
        simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H4 _) hLe41_k
          (fun _ hq => TwoZoneReach.root hq) p hp)
    have hAl1 := v2Obs_al_of_tcPre hPre4' hPre1
      (hLe41.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hAl4
    have hPre1' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur0)
      (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat idx0)
        Rbase0))) (fun q => by
      have h0n : (0#64 : BitVec 64).toNat = 0 := by decide
      simp only [h0n, v2BagOfArrPrefix, bagEmpty, bagAdd]; omega) hPre1
    refine ⟨nparams.toNat + nindices.toNat + 1,
      v2Obs_pass5a_idxLoop_walk (Rbase := Rbase0) (F := Fext) hCal hSem4 hst192 hst2352 hst2480
        hnpLe hniLe hncLe hparL hmin0L hArOk hErrQ
        (fun lhF lnF ngF mCF nMinF tmpFvF mMajF recTy teF taF minorsF tiF uiF buF uvF vvF xsF
          idxArrF lctxNF HF extF tdF RbaseF recTyE mCFid mF hnMinF htaF hminF htiF huiF hbuF huvF
          hvvF hxsF hidxF hngF hLpsF hLpsRF hIndNmF hIndNmRF hIcF hIcRF hCtorsF hCtorsRF hPfxF
          hRnF hRnRF hLvF hLvRF hMcF hMcRF hParF hMinF hRecNe hRecL hElimF hPreF hAlF =>
          hAfter lkenv4 envRaw stRaw lhF lnF ngPfx ngF nparams indName ic' nindices lv' rn' mCF
            nMinF tmpFvF lparams origTy ctors elimLvl' nindices mMajF nAdd4 recTy teF isK' hasLE'
            par' taF minorsF tiF uiF buF uvF vvF xsF idxArrF added4 ra0 lctxNF HF extF envData4
            tdF RbaseF pfxNm recTyE mCFid Fext mF hSem4 hst192 hst2480 hnpLe hParLen hniLe hniEq
            hnMinF (by omega) (by omega) hparL htaF hminF htiF huiF hbuF huvF hvvF hxsF hidxF
            hadd4L hra0 hngF hArOk hLpsF hLpsRF hIndNmF hIndNmRF hIcF hIcRF hCtorsF hCtorsRF
            hPfxF hRnNe hRnF hRnRF hLvNe hLvF hLvRF hMcF hMcRF hParF hMinF hRecNe hRecL hElimF
            hKIff hLEIff hKeq hLEeq hHook hPreF hAlF)
        (nparams.toNat + nindices.toNat + 1) cur0 0#64 0#64 ngIdx' lh' ln' te1 ta' ti0 ui0 bu0 uv0
        vv0 xs0 idx0 lctxN' H1 ext1 td1 cur0E m1
        (by have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0n]; omega)
        (by have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0n]; omega)
        (fun _ => rfl) (fun h => by simp at h ⊢; omega) htaL hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0L
        (by have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; rw [h0n]; omega) hcur0 hCur0L
        (liveLpsIn_mono_on hLe41_k (heapClosed_reach H4 _) (hRkEq ▸ hLpsR4) hLps4)
        (hLift41 _ (hRkEq ▸ hLpsR4))
        (liveNameIn_mono_on hLe41_k (heapClosed_reach H4 _) (hRkEq ▸ hIndNmR4) hIndNm4)
        (hLift41 _ (hRkEq ▸ hIndNmR4))
        (liveExprIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hIcNe]; simp only [bagSingle, ↓reduceIte]; omega)) hIc4)
        (hLift41 _ (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hIcNe]; simp only [bagSingle, ↓reduceIte]; omega)))
        (v2Obs_listRealizes_monoOn_s1 (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
          hLe41_k (heapClosed_reach H4 _)
          (fun _ _ hq => v2Obs_ctor_realizes_monoOn_s1 hLe41_k (heapClosed_reach H4 _) hq)
          (hRkEq ▸ hCtorsR4) hCtors4)
        (hLift41 _ (hRkEq ▸ hCtorsR4))
        (liveNameIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx4
          simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hne]; simp only [bagSingle, ↓reduceIte]; omega)) hPfx4)
        (liveNameIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRnNe]; simp only [bagSingle, ↓reduceIte]; omega)) hRn4)
        (hLift41 _ (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRnNe]; simp only [bagSingle, ↓reduceIte]; omega)))
        (liveLevelsIn_mono_on hLe41_k (heapClosed_reach H4 _) (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hLvNe]; simp only [bagSingle, ↓reduceIte]; omega)) hLv4)
        (hLift41 _ (TwoZoneReach.root (by
          simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hLvNe]; simp only [bagSingle, ↓reduceIte]; omega)))
        (fun j hj hjl => by
          obtain ⟨fid, hL, _⟩ := hParFv4 j hj hjl
          have hne : par'[j]'hjl ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 hL).1
          have hR : HeapReach H4 (rcSupp Rbase0) (par'[j]'hjl) := TwoZoneReach.root (by
            have hpos := v2Obs_bagOfArrPrefix_pos hj hjl hne
            simp only [Rbase0, rcSupp, bagAdd]; omega)
          exact ⟨fid, liveExprIn_mono_on hLe41_k (heapClosed_reach H4 _)
            (heapReach_mono_roots (fun q hq => by
              simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hR) hL,
           heapReach_mono_leOn_sub (heapClosed_reach H4 _)
            (hLe41_k.anti fun p hp => heapReach_mono_roots (fun q hq => by
              simp only [Rkeep0, v2ObsRecRkeep, rcSupp, bagAdd] at hq ⊢; omega) hp)
            (fun _ hq => TwoZoneReach.root hq) _ hR⟩)
        (fun _ hj => by simp at hj)
        (by rcases hElLive4 with ⟨hF, h1, hZ⟩ | ⟨hT, uNm, hnin, hP⟩
            · exact Or.inl ⟨hF, h1, hZ⟩
            · have hR : HeapReach H4 (rcSupp Rkeep0) elimLvl' := TwoZoneReach.root (by
                simp only [Rkeep0, Rbase0, v2ObsRecRkeep, rcSupp, bagAdd, v2BagOfOptPtr]
                rw [ite_eq_right hElNe]; simp only [bagSingle, ↓reduceIte]; omega)
              exact Or.inr ⟨hT, uNm, hnin, liveLevelIn_mono_on hLe41_k (heapClosed_reach H4 _)
                hR hP, hLift41 _ hR⟩)
        hPre1' hAl1⟩

/-- **Full `V2IndObsStage5Callees` Constructor (`v2Obs_stage5Callees_of_pass5`)**:
discharges `V2IndObsStage5Callees.hPass5ac` constructively via `v2Obs_pass5ac_walk`! -/
theorem v2Obs_stage5Callees_of_pass5 {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {Γc : Env}
    (hCal : V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc) :
    V2IndObsStage5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors
      isKB hasLEB Γc :=
  ⟨hCal.1, hCal.2.1, hCal.2.2.1, hCal.2.2.2.1, hCal.2.2.2.2.1, hCal.2.2.2.2.2.1,
   hCal.2.2.2.2.2.2.1, hCal.2.2.2.2.2.2.2.1, hCal.2.2.2.2.2.2.2.2.1,
   fun hSt4 hErrQ hAfter => v2Obs_pass5ac_walk hCal hSt4 hErrQ hAfter⟩

end

#assert_std3 v2Obs_pass5ac_walk
#assert_std3 v2Obs_stage5Callees_of_pass5

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5
