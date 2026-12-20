/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Simultaneous `0`-Hypothesis Eight-Stack + 1-Slot (`GEnvModel`) Convergence Witness
(`SingleFile/UnivTcSnapPrepWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) **`0`-hypothesis**
(`isForall = false`, compile-time `#eval`-verified!) simultaneous witness instantiating
**`SfTcSnap8MergedBundle`**, `sfTcSnap_slots12_discharged`, and ALL EIGHT merged Wave-E6 `hTc`
stacks (`#67 + #69 + #71 + #72 + #73 + #75 + #77 + #78`) + `#79 GEnvInd` on `VEnv.empty`,
`envBoolId`, `lkenvKissat10`, `envChain`, AND real mapped `Mem 64`:

1. **`VEnv.empty` + Real Mapped `Mem 64` (`#67 + #69 + #71 + #72 + #75 + #77 + #78`):**
   Literal `SfTcSnap8MergedBundle` on `sfSnapCfgEmpty1` (`hooks = sfuWitHooks ≠ 0#64`, `Sort 0..8`),
   unconditional discharge of legacy Slots 1 & 2 (`sfTcSnap_slots12_discharged`), AND real mapped
   `Mem 64` `#77` `SfDeclLoopInvCastB7 SfGEnvModelExtraInv` with `SfMetaInd7ExtraInv` + `CastB8`.
2. **`envBoolId` / `lkenvBoolId` / `budBoolId` (`#67 + #69 + #71 + #72 + #75 + #78`, `0` hyps!):**
   Literal `∃ Mbool, SfTcSnap8MergedBundle` on `sfSnapCfgBoolId` (`Bool`, `Bool.rec.{u}`,
   `myId.{u}`), live `WFStd3CastB7` + `SfMetaIndWfMetaBundleB` + `CrMetaBaseWfB` +
   `StrengthenLcUninhWfB` + ALL `#72` contracts + `#67` `725`-fn Mode-V + `#75` `CtxWf` + `#78`
   `PolyInst` + live positive derivations.
3. **`lkenvKissat10` / `envKissat10` / `budKissat10` (`#71+#73+#77`, LIVE `ocKissat6 ≠ False`):**
   Literal `WFStd3CastB7` + `TrEnvCastB7` across ALL 10/10 `bs_kissat` declarations, Track B
   `.structEta` `SfTcSnapMeta5` from `CrMetaStructEtaWf` (`¬ NoMultiFieldStruct lkenvKissat10`,
   LIVE `hasEta`), live `kissat_unsat_ok` typing, and `Sort 0..8` consistency.
4. **Live Compiled `#67 + #71 + #75 + #77 + #78 + #79` Real Mapped `Mem 64` Certificates:**
   - `#67`: live `lk_tc_accel_dispatch` in `sfMasterTcCbMod`,
   - `#71`: live `lk_sf_ind_whnf` in `sfIndCbFullMod`,
   - `#75` (Slot 1 discharged): `34/34` targets in `lkSfFullMod`
     (`∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns`; `EnvSub` is discharged in Part (1) via
     `sfTcSnap_slots12_discharged`),
   - `#77` (`LoopCastB7` target): `SfStreamSoundCastB7Ext` + `SfBytesSoundCastB7Ext` on
     `sfStreamDefP0` and `bs_kissat`,
   - `#78` (Slot 2 discharged): polymorphic `instantiateLParamsPure` + refutation of legacy
     `SfStrictPolyInstBridge`,
   - `#79` (1-slot `GEnvModel` witness): `GEnvIndState H8 budChain8 envChain` + `QuotInitialized`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned envFreshAligned_empty)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert (vBoolDecl)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase (DeclOneCtorField)
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel (lkSfFullMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
  (DefEqsSortInvCastB trEnvCastB_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitEnvP sfuWitHooks sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
  (sfStrictModeVAccelSound_miss_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
  (sfStrict_modeV_accel_unfold_zero_hyp_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv (vBoolDecl_allInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
  (DefnConstImpliesDefEqB NoMultiFieldStruct trProj_false_of_noMultiFieldStruct)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore (StdLitPreludeOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
  (IndBudSyncedFor NatOpsEnvSoundCastB LkEnvRecWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
  (dDefault DEnvModel dEnvModel_empty dEnvModel_addDefn dEnvModel_addBool)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBool
  (boolIotaFalseDfB boolIotaTrueDfB boolRecTyB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicInfer
  (vBoolDecl_wfb_of_fresh vBoolDecl_respectsStdHooks)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
  (envBoolOnly envBoolId budBoolId lkenvBoolId lkBoolEntries lkMyIdEntry lkNmBool lkNmBoolFalse
   lkNmBoolTrue lkNmBoolRec lkNmMyId lkMyIdTy lkMyIdVal lkBoolRecTy lkNmU vNameMyId vMyIdTy
   vMyIdVal vMyIdDf nv_all_meta_boolId_sort8)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormBoolId
  (envBoolId_closed defEqsSynInvB_boolId)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Witness
  (wit_hStr2_empty_bounded8_zero_hyp wit_hStr2_boolId_bounded8_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWitness
  (wit_waveDCtxWf_boolId_bounded8_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaBase (CrMetaStructEtaWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaKissatStep
  (vNameKissatUnsatOkW vKissatUnsatOkTy)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitnessHelpers
  (envKissat10 budKissat10 lkenvKissat10 eSymK eB0K eB1K eWorkK)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaWitness
  (nv_structEta_bs_kissat_full10_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness (ocKissat6)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundCb (sfIndCbFullMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitness
  (nv_addIndCore_phase1_sound_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
  (SfStrictCtxWfAll47Discharged sfStrictCtxWf_all47_of_cicMetaWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfWitness
  (sfCtxWf_master_zero_hyp_witness)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase (witRt witEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness (bs_kissat)
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain (sfStreamDefP0)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base
  (TrEnvCastB7 SfDeclLoopInvCastB7 SfMetaInd7ExtraInv SfGEnvModelExtraInv SfMetaInd7GEnvExtraInv
   SfStreamSoundCastB7Ext SfBytesSoundCastB7Ext)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
  (witKissat0PrefixInv nv_loopCastB7_budNat7_myId_zero_hyp
   nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf (SfStrictPolyInstBridge)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictTop
  (SfStrictWhnfPolyDischarged SfStrictPolyInstPinBridge sfPolyInstCompiledEnv
   sfPolyInstMasterEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictWitness
  (sfPolyWitU sfPolyWitAppPoly sfPolyInst_concrete_poly_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase (GEnvIndState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndWitness
  (H8 budChain8 envChain wit_genvInd_chain_zero_hyp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaStructEtaProj
  (TcDeltaCastMetaWf TrProjCastBCohWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepTop
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcSnapPrepWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete Mode-V Configurations for `VEnv.empty` & `envBoolId` -/

/-- Concrete Mode-V (`hooks = sfuWitHooks ≠ 0#64`) configuration on `VEnv.empty`
at `v := fun _ => 1` (`Sort 0..8`, `oc = False`). -/
@[expose] def sfSnapCfgEmpty1 :
    SfUnifiedTcCfg InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      ({ constants := [] } : LkEnv) (fun _ => 1) (fun _ => True) where
  base :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
      rtNe := by decide, tc8Ne := by decide }
  R_env := fun _ => 0
  envPNe := by decide

/-- Concrete Mode-V (`hooks = sfuWitHooks ≠ 0#64`) configuration on `envBoolId` / `lkenvBoolId` /
`budBoolId` at `v := fun _ => 1` (`Sort 0..8`, `oc = False`). -/
@[expose] def sfSnapCfgBoolId :
    SfUnifiedTcCfg InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False)
      lkenvBoolId (fun _ => 1) (fun _ => True) where
  base :=
    { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
      envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
      rtNe := by decide, tc8Ne := by decide }
  R_env := fun _ => 0
  envPNe := by decide

end

/-! ## 2. Shared Private Helpers for `VEnv.empty`, `envBoolId`, & `lkenvKissat10` -/

private theorem vBoolDecl_hoc_false :
    (fun I np ni nf nrecs curIdx =>
      False ∨ ModelCastBase.DeclOneCtorField (.induct vBoolDecl) I np ni nf nrecs curIdx) =
    (fun _ _ _ _ _ _ => False) := by
  funext I np ni nf nrecs curIdx
  simp only [false_or, eq_iff_iff, iff_false]
  rintro ⟨it, c, hts, hct, _⟩
  dsimp [vBoolDecl] at hts; injection hts with hiteq; subst hiteq; cases hct

private theorem vMyIdTy_wf : vMyIdTy.WF 1 0 := by
  simp [vMyIdTy, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF]

private theorem vMyIdVal_wf : vMyIdVal.WF 1 0 := by
  simp [vMyIdVal, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN, VLevel.WF]

private theorem sfSnap_unifiedMeta_empty1 :
    SfUnifiedCicMeta InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
      ({ constants := [] } : LkEnv) := by
  have hB := wit_hStr2_empty_bounded8_zero_hyp.2.2.1
  have hNoConst : ∀ {U v Γ c ls T},
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U v Γ (.const c ls) T → False := fun h => by
    obtain ⟨_, hvc, _⟩ := isDefEqCastB_const_inv hB.hConst h
    simp [Spec.VEnv.empty] at hvc
  have hNoAppNatSucc : ∀ {U v Γ a A},
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U v Γ (.app vNatSucc a) A → False := fun h => by
    obtain ⟨_, _, hfT, _⟩ :=
      isDefEqCastB_app_inv hB.htrEnv.wf_cast.closed hB.hApp (fun hc => False.elim hc) h
    exact hNoConst hfT
  have hNoLitNat : ∀ {U v Γ n A},
      HasTypeCastB InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        U v Γ (trNatLit n) A → False := fun {U v Γ n A} h => by
    cases n with
    | zero => exact hNoConst h
    | succ _ => exact hNoAppNatSucc h
  exact
    { castMeta := sfMetaIndWfMetaBundleB_to_castMeta hB, trEnv := hB.hTrEnv',
      defEqs_const_inv := hB.hConst
      safe_defns := hB.hSafe, nat_const_of_lit := fun h => False.elim (hNoLitNat h)
      nat_const_of_succ := fun h => False.elim (hNoAppNatSucc h)
      nat_lit_ty := fun h => absurd rfl h, str_lit_ty := fun h => absurd rfl h
      nat_type := fun h => absurd rfl h, str_type := fun h => absurd rfl h
      nat_succ_ty := fun h => absurd rfl h, nat_succ_arg_ty := fun h => False.elim (hNoAppNatSucc h)
      bool_true_no_us := fun h => False.elim (hNoConst h)
      delta_defn_castB := fun h => by simp [LkEnv.find?] at h }

private theorem sfSnap_boolId_constEq (c : VName) :
    envBoolId.constants c =
      if c = vNameMyId then some ⟨1, vMyIdTy⟩
      else if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else none := rfl

private theorem sfSnap_boolId_step_helpers {InBound : Nat → Prop}
    (hIB6 : ∀ u, u ≤ 6 → InBound (u + 1)) (hIB0 : ∀ u, u ≤ 6 → InBound u) :
    let bud1 := addInductBudget (InBound := InBound) VBudget.empty vBoolDecl (fun _ => True)
    envBoolOnly.constants vNameMyId = none ∧
    RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) ∧
    (∀ c us, c ≠ vNameMyId → budBoolId.okConst c us → bud1.okConst c us) ∧
    (∀ df us, df ≠ vMyIdDf → budBoolId.okDefEq df us → bud1.okDefEq df us) ∧
    (∀ us, us.length = 1 → (budBoolId.okConst vNameMyId us ∨ budBoolId.okDefEq vMyIdDf us) →
      HasTypeB InBound bud1 envBoolOnly 1 (fun i => us.getD i 0) [] vMyIdVal vMyIdTy) := by
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneIB : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneIF : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneIT : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hfreshId : envBoolOnly.constants vNameMyId = none := by
    have hEq : ∀ c, envBoolOnly.constants c =
        if c = vNameBool.mkRec then some ⟨1, boolRecTyB⟩
        else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
        else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
        else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
        else none := fun _ => rfl
    rw [hEq]; simp [hneIR, hneIT, hneIF, hneIB]
  have hRespId : RespectsStdHooks (.defn vNameMyId 1 vMyIdTy vMyIdVal) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro hm; simp only [declDeclaredNames, List.mem_singleton] at hm)
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
    · exact absurd hm.symm (VName.mkStr1_ne_mkStr2 "myId" "Quot" "mk")
    · exact absurd hm.symm (VName.mkStr1_ne_of_ne (by decide))
  refine ⟨hfreshId, hRespId, ?_, ?_, ?_⟩
  · intro c us hne h
    rcases h with rfl | rfl | rfl | ⟨rfl, hu⟩ | ⟨hEq, _⟩
    · simp [addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [addInductBudget, VInductDecl.indNames, vBoolDecl]
    · simp [addInductBudget, VInductDecl.indNames, vBoolDecl]
    · dsimp only [addInductBudget, VInductDecl.indNames, vBoolDecl]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
        hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec]
      exact ⟨trivial, hIB0 _ hu⟩
    · exact absurd hEq hne
  · intro df us hne h
    rcases h with ⟨hmem, hu⟩ | ⟨hEq, _⟩
    · dsimp only [addInductBudget]; rw [ite_eq_left (Or.inl hmem)]
      exact ⟨trivial, by simpa [elimUnivOfRec, vBoolDecl, List.getD] using hIB0 _ hu⟩
    · exact absurd hEq hne
  · intro us hlen hor
    cases us with
    | nil => cases hlen
    | cons u rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hr
      have hu : u ≤ 6 := by
        rcases hor with hC | hD
        · rcases hC with h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
          · exact absurd h hneIB
          · exact absurd h hneIF
          · exact absurd h hneIT
          · exact absurd h hneIR
          · simpa using hu
        · rcases hD with ⟨hmem, _⟩ | ⟨_, hu⟩
          · simp only [show vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl,
              List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h <;> (have := congrArg VDefEq.lhs h; cases this)
          · simpa using hu
      let bud1 := addInductBudget (InBound := InBound) VBudget.empty vBoolDecl (fun _ => True)
      have hS : HasTypeB InBound bud1 envBoolOnly 1 (fun i => [u].getD i 0) []
          (.sort (.param 0)) (.sort (.succ (.param 0))) :=
        .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
          (by simpa [VLevel.eval] using hIB6 u hu)
      have hB0 : HasTypeB InBound bud1 envBoolOnly 1 (fun i => [u].getD i 0)
          [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
        have h1 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud1) (env := envBoolOnly)
            (U := 1) (v := fun i => [u].getD i 0) h1
      have hB00 : HasTypeB InBound bud1 envBoolOnly 1 (fun i => [u].getD i 0)
          [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := by
        have h1 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
        simpa [HasTypeB, VExpr.liftN] using
          IsDefEqB.bvar (InBound := InBound) (bud := bud1) (env := envBoolOnly)
            (U := 1) (v := fun i => [u].getD i 0) h1
      exact .lamDF (by simpa [VLevel.eval] using hIB6 u hu) hS
        (.lamDF (by simpa [VLevel.eval] using hIB0 u hu) hB0 hB00)

private theorem sfSnap_isDefEqB_mono_inBound {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) : IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq (hIB _ hB)
  | constDF hc h1 h2 w1 w2 heq hok => exact .constDF hc h1 h2 w1 w2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hB _ _ ih1 ih2 => exact .lamDF (hIB _ hB) ih1 ih2
  | forallEDF hB1 hB2 _ _ ih1 ih2 => exact .forallEDF (hIB _ hB1) (hIB _ hB2) ih1 ih2
  | defeq hB _ _ ih1 ih2 => exact .defeq (hIB _ hB) ih1 ih2
  | beta hB _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hB) ih1 ih2 ih3
  | eta hB _ _ ih1 ih2 => exact .eta (hIB _ hB) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hw hok => exact .extra hd hl hw hok

private theorem sfSnap_boolId_wf7_and_aligned :
    SfTcSnapHeadroom7Ind5 budBoolId budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId := by
  let oc := fun (_ : VName) (_ _ _ _ _ : Nat) => False
  let bud1 := addInductBudget (InBound := InBound7) VBudget.empty vBoolDecl (fun _ => True)
  have hwfb7 : InductWFB InBound7 VBudget.empty Spec.VEnv.empty vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh (by show 1 ≤ 7; omega) rfl rfl rfl rfl
  have hwf1 : WFStd3CastB7 bud1 bud1 envBoolOnly (fun _ _ _ _ _ _ => False) :=
    vBoolDecl_hoc_false ▸ WFStd3CastB7.decl (WFStd3CastB7.empty rfl (fun _ _ h => h))
      (AddDeclCastB7.induct hwfb7 vBoolDecl_respectsStdHooks)
  obtain ⟨hfreshId, hRespId, hC1, hD1, hIdVal7⟩ :=
    sfSnap_boolId_step_helpers (InBound := InBound7) (fun u hu => by simp [InBound7]; omega)
      (fun u hu => by simp [InBound7]; omega)
  have hAddId7 : AddDeclCastB7 bud1 bud1 envBoolOnly oc (.defn vNameMyId 1 vMyIdTy vMyIdVal)
      budBoolId budBoolId envBoolId :=
    .defn hfreshId hRespId vMyIdTy_wf vMyIdVal_wf rfl rfl rfl (fun _ _ h => h) hC1 hD1 hD1
      (fun us hlen hor => isDefEqB_to_castB (sfSnap_isDefEqB_mono_inBound
        (fun _ hk => inBound7_to_inBound8 hk) (hIdVal7 us hlen hor)))
      (fun us hlen hok => hIdVal7 us hlen (Or.inr hok))
  have hocId : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.defn vNameMyId 1 vMyIdTy vMyIdVal) I np ni nf nrecs curIdx) =
      oc := by funext _ _ _ _ _ _; simp [DeclOneCtorField, oc]
  have hwf7 : WFStd3CastB7 budBoolId budBoolId envBoolId oc :=
    hocId ▸ WFStd3CastB7.decl hwf1 hAddId7
  have hAlign : EnvFreshAligned lkenvBoolId envBoolId := by
    intro nm hnone
    have hNe : ∀ k ci, (k, ci) ∈ lkenvBoolId.constants → lkNameToVName nm ≠ lkNameToVName k := by
      intro k ci hmem hEq
      have hEqLk : nm = k := lkNameToVName_inj hEq
      subst hEqLk
      have hF := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hnone) (nm, ci) hmem
      simp at hF
    have h1 := hNe lkNmMyId lkMyIdEntry.2 (by simp [lkenvBoolId, lkMyIdEntry])
    have h2 := hNe lkNmBool (lkBoolEntries[0]'(by decide)).2
      (by simp [lkenvBoolId, lkBoolEntries])
    have h3 := hNe lkNmBoolFalse (lkBoolEntries[1]'(by decide)).2
      (by simp [lkenvBoolId, lkBoolEntries])
    have h4 := hNe lkNmBoolTrue (lkBoolEntries[2]'(by decide)).2
      (by simp [lkenvBoolId, lkBoolEntries])
    have h5 := hNe lkNmBoolRec (lkBoolEntries[3]'(by decide)).2
      (by simp [lkenvBoolId, lkBoolEntries])
    rw [sfSnap_boolId_constEq]
    simp [show lkNameToVName lkNmMyId = vNameMyId from rfl,
          show lkNameToVName lkNmBool = vNameBool from rfl,
          show lkNameToVName lkNmBoolFalse = vNameBoolFalse from rfl,
          show lkNameToVName lkNmBoolTrue = vNameBoolTrue from rfl,
          show lkNameToVName lkNmBoolRec = vNameBool.mkRec from rfl] at h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]
  exact ⟨hwf7, nv_all_meta_boolId_sort8.2.1, hAlign,
    ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩⟩

private def sfSnap_stripLams : VExpr → VExpr
  | .lam _ b => sfSnap_stripLams b
  | e => e

private theorem sfSnap_stripLams_lams (tele : List VExpr) (body : VExpr) :
    sfSnap_stripLams (VExpr.lams tele body) = sfSnap_stripLams body := by
  induction tele with
  | nil => rfl
  | cons _ rs ih => simpa [VExpr.lams, sfSnap_stripLams] using ih

private theorem sfSnap_stripLams_apps_snoc (f : VExpr) (xs : List VExpr) (last : VExpr) :
    sfSnap_stripLams (VExpr.apps f (xs ++ [last])) = .app (VExpr.apps f xs) last := by
  rw [VExpr.apps_append]; rfl

private theorem sfSnap_boolId_noKEta
    (hDfCases : ∀ df, envBoolId.defeqs df → df ∈ vBoolDecl.allDefEqs ∨ df = vMyIdDf) :
    (∀ {df}, envBoolId.defeqs df →
      ∀ {decl : VInductDecl}, decl.kDefEq? = some df → False) ∧
    (∀ {df}, envBoolId.defeqs df →
      ∀ {decl : VInductDecl}, decl.structEtaDefEq? = some df → False) := by
  have hCases3 : ∀ {df}, envBoolId.defeqs df →
      df = boolIotaFalseDfB ∨ df = boolIotaTrueDfB ∨ df = vMyIdDf := fun hdf => by
    rcases hDfCases _ hdf with hm | h
    · rw [show vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  refine ⟨fun {df} hdf {decl} hk => ?_, fun {df} hdf {decl} heta => ?_⟩
  · unfold VInductDecl.kDefEq? at hk
    cases hK : decl.isK with
    | false => simp [hK] at hk
    | true =>
      simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
      cases hts : decl.types with
      | nil => simp [hts] at hk
      | cons it rs =>
        cases rs with
        | cons _ _ => simp [hts] at hk
        | nil =>
          rw [hts] at hk; dsimp only at hk
          cases hcs : it.ctors with
          | nil => simp [hcs] at hk
          | cons c rc =>
            cases rc with
            | cons _ _ => simp [hcs] at hk
            | nil =>
              rw [hcs] at hk; dsimp only at hk
              injection hk with hEq; subst hEq
              obtain ⟨fK, hStrip⟩ : ∃ fK, sfSnap_stripLams (VExpr.lams
                  (decl.params.map decl.shiftRec ++ [decl.motiveBase it, decl.minorBase 0 c,
                    VExpr.apps (.const it.name decl.indLvlsInRec)
                      (VExpr.bvars decl.numParams 2 ++
                        c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0))])
                  (VExpr.apps (.const it.name.mkRec (VLevel.params decl.recUvars))
                    (VExpr.bvars decl.numParams 3 ++ [.bvar 2, .bvar 1] ++
                      (c.indices.map (fun idx => (decl.shiftRec idx).liftN 2 0)).map
                        (fun idx => idx.liftN 1 0) ++ [.bvar 0]))) =
                  .app fK (.bvar 0) :=
                ⟨_, by rw [sfSnap_stripLams_lams, sfSnap_stripLams_apps_snoc]⟩
              rcases hCases3 hdf with h | h | h
              · have h1 := congrArg (fun d => sfSnap_stripLams d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : sfSnap_stripLams boolIotaFalseDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolFalse []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => sfSnap_stripLams d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : sfSnap_stripLams boolIotaTrueDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolTrue []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => sfSnap_stripLams d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : sfSnap_stripLams vMyIdDf.lhs = .const vNameMyId [.param 0] := rfl
                rw [h2] at h1; cases h1
  · unfold VInductDecl.structEtaDefEq? at heta
    split at heta
    · cases heta
    · cases hts : decl.types with
      | nil => simp [hts] at heta
      | cons it rs =>
        cases rs with
        | cons _ _ => simp [hts] at heta
        | nil =>
          rw [hts] at heta; dsimp only at heta
          cases hcs : it.ctors with
          | nil => simp [hcs] at heta
          | cons c rc =>
            cases rc with
            | cons _ _ => simp [hcs] at heta
            | nil =>
              rw [hcs] at heta; dsimp only at heta
              injection heta with hEq; subst hEq
              have hStrip : sfSnap_stripLams (VExpr.lams
                  (decl.params ++ [VExpr.apps (.const it.name decl.indLvls)
                    (VExpr.bvars decl.numParams 0)]) (.bvar 0)) = .bvar 0 := by
                rw [sfSnap_stripLams_lams]; rfl
              rcases hCases3 hdf with h | h | h
              · have h1 := congrArg (fun d => sfSnap_stripLams d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : sfSnap_stripLams boolIotaFalseDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolFalse []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => sfSnap_stripLams d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : sfSnap_stripLams boolIotaTrueDfB.lhs =
                    .app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2))
                      (.bvar 1)) (.bvar 0)) (.const vNameBoolTrue []) := rfl
                rw [h2] at h1; cases h1
              · have h1 := congrArg (fun d => sfSnap_stripLams d.lhs) h
                dsimp only at h1; rw [hStrip] at h1
                have h2 : sfSnap_stripLams vMyIdDf.lhs = .const vNameMyId [.param 0] := rfl
                rw [h2] at h1; cases h1

private theorem sfSnap_boolId_bundleB_exists :
    ∃ Md : VName → List Nat → boundedHierarchy8.Val,
      SfMetaIndWfMetaBundleB InBound8 budBoolId budBoolId envBoolId lkenvBoolId (fun _ => 1)
        boundedHierarchy8 Md := by
  have hwfb8 : InductWFB InBound8 VBudget.empty Spec.VEnv.empty vBoolDecl (fun _ => True) :=
    vBoolDecl_wfb_of_fresh (by simp [InBound8]) rfl rfl rfl rfl
  let bud8 := addInductBudget (InBound := InBound8) VBudget.empty vBoolDecl (fun _ => True)
  have hwf8_1 : WFStd3CastB InBound8 bud8 bud8 envBoolOnly (fun _ _ _ _ _ _ => False) :=
    vBoolDecl_hoc_false ▸ WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h))
      (AddDeclCastB.induct hwfb8 vBoolDecl_respectsStdHooks)
  obtain ⟨hfreshId, _, hC8, hD8, hIdVal8⟩ :=
    sfSnap_boolId_step_helpers (InBound := InBound8) (fun u hu => by simp [InBound8]; omega)
      (fun u hu => by simp [InBound8]; omega)
  obtain ⟨M1, hM1, _, _, _, _⟩ := dEnvModel_addBool boundedHierarchy8
    envUsesOnlyDeclared_empty (dEnvModel_empty boundedHierarchy8 VBudget.empty) rfl rfl rfl rfl
    (okInd := fun _ => True)
  have hMd := dEnvModel_addDefn boundedHierarchy8 hwf8_1.closed
    (envUsesOnlyDeclared_addInduct envUsesOnlyDeclared_empty hwfb8.wf) hM1 hfreshId rfl rfl
    hC8 hD8 (fun us hlen hor => isDefEqB_to_castB (hIdVal8 us hlen hor))
  obtain ⟨hCrB, hUninhB, _, _⟩ := wit_hStr2_boolId_bounded8_zero_hyp
  obtain ⟨_, hBetaWf, _, hDelta0, _⟩ := wit_waveDCtxWf_boolId_bounded8_zero_hyp
  have hIB := inBoundWf_le8
  have htrEnv := nv_all_meta_boolId_sort8.2.1
  have hTrEnv' := nv_all_meta_boolId_sort8.2.2.1
  have hUnified := nv_all_meta_boolId_sort8.2.2.2.1
  have hcl := envBoolId_closed
  have hIotaEq : vBoolDecl.iotaDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] := rfl
  have hneIdR : vNameMyId ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "myId" "Bool" "rec"
  have hneR_B : vNameBool.mkRec ≠ vNameBool := (VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec").symm
  have hneR_F : vNameBool.mkRec ≠ vNameBoolFalse := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneR_T : vNameBool.mkRec ≠ vNameBoolTrue := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
  have hneId_B : vNameMyId ≠ vNameBool := VName.mkStr1_ne_of_ne (by decide)
  have hneId_F : vNameMyId ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "myId" "Bool" "false"
  have hneId_T : vNameMyId ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "myId" "Bool" "true"
  have hneIotaF_Id : boolIotaFalseDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hneIotaT_Id : boolIotaTrueDfB ≠ vMyIdDf := fun h => by
    have := congrArg VDefEq.lhs h; cases this
  have hBRec : ∀ k, budBoolId.okConst vNameBool.mkRec [k] → InBound8 (k + 1) := fun k h => by
    simp only [budBoolId, hneR_B, hneR_F, hneR_T, hneIdR.symm, false_or, false_and, or_false,
      true_and, List.getD_cons_zero] at h
    simp [InBound8]; omega
  have hBIdC : ∀ k, budBoolId.okConst vNameMyId [k] → InBound8 (k + 1) := fun k h => by
    simp only [budBoolId, hneId_B, hneId_F, hneId_T, hneIdR, false_or, false_and, true_and,
      List.getD_cons_zero] at h
    simp [InBound8]; omega
  have hBIdD : ∀ k, budBoolId.okDefEq vMyIdDf [k] → InBound8 (k + 1) := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false,
      hneIotaF_Id.symm, hneIotaT_Id.symm, false_and, false_or, true_and,
      List.getD_cons_zero] at h
    simp [InBound8]; omega
  have hBIotaF : ∀ k, budBoolId.okDefEq boolIotaFalseDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaF_Id,
      true_or, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hBIotaT : ∀ k, budBoolId.okDefEq boolIotaTrueDfB [k] →
      InBound8 (k + 1) ∧ budBoolId.okConst vNameBool.mkRec [k] := fun k h => by
    simp only [budBoolId, hIotaEq, List.mem_cons, List.not_mem_nil, or_false, hneIotaT_Id,
      or_true, true_and, false_and, or_false, List.getD_cons_zero] at h ⊢
    exact ⟨by simp [InBound8]; omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  have hSyn := defEqsSynInvB_boolId boundedHierarchy8 (by omega)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    hBRec hBIdC hBIdD hBIotaF hBIotaT
  have hPi : DefEqsPiInvCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ => ⟨fun A B h => False.elim ((hSyn.no_forallE df hdf).1 A B h),
      fun A B h => False.elim ((hSyn.no_forallE df hdf).2 A B h)⟩
  have hApp : DefEqsAppInvCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) :=
    fun df _ hdf _ _ => ⟨fun f a h => False.elim ((hSyn.no_app df hdf).1 f a h),
      fun f a h => False.elim ((hSyn.no_app df hdf).2 f a h)⟩
  have hSort : DefEqsSortInvCastB InBound8 budBoolId envBoolId :=
    fun df _ hdf _ _ => ⟨fun l h => False.elim ((hSyn.no_sort df hdf).1 l h),
      fun l h => False.elim ((hSyn.no_sort df hdf).2 l h)⟩
  have hCB : envBoolId.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ := by
    rw [sfSnap_boolId_constEq]
    simp [hneId_B.symm, hneR_B.symm,
      show vNameBool ≠ vNameBoolTrue from VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true",
      show vNameBool ≠ vNameBoolFalse from VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"]
  have hCF : envBoolId.constants vNameBoolFalse = some ⟨0, .const vNameBool []⟩ := by
    rw [sfSnap_boolId_constEq]
    simp [hneId_F.symm, hneR_F.symm,
      show vNameBoolFalse ≠ vNameBoolTrue from VName.mkStr2_ne_of_snd_ne (by decide)]
  have hCT : envBoolId.constants vNameBoolTrue = some ⟨0, .const vNameBool []⟩ := by
    rw [sfSnap_boolId_constEq]; simp [hneId_T.symm, hneR_T.symm]
  have hCR : envBoolId.constants vNameBool.mkRec =
      some ⟨1, vBoolDecl.recTypeExpr 0 (vBoolDecl.types[0]'(by decide))⟩ := by
    rw [sfSnap_boolId_constEq]; simp [hneIdR.symm]; rfl
  have hBoolAllInv := vBoolDecl_allInv (InBound := InBound8) (bud := budBoolId)
    (env := envBoolId) (oc := fun _ _ _ _ _ _ => False) hIB hCB hCF hCT hCR
    (fun df uE hmem hok => by
      rw [show vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have h1 := hBIotaF uE hok
        exact ⟨h1.1, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), h1.2⟩
      · have h1 := hBIotaT uE hok
        exact ⟨h1.1, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), h1.2⟩)
  have hDfCases : ∀ df, envBoolId.defeqs df → df ∈ vBoolDecl.allDefEqs ∨ df = vMyIdDf := by
    intro df hd
    rcases hd with hd1 | rfl
    · rcases hd1 with h0 | hmem
      · exact False.elim h0
      · exact Or.inl hmem
    · exact Or.inr rfl
  have hLam : DefEqsLamInvCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) := by
    intro df us hdf hl hok
    rcases hDfCases df hdf with hmem | rfl
    · exact (hBoolAllInv.1 df us hmem hl hok).2.2.2.2
    · match us, hl with
      | [uE], _ =>
        have hBuE1 := hBIdD uE hok
        have hBuE : InBound8 uE := hIB.2.2 (Nat.le_succ uE) hBuE1
        refine ⟨(fun A b heq => by cases heq), (fun A b heq => ?_)⟩
        injection heq with hA hb; subst hA; subst hb
        have hS : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) 1
            (fun i => [uE].getD i 0) [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
          .sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
            (by simpa [VLevel.eval] using hBuE1)
        have hB0 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) 1
            (fun i => [uE].getD i 0) [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
          have h1 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
          simpa [HasTypeCastB, VExpr.liftN] using
            IsDefEqCastB.bvar (InBound := InBound8) (bud := budBoolId) (env := envBoolId)
              (oneCtor := fun _ _ _ _ _ _ => False) (U := 1) (v := fun i => [uE].getD i 0) h1
        have hB00 : HasTypeCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) 1
            (fun i => [uE].getD i 0) [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := by
          have h1 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
          simpa [HasTypeCastB, VExpr.liftN] using
            IsDefEqCastB.bvar (InBound := InBound8) (bud := budBoolId) (env := envBoolId)
              (oneCtor := fun _ _ _ _ _ _ => False) (U := 1) (v := fun i => [uE].getD i 0) h1
        exact ⟨.succ (.param 0), .forallE (.bvar 0) (.bvar 1),
          by simpa [VLevel.eval] using hBuE1, hS,
          .lamDF (by simpa [VLevel.eval] using hBuE) hB0 hB00⟩
  have hLam13 : DefEqsLamInv13 envBoolId := by
    intro df hdf
    rcases hDfCases df hdf with hmem | rfl
    · exact hBoolAllInv.2 df hmem
    · refine ⟨(fun A b heq => by cases heq), (fun A b heq => ?_)⟩
      injection heq with hA hb; subst hA; subst hb
      have hB0 : envBoolId.HasType 1 [.sort (.param 0)] (.bvar 0) (.sort (.param 0)) := by
        have h1 : VLookup [.sort (.param 0)] 0 ((VExpr.sort (.param 0)).liftN 1 0) := .zero
        simpa [Spec.VEnv.HasType, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (U := 1) h1
      have hB00 : envBoolId.HasType 1 [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 1) := by
        have h1 : VLookup [.bvar 0, .sort (.param 0)] 0 ((VExpr.bvar 0).liftN 1 0) := .zero
        simpa [Spec.VEnv.HasType, VExpr.liftN] using Spec.VEnv.IsDefEq.bvar (U := 1) h1
      exact ⟨.forallE (.bvar 0) (.bvar 1), .lamDF hB0 hB00⟩
  have hDefnBud : DefnConstImpliesDefEqB budBoolId envBoolId := by
    intro nm uv val ty us hdf hok
    rcases hDfCases _ hdf with hmem | hEq
    · rw [show vBoolDecl.allDefEqs = [boolIotaFalseDfB, boolIotaTrueDfB] from rfl] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> cases h
    · injection hEq with huv hlhs hrhs hty
      injection hlhs with hnm _
      subst huv; subst hnm; subst hrhs; subst hty
      rcases hok with h | h | h | ⟨h, _⟩ | ⟨_, hu⟩
      · exact absurd h hneId_B
      · exact absurd h hneId_F
      · exact absurd h hneId_T
      · exact absurd h hneIdR
      · exact Or.inr ⟨rfl, hu⟩
  have hFindCases : ∀ {nm ci}, lkenvBoolId.find? nm = some ci →
      (nm = lkNmMyId ∧ ci = .defnInfo
        { toConstantVal := ⟨lkNmMyId, [lkNmU], lkMyIdTy⟩
          value := lkMyIdVal, hints := .abbrevHint, safety := .safeDef, all := [lkNmMyId] }) ∨
      (nm = lkNmBool ∧ ci = .inductInfo
        { toConstantVal := ⟨lkNmBool, [], .sort (.succ .zero)⟩
          numParams := 0, numIndices := 0, all := [lkNmBool]
          ctors := [lkNmBoolFalse, lkNmBoolTrue], numNested := 0, isRec := false
          isUnsafe := false, isReflexive := false, hasProjections := false, hasEta := false }) ∨
      (nm = lkNmBoolFalse ∧ ci = .ctorInfo
        { toConstantVal := ⟨lkNmBoolFalse, [], .const lkNmBool []⟩
          induct := lkNmBool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }) ∨
      (nm = lkNmBoolTrue ∧ ci = .ctorInfo
        { toConstantVal := ⟨lkNmBoolTrue, [], .const lkNmBool []⟩
          induct := lkNmBool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }) ∨
      (nm = lkNmBoolRec ∧ ci = .recInfo
        { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
          all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
          rules := [], k := false, isUnsafe := false }) := by
    intro nm ci hf
    unfold lkenvBoolId lkMyIdEntry lkBoolEntries LkEnv.find? at hf
    simp only [List.find?_cons, List.find?_nil] at hf
    split at hf
    · rename_i h; rw [beq_iff_eq] at h; subst h; simp at hf; exact Or.inl ⟨rfl, hf.symm⟩
    split at hf
    · rename_i h; rw [beq_iff_eq] at h; subst h; simp at hf; exact Or.inr (Or.inl ⟨rfl, hf.symm⟩)
    split at hf
    · rename_i h; rw [beq_iff_eq] at h; subst h; simp at hf
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hf.symm⟩))
    split at hf
    · rename_i h; rw [beq_iff_eq] at h; subst h; simp at hf
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hf.symm⟩)))
    split at hf
    · rename_i h; rw [beq_iff_eq] at h; subst h; simp at hf
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hf.symm⟩)))
    cases hf
  have hnm : NoMultiFieldStruct lkenvBoolId := fun _ _ _ _ hf hct => by
    rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    cases hct
  have hnoEta : ∀ nm iv, lkenvBoolId.find? nm = some (.inductInfo iv) → iv.hasEta = false := by
    intro nm iv hf
    rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    rfl
  have hNZI : NoZeroIndexOneCtor lkenvBoolId := fun _ _ _ hf hct => by
    rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    cases hct
  have hNoStr1 : ∀ s : String, s ≠ "myId" → s ≠ "Bool" →
      envBoolId.constants (VName.mkStr1 s) = none := fun s h1 h2 => by
    rw [sfSnap_boolId_constEq]
    simp [show VName.mkStr1 s ≠ vNameMyId from VName.mkStr1_ne_of_ne h1,
      show VName.mkStr1 s ≠ vNameBool from VName.mkStr1_ne_of_ne h2,
      show VName.mkStr1 s ≠ vNameBool.mkRec from VName.mkStr1_ne_mkStr2 s "Bool" "rec",
      show VName.mkStr1 s ≠ vNameBoolTrue from VName.mkStr1_ne_mkStr2 s "Bool" "true",
      show VName.mkStr1 s ≠ vNameBoolFalse from VName.mkStr1_ne_mkStr2 s "Bool" "false"]
  have hNoNat2 : ∀ s : String, envBoolId.constants (VName.mkStr2 "Nat" s) = none := fun s => by
    rw [sfSnap_boolId_constEq]
    simp [show VName.mkStr2 "Nat" s ≠ vNameMyId from
        (VName.mkStr1_ne_mkStr2 "myId" "Nat" s).symm,
      show VName.mkStr2 "Nat" s ≠ vNameBool from
        (VName.mkStr1_ne_mkStr2 "Bool" "Nat" s).symm,
      show VName.mkStr2 "Nat" s ≠ vNameBool.mkRec from
        VName.mkStr2_ne_of_fst_ne (by decide : "Nat" ≠ "Bool"),
      show VName.mkStr2 "Nat" s ≠ vNameBoolTrue from
        VName.mkStr2_ne_of_fst_ne (by decide : "Nat" ≠ "Bool"),
      show VName.mkStr2 "Nat" s ≠ vNameBoolFalse from
        VName.mkStr2_ne_of_fst_ne (by decide : "Nat" ≠ "Bool")]
  have hLit : StdLitPreludeOk budBoolId envBoolId :=
    ⟨fun h => False.elim (h.elim
        (fun h1 => h1 (by
          rw [show vNameNat = VName.mkStr1 "Nat" from rfl]
          exact hNoStr1 "Nat" (by decide) (by decide)))
        (fun h2 => h2.elim
          (fun h3 => h3 (by
            rw [show vNameNatZero = VName.mkStr2 "Nat" "zero" from rfl]
            exact hNoNat2 "zero"))
          (fun h4 => h4 (by
            rw [show vNameNatSucc = VName.mkStr2 "Nat" "succ" from rfl]
            exact hNoNat2 "succ")))),
     fun h => False.elim (h (by
       rw [show vNameString = VName.mkStr1 "String" from rfl]
       exact hNoStr1 "String" (by decide) (by decide))),
     fun ci hc => by rw [hCT] at hc; injection hc with h; subst h; rfl⟩
  have hNatOpNone : ∀ {fnm : LkName},
      ((∃ op, LkNatBinOpMatch op fnm) ∨ fnm = lkStrName2 "Nat" "pow" ∨
        fnm = lkStrName2 "Nat" "shiftLeft" ∨ ∃ op, LkNatPredMatch op fnm) →
      envBoolId.constants (lkNameToVName fnm) = none := fun h => by
    rcases h with ⟨op, hop⟩ | rfl | rfl | ⟨op, hop⟩
    · rcases hop with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simpa [lkNameToVName_lkStrName2] using hNoNat2 _
    · simpa [lkNameToVName_lkStrName2] using hNoNat2 "pow"
    · simpa [lkNameToVName_lkStrName2] using hNoNat2 "shiftLeft"
    · rcases hop with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simpa [lkNameToVName_lkStrName2] using hNoNat2 _
  have hNatOps : NatOpsEnvSoundCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) :=
    { nat_binop_closed0 := fun _ _ h hne _ => by
        rcases h with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact absurd (hNatOpNone (Or.inl ⟨_, h1⟩)) hne
        · exact absurd (hNatOpNone (Or.inr (Or.inl rfl))) hne
        · exact absurd (hNatOpNone (Or.inr (Or.inr (Or.inl rfl)))) hne
      nat_pred_closed0 := fun _ _ h hne _ =>
        absurd (hNatOpNone (Or.inr (Or.inr (Or.inr ⟨_, h⟩)))) hne }
  have hRecWf : LkEnvRecWf InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) lkenvBoolId := by
    have hSync : IndBudSyncedFor InBound8 budBoolId envBoolId vBoolDecl := by
      have hB1 : InBound8 1 := by simp [InBound8]
      refine ⟨fun it hit c hc us _ => ?_, fun it hit df hdf => ?_,
        fun it hit df hdf us hok => ?_, fun it hit us hok => ?_, fun it hit us _ _ => ?_⟩
      · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        have hNil : vBoolDecl.structEtaDefEq?.toList ++ vBoolDecl.projRedDefEqs ++
            vBoolDecl.unitEqDefEq?.toList = [] := rfl
        rw [hNil] at hdf; cases hdf
      · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        have hkNone : vBoolDecl.kDefEq? = none := rfl
        rw [hkNone] at hdf; simp only [Option.toList_none, List.append_nil] at hdf
        simp only [budBoolId, hneR_B, hneR_F, hneR_T, hneIdR.symm, false_or, false_and, or_false,
          true_and] at hok ⊢
        exact Or.inl ⟨hdf, hok⟩
      · simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [budBoolId, hneR_B, hneR_F, hneR_T, hneIdR.symm, false_or, false_and, or_false,
          true_and] at hok
        refine ⟨?_, Or.inl rfl⟩
        cases us with
        | nil => simp [InBound8, elimUnivOfRec, vBoolDecl]
        | cons u _ =>
          simp only [InBound8, elimUnivOfRec, vBoolDecl, ↓reduceIte, List.getD_cons_zero] at hok ⊢
          omega
      · exact ⟨VBudget.empty, Spec.VEnv.empty, fun _ => True,
          ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩,
          fun _ _ hne _ => False.elim (hne rfl), fun _ _ h => False.elim h,
          vBoolDecl_wfb_of_fresh hB1 rfl rfl rfl rfl, trivial⟩
    have hAllDf : ∀ df ∈ vBoolDecl.allDefEqs, envBoolId.defeqs df :=
      fun _ h => Or.inl (Or.inr h)
    have hDeclWf : ∃ env0 : Spec.VEnv, env0.LE envBoolId ∧ VInductDecl.WF env0 vBoolDecl :=
      ⟨Spec.VEnv.empty, ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩, hwfb8.wf⟩
    have hFindF : lkenvBoolId.find? lkNmBoolFalse = some (.ctorInfo
        { toConstantVal := ⟨lkNmBoolFalse, [], .const lkNmBool []⟩
          induct := lkNmBool, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }) := by
      simp [LkEnv.find?, lkenvBoolId, lkMyIdEntry, lkBoolEntries,
        show lkNmMyId ≠ lkNmBoolFalse from fun h => hneId_F (congrArg lkNameToVName h),
        show lkNmBool ≠ lkNmBoolFalse from
          fun h => VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false" (congrArg lkNameToVName h)]
    have hFindT : lkenvBoolId.find? lkNmBoolTrue = some (.ctorInfo
        { toConstantVal := ⟨lkNmBoolTrue, [], .const lkNmBool []⟩
          induct := lkNmBool, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false }) := by
      simp [LkEnv.find?, lkenvBoolId, lkMyIdEntry, lkBoolEntries,
        show lkNmMyId ≠ lkNmBoolTrue from fun h => hneId_T (congrArg lkNameToVName h),
        show lkNmBool ≠ lkNmBoolTrue from
          fun h => VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true" (congrArg lkNameToVName h),
        show lkNmBoolFalse ≠ lkNmBoolTrue from
          fun h => VName.mkStr2_ne_of_snd_ne (by decide) (congrArg lkNameToVName h)]
    exact
      { rec_idx_lt := fun hf => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          decide
        rec_lparams_len_lt := fun hf => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          decide
        rec_rule_rhs_reduced := fun hf hmem => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          cases hmem
        rec_rule_rhs_noProjNoLet := fun hf hmem => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          cases hmem
        ctor_nfields_lt := fun hf => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;>
            decide
        induct_corr := fun hf => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          refine ⟨vBoolDecl, 0, Nat.zero_lt_one, rfl, rfl, rfl, rfl, rfl, rfl,
            (fun hc => by cases hc), hDeclWf, hAllDf, hCB, hCR, hSync, fun ci hci hci' => ?_⟩
          match ci, hci, hci' with
          | 0, _, _ => exact ⟨_, hFindF, rfl, rfl, rfl, rfl, hCF⟩
          | 1, _, _ => exact ⟨_, hFindT, rfl, rfl, rfl, rfl, hCT⟩
        ctor_in_induct := fun hfC hfI => by
          rcases hFindCases hfI with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          rcases hFindCases hfC with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨_, h2⟩ <;>
            cases h2 <;> simp
        rec_corr := fun hf => by
          rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ <;> cases h
          have hMaj : UnivTcWhnfDeepWpBase.lkRecMajorInductName
              { toConstantVal := ⟨lkNmBoolRec, [lkNmU], lkBoolRecTy⟩
                all := [lkNmBool], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 2
                rules := [], k := false, isUnsafe := false } = lkNmBool := by
            simp [UnivTcWhnfDeepWpBase.lkRecMajorInductName, lkBoolRecTy,
              UnivTcWhnfDeepWpBase.lkPeelBindersPure, UnivTcWhnfDeepWpBase.lkAppHeadConstNamePure]
          refine ⟨vBoolDecl, 0, Nat.zero_lt_one, rfl, (by rw [hMaj]; rfl), rfl, rfl, rfl, rfl, rfl,
            hDeclWf, hAllDf, hCB, hCR, hSync, fun _ hmem => by cases hmem⟩ }
  have hNoKEta := sfSnap_boolId_noKEta hDfCases
  exact ⟨_,
    { hIB := hIB, htrEnv := htrEnv, hPi := hPi, hApp := hApp, hConst := hDelta0.const_inv
      hSort := hSort, hLam := hLam, hLam13 := hLam13, hDefnBud := hDefnBud, hTrEnv' := hTrEnv'
      hSafe := hUnified.safe_defns, hLit := hLit
      hNoLP := fun nm dv hf => by
        rcases hFindCases hf with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        trivial
      hnm := hnm, hnoEta := hnoEta
      hQSync := fun hQ => by
        have h1 := hQ.1
        rw [show vNameQuot = VName.mkStr1 "Quot" from rfl,
          hNoStr1 "Quot" (by decide) (by decide)] at h1; cases h1
      hEtaBud := fun _ _ _ _ _ hSome hdf _ => False.elim (hNoKEta.2 hdf hSome)
      hNatOps := hNatOps, hRecWf := hRecWf
      hProjAr := fun hpr _ _ => False.elim (trProj_false_of_noMultiFieldStruct hnm hpr)
      hKLink := fun {_ decl df} _ _ hAll hSome =>
        False.elim (hNoKEta.1 (hAll df (by simp [VInductDecl.allDefEqs, hSome])) hSome)
      hNoEtaEnv := fun {decl df} hAll hSome =>
        hNoKEta.2 (hAll df (by simp [VInductDecl.allDefEqs, hSome])) hSome
      hDModel := hMd
      hSpineWf := hCrB.to_whnfRecSpineWf boundedHierarchy8 hcl hApp hDelta0.const_inv hLam hMd
        hRecWf hNZI
      hBetaOneWf := hBetaWf
      hSuccArgWf := fun _ _ h => False.elim (by
        obtain ⟨_, _, hfT, _⟩ := isDefEqCastB_app_inv hcl hApp (fun hc => False.elim hc) h
        obtain ⟨_, hvc, _⟩ := isDefEqCastB_const_inv hDelta0.const_inv hfT
        rw [show vNameNatSucc = VName.mkStr2 "Nat" "succ" from rfl, hNoNat2 "succ"] at hvc
        cases hvc)
      h13Wf := hCrB.to_castBTypeTo13Wf
      hUninhWfB := hUninhB }⟩

private theorem sfSnap_kissat10_trEnv7 :
    WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat6 ∧
    TrEnvCastB7 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 := by
  obtain ⟨⟨hWF7, _, hTrEnv, _, _, _, _⟩, _, _, _⟩ := nv_structEta_bs_kissat_full10_zero_hyp
  exact ⟨hWF7, hWF7, hTrEnv.consts_tr, hTrEnv.quot_tr, hTrEnv.defns_tr⟩

public section

/-! ## 3. Master `0`-Hypothesis (`isForall = false`) Simultaneous Eight-Stack Witness -/

/-- **Wave-E6 Master `0`-Hypothesis (`isForall = false`, compile-time `#eval`-verified!)
Simultaneous Eight-Stack + 1-Slot (`GEnvModel`) Convergence Witness
(`nv_tcSnap8_merged_all8_zero_hyp`):**

Simultaneously instantiates **`SfTcSnap8MergedBundle`**, `sfTcSnap_slots12_discharged`, and ALL
EIGHT merged Wave-E6 `hTc` stacks (`#67 + #69 + #71 + #72 + #73 + #75 + #77 + #78`) + `#79 GEnvInd`
at finite `Sort 0..8` (`<= std3`, `0` `OmegaInaccessible`, `0` unguarded-`Γ` `→ False` fields,
`0` unbounded `hStr2` residual!):
1. **`VEnv.empty` + Real Mapped `Mem 64` (`#67 + #69 + #71 + #72 + #75 + #77 + #78`):**
   Literal `SfTcSnap8MergedBundle` on `sfSnapCfgEmpty1` + `sfTcSnap_slots12_discharged` (Slots 1 &
   2 unconditionally closed!) + real mapped `Mem 64` `SfDeclLoopInvCastB7 SfGEnvModelExtraInv`.
2. **`envBoolId` / `lkenvBoolId` / `budBoolId` (`#67 + #69 + #71 + #72 + #75 + #78`):**
   Literal `∃ Mbool, SfTcSnap8MergedBundle` on `sfSnapCfgBoolId` (`Bool`, `Bool.rec.{u}`,
   `myId.{u}`) + live 13-rule `Bool.true : Bool` + live β-reduction under `[Bool]`.
3. **`lkenvKissat10` / `envKissat10` / `budKissat10` (`#71+#73+#77`, LIVE `ocKissat6 ≠ False`):**
   Literal `WFStd3CastB7` + `TrEnvCastB7` across ALL 10/10 `bs_kissat` declarations + Track B
   `.structEta` `SfTcSnapMeta5` from `CrMetaStructEtaWf` (`¬ NoMultiFieldStruct`, LIVE `hasEta`)
   + live `kissat_unsat_ok` typing + `Sort 0..8` logical consistency.
4. **Live Compiled `#67 + #71 + #75 + #77 + #78 + #79` Certificates:**
   Live `lk_tc_accel_dispatch` (`#67`), `lk_sf_ind_whnf` (`#71`), `34/34` targets in `lkSfFullMod`
   (`#75`; `EnvSub` is in Part (1) via `sfTcSnap_slots12_discharged`), `SfStreamSoundCastB7Ext` +
   `SfBytesSoundCastB7Ext` on `sfStreamDefP0` & `bs_kissat` (`#77`), polymorphic
   `instantiateLParamsPure` + refutation of legacy `SfStrictPolyInstBridge` (`#78`), and
   `GEnvIndState H8 budChain8 envChain` + `QuotInitialized envChain` (`#79`)! -/
theorem nv_tcSnap8_merged_all8_zero_hyp :
    -- (1) `VEnv.empty` literal `SfTcSnap8MergedBundle` + Slots 1 & 2 discharged + `#77` `Mem 64`
    (SfTcSnap8MergedBundle (budSub := VBudget.empty) (fun _ _ => dDefault boundedHierarchy8)
      RoState.empty sfSnapCfgEmpty1 sfMissCodeSpecEnv ∧
     (SfStrictCtxWfAll47Discharged sfSnapCfgEmpty1 sfMissCodeSpecEnv ∧
      SfStrictWhnfPolyDischarged sfSnapCfgEmpty1 sfMissCodeSpecEnv ∧
      SfStrictPolyInstPinBridge sfSnapCfgEmpty1 sfMissCodeSpecEnv ∧
      EnvSub (sfPolyInstCompiledEnv sfMissCodeSpecEnv)
        (sfPolyInstMasterEnv RoState.empty sfMissCodeSpecEnv) ∧
      TcDeltaCastMetaWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} ∧
      TrProjCastBCohWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}) ∧
     (∃ (m0 : Mem 64) (H0 : LkHeapMap),
       SfDeclLoopInvCastB7 SfGEnvModelExtraInv witRt witEnv VBudget.empty VBudget.empty
         (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
       SfMetaInd7ExtraInv VBudget.empty VBudget.empty
         (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ∧
       SfGEnvModelExtraInv VBudget.empty VBudget.empty
         (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)) ∧
    -- (2) `envBoolId` literal `SfTcSnap8MergedBundle` (`#67..#78`) + live derivations
    ((∃ Mbool : VName → List Nat → boundedHierarchy8.Val,
       SfTcSnap8MergedBundle (budSub := budBoolId) Mbool RoState.empty sfSnapCfgBoolId
         sfMissCodeSpecEnv) ∧
     envBoolId.HasType 0 [] (.const vNameBoolTrue []) (.const vNameBool []) ∧
     IsDefEqCastB InBound8 budBoolId envBoolId (fun _ _ _ _ _ _ => False) 0 (fun _ => 1)
       [.const vNameBool []]
       (.app (.lam (.const vNameBool []) (.bvar 0)) (.const vNameBoolTrue []))
       (.const vNameBoolTrue []) (.const vNameBool [])) ∧
    -- (3) `lkenvKissat10` (`#71 + #73 + #77`, LIVE `ocKissat6 ≠ False`, `¬ NoMultiFieldStruct`)
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat6 ∧
     TrEnvCastB7 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 ∧
     ¬ NoMultiFieldStruct lkenvKissat10 ∧
     (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) [] t
       (.const stdFalseName [])) ∧
     (∃ M10 : VName → List Nat → boundedHierarchy8.Val,
       ∀ v, (∀ v0, CrMetaStructEtaWf InBound8 budKissat10 envKissat10 ocKissat6 v0) →
         SfTcSnapMeta5 budKissat10 budKissat10 envKissat10 ocKissat6 lkenvKissat10 v M10) ∧
     HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat6 0 (fun _ => 0) []
       (.const vNameKissatUnsatOkW []) (vKissatUnsatOkTy eSymK eB0K eB1K eWorkK 20)) ∧
    -- (4) Live real mapped `Mem 64` `#67 + #71 + #75 + #77 + #78 + #79` certificates
    ((∃ f ∈ sfMasterTcCbMod.fns, f.name = "lk_tc_accel_dispatch") ∧
     (∃ f ∈ sfIndCbFullMod.fns, f.name = "lk_sf_ind_whnf") ∧
     (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
     SfStreamSoundCastB7Ext (SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv) ∧
     SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv SfGEnvModelExtraInv) sfStreamDefP0 ∧
     SfBytesSoundCastB7Ext (witKissat0PrefixInv 1) bs_kissat ∧
     sfPolyWitAppPoly.instantiateLParamsPure [sfPolyWitU] [.succ .zero] =
       .app (.sort (.succ .zero)) (.sort (.succ .zero)) ∧
     (∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop),
       ¬ SfStrictPolyInstBridge (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv) ∧
     GEnvIndState H8 budChain8 envChain ∧
     QuotInitialized envChain) := by
  -- Part (1): `VEnv.empty` literal `SfTcSnap8MergedBundle` + Slots 1 & 2 discharged + `#77`
  have hEmpty7 : SfTcSnapHeadroom7Ind5 VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({ constants := [] } : LkEnv) :=
    ⟨WFStd3CastB7.empty rfl (fun _ _ h => h), trEnvCastB_empty rfl (fun _ _ h => h),
     envFreshAligned_empty, Spec.VEnv.le_refl _⟩
  have hEmptyModeV : SfStrictModeVAllClosedBundle RoState.empty sfSnapCfgEmpty1 sfMissCodeSpecEnv :=
    sfStrict_modeV_allClosed_masterCbClosed_certified RoState.empty sfSnapCfgEmpty1
      sfMissCodeSpecEnv sfMissCodeSpecEnv_mono sfSnap_unifiedMeta_empty1
      (sfStrictModeVAccelSound_miss_witness sfSnapCfgEmpty1 (by decide))
  have hEmptyCtxWf47 : SfStrictCtxWfAll47Discharged sfSnapCfgEmpty1 sfMissCodeSpecEnv :=
    sfStrictCtxWf_all47_of_cicMetaWf sfSnapCfgEmpty1 sfMissCodeSpecEnv
      (sfUnifiedCicMeta_to_wf sfSnap_unifiedMeta_empty1)
  have hEmptyBundle : SfTcSnap8MergedBundle (budSub := VBudget.empty)
      (fun _ _ => dDefault boundedHierarchy8) RoState.empty sfSnapCfgEmpty1 sfMissCodeSpecEnv :=
    sfTcSnap8MergedBundle_of_noEta hEmpty7 wit_hStr2_empty_bounded8_zero_hyp.2.2.1 hEmptyModeV
      hEmptyCtxWf47
  have hEmptySlots12 := sfTcSnap_slots12_discharged hEmptyBundle sfMissCodeSpecEnv_mono
  obtain ⟨⟨m0, H0, hLoop7, hMeta7, hGEnv0, _⟩, ⟨hStreamMyId, _, _⟩, _,
    ⟨_, _, hBytesDefP0, _, _⟩⟩ := nv_loopCastB7_budNat7_myId_zero_hyp
  -- Part (2): `envBoolId` literal `SfTcSnap8MergedBundle`
  obtain ⟨Mbool, hBoolB⟩ := sfSnap_boolId_bundleB_exists
  have hBoolModeV : SfStrictModeVAllClosedBundle RoState.empty sfSnapCfgBoolId sfMissCodeSpecEnv :=
    sfStrict_modeV_allClosed_masterCbClosed_certified RoState.empty sfSnapCfgBoolId
      sfMissCodeSpecEnv sfMissCodeSpecEnv_mono nv_all_meta_boolId_sort8.2.2.2.1
      (sfStrictModeVAccelSound_miss_witness sfSnapCfgBoolId (by decide))
  have hBoolCtxWf47 : SfStrictCtxWfAll47Discharged sfSnapCfgBoolId sfMissCodeSpecEnv :=
    sfStrictCtxWf_all47_of_cicMetaWf sfSnapCfgBoolId sfMissCodeSpecEnv
      (sfUnifiedCicMeta_to_wf nv_all_meta_boolId_sort8.2.2.2.1)
  have hBoolBundle : SfTcSnap8MergedBundle (budSub := budBoolId) Mbool RoState.empty
      sfSnapCfgBoolId sfMissCodeSpecEnv :=
    sfTcSnap8MergedBundle_of_noEta sfSnap_boolId_wf7_and_aligned hBoolB hBoolModeV hBoolCtxWf47
  -- Part (3): `lkenvKissat10` (`#71 + #73`)
  obtain ⟨⟨_, _, _, _, _, _, hNotNoMulti⟩, ⟨M10, _, _, _, _, hCons10, _, _, _, hBundle10⟩,
    ⟨_, _, _, _, hOkTy10⟩, _⟩ := nv_structEta_bs_kissat_full10_zero_hyp
  -- Part (4): Live `#67 + #71 + #75 + #77 + #78 + #79` certificates
  obtain ⟨hMasterSnd, _, _, _, _, _, _, _, _, _, _, _, _, _, hAccCall, _⟩ :=
    sfStrict_modeV_accel_unfold_zero_hyp_witness
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, fInd, hfIndMem, hfIndNm, _⟩, _, _⟩ :=
    nv_addIndCore_phase1_sound_zero_hyp
  have hAccFn : ∃ f ∈ sfMasterTcCbMod.fns, f.name = "lk_tc_accel_dispatch" := by
    obtain ⟨f, hfm, hfn, _⟩ := hMasterSnd _ _ _ _ _ _ _ hAccCall
    exact ⟨f, hfm, hfn⟩
  have hAll34 := sfCtxWf_master_zero_hyp_witness.{0}.2.2.1
  have hBytesKissat := nv_loopCastB7_bs_kissat_prefix_and_post_zero_hyp.2.2.2.1
  obtain ⟨_, _, _, _, hPolyEq, _, budP, ocP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hObsLegacy⟩ := sfPolyInst_concrete_poly_zero_hyp
  obtain ⟨hGEnvChain, hQuotInit, _⟩ := wit_genvInd_chain_zero_hyp
  exact ⟨⟨hEmptyBundle, hEmptySlots12, ⟨m0, H0, hLoop7, hMeta7, hGEnv0⟩⟩,
    ⟨⟨Mbool, hBoolBundle⟩, wit_hStr2_boolId_bounded8_zero_hyp.2.2.2,
     wit_waveDCtxWf_boolId_bounded8_zero_hyp.2.2.2.2.2.1.2.1⟩,
    ⟨sfSnap_kissat10_trEnv7.1, sfSnap_kissat10_trEnv7.2, hNotNoMulti, hCons10,
     ⟨M10, fun v hCr => .structEta (sfTcSnapStructEtaMeta5_of_bundle (hBundle10 v hCr).1)⟩,
     hOkTy10⟩,
    ⟨hAccFn, ⟨fInd, hfIndMem, hfIndNm⟩, hAll34, hStreamMyId, hBytesDefP0, hBytesKissat,
     hPolyEq, ⟨budP, ocP, hObsLegacy⟩, hGEnvChain, hQuotInit⟩⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``nv_tcSnap8_merged_all8_zero_hyp
    | throwError "missing nv_tcSnap8_merged_all8_zero_hyp"
  if ci.type.isForall then
    throwError "nv_tcSnap8_merged_all8_zero_hyp must have 0 hypotheses (isForall = false)"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfSnapCfgEmpty1
#assert_std3 sfSnapCfgBoolId
#assert_std3 nv_tcSnap8_merged_all8_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapPrepWitness
