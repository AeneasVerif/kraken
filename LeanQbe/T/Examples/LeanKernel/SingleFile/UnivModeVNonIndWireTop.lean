/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsChain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10Bucket1Plug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# SingleFile Mode-V Non-Inductive Wiring Top (`SingleFile/UnivModeVNonIndWireTop`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`) top-level non-inductive Mode-V wiring, `MR 105` `0`-hypothesis semantic pack,
formal obstruction suite on `MR 103` & `LkSfBucket2HookStepLeaf`, and clean habitable bridges:

1. **Complete `0`-Hypothesis `SfKissat10PrefixSemPackClean` (`MR 105`):**
   - `sfModeVWire_noQuot_mkDecls`: `lkDeclPinOn decl = false` across all `10/10` decls of
     `kissat10MkDecls stubRet claimRet`.
   - `crMetaBaseWfB_kissatPrefix_anyV`: lifts `CrMetaBaseWfB InBound8` to ANY `v0` with
     `∀ i, 1 ≤ v0 i` across ALL `11` prefixes `k = 0..10`.
   - `kissat10_decl10_modeV_eval_uncond`: Mode-V `decl10` theorem typing + `evalNativeBinRc`
     definitional equality + `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20#64`.
   - `SfKissat10PrefixSemPackClean` & `sfKissat10PrefixSemPackClean_uncond` (`0` hyps!).
2. **Formal Obstruction Suite on `MR 103` & `LkSfBucket2HookStepLeaf` (`0` `sorry`):**
   - `obstruct_sfKissat10PrefixSemPack_kissat10ModeV`: refutes
     `∃ GEnvInv, SfKissat10PrefixSemPack kissat10ModeVPrefixInv GEnvInv` (`prefix0` +
     `prefix_to_meta7` at `0` + `meta7_to_next` at `9` → `VEnv.empty.constants kissat_unsat_ok
     = some ...`, contradiction!).
   - `obstruct_sfKissat10PrefixSemPack_kissat10Exact`: refutes
     `∃ GEnvInv, SfKissat10PrefixSemPack (kissat10ExactPrefixInv ret) GEnvInv` for all `ret`.
   - `obstruct_sfKissat10PrefixSemPack_meta7_ge3`: independent `MR 105` `Char` obstruction on
     `SfMetaIndState7` for `3 ≤ k ≤ 10`.
   - `obstruct_modeVNonIndWiring_kmF`: refutes unconstrained
     `∀ ExtFrame kept, KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept)`.
   - `obstruct_modeVNonIndWiring_envWf3aStd_oddOps`: refutes `envWf3aStd`'s unaligned `opsRaw`
     conclusion whenever `opsRaw.toNat % 8 ≠ 0`.
   - `obstruct_bucket2_hBodyImp`: refutes `LkSfBucket2HookStepLeaf.hBodyImp`
     (`lkAddDeclFullBodySpec → lkEnvAddDeclExtSpec ... SafeSpec`) for EVERY `(Γext, Ψ, ro, Ψext)`
     satisfying `hΨm` + `hcs`, via `decl = 9#64` (`.quotDecl`) on a `12`-byte `quotInit = 1#32`
     memory (`0x2000#64 ∉ m`)!
3. **Clean Habitable Mode-V Non-Inductive Wiring (`SfModeVNonIndWiringClean`) & Core Bundle:**
   - `sfModeV_nonInd_wire_core_bundle`: bundles ALL unconditionally discharged wiring components
     (`hCoreVm`, `hΨm`, `sfCbOnlyRo_conforms`, `sfModeVRealCompiledPsi_conforms_fold`, `ext3a`,
     `kmF_st216`, `noQuot_bsKissat`, `noQuot_mkDecls`, `entry_to_body_fullRo`,
     `checkDeclHooks_entry_to_body_fullRo`, `sf3b_has_uncondLeaf2DeclSpec`,
     `sfKissat10PrefixSemPackClean_uncond`) on any `Sf5StageCanonDeps`!
   - `SfModeVNonIndWiringClean` & `sfModeV_withNb_allClosed_and_tcOps_clean`: clean habitable
     Mode-V `WithNb` + `MR 90` + `MR 67` + `MR 82` + `MR 105` wiring theorem!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native Std.Alloc.Spec Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Core.Spec Env Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv
open Env.AddDecl Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveCicBridge Env.DeclCicBridge
open Env.Quot Env.QuotProofs
open LeanKernel.Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound
open TypeChecker.EngineWpCore (EnvSub)
open TypeChecker.EngineWpState (SpecMono)
open Decode Kernel Wp Wp2 FullWpPlain FullWpL2Api FullWpL1Dec
open FullWpCanon hiding sfCanonΓ_of_L1
open KissatWitness NativeBinCb NativeBinWp NativeBinMulti UnivNativeBinSlabIndepBitblast
open ByteSemBridge
open UnivCanonAxiomsWpBase (LkAxiomIsCanonStd3)
open UnivSingleFileTopWp UnivDecodeBridgeWpBase
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeAddDeclBase (lkEnvAddDeclExtSpec lkLeanAddDeclExtSpec)
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullAssemblyWpTop
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg SfUnifiedCicMeta)
open UnivTcCbUnifiedBase UnivTcCbUnifiedTop UnivTcZeroAlgBase
open UnivCbBridgeWpTop (CodeSpecAll)
open UnivModeVAccelStrictBase UnivModeVAccelStrictUnfold
open UnivSingleFileDeclLoop
open UnivMetaCicCore (StdNatPreludeOk)
open UnivMetaCicDepth (DEnvModel)
open UnivMetaIndPreserveDepth (DOneCtorProjSem)
open UnivMetaIndPreserveBase (InBound8 WFStd3CastB7)
open UnivMetaIndPreserveStepCore (SfMetaIndState7)
open UnivMetaHStr2Bounds (CrMetaBaseWfB crMetaBaseWfB_of_gEnvModel)
open UnivMetaCrNormCastBase (DefEqsSynInvB)
open UnivMetaCrNormSoundBase (GEnvModel)
open UnivTcCtxWfTop (SfCtxWfCbBridgeH)
open UnivTcEnvBridgeBase UnivTcEnvBridgeTop
open UnivLoopCastB7Base hiding SfDeclLoopInvCastB7 SfLoopStepSoundCastB7Step
open UnivKissatGEnvEnv UnivKissatGEnvTrEnv UnivKissatGEnvModel UnivKissatGEnvWitness
open UnivKissat10HookStepBase UnivKissat10HookStepModeV
open UnivKissat10ModeVStepsBase UnivKissat10ModeVStepsGEnv UnivKissat10ModeVStepsSynInv
open UnivKissat10ModeVStepsMeta UnivKissat10ModeVStepsCrMeta UnivKissat10ModeVStepsAccel
open UnivKissat10ModeVStepsChain
open UnivKissat10Bucket1Plug UnivLeafQuotSafeWitness
open UnivModeVNonIndWireBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVNonIndWireTop leaked arch imports: {arch.toList}"

/-! ## 1. Complete `0`-Hypothesis `SfKissat10PrefixSemPackClean` (`MR 105`) -/

public section

/-- `0`-hypothesis proof that NO declaration in `kissat10MkDecls stubRet claimRet` is `.quotDecl`,
so `lkDeclPinOn decl = false` across ALL `10/10` entries! -/
theorem sfModeVWire_noQuot_mkDecls (stubRet claimRet : Nat) {idx : Nat} {decl : LkDecl}
    (hAt : (kissat10MkDecls stubRet claimRet)[idx]? = some decl) :
    lkDeclPinOn decl = false := by
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
  all_goals
    simp only [kissat10MkDecls, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hAt
  all_goals (subst hAt; rfl)

/-- General positive-valuation lift of `MR 105`'s `CrMetaBaseWfB` across ALL `11` prefixes
`k = 0..10` for ANY `ret : Nat` and ANY `v0 : Nat → Nat` with `∀ i, 1 ≤ v0 i`! -/
theorem crMetaBaseWfB_kissatPrefix_anyV (ret k : Nat) (hk : k ≤ 10)
    (v0 : Nat → Nat) (hv0 : ∀ i, 1 ≤ v0 i) :
    CrMetaBaseWfB InBound8 (kissatPrefixBud ret k) (kissatPrefixEnv ret k) v0 :=
  crMetaBaseWfB_of_gEnvModel boundedHierarchy8 (kissatPrefixEnv_closed ret k) hv0
    (fun U => ⟨_, gEnvModel_kissatPrefix ret k hk U v0 (fun i _ => hv0 i)⟩)
    (defEqsSynInvB_kissatPrefix ret k hk)
    (fun hwf hInd hPi hI =>
      pi_ind_disj_kissatPrefix hk (fun i _ => hv0 i) hwf hInd hPi hI)
    (fun hwf hInd hI =>
      sort_ind_disj_kissatPrefix hk (fun i _ => hv0 i) hwf hInd hI)
    (fun _ hQ _ _ _ _ _ _ => quot_inj_kissatPrefix hk _ v0 hQ)
    (fun hwf _ hc hP1 hI1 hP2 hI2 _ _ hx1 hx2 =>
      ind_inj_kissatPrefix hk (fun i _ => hv0 i) hwf hc hP1 hI1 hP2 hI2 hx1 hx2)

/-- Exact Mode-V `decl10` theorem typing & `evalNativeBinRc` definitional equality on
`envKissat10` (`ret = 20`) linked directly to `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20#64`. -/
theorem kissat10_decl10_modeV_eval_uncond :
    HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
    IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
    (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat = 20 := by
  have hB := kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20
  have hcThm : envKissat10.constants vNameKissatUnsatOk =
      some ⟨0, vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20⟩ := by
    change (envKissat10Param _ _ _ _ 20 20).constants vNameKissatUnsatOk = _
    rw [envKissat10Param_const_eq]; simp
  have hTy0 : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] (.const vNameKissatUnsatOk [])
      ((vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL []) :=
    .constDF hcThm rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokThm
  have hTy : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) := by
    simpa [HasTypeCastB, vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using hTy0
  have hDf : envKissat10.defeqs (vEvalBinDf 20) := by
    change (envKissat10Param _ _ _ _ 20 20).defeqs (vEvalBinDf 20)
    rw [envKissat10Param_defeqs_iff, envKissat9Param_defeqs_iff, envKissat8Param_defeqs_iff]
    exact Or.inl (Or.inr rfl)
  have hEq0 : IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] ((vEvalBinDf 20).lhs.instL []) ((vEvalBinDf 20).rhs.instL [])
      ((vEvalBinDf 20).type.instL []) :=
    .extra (ls := []) hDf rfl (fun _ h => nomatch h) hB.hokDEv
  have hEq : IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0
      (fun _ => 1) [] (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy := by
    simpa [vEvalBinDf, vEvalBinVal, vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, trNatLit_instL] using hEq0
  have hRc : (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat = 20 := by
    rw [bvSolve_kissatUnsat_evalNativeBinRc_20]; rfl
  exact ⟨hTy, hEq, hRc⟩

/-- **Clean Habitable Kissat-10 Prefix Semantic Pack (`SfKissat10PrefixSemPackClean`):**
replaces `MR 103`'s uninhabited `idx`-oblivious `meta7_to_next` and `Char`-obstructed
`SfMetaIndState7` (`k ≥ 3`) with the exact, `0`-hypothesis-inhabited prefix-indexed meta-theory
from `MR 105` (`WFStd3CastB7`, `TrEnvCastB7`, `EnvFreshAligned`, `DEnvModel` + `DOneCtorProjSem`,
`StdNatPreludeOk`, `DefEqsLamInvCastB`, `GEnvModel` + `DefEqsSynInvB` + `CrMetaBaseWfB` for ANY
positive `v0`, all `4/4` non-inductive `DeclAddOutcomeCastB7Prefix` transitions on
`kissat10MkDecls 20 20`, Mode-V decl-10 `bvSolve_kissatUnsat_evalNativeBinRc_20 = 20`, and
projection into `kissat10ModeVPrefixInv`)! -/
structure SfKissat10PrefixSemPackClean
    (PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop) : Prop where
  prefix0 :
    PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty
  meta_at : ∀ {idx : Nat} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv},
    idx ≤ 10 → PrefixInv idx budSub bud oc lkenv env →
    WFStd3CastB7 budSub bud env oc ∧
    UnivLoopCastB7Base.TrEnvCastB7 budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧
    (∃ M, DEnvModel boundedHierarchy8 bud env M ∧ DOneCtorProjSem boundedHierarchy8 M oc) ∧
    DefEqsLamInvCastB InBound8 bud env oc ∧
    StdNatPreludeOk bud env ∧
    (∀ v0, (∀ i, 1 ≤ v0 i) →
      (∀ U, ∃ M, GEnvModel boundedHierarchy8 bud env U v0 M) ∧
      DefEqsSynInvB InBound8 bud env ∧ CrMetaBaseWfB InBound8 bud env v0)
  nonInd_step_mkDecls : ∀ {idx : Nat} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv} {env : Spec.VEnv}
    {decl : LkDecl},
    idx < (kissat10MkDecls 20 20).length → (kissat10MkDecls 20 20)[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    PrefixInv idx budSub bud oc lkenv env →
    ∃ budSub' bud' lkenv' env' oc',
      DeclAddOutcomeCastB7Prefix PrefixInv idx budSub bud lkenv env oc decl
        budSub' bud' lkenv' env' oc'
  decl10_modeV_eval :
    HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
    IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
    (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      kissatUnsatBA kissatFuelBA 8192 bvSolve_kissatUnsat_8K_qbe3WpSingleton).toNat = 20
  to_modeV : ∀ {k budSub bud oc lkenv env},
    PrefixInv k budSub bud oc lkenv env →
    kissat10ModeVPrefixInv k budSub bud oc lkenv env
  ten_closed : ∀ {budSub bud oc lkenv env},
    PrefixInv 10 budSub bud oc lkenv env →
    WFStd3CastB7 budSub bud env oc ∧
    UnivLoopCastB7Base.TrEnvCastB7 budSub bud env oc lkenv ∧
    EnvFreshAligned lkenv env ∧
    (¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20)

/-- **Complete `0`-Hypothesis Instantiation of `SfKissat10PrefixSemPackClean` on
`kissat10ExactPrefixInv 20` (`MR 105`):**
unconditionally discharges ALL `6/6` fields across all `11` prefixes `k = 0..10` and all `4/4`
non-inductive declarations (`UInt64`, `evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`)! -/
theorem sfKissat10PrefixSemPackClean_uncond :
    SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20) where
  prefix0 := kissat10ExactPrefixInv_zero 20
  meta_at := fun {idx _ _ _ _ _} hle hInv => by
    rcases hInv with ⟨_, rfl, rfl, rfl, rfl, rfl, hwf, htr, hal, hD, _, _, hLam, _, hNat, _, _⟩
    exact ⟨hwf, htr, hal, hD, hLam, hNat, fun v0 hv0 =>
      ⟨fun U => ⟨_, gEnvModel_kissatPrefix 20 idx hle U v0 (fun i _ => hv0 i)⟩,
       defEqsSynInvB_kissatPrefix 20 idx hle,
       crMetaBaseWfB_kissatPrefix_anyV 20 idx hle v0 hv0⟩⟩
  nonInd_step_mkDecls := fun {idx _ _ _ _ _ decl} hLt hAt hNotInd hInv => by
    rcases hInv with ⟨_, rfl, rfl, rfl, rfl, rfl, _⟩
    have hD4 := kissat10_defn_thm_declAddOutcomeCastB7 20
    rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
    · simp only [kissat10MkDecls, List.getElem?_cons_zero, Option.some.injEq] at hAt
      exact False.elim (hNotInd _ _ _ _ hAt.symm)
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      exact False.elim (hNotInd _ _ _ _ hAt.symm)
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      exact False.elim (hNotInd _ _ _ _ hAt.symm)
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      subst hAt
      exact ⟨_, _, _, _, _, hD4.1, kissat10ExactPrefixInv_holds 20 4 (by decide)⟩
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      exact False.elim (hNotInd _ _ _ _ hAt.symm)
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      exact False.elim (hNotInd _ _ _ _ hAt.symm)
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      exact False.elim (hNotInd _ _ _ _ hAt.symm)
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      subst hAt
      exact ⟨_, _, _, _, _, hD4.2.1, kissat10ExactPrefixInv_holds 20 8 (by decide)⟩
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      subst hAt
      exact ⟨_, _, _, _, _, hD4.2.2.1, kissat10ExactPrefixInv_holds 20 9 (by decide)⟩
    · simp only [kissat10MkDecls, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hAt
      subst hAt
      exact ⟨_, _, _, _, _, hD4.2.2.2, kissat10ExactPrefixInv_holds 20 10 (by decide)⟩
    · simp only [kissat10MkDecls_length] at hLt; omega
  decl10_modeV_eval := kissat10_decl10_modeV_eval_uncond
  to_modeV := kissat10ExactPrefixInv_to_modeVPrefixInv
  ten_closed := kissat10ExactPrefixInv_ten_closed

/-! ## 2. Formal Obstruction Suite on `MR 103` & `LkSfBucket2HookStepLeaf` -/

/-- **Formal Obstruction 1 (`obstruct_sfKissat10PrefixSemPack_kissat10ModeV`):**
`MR 103`'s `SfKissat10PrefixSemPack kissat10ModeVPrefixInv GEnvInv` is **PROVABLY UNINHABITED**
for EVERY `GEnvInv`: combining `prefix0` (at `idx = 0`), `prefix_to_meta7` (at `idx = 0`), and
`meta7_to_next` (at `idx = 9`, since `GEnvInv` is not indexed by `idx`!) derives
`kissat10ModeVPrefixInv 10 ... Spec.VEnv.empty`, forcing `Spec.VEnv.empty.constants
vNameKissatUnsatOk = some ...`, contradiction! -/
theorem obstruct_sfKissat10PrefixSemPack_kissat10ModeV :
    ¬ ∃ GEnvInv, SfKissat10PrefixSemPack kissat10ModeVPrefixInv GEnvInv := by
  rintro ⟨GEnvInv, sem⟩
  have h0 := sem.prefix0
  have hM0 := sem.prefix_to_meta7 (idx := 0) (by rw [bs_kissat_decls_length]; omega) h0
  have h10 := sem.meta7_to_next (idx := 9) (by rw [bs_kissat_decls_length]; omega) hM0.1 hM0.2
  have hConst := (h10.2.2.2.2.2 rfl).1
  simp [Spec.VEnv.empty] at hConst

/-- **Formal Obstruction 2 (`obstruct_sfKissat10PrefixSemPack_kissat10Exact`):**
`MR 103`'s `SfKissat10PrefixSemPack (kissat10ExactPrefixInv ret) GEnvInv` is **PROVABLY
UNINHABITED** for EVERY `ret : Nat` and EVERY `GEnvInv`! -/
theorem obstruct_sfKissat10PrefixSemPack_kissat10Exact (ret : Nat) :
    ¬ ∃ GEnvInv, SfKissat10PrefixSemPack (kissat10ExactPrefixInv ret) GEnvInv := by
  rintro ⟨GEnvInv, sem⟩
  have h0 := sem.prefix0
  have hM0 := sem.prefix_to_meta7 (idx := 0) (by rw [bs_kissat_decls_length]; omega) h0
  have h10 := sem.meta7_to_next (idx := 9) (by rw [bs_kissat_decls_length]; omega) hM0.1 hM0.2
  have hEqEnv : Spec.VEnv.empty = kissatPrefixEnv ret 10 := h10.2.2.2.2.2.1
  have hF : (kissatPrefixEnv ret 10).constants stdFalseName = some ⟨0, .sort .zero⟩ :=
    (kissatPrefix_ge1_lookups (ret := ret) (by decide) (by decide)).1
  rw [← hEqEnv] at hF
  simp [Spec.VEnv.empty] at hF

/-- **Formal Obstruction 3 (`obstruct_sfKissat10PrefixSemPack_meta7_ge3`):**
Independently of `meta7_to_next`, `MR 105`'s `obstruct_sfMetaIndState7_kissatPrefix_ge3` refutes
`SfKissat10PrefixSemPack.prefix_to_meta7` on `kissatPrefixEnv ret k` for every `3 ≤ k ≤ 10`
because `String` is declared without `Char` (`StdStringPreludeOk` fails). -/
theorem obstruct_sfKissat10PrefixSemPack_meta7_ge3 (ret k : Nat) (h3 : 3 ≤ k) (hk : k ≤ 10) :
    ¬ ∃ Msem, SfMetaIndState7 (kissatPrefixBud ret k) (kissatPrefixBud ret k)
      (kissatPrefixEnv ret k) (kissatPrefixOc k) (kissatPrefixLkEnv ret k) Msem :=
  obstruct_sfMetaIndState7_kissatPrefix_ge3 ret k h3 hk

/-- **Formal Obstruction 4 (`obstruct_modeVNonIndWiring_kmF`):**
`MR 103`'s `SfKissat10ModeVNonIndWiring.kmF` universally quantifies over arbitrary `(ExtFrame,
kept)` without requiring `∀ bp ∈ kept, ∀ mF, ExtFrame mF → bp.2 ∈ mF`. For ANY `(rt, p)`
admitting two `MultiHeapInv rt` heaps with `live1 p = some (allocCap 8)` and `live2 p = none`,
instantiating `ExtFrame := emp` and `kept := [(8#64, p)]` refutes `kmF`! -/
theorem obstruct_modeVNonIndWiring_kmF {rt p : BitVec 64}
    {regs1 regs2 : List RegionEntry} {live1 live2 : AllocMap} {m1 m2 : Mem 64}
    (h1 : MultiHeapInv rt regs1 live1 m1) (h2 : MultiHeapInv rt regs2 live2 m2)
    (hl1 : live1 p = some (allocCap 8)) (hl2 : live2 p = none) :
    ¬ (∀ (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
      KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept)) := by
  intro hKm
  have hInst : KeepMetaOnFrame rt emp (SfScratchOwned (sfScratchOwn rt) [(8#64, p)]) :=
    hKm emp [(8#64, p)]
  have hEqEmp : Eq (∅ : Mem 64) = emp := funext fun m => propext (by rw [emp_iff]; exact eq_comm)
  have hm1 : (MultiHeapInv rt regs1 live1 ⋆ Eq (∅ : Mem 64) ⋆ emp) m1 := by
    rw [hEqEmp]; simpa only [sep_emp] using h1
  have hm2 : (MultiHeapInv rt regs2 live2 ⋆ Eq (∅ : Mem 64) ⋆ emp) m2 := by
    rw [hEqEmp]; simpa only [sep_emp] using h2
  have hPres : ∀ q c, live1 q = some c → q ∈ (∅ : Mem 64) → live2 q = some c := by
    intro q _ _ hq; simp at hq
  have hOwn1 : SfScratchOwned (sfScratchOwn rt) [(8#64, p)] m1 := by
    intro bp hbp
    simp only [List.mem_singleton] at hbp
    subst hbp
    exact ⟨regs1, live1, emp, by simpa [sep_emp] using h1, hl1⟩
  have hOwn2 := hInst (by rw [← hEqEmp]) hm1 hm2 hPres hOwn1
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn2 (8#64, p) List.mem_cons_self
  obtain ⟨_, h2Eq, _⟩ := sep_tighten_r (P := MultiHeapInv rt regs2 live2) (R := emp)
    (by simpa [sep_emp] using h2)
  obtain ⟨_, hAEq, _⟩ := sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split h2Eq hAEq
  rw [← hlvEq, hl2] at hlvA
  cases hlvA

/-- **Formal Obstruction 5 (`obstruct_modeVNonIndWiring_envWf3aStd_oddOps`):**
`MR 103`'s `SfKissat10ModeVNonIndWiring.envWf3aStd` claims `opsRaw.toNat % 8 = 0` from
`LkLiveHeapInvCore ⋆ lkAddDeclTcOpsMem opsRaw ... ⋆ lkEnvLiveMem ... ⋆ ExtFrame ⋆ F0`, even
though none of those predicates constrains `opsRaw.toNat % 8 = 0`. -/
theorem obstruct_modeVNonIndWiring_envWf3aStd_oddOps {rt pool envPtr st hooks ctxRaw opsRaw
    pChk pES pIP pDE pAI : BitVec 64} {lkenv : LkEnv} {H0 : LkHeapMap}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {RoFrame F0 : Mem 64 → Prop} {m3 : Mem 64}
    (hOdd : opsRaw.toNat % 8 ≠ 0)
    (hm3 : (LkLiveHeapInvCore rt H0 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
      lkEnvLiveMem H0 envPtr lkenv ⋆
      SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw RoFrame ⋆
      F0) m3) :
    ¬ (∀ (opsRaw' : BitVec 64) (m3' : Mem 64),
      (LkLiveHeapInvCore rt H0 ⋆
        lkAddDeclTcOpsMem opsRaw' pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        lkEnvLiveMem H0 envPtr lkenv ⋆
        SfDeclStepExtFrame StInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw' RoFrame ⋆
        F0) m3' →
      opsRaw'.toNat % 8 = 0) :=
  fun h => hOdd (h opsRaw m3 hm3)

end

private theorem envFoldN_append (Γ₀ : Env) (ss1 ss2 : List InductiveNestedWp2.EnvStep) :
    InductiveNestedWp2.envFold Γ₀ (ss1 ++ ss2) =
      InductiveNestedWp2.envFold (InductiveNestedWp2.envFold Γ₀ ss1) ss2 := by
  induction ss1 generalizing Γ₀ with
  | nil => rfl
  | cons a t ih => exact ih _

private theorem envFold_extract_quot_step {Γb : Env} {Ψ : CodeSpecEnv}
    {rt pool env : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkEnvAddQuotSpec
      (InductiveNestedWp2.cSpec Γb "lk_expr_eqv" [i64, i64, i64, i64] [i32])
      (InductiveNestedWp2.cSpec Γb "lk_env_add_const" [i64, i64, i64, i64] [i32])
      (InductiveNestedWp2.cSpec Γb "lk_env_find_rt" [i64, i64, i64, i64] [i64])
      (rt, pool, env, ()) m Q (fun _ _ _ _ => False)) :
    InductiveNestedWp2.cSpec
      (InductiveNestedWp2.envFold Γb ((lkQuotAddDeclCoreSteps Γb Ψ).take 22))
      "lk_env_add_quot" [i64, i64, i64] [i32] (rt, pool, env, ()) m Q (fun _ _ _ _ => False) := by
  let ss := lkQuotAddDeclCoreSteps Γb Ψ
  have hNot : "lk_env_add_quot" ∉ ((ss.take 22).drop 8).map (·.fn.name) := by
    dsimp only [ss, lkQuotAddDeclCoreSteps, List.take, List.drop, List.map]; decide
  have hsp : ss.take 22 = ss.take 7 ++
      ⟨lk_env_add_quot, fun _ => lkEnvAddQuotSpec
        (InductiveNestedWp2.cSpec Γb "lk_expr_eqv" [i64, i64, i64, i64] [i32])
        (InductiveNestedWp2.cSpec Γb "lk_env_add_const" [i64, i64, i64, i64] [i32])
        (InductiveNestedWp2.cSpec Γb "lk_env_find_rt" [i64, i64, i64, i64] [i64])⟩ ::
      (ss.take 22).drop 8 := by
    dsimp only [ss, lkQuotAddDeclCoreSteps, List.take, List.drop, List.append]; rfl
  dsimp only [InductiveNestedWp2.cSpec, InductiveNestedWp2.cCall]
  refine ⟨Q, ?_, fun _ _ hx => hx⟩
  change InductiveNestedWp2.envFold Γb (ss.take 22) "lk_env_add_quot" [i64, i64, i64] [i32]
    (rt, pool, env, ()) m Q (fun _ _ _ _ => False)
  rw [hsp, envFoldN_append]
  dsimp only [InductiveNestedWp2.envFold]
  rw [InductiveNestedWp2.envFold_notin _ _ _ _ _ hNot]
  dsimp only [InductiveNestedWp2.envBind]
  rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem quotInit1_mem_exists :
    ∃ (m : Mem 64) (R : Mem 64 → Prop),
      (cell (t := i32) (0x2000#64 + 32#64) 1#32 ⋆ cell64 (0x2000#64 + 48#64) 0#64 ⋆ R) m ∧
      0x2000#64 ∉ m := by
  let b1 : List UInt8 := Int.toBytes 4 ((toBits i32 (1#32 : BitVec 32)).setWidth 32).toInt
  let bMid : List UInt8 := List.replicate 12 0
  let b2 : List UInt8 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let m : Mem 64 := ((b1 ++ bMid) ++ b2).At (0x2000#64 + 32#64)
  have hl1 : b1.length = 4 := Int.toBytes_length 4 _
  have hlM : bMid.length = 12 := List.length_replicate
  have hl2 : b2.length = 8 := Int.toBytes_length 8 _
  have hAt : Eq (((b1 ++ bMid) ++ b2).At (0x2000#64 + 32#64)) m := rfl
  rw [eq_append_At (0x2000#64 + 32#64) (b1 ++ bMid) b2 (by simp [hl1, hlM, hl2]),
    eq_append_At (0x2000#64 + 32#64) b1 bMid (by simp [hl1, hlM])] at hAt
  have h16 : (0x2000#64 + 32#64) + BitVec.ofNat 64 (b1 ++ bMid).length = 0x2000#64 + 48#64 := by
    simp only [List.length_append, hl1, hlM]; decide
  rw [h16] at hAt
  have hSep : (cell (t := i32) (0x2000#64 + 32#64) 1#32 ⋆ cell64 (0x2000#64 + 48#64) 0#64 ⋆
      Eq (bMid.At ((0x2000#64 + 32#64) + BitVec.ofNat 64 b1.length))) m := by
    change ((cell (t := i32) (0x2000#64 + 32#64) 1#32 ⋆
      Eq (bMid.At ((0x2000#64 + 32#64) + BitVec.ofNat 64 b1.length))) ⋆
      cell64 (0x2000#64 + 48#64) 0#64) m at hAt
    fperm hAt
  have hReg : region (0x2000#64 + 32#64) 24 m :=
    ⟨(b1 ++ bMid) ++ b2, by simp [hl1, hlM, hl2], rfl⟩
  refine ⟨m, Eq (bMid.At ((0x2000#64 + 32#64) + BitVec.ofNat 64 b1.length)), hSep, ?_⟩
  intro hmem
  obtain ⟨i, hi, heq⟩ := (region_mem_iff hReg 0x2000#64).mp hmem
  have htn := congrArg BitVec.toNat heq.symm
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
  omega

private theorem lkEnvFullMem_head_mem {env es cap len tomb ver upEnv upGen : BitVec 64}
    {qi tl : BitVec 32} {m : Mem 64}
    (hm : lkEnvFullMem env es cap len tomb qi tl ver upEnv upGen m) : env ∈ m := by
  unfold lkEnvFullMem lkEnvStructMem at hm
  have hFront : (cell64 env es ⋆
      (cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆ cell64 (env + 24#64) tomb ⋆
        cell (t := i32) (env + 32#64) qi ⋆ cell (t := i32) (env + 36#64) tl ⋆
        cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) upEnv ⋆ cell64 (env + 56#64) upGen)) m := by
    fperm hm
  obtain ⟨mc, _, rfl, _, hc, _⟩ := sep_iff.mp hFront
  exact Std.ExtHashMap.mem_union_iff.mpr
    (Or.inl ((region_mem_iff (cell_to_region (b := 8) hc) env).mpr ⟨0, by decide, by simp⟩))

private theorem decodeEnvData_mem_head {d : LkDecodeEnvData} {st : DecodeSt} {env : BitVec 64}
    {m : Mem 64} (hm : d.mem st env m) : env ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  split at hm
  · exact lkEnvFullMem_head_mem hm.2.2
  · cases htok : d.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some allocSz =>
      rw [htok] at hm
      obtain ⟨_, _, hsep⟩ := hm
      have hF : (lkEnvFullMem env d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
          (lkEnvSlots d.es d.slots ⋆
            lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz)) m := by
        fperm hsep
      obtain ⟨me, _, rfl, _, hme, _⟩ := sep_iff.mp hF
      exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (lkEnvFullMem_head_mem hme))

public section

/-- **Formal Obstruction 7 (`obstruct_bucket2_hBodyImp`):**
`LkSfBucket2HookStepLeaf.hBodyImp` (`lkAddDeclFullBodySpec → asmAdExtSpec`) is **PROVABLY FALSE**
for EVERY `(Γext, Ψ, ro, Ψext)` satisfying `hΨm` and `hcs`!
Proof: take `decl = 9#64` (`.quotDecl`), `Q = fun _ _ => True`, and a `12`-byte memory `m` with
`cell32 (0x2000#64 + 32#64) 1#32 ⋆ cell64 (0x2000#64 + 48#64) 0#64` (`0x2000#64 ∉ m`). Compiled
`lk_env_add_decl.body` observes `quotInit = 1#32 ≠ 0#32` and returns `0#32` cleanly without
touching `0x2000#64`, whereas `lkEnvAddQuotSafeSpec` inside `lkEnvAddDeclExtSpec` requires
`LkDecodeEnvData.mem` at `0x2000#64` (forcing `0x2000#64 ∈ m`, contradiction)! -/
theorem obstruct_bucket2_hBodyImp (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (Ψext : CodeSpecEnv) (hΨm : ∀ ro', CodeSpecMono (Ψ ro'))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro)) :
    ¬ (∀ xs m Q,
      lkAddDeclFullBodySpec Γext Ψ ro xs m Q (fun _ _ _ _ => False) →
      lkEnvAddDeclExtSpec Ψext lkExprCheckStructuralSafeSpec lkEnvUpdateCleanSingleSafeSpec
        lkEnvAddQuotSafeSpec xs m Q (fun _ _ _ _ => False)) := by
  intro hBodyImp
  obtain ⟨m, Rm, hm, hNotMem⟩ := quotInit1_mem_exists
  let xs : Tup Val [i64, i64, i64, i64, i32, i64] :=
    (0x1000#64, 0#64, 0x2000#64, 9#64, 1#32, 0x3000#64, ())
  have hEntry : lkAddDeclFullEntrySpec Γext Ψ ro xs m (fun _ _ => True)
      (fun _ _ _ _ => False) := by
    dsimp only [lkAddDeclFullEntrySpec, xs]
    refine lkAddDeclIndFullEnv_enter_add_decl ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (by decide : ¬(0x1000#64 = 0#64 ∨ 0x2000#64 = 0#64 ∨ 9#64 = 0#64))]
    dsimp only [Env.QuotProofs.lkCps, lkObjTagSpec]
    rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)]
    rw [ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32)]
    rw [ite_eq_right (by decide : ¬(9#64 ≠ 9#64))]
    refine envFold_extract_quot_step ?_
    dsimp only [Env.QuotProofs.lkEnvAddQuotSpec, Env.QuotProofs.lkLeanEnvAddQuotSpec,
      Env.QuotProofs.lkCps]
    rw [ite_eq_right (by decide : ¬(0x1000#64 = 0#64 ∨ 0x2000#64 = 0#64))]
    refine ⟨1#32, 0#64, Rm, hm, ?_⟩
    rw [ite_eq_left (by decide : (1#32 &&& 1#32) ≠ 0#32)]
    dsimp only
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    dsimp only [lkExpectOkRcSpec]
    rw [ite_eq_right (by decide : ¬((if true then 0#32 else 0#32) ≠ 0#32))]
    trivial
  have hBody : lkAddDeclFullBodySpec Γext Ψ ro xs m (fun _ _ => True) (fun _ _ _ _ => False) :=
    lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs hEntry
  have hExt := hBodyImp xs m (fun _ _ => True) hBody
  dsimp only [lkEnvAddDeclExtSpec, lkCWrapVoidSpec, Env.QuotProofs.lkCps, lkLeanAddDeclExtSpec,
    xs] at hExt
  rw [ite_eq_right (by decide : ¬(0x1000#64 = 0#64 ∨ 0x2000#64 = 0#64 ∨ 9#64 = 0#64))] at hExt
  dsimp only [lkObjTagSpec] at hExt
  rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true)] at hExt
  rw [ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32)] at hExt
  rw [ite_eq_right (by decide : ¬(9#64 ≠ 9#64))] at hExt
  rcases hExt with ⟨d, st, rest, F, _, hmExt, _⟩
  obtain ⟨m12, mF, rfl, _, h12, _⟩ := sep_iff.mp hmExt
  obtain ⟨_, md, rfl, _, _, hmd⟩ := sep_iff.mp h12
  exact hNotMem (Std.ExtHashMap.mem_union_iff.mpr
    (Or.inl (Std.ExtHashMap.mem_union_iff.mpr (Or.inr (decodeEnvData_mem_head hmd)))))

/-! ## 3. Clean Habitable Mode-V Non-Inductive Wiring & Compiled SingleFile Bundles -/

/-- **Unconditional Core Mode-V Non-Inductive Wiring Bundle (`sfModeV_nonInd_wire_core_bundle`):**
discharges EVERY unconditionally true component of Mission Items 1–4 across ANY SingleFile module
chain satisfying `Sf5StageCanonDeps` with `Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1
L1Mod ro)` and `"lk_sf_corevm_exec_cb" ∈ L1Mod`:
1. `hCoreVm`, `hΨm` (`CodeSpecMono (sfModeVNonIndPsi ... ro)`), `sfCbOnlyRo_conforms` (`hcs` with
   `0` mocks), `sfModeVRealCompiledPsi` (`CodeSpecMono` + `CodeSpecAll` + `CodeSpec.Conforms` of
   `609`-fn `sfAddDeclWpFold`), and `CodeSpecLe` embeddings of `sf3bAdCode` & `sf3bAdCodeWithNb`;
2. `AddDeclCoreExtCompat sfModeVWireExtEnv` + `3/3` `lkSfRtLiveMod` realization;
3. Full-`ro` compiled `lk_env_add_decl` entry-to-body soundness
   (`sfModeVWire_entry_to_body_fullRo`) + `lkSfCheckDeclHooksSpec` lift + `3/3` add-decl leaf
   membership (`sf3b_has_uncondLeaf2DeclSpec`);
4. `KeepMetaOnFrame` on `[(216#64, st)]` + `lkDeclPinOn = false` across ALL `10/10` decls of both
   `bs_kissat_decls` and `kissat10MkDecls 20 20`;
5. Complete `0`-hypothesis `SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20)`! -/
theorem sfModeV_nonInd_wire_core_bundle {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name) :
    let Ψmv := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2
    let Ψrc := sfModeVRealCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2
    (∀ ro', CodeSpecMono (Ψmv ro')) ∧
    CodeSpec.Conforms (sfCbOnlyRo ro)
      (lkAddDeclIndFullEnv sfModeVWireExtEnv Ψmv (sfCbOnlyRo ro)) (Ψmv (sfCbOnlyRo ro)) ∧
    (CodeSpecMono (Ψrc ro) ∧ CodeSpecAll (Ψrc ro) ∧
      CodeSpecLe (Ψmv ro) (Ψrc ro) ∧
      CodeSpec.Conforms ro (sfAddDeclWpFold ro (Ψrc ro)) (Ψrc ro)) ∧
    (CodeSpecLe (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) (Ψmv ro) ∧
      CodeSpecLe (sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2
        [bvSolveVerifiedBin] ro) (Ψmv ro)) ∧
    AddDeclCoreExtCompat sfModeVWireExtEnv ∧
    (∀ xs m Q,
      lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => Ψmv ro) ro xs m Q
        (fun _ _ _ _ => False) →
      lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => Ψmv ro) ro xs m Q
        (fun _ _ _ _ => False)) ∧
    (∀ xs m Q,
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec sfModeVWireExtEnv (fun _ => Ψmv ro) ro) xs m Q
        (fun _ _ _ _ => False) →
      lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec sfModeVWireExtEnv (fun _ => Ψmv ro) ro) xs m Q
        (fun _ _ _ _ => False)) ∧
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) ∧
    (∀ rt pool envPtr st hooks ctxRaw opsRaw RoFrame,
      KeepMetaOnFrame rt
        (SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
          RoFrame)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, st)])) ∧
    (∀ (idx : Nat) (decl : LkDecl), bs_kissat_decls[idx]? = some decl → lkDeclPinOn decl = false) ∧
    (∀ (idx : Nat) (decl : LkDecl), (kissat10MkDecls 20 20)[idx]? = some decl →
      lkDeclPinOn decl = false) ∧
    SfKissat10PrefixSemPackClean (kissat10ExactPrefixInv 20) :=
  ⟨fun ro' => sfModeVNonIndPsi_mono deps hCoreVm ro',
   sfCbOnlyRo_conforms (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2) ro,
   ⟨sfModeVRealCompiledPsi_mono L1Mod L2PlainMod L2Mod semL2Plain semL2 ro,
    sfModeVRealCompiledPsi_all L1Mod L2PlainMod L2Mod semL2Plain semL2 ro,
    sfModeVNonIndPsi_le_realCompiledPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro,
    sfModeVRealCompiledPsi_conforms_fold L1Mod L2PlainMod L2Mod semL2Plain semL2 ro⟩,
   ⟨sf3bAdCode_le_modeVNonIndPsi deps ro,
    sf3bAdCodeWithNb_le_modeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro⟩,
   sfModeVWireExtEnv_compat,
   sfModeVWire_entry_to_body_fullRo _ (sfModeVNonIndPsi_mono deps hCoreVm ro) ro,
   sfModeVWire_checkDeclHooks_entry_to_body_fullRo _ (sfModeVNonIndPsi_mono deps hCoreVm ro) ro,
   sf3b_has_uncondLeaf2DeclSpec deps true ro hL1Le,
   sfModeVWire_keepMetaOnFrame_st216,
   fun (_ : Nat) _ hAt => sfModeVWire_noQuot_bsKissat hAt,
   fun (_ : Nat) _ hAt => sfModeVWire_noQuot_mkDecls 20 20 hAt,
   sfKissat10PrefixSemPackClean_uncond⟩

/-- **Clean Habitable Mode-V Non-Inductive Wiring Residual (`SfModeVNonIndWiringClean`):**
exact residual TC/Mode-V compiled slots remaining AFTER unconditionally discharging `hCoreVm`,
`Γext := sfModeVWireExtEnv` (`ext3a`), `Ψ := sfModeVNonIndPsi` (`hΨm` + `sfCbOnlyRo_conforms` +
`entry_to_body_fullRo`), `kmF` (scoped to `[(216#64, st)]`), `noQuot` (`lkDeclPinOn = false`),
and `SfKissat10PrefixSemPackClean` (`MR 105`), fixing every formal obstruction found in `MR 103`!
-/
structure SfModeVNonIndWiringClean
    (L1Mod L2PlainMod L2Mod : Module) (semL2Plain semL2 : Env → Env) (ro : RoState)
    (Γcb : Env) (Ψtc : CodeSpecEnv) (rt pool envPtr : BitVec 64) : Prop where
  hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
    (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  cbBridge_mkDecls : ∀ (idx : Nat) (decl : LkDecl) (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
    idx < (kissat10MkDecls 20 20).length → (kissat10MkDecls 20 20)[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    ∃ addrs : LkTcCallbackAddrs,
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      ∀ (H0 : LkHeapMap) (st opsRaw : BitVec 64) (Roots : BitVec 64 → Prop)
        (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
        (∀ bp ∈ kept, ∀ mF, ExtFrame mF → bp.2 ∈ mF) →
        ∃ okVal, LkDeclLevelsBound InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
            okVal decl ∧
          SfCtxWfCbBridgeH InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
            (kissatPrefixOc idx) okVal ro
            (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) Γcb
            rt pool st envPtr opsRaw addrs H0 Roots ExtFrame
            (SfScratchOwned (sfScratchOwn rt) kept) (kissatPrefixLkEnv 20 idx)
            (lkDeclLevelParams decl) false
  modeVAccel_at : ∀ (idx : Nat) (decl : LkDecl) {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV),
    idx < (kissat10MkDecls 20 20).length → (kissat10MkDecls 20 20)[idx]? = some decl →
    (∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU) →
    SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) →
    ∃ Ψmv, CodeSpecLe Ψmv
        (sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) ∧
      SfStrictModeVAccelSound cfg Ψmv

/-- **Clean Mode-V `WithNb` + `MR 90` + `MR 67` + `MR 105` Transfer
(`sfModeV_withNb_allClosed_and_tcOps_clean`):**
from `SfModeVNonIndWiringClean`, derives `SfStrictModeVAllClosedBundle` on `sfModeVNonIndPsi`,
`732`-fn `sfMasterTcIndCbClosedEnv ≤ sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` realization on BOTH
`sf3bAdCodeWithNb` and `sfModeVNonIndPsi`, `bvSolveVerifiedBin` `ModuleOk` + `nativeBinRcSpecCore`,
and `sf3b_has_uncondLeaf2DeclSpec` (`MR 76 + 98 + 106`)! -/
theorem sfModeV_withNb_allClosed_and_tcOps_clean
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hCoreVm : "lk_sf_corevm_exec_cb" ∈ L1Mod.fns.map Fn.name)
    {Γcb : Env} {Ψtc : CodeSpecEnv} {rt pool envPtr : BitVec 64}
    (W : SfModeVNonIndWiringClean L1Mod L2PlainMod L2Mod semL2Plain semL2 ro Γcb Ψtc
      rt pool envPtr)
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    {idx : Nat} {decl : LkDecl} (hLt : idx < (kissat10MkDecls 20 20).length)
    (hAt : (kissat10MkDecls 20 20)[idx]? = some decl)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    {v : Nat → Nat} {okV : List LkName → Prop}
    (cfg : SfUnifiedTcCfg InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx) v okV)
    (hMeta : SfUnifiedCicMeta InBound8 (kissatPrefixBud 20 idx) (kissatPrefixEnv 20 idx)
      (kissatPrefixOc idx) (kissatPrefixLkEnv 20 idx)) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    let Ψall := sfModeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
    SfStrictModeVAllClosedBundle ro cfg Ψall ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X ∧
        Ψall addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X ∧
        Ψall addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (sfUncondLeaf2DeclSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro) := by
  obtain ⟨Ψmv, hLeMv, hAccel⟩ := W.modeVAccel_at idx decl cfg hLt hAt hNotInd hMeta
  have hMvBv := sfStrict_modeV_bvSolveCb8_to_sfModeVAdCodeWithNb deps ro hCoreVm cfg hMeta hLeMv
    hAccel
  have h4nb := sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc
    W.hL2 W.hL2Asm (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT)
    (pD := pD) (indCtxRaw := indCtxRaw) hAd
  have hLeUnion := sf3bAdCodeWithNb_le_modeVNonIndPsi L1Mod L2PlainMod L2Mod semL2Plain semL2 ro
  exact ⟨hMvBv.1,
    sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc W.hL2 W.hL2Asm,
    ⟨fun xs m Q X h => ⟨h4nb.1 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.1 xs m Q X h)⟩,
     fun xs m Q X h => ⟨h4nb.2.1 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.2.1 xs m Q X h)⟩,
     fun xs m Q X h => ⟨h4nb.2.2.1 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.2.2.1 xs m Q X h)⟩,
     fun xs m Q X h => ⟨h4nb.2.2.2 xs m Q X h, hLeUnion _ _ _ xs m Q X (h4nb.2.2.2 xs m Q X h)⟩⟩,
    hMvBv.2,
    sf3b_has_uncondLeaf2DeclSpec deps true ro hL1Le⟩

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfModeVWire_noQuot_mkDecls
#assert_std3 crMetaBaseWfB_kissatPrefix_anyV
#assert_std3 kissat10_decl10_modeV_eval_uncond
#assert_std3 SfKissat10PrefixSemPackClean
#assert_std3 sfKissat10PrefixSemPackClean_uncond
#assert_std3 obstruct_sfKissat10PrefixSemPack_kissat10ModeV
#assert_std3 obstruct_sfKissat10PrefixSemPack_kissat10Exact
#assert_std3 obstruct_sfKissat10PrefixSemPack_meta7_ge3
#assert_std3 obstruct_modeVNonIndWiring_kmF
#assert_std3 obstruct_modeVNonIndWiring_envWf3aStd_oddOps
#assert_std3 obstruct_bucket2_hBodyImp
#assert_std3 sfModeV_nonInd_wire_core_bundle
#assert_std3 SfModeVNonIndWiringClean
#assert_std3 sfModeV_withNb_allClosed_and_tcOps_clean

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVNonIndWireTop
