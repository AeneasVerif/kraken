/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Arena
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndCustom
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvRecIndGen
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
# Wave-E6 Final Bucket-2 Convergence Capstone (`SingleFile/UnivTcSnapKissatFinalTop`)

Arch-free (`0` ISA imports `#eval`, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` `#assert_std3`, `0` `sorry`) capstone unifying ALL `16` merged Bucket-2 stacks (`#67..#90`):

1. **Universal `#79 GEnvInd + #81 GEnvRecInd + #69 CrMetaBaseWfB + #82 TcCtxWfMetaB` Chain Step:**
   - `gEnvIndState_to_crMetaBaseWfB` & `gEnvIndState_to_tcCtxWfMetaB_and_finalMetaPack`,
   - `gEnvIndState_addNat`: lifts `#81` recursive `vNatDecl.addInduct` into `#79` `GEnvIndState`,
   - `SfGEnvIndRecChainStep` / `SfGEnvIndRecChain` &
     `sfGEnvIndRec_chain_step_to_crMetaBaseWfB_and_tcCtxWfMetaB` (`addAx`, `addThm`, `addOpaque`,
     `addDefn`, `addQuot`, `addCustomInduct`, `addNat`).
2. **`#87 KissatGEnv + #90 TcEnvBridge → #77 LoopCastB7` Closed Mode-V `WithNb` Arena Convergence:**
   - `sfTcSnapKissat10_crNorm_and_policy_closed`: `0`-hyp `#87 + #90` convergence theorem,
   - `sfTcSnapKissat10_modeV_withNb_castB7_closed` &
     `sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`: plug `#87 + #90` directly into `#77`'s
     Mode-V `withNb` arena driver on `#[bs_kissat, mv_kissat]` + `[bvSolveVerifiedBin]` (`0` policy
     or domain-check hyps!) with `732`-fn `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4`
     `lk_sf_ad_*` on `sf3bAdCodeWithNb`, `bvSolveVerifiedBin` `ModuleOk`, and `#87` `envKissat10`.
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open Core.Spec Env.Spec Spec Spec.Model Spec.TcEnvMetaCastCore
open SingleFile.Decode SingleFile.Kernel SingleFile.FullWpPlain SingleFile.FullWpL2Api
open SingleFile.FullWpCanon hiding sfCanonΓ_of_L1
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpOps
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaTotalSafetyWpBase
open SingleFile.UnivArenaTotalSafetyWpLoop SingleFile.UnivSingleFileModeVWp
open SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcEnvBridgeKissatPol
open SingleFile.UnivTcEnvBridgeTop SingleFile.UnivTcSnapKissatFinalBase
open SingleFile.UnivMetaIndPreserveStepCore SingleFile.UnivMetaIndPreserveCrWf
open SingleFile.UnivMetaHStr2Bounds SingleFile.UnivMetaCrNormCastBase
open SingleFile.UnivMetaCrNormGlue SingleFile.UnivMetaCrNormSoundBase
open SingleFile.UnivTcCicUnifiedWpBase SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcFullAssemblyWpTop SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcCbUnifiedBase
open SingleFile.UnivModeVAccelStrictUnfold SingleFile.UnivTcCtxWfTop SingleFile.UnivAddDeclIndWp
open SingleFile.UnivAddDeclIndWpBase SingleFile.ByteSemBridge SingleFile.NativeBinWp
open SingleFile.NativeBinMulti SingleFile.UnivNativeBinSlabIndepBitblast
open SingleFile.UnivCanonAxiomsWpBase SingleFile.UnivPolicyEnforceWpBase
open SingleFile.UnivSingleFileTopWp SingleFile.UnivKissatGEnvTrEnv SingleFile.UnivKissatGEnvWitness
open Runtime.Spec (LkHeapMap)
open Env.DeclCicBridge (EnvFreshAligned)
open Env.InductiveCicBridge (LkTcCallbackAddrs)
open Spec.Cert (vNatDecl)
open Spec.Consistency (boundedHierarchy8)
open Spec.TcEnvMetaCastInv (DefEqsLamInvCastB)
open TypeChecker.EngineWpState (SpecMono lkTcEnvVerTag)
open SingleFile.KissatWitness
  (bs_kissat bs_kissat_decls mv_kissat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
open SingleFile.UnivDecodeSpec (sfDecodeFilePure)
open SingleFile.UnivMetaCicBase (NoMultiFieldStruct)
open SingleFile.UnivMetaIndPreserveBase (InBound7 InBound8 WFStd3CastB7 NoZeroIndexOneCtor)
open SingleFile.UnivTcCtxWfMetaBBase (SfCtxWfTcMetaBundleB)
open SingleFile.UnivLoopCastB7Base
  (SfMetaInd7GEnvExtraInv SfBytesSoundCastB7Ext SfStreamSoundCastB7Ext
   SfLoopStepSoundCastB7Step SfLoopStepSoundPrefixGuided)
open SingleFile.UnivLoopCastB7Arena
  (lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked
   lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked)
open SingleFile.UnivKissatGEnvEnv
  (budKissat10 envKissat10 ocKissat10 vNameKissatUnsatOk vNameEvalNativeBinRc vThmTy vEvalBinVal
   vEvalBinTy kissatSymNat)
open SingleFile.UnivGEnvIndBase (AmbientExt GTagSpec GEnvIndState gApps gApps_cons gApps_nil)
open SingleFile.UnivGEnvIndDecl
  (HasTypeSynB DefnRhsSynOk canonLevels canonLevels_eq_wf canonLevels_spec
   vLevel_listEquiv_length gEnvIndState_addAx gEnvIndState_addThm gEnvIndState_addOpaque
   gEnvIndState_addDefn)
open SingleFile.UnivGEnvIndQuotStep (QuotBudOk gApps_empty not_mem_empty_gSortCar gApp_gType)
open SingleFile.UnivGEnvIndQuotTop (gEnvIndState_addQuot)
open SingleFile.UnivGEnvIndCustom
  (InductPluginSpec not_indTy_of_nonSort vName_ne_str1 gEnvIndState_addCustomInduct)
open SingleFile.UnivGEnvRecIndCore (gIndTag)
open SingleFile.UnivGEnvRecIndNatBase
  (natRecTyB natIotaZeroDfB natIotaSuccDfB gNatZero gNatType gTag_gNatType gNatSuccVal
   gNatRecVal gNatRecVal_congr)
open SingleFile.UnivGEnvRecIndNat
  (vNat_names_ne vNatDecl_addInduct_const_eq vNatDecl_addInduct_defeqs_iff gNatExtendM
   gEnvModelOn_addNat defEqsSynInvB_addNat defEqsLamInvCastB_of_synInvB)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcSnapKissatFinalTop leaked arch imports: {arch.toList}"

/-! ## Private Helpers for `#79 GEnvInd + #81 GEnvRecInd` `Nat` Model Transfer -/

private def ExprConstEq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M1 M2 : VName → List VLevel → H.Val) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const c ls => M1 c ls = M2 c ls
  | .app f a | .lam f a | .forallE f a => ExprConstEq H M1 M2 f ∧ ExprConstEq H M1 M2 a

private theorem gEval_eq_of_exprConstEq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} :
    ∀ (e : VExpr) (ρ : List H.Val), ExprConstEq H M1 M2 e →
      gEval H bud env U v M1 ρ e = gEval H bud env U v M2 ρ e
  | .bvar _, _, _ | .sort _, _, _ => rfl
  | .const _ _, _, h => h
  | .app f a, ρ, ⟨hf, ha⟩ => by
      simp only [gEval, gEval_eq_of_exprConstEq H bud env U v f ρ hf,
        gEval_eq_of_exprConstEq H bud env U v a ρ ha]
  | .lam A b, ρ, ⟨hA, hb⟩ => by
      simp only [gEval, gEval_eq_of_exprConstEq H bud env U v A ρ hA]
      exact gLam_congr H bud env U v fun x _ => gEval_eq_of_exprConstEq H bud env U v b (x :: ρ) hb
  | .forallE A B, ρ, ⟨hA, hB⟩ => by
      simp only [gEval, gEval_eq_of_exprConstEq H bud env U v A ρ hA]
      exact gPi_congr H bud env U v fun x _ => gEval_eq_of_exprConstEq H bud env U v B (x :: ρ) hB

private theorem gTypeSem_iff_of_exprConstEq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} :
    ∀ (e : VExpr) (ρ : List H.Val), ExprConstEq H M1 M2 e →
      (GTypeSem H bud env U v M1 ρ e ↔ GTypeSem H bud env U v M2 ρ e)
  | .forallE A B, ρ, ⟨hA, hB⟩ => by
      simp only [GTypeSem, gEval_eq_of_exprConstEq H bud env U v A ρ hA]
      exact ⟨fun ⟨u, hu, hB0, hAm, hF⟩ => ⟨u, hu, hB0, hAm, fun x hx =>
        (gTypeSem_iff_of_exprConstEq H bud env U v B (x :: ρ) hB).mp (hF x hx)⟩,
        fun ⟨u, hu, hB0, hAm, hF⟩ => ⟨u, hu, hB0, hAm, fun x hx =>
          (gTypeSem_iff_of_exprConstEq H bud env U v B (x :: ρ) hB).mpr (hF x hx)⟩⟩
  | .sort _, _, _ => Iff.rfl
  | .bvar _, ρ, h | .const _ _, ρ, h | .app _ _, ρ, h | .lam _ _, ρ, h => by
      simp only [GTypeSem, gEval_eq_of_exprConstEq H bud env U v _ ρ h]

private theorem gSpineSyn_iff_of_exprConstEq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M1 M2 : VName → List VLevel → H.Val} :
    ∀ (e : VExpr) (ρ : List H.Val) (Δ σ : List VExpr), ExprConstEq H M1 M2 e →
      (gSpineSyn H bud env U v M1 ρ e Δ σ ↔ gSpineSyn H bud env U v M2 ρ e Δ σ)
  | .forallE A B, ρ, Δ, σ, ⟨hA, hB⟩ => by
      simp only [gSpineSyn, gEval_eq_of_exprConstEq H bud env U v A ρ hA,
        gEval_eq_of_exprConstEq H bud env U v (.forallE A B) ρ ⟨hA, hB⟩]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun pre Δ' x ea hcc hx hea =>
        (gSpineSyn_iff_of_exprConstEq H bud env U v B (x :: ρ) Δ'
          (ea :: σ.map (·.liftN pre.length 0)) hB).mp (h3 pre Δ' x ea hcc hx hea)⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun pre Δ' x ea hcc hx hea =>
          (gSpineSyn_iff_of_exprConstEq H bud env U v B (x :: ρ) Δ'
            (ea :: σ.map (·.liftN pre.length 0)) hB).mpr (h3 pre Δ' x ea hcc hx hea)⟩⟩
  | .bvar _, ρ, _, _, h | .sort _, ρ, _, _, h | .const _ _, ρ, _, _, h
  | .app _ _, ρ, _, _, h | .lam _ _, ρ, _, _, h => by
      simp only [gSpineSyn, gEval_eq_of_exprConstEq H bud env U v _ ρ h]

private theorem exprConstEq_of_hasConst {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool}
    (hAgree : ∀ c ls, p c = false → M1 c ls = M2 c ls) :
    ∀ (e : VExpr), e.hasConst p = false → ExprConstEq H M1 M2 e
  | .bvar _, _ | .sort _, _ => trivial
  | .const c ls, hc => hAgree c ls hc
  | .app f a, hc | .lam f a, hc | .forallE f a, hc => by
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc
      exact ⟨exprConstEq_of_hasConst H hAgree f hc.1, exprConstEq_of_hasConst H hAgree a hc.2⟩

private theorem vExpr_hasConst_mono {p q : VName → Bool} (hpq : ∀ c, p c = false → q c = false) :
    ∀ (e : VExpr), e.hasConst p = false → e.hasConst q = false
  | .bvar _, _ | .sort _, _ => rfl
  | .const c _, hc => hpq c hc
  | .app f a, hc | .lam f a, hc | .forallE f a, hc => by
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hc ⊢
      exact ⟨vExpr_hasConst_mono hpq f hc.1, vExpr_hasConst_mono hpq a hc.2⟩

private theorem vNat_fresh_ne {env0 : Spec.VEnv} {c : VName} {ci : VConstant}
    (hfN : env0.constants vNameNat = none) (hfZ : env0.constants vNameNatZero = none)
    (hfS : env0.constants vNameNatSucc = none) (hfR : env0.constants vNameNat.mkRec = none)
    (hc : env0.constants c = some ci) :
    c ≠ vNameNat ∧ c ≠ vNameNatZero ∧ c ≠ vNameNatSucc ∧ c ≠ vNameNat.mkRec :=
  ⟨fun h => (by subst h; rw [hfN] at hc; cases hc),
   fun h => (by subst h; rw [hfZ] at hc; cases hc),
   fun h => (by subst h; rw [hfS] at hc; cases hc),
   fun h => (by subst h; rw [hfR] at hc; cases hc)⟩

private theorem vNat_le_addInduct {env0 : Spec.VEnv}
    (hfN : env0.constants vNameNat = none) (hfZ : env0.constants vNameNatZero = none)
    (hfS : env0.constants vNameNatSucc = none) (hfR : env0.constants vNameNat.mkRec = none) :
    env0.LE (vNatDecl.addInduct env0) :=
  ⟨fun c ci hc => by
     obtain ⟨h1, h2, h3, h4⟩ := vNat_fresh_ne hfN hfZ hfS hfR hc
     rw [vNatDecl_addInduct_const_eq]; simp [h1, h2, h3, h4, hc],
   fun df hd => (vNatDecl_addInduct_defeqs_iff env0 df).mpr (Or.inl hd)⟩

private theorem envClosed_addNat {env0 : Spec.VEnv} (hcl : env0.Closed) :
    (vNatDecl.addInduct env0).Closed := by
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [vNatDecl_addInduct_const_eq] at hc
    repeat' split at hc
    all_goals first | exact hcl.1 c ci hc | (injection hc with h; subst h; constructor <;>
      simp [natRecTyB, VExpr.LevelWF, VLevel.WF, VExpr.ClosedN])
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hd with h0 | rfl | rfl
    · exact hcl.2 df h0
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [natIotaZeroDfB, VExpr.LevelWF, VLevel.WF, VExpr.ClosedN]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp [natIotaSuccDfB, VExpr.LevelWF, VLevel.WF, VExpr.ClosedN]

private theorem envUsesOnlyDeclared_addNat {env0 : Spec.VEnv} (hUses0 : EnvUsesOnlyDeclared env0)
    (hfN : env0.constants vNameNat = none) (hfZ : env0.constants vNameNatZero = none)
    (hfS : env0.constants vNameNatSucc = none) (hfR : env0.constants vNameNat.mkRec = none) :
    EnvUsesOnlyDeclared (vNatDecl.addInduct env0) := by
  obtain ⟨hneNZ, hneNS, hneNR, hneZS, hneZR, hneSR⟩ := vNat_names_ne
  have hle := vNat_le_addInduct hfN hfZ hfS hfR
  have hNone : ∀ c, (env0.constants c).isNone = false →
      ((vNatDecl.addInduct env0).constants c).isNone = false := fun c hc => by
    cases h0 : env0.constants c with
    | none => simp [h0] at hc | some ci => rw [hle.1 c ci h0]; rfl
  have hcN : ((vNatDecl.addInduct env0).constants vNameNat).isNone = false := by
    simp [vNatDecl_addInduct_const_eq, hneNZ, hneNS, hneNR]
  have hcZ : ((vNatDecl.addInduct env0).constants vNameNatZero).isNone = false := by
    simp [vNatDecl_addInduct_const_eq, hneZS, hneZR]
  have hcS : ((vNatDecl.addInduct env0).constants vNameNatSucc).isNone = false := by
    simp [vNatDecl_addInduct_const_eq, hneSR]
  have hcR : ((vNatDecl.addInduct env0).constants vNameNat.mkRec).isNone = false := by
    simp [vNatDecl_addInduct_const_eq]
  refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
  · rw [vNatDecl_addInduct_const_eq] at hc
    repeat' split at hc
    all_goals first
      | exact vExpr_hasConst_mono hNone _ (hUses0.1 c ci hc)
      | (injection hc with h; subst h; simp [natRecTyB, VExpr.hasConst, hcN, hcZ, hcS])
  · rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hd with h0 | rfl | rfl
    · obtain ⟨hL, hR, hT⟩ := hUses0.2 df h0
      exact ⟨vExpr_hasConst_mono hNone _ hL, vExpr_hasConst_mono hNone _ hR,
        vExpr_hasConst_mono hNone _ hT⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp [natIotaZeroDfB, VExpr.hasConst, hcN, hcZ, hcS, hcR]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [natIotaSuccDfB, VExpr.hasConst, hcN, hcZ, hcS, hcR]

private theorem vNat_nonInd_cases {env0 : Spec.VEnv} {decl' : VInductDecl} {d : Nat}
    {hd : d < decl'.types.length}
    (hc : (vNatDecl.addInduct env0).constants (decl'.types[d]'hd).name =
      some ⟨decl'.uvars, decl'.indTypeExpr (decl'.types[d]'hd)⟩) :
    ((decl'.types[d]'hd).name = vNameNat ∧
      (⟨0, .sort (.succ .zero)⟩ : VConstant) =
        ⟨decl'.uvars, decl'.indTypeExpr (decl'.types[d]'hd)⟩) ∨
    env0.constants (decl'.types[d]'hd).name =
      some ⟨decl'.uvars, decl'.indTypeExpr (decl'.types[d]'hd)⟩ := by
  rw [vNatDecl_addInduct_const_eq] at hc
  split at hc
  · injection hc with h
    have hE := (VConstant.mk.inj h).2
    exact False.elim (not_indTy_of_nonSort (decl := decl') (d := d) (hd := hd)
      (bs := [.forallE (.const vNameNat []) (.sort (.param 0)),
        .app (.bvar 0) (.const vNameNatZero []),
        .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))),
        .const vNameNat []])
      (body := .app (.bvar 3) (.bvar 0)) (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)
      (by simpa [natRecTyB, VExpr.foralls] using hE))
  · split at hc
    · injection hc with h
      exact False.elim (not_indTy_of_nonSort (decl := decl') (d := d) (hd := hd)
        (bs := [.const vNameNat []]) (body := .const vNameNat [])
        (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)
        (by simpa [VExpr.foralls] using (VConstant.mk.inj h).2))
    · split at hc
      · injection hc with h
        exact False.elim (not_indTy_of_nonSort (decl := decl') (d := d) (hd := hd)
          (bs := []) (body := .const vNameNat [])
          (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)
          (by simpa [VExpr.foralls] using (VConstant.mk.inj h).2))
      · split at hc
        · rename_i hNm; injection hc with h; exact Or.inl ⟨hNm, h⟩
        · exact Or.inr hc

public section

/-! ## 1. Universal `#79 GEnvInd + #81 GEnvRecInd + #69 CrMetaBaseWfB + #82 TcCtxWfMetaB` Chain
Step Convergence -/

/-- Unconditional `#79 GEnvIndState → #69 CrMetaBaseWfB` projection (`0` extra hyps!). -/
theorem gEnvIndState_to_crMetaBaseWfB {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i) : CrMetaBaseWfB InBound bud env v :=
  crMetaBaseWfB_of_gEnvModel H S.closed hvPos (S.to_gEnvModel hvPos) S.syn_inv
    (fun hwf hInd hPi hI => S.to_pi_ind_disj hvPos hwf hInd hPi hI)
    (fun hwf hInd hI => S.to_sort_ind_disj hvPos hwf hInd hI)
    (fun hwf hQI ha1 hr1 ha2 hr2 hx1 hx2 => S.to_quot_inj hvPos hwf hQI ha1 hr1 ha2 hr2 hx1 hx2)
    (fun hwf hDfs hcI hP1 hI1 hP2 hI2 hps hix hx1 hx2 =>
      S.to_ind_inj hvPos hwf hDfs hcI hP1 hI1 hP2 hI2 hps hix hx1 hx2)

/-- Direct `#79 + #69 + #82 + #67/#78/#89` master discharge from `GEnvIndState` +
`SfMetaIndState7`. -/
theorem gEnvIndState_to_tcCtxWfMetaB_and_finalMetaPack
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {ro : RoState} {Ψ : CodeSpecEnv} {Γcb : Env}
    {rt pool st envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (SG : GEnvIndState boundedHierarchy8 bud env)
    (S7 : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    CrMetaBaseWfB InBound8 bud env v ∧
    SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψ) (rt := rt) (envPtr := envPtr)
      (opsPtr := opsPtr) (addrs := addrs) (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame)
      (KeepMeta := KeepMeta) (lpsDecl := lpsDecl) (pinOn := pinOn) cfg := by
  have hPack := sfTcFinalMetaPack_of_state7_crMetaBaseWfB hΨM S7 hvPos (SG.to_gEnvModel hvPos)
    SG.syn_inv hnm hNZI hnoEta (fun _ hv0 => gEnvIndState_to_crMetaBaseWfB SG hv0) hModeV hCb
  exact ⟨gEnvIndState_to_crMetaBaseWfB SG hvPos, hPack.1, hPack.2⟩

/-- Bridge `#79` `UnivGEnvIndBase.GEnvModelOn` → `#81` `UnivGEnvRecIndCore.GEnvModelOn`. -/
theorem gEnvIndModelOn_to_recModelOn {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud0 budA : VBudget} {env0 envA : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val} (hAmb : AmbientExt bud0 env0 budA envA)
    (hM : UnivGEnvIndBase.GEnvModelOn H budA envA env0 U v M) :
    UnivGEnvRecIndCore.GEnvModelOn H budA envA env0 bud0 U v M where
  const_congr := fun hc h1 h2 hw1 hw2 hleq hok =>
    hM.const_congr hc h1 h2 hw1 hw2 hleq ((hAmb.const_iff _ _ _ hc).mpr hok)
  const_ok := fun hc hl hw hok => hM.const_ok hc hl hw ((hAmb.const_iff _ _ _ hc).mpr hok)
  defeq_ok := fun hd hl hw hok => hM.defeq_ok hd hl hw ((hAmb.defeq_iff _ _ hd).mpr hok)

/-- Preconditions for extending `#79 GEnvIndState H bud0 env0` with `#81` recursive `vNatDecl`. -/
structure SfGEnvAddNatPre (InBound : Nat → Prop) (bud0 bud1 : VBudget) (env0 : Spec.VEnv) :
    Prop where
  subC : ∀ c us, bud0.okConst c us → bud1.okConst c us
  subD : ∀ df us, bud0.okDefEq df us → bud1.okDefEq df us
  oldC : ∀ c us, c ≠ vNameNat → c ≠ vNameNatZero → c ≠ vNameNatSucc → c ≠ vNameNat.mkRec →
    bud1.okConst c us → bud0.okConst c us
  oldD : ∀ df us, df ≠ natIotaZeroDfB → df ≠ natIotaSuccDfB →
    bud1.okDefEq df us → bud0.okDefEq df us
  freshN : env0.constants vNameNat = none
  freshZ : env0.constants vNameNatZero = none
  freshS : env0.constants vNameNatSucc = none
  freshR : env0.constants vNameNat.mkRec = none
  inBound2 : InBound 2
  okN : bud1.okConst vNameNat []
  okZ : bud1.okConst vNameNatZero []
  okS : bud1.okConst vNameNatSucc []
  recOk : ∀ k, bud1.okConst vNameNat.mkRec [k] →
    InBound (k + 1) ∧ bud1.okDefEq natIotaZeroDfB [k] ∧ bud1.okDefEq natIotaSuccDfB [k]
  iotaZOk : ∀ k, bud1.okDefEq natIotaZeroDfB [k] →
    InBound (k + 1) ∧ bud1.okConst vNameNat.mkRec [k] ∧ bud1.okDefEq natIotaSuccDfB [k]
  iotaSOk : ∀ k, bud1.okDefEq natIotaSuccDfB [k] →
    InBound (k + 1) ∧ bud1.okConst vNameNat.mkRec [k] ∧ bud1.okDefEq natIotaZeroDfB [k]

/-- Universal `#79 + #81` recursive-`Nat` extension lifting `vNatDecl.addInduct` into
`GEnvIndState`. -/
theorem gEnvIndState_addNat {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud0 bud1 : VBudget} {env0 : Spec.VEnv} (S : GEnvIndState H bud0 env0)
    (P : SfGEnvAddNatPre InBound bud0 bud1 env0) :
    GEnvIndState H bud1 (vNatDecl.addInduct env0) := by
  let env1 := vNatDecl.addInduct env0
  obtain ⟨hneNZ, hneNS, hneNR, hneZS, hneZR, hneSR⟩ := vNat_names_ne
  have hSyn1 : DefEqsSynInvB InBound bud1 env1 :=
    defEqsSynInvB_addNat H S.syn_inv P.subC P.subD P.oldC P.oldD P.freshN P.freshZ P.freshS
      P.freshR P.inBound2 P.okN P.okZ P.okS (fun k hk => (P.recOk k hk).1)
      (fun k hk => ⟨(P.iotaZOk k hk).1, (P.iotaZOk k hk).2.1⟩)
      (fun k hk => ⟨(P.iotaSOk k hk).1, (P.iotaSOk k hk).2.1⟩)
  have hle01 := vNat_le_addInduct P.freshN P.freshZ P.freshS P.freshR
  have hOldC_iff : ∀ c ci us, env0.constants c = some ci →
      (bud1.okConst c us ↔ bud0.okConst c us) := fun c ci us hc =>
    let ⟨h1, h2, h3, h4⟩ := vNat_fresh_ne P.freshN P.freshZ P.freshS P.freshR hc
    ⟨P.oldC c us h1 h2 h3 h4, P.subC c us⟩
  have hOldD_iff : ∀ df us, env0.defeqs df → (bud1.okDefEq df us ↔ bud0.okDefEq df us) := by
    intro df us hd
    have hneZ : df ≠ natIotaZeroDfB := fun e => by
      subst e; have hL := (S.uses_only.2 natIotaZeroDfB hd).1
      simp [natIotaZeroDfB, VExpr.hasConst, P.freshN] at hL
    have hneS : df ≠ natIotaSuccDfB := fun e => by
      subst e; have hL := (S.uses_only.2 natIotaSuccDfB hd).1
      simp [natIotaSuccDfB, VExpr.hasConst, P.freshN] at hL
    exact ⟨P.oldD df us hneZ hneS, P.subD df us⟩
  refine ⟨envClosed_addNat S.closed,
    envUsesOnlyDeclared_addNat S.uses_only P.freshN P.freshZ P.freshS P.freshR,
    hSyn1, defEqsLamInvCastB_of_synInvB hSyn1, ?_⟩
  intro budA envA hAmb1A U v hvPos
  have hAmb0A : AmbientExt bud0 env0 budA envA := AmbientExt.trans hle01 hOldC_iff hOldD_iff hAmb1A
  obtain ⟨M0, hM0, hTag0⟩ := S.ambient_model budA envA hAmb0A U v hvPos
  have hEnvM : env1.constants vNameNat = some ⟨0, .sort (.succ .zero)⟩ ∧
      env1.constants vNameNatZero = some ⟨0, .const vNameNat []⟩ ∧
      env1.constants vNameNatSucc =
        some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩ ∧
      env1.constants vNameNat.mkRec = some ⟨1, natRecTyB⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [env1, vNatDecl_addInduct_const_eq, hneNR, hneNS, hneNZ, hneZR,
      hneZS, hneSR]
  obtain ⟨hcN1, hcZ1, hcS1, hcR1⟩ := hEnvM
  have hdZ1 : env1.defeqs natIotaZeroDfB :=
    (vNatDecl_addInduct_defeqs_iff env0 _).mpr (Or.inr (Or.inl rfl))
  have hdS1 : env1.defeqs natIotaSuccDfB :=
    (vNatDecl_addInduct_defeqs_iff env0 _).mpr (Or.inr (Or.inr rfl))
  have hcNA := hAmb1A.env_le.1 _ _ hcN1; have hcZA := hAmb1A.env_le.1 _ _ hcZ1
  have hcSA := hAmb1A.env_le.1 _ _ hcS1; have hcRA := hAmb1A.env_le.1 _ _ hcR1
  have hokNA := (hAmb1A.const_iff _ _ _ hcN1).mpr P.okN
  have hokZA := (hAmb1A.const_iff _ _ _ hcZ1).mpr P.okZ
  have hokSA := (hAmb1A.const_iff _ _ _ hcS1).mpr P.okS
  have hMNat := gEnvModelOn_addNat H hAmb1A.envA_closed hvPos P.inBound2 S.uses_only
    (gEnvIndModelOn_to_recModelOn hAmb0A hM0) hAmb1A.env_le P.freshN P.freshZ P.freshS P.freshR
    P.oldC P.oldD hokNA hokZA hokSA
    (fun k hk => ⟨(P.recOk k hk).1, (hAmb1A.const_iff _ _ _ hcR1).mpr hk,
      (hAmb1A.defeq_iff _ _ hdZ1).mpr (P.recOk k hk).2.1,
      (hAmb1A.defeq_iff _ _ hdS1).mpr (P.recOk k hk).2.2⟩)
    (fun k hk => ⟨(P.iotaZOk k hk).1, (hAmb1A.const_iff _ _ _ hcR1).mpr (P.iotaZOk k hk).2.1,
      (hAmb1A.defeq_iff _ _ hdZ1).mpr hk, (hAmb1A.defeq_iff _ _ hdS1).mpr (P.iotaZOk k hk).2.2⟩)
    (fun k hk => ⟨(P.iotaSOk k hk).1, (hAmb1A.const_iff _ _ _ hcR1).mpr (P.iotaSOk k hk).2.1,
      (hAmb1A.defeq_iff _ _ hdZ1).mpr (P.iotaSOk k hk).2.2, (hAmb1A.defeq_iff _ _ hdS1).mpr hk⟩)
  let Mnat := gNatExtendM H budA envA U v M0
  let M' : VName → List VLevel → H.Val := fun c ls =>
    if c = vNameNat then match ls with | [] => gNatType H budA envA U v | _ => H.empty
    else if c = vNameNatZero then match ls with | [] => gNatZero H | _ => H.empty
    else if c = vNameNatSucc then match ls with | [] => gNatSuccVal H budA envA U v | _ => H.empty
    else if c = vNameNat.mkRec then
      match ls with
      | [l] => gNatRecVal H budA envA U v ((canonLevels U [l]).getD 0 .zero) | _ => H.empty
    else M0 c ls
  have hM'_eq_Mnat_rec : ∀ (l : VLevel), l.WF U → InBound (l.eval v + 1) →
      budA.okConst vNameNat.mkRec [l.eval v] → M' vNameNat.mkRec [l] = Mnat vNameNat.mkRec [l] := by
    intro l hwl hBl hokR
    obtain ⟨hLen, hWfC, hEqC⟩ := canonLevels_spec (U := U) (ls := [l]) (by simp [hwl])
    match hcL : canonLevels U [l], hLen with
    | [l'], _ =>
      rw [hcL] at hWfC hEqC
      have heq' : l'.Equiv l := by cases hEqC with | cons h _ => exact fun v0 => (h v0).symm
      simp only [M', Mnat, gNatExtendM, hneNR.symm, hneZR.symm, hneSR.symm, ↓reduceIte, hcL,
        List.getD_cons_zero]
      exact gNatRecVal_congr H budA envA U v hAmb1A.envA_closed hvPos hcNA hcZA hcSA hcRA
        hokNA hokZA hokSA (hWfC l' (by simp)) hwl heq'
        (by rwa [heq' v]) (by rwa [heq' v])
  have hAgree0 : ∀ c ci, env0.constants c = some ci → ∀ ls, M' c ls = M0 c ls := fun c ci hc ls =>
    let ⟨h1, h2, h3, h4⟩ := vNat_fresh_ne P.freshN P.freshZ P.freshS P.freshR hc
    by simp [M', h1, h2, h3, h4]
  have hAgree0N : ∀ c, (env0.constants c).isNone = false → ∀ ls, M' c ls = Mnat c ls := by
    intro c hc ls
    cases h0 : env0.constants c with
    | none => simp [h0] at hc
    | some ci =>
      obtain ⟨h1, h2, h3, h4⟩ := vNat_fresh_ne P.freshN P.freshZ P.freshS P.freshR h0
      simp [M', Mnat, gNatExtendM, h1, h2, h3, h4]
  have hConAll : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M' c ls1 = M' c ls2 := by
    intro c ls1 ls2 hw1 hw2 heq; have hlen := vLevel_listEquiv_length heq
    by_cases h1 : c = vNameNat
    · subst h1; simp only [M', ↓reduceIte]; cases ls1 <;> cases ls2 <;> simp at hlen ⊢
    · by_cases h2 : c = vNameNatZero
      · subst h2; simp only [M', hneNZ.symm, ↓reduceIte]; cases ls1 <;> cases ls2 <;> simp at hlen ⊢
      · by_cases h3 : c = vNameNatSucc
        · subst h3; simp only [M', hneNS.symm, hneZS.symm, ↓reduceIte]
          cases ls1 <;> cases ls2 <;> simp at hlen ⊢
        · by_cases h4 : c = vNameNat.mkRec
          · subst h4; simp only [M', hneNR.symm, hneZR.symm, hneSR.symm, ↓reduceIte]
            match ls1, ls2, hlen with
            | [], [], _ | _ :: _ :: _, _ :: _ :: _, _ => rfl
            | [a], [b], _ => dsimp only; rw [canonLevels_eq_wf hw1 heq]
          · simp only [M', h1, h2, h3, h4, ↓reduceIte]; exact hTag0.const_congr_all hw1 hw2 heq
  have hM'_eq_N : M' vNameNat [] = Mnat vNameNat [] := by simp [M', Mnat, gNatExtendM]
  have hM'_eq_Z : M' vNameNatZero [] = Mnat vNameNatZero [] := by
    simp [M', Mnat, gNatExtendM, hneNZ.symm]
  have hM'_eq_S : M' vNameNatSucc [] = Mnat vNameNatSucc [] := by
    simp [M', Mnat, gNatExtendM, hneNS.symm, hneZS.symm]
  have hTag0' := hTag0.update_fresh H S.uses_only hAgree0 hConAll
  refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConAll hw1 hw2 heq, ?_, ?_⟩,
    ⟨hConAll, ?_, ?_, ?_⟩⟩
  · intro c ci ls hc hlen hwf hokA
    have hok1 := (hAmb1A.const_iff c ci _ hc).mp hokA
    have hNatOk := hMNat.const_ok hc hlen hwf hok1
    have hEqM : M' c ls = Mnat c ls ∧ ExprConstEq H M' Mnat (ci.type.instL ls) := by
      rw [vNatDecl_addInduct_const_eq] at hc
      split at hc
      · rename_i h1; subst h1; injection hc with h; subst h
        match ls, hlen with
        | [l], _ =>
          refine ⟨hM'_eq_Mnat_rec l (hwf l (by simp))
            (P.recOk (l.eval v) (by simpa using hok1)).1 (by simpa using hokA), ?_⟩
          simp [natRecTyB, VExpr.instL, ExprConstEq, hM'_eq_N, hM'_eq_Z, hM'_eq_S]
      · split at hc
        · rename_i h2; subst h2; injection hc with h; subst h
          match ls, hlen with
          | [], _ => exact ⟨hM'_eq_S, by simp [VExpr.instL, ExprConstEq, hM'_eq_N]⟩
        · split at hc
          · rename_i h3; subst h3; injection hc with h; subst h
            match ls, hlen with
            | [], _ => exact ⟨hM'_eq_Z, by simp [VExpr.instL, ExprConstEq, hM'_eq_N]⟩
          · split at hc
            · rename_i h4; subst h4; injection hc with h; subst h
              match ls, hlen with | [], _ => exact ⟨hM'_eq_N, trivial⟩
            · refine ⟨hAgree0N c (by rw [hc]; rfl) ls,
                exprConstEq_of_hasConst H (fun c0 ls0 h0 => hAgree0N c0 h0 ls0) _
                  (by rw [UnivGEnvIndBase.vExpr_hasConst_instL]; exact S.uses_only.1 c ci hc)⟩
    have hEv := gEval_eq_of_exprConstEq H budA envA U v (ci.type.instL ls) [] hEqM.2
    rw [hEqM.1, hEv]
    exact ⟨hNatOk.1,
      (gTypeSem_iff_of_exprConstEq H budA envA U v _ [] hEqM.2).mpr hNatOk.2.1, hNatOk.2.2.1,
      fun Δ =>
        (gSpineSyn_iff_of_exprConstEq H budA envA U v _ [] Δ [] hEqM.2).mpr (hNatOk.2.2.2.1 Δ),
      hNatOk.2.2.2.2⟩
  · intro df ls hd hlen hwf hokA
    have hok1 := (hAmb1A.defeq_iff df _ hd).mp hokA
    have hNatOk := hMNat.defeq_ok hd hlen hwf hok1
    have hEqDf : ExprConstEq H M' Mnat (df.lhs.instL ls) ∧
        ExprConstEq H M' Mnat (df.rhs.instL ls) ∧ ExprConstEq H M' Mnat (df.type.instL ls) := by
      rcases (vNatDecl_addInduct_defeqs_iff env0 df).mp hd with h0 | rfl | rfl
      · obtain ⟨hL, hR, hT⟩ := S.uses_only.2 df h0
        have hMk : ∀ e : VExpr, e.hasConst (fun n => (env0.constants n).isNone) = false →
            ExprConstEq H M' Mnat (e.instL ls) := fun e he =>
          exprConstEq_of_hasConst H (fun c0 ls0 h => hAgree0N c0 h ls0) (e.instL ls)
            (by rw [UnivGEnvIndBase.vExpr_hasConst_instL]; exact he)
        exact ⟨hMk _ hL, hMk _ hR, hMk _ hT⟩
      · match ls, hlen with
        | [l], _ =>
          obtain ⟨hBl, hokR1, _⟩ := P.iotaZOk (l.eval v) (by simpa using hok1)
          have hRecEq := hM'_eq_Mnat_rec l (hwf l (by simp)) hBl
            ((hAmb1A.const_iff _ _ _ hcR1).mpr hokR1)
          refine ⟨?_, ?_, ?_⟩ <;> simp [natIotaZeroDfB, VExpr.instL, VLevel.inst, ExprConstEq,
            hM'_eq_N, hM'_eq_Z, hM'_eq_S, hRecEq]
      · match ls, hlen with
        | [l], _ =>
          obtain ⟨hBl, hokR1, _⟩ := P.iotaSOk (l.eval v) (by simpa using hok1)
          have hRecEq := hM'_eq_Mnat_rec l (hwf l (by simp)) hBl
            ((hAmb1A.const_iff _ _ _ hcR1).mpr hokR1)
          refine ⟨?_, ?_, ?_⟩ <;> simp [natIotaSuccDfB, VExpr.instL, VLevel.inst, ExprConstEq,
            hM'_eq_N, hM'_eq_Z, hM'_eq_S, hRecEq]
    rw [gEval_eq_of_exprConstEq H budA envA U v _ [] hEqDf.1,
      gEval_eq_of_exprConstEq H budA envA U v _ [] hEqDf.2.1,
      gEval_eq_of_exprConstEq H budA envA U v _ [] hEqDf.2.2]
    have hTS := fun {e} (h : ExprConstEq H M' Mnat e) =>
      (gTypeSem_iff_of_exprConstEq H budA envA U v e [] h).mpr
    have hSS := fun {e} {Δ} (h : ExprConstEq H M' Mnat e) =>
      (gSpineSyn_iff_of_exprConstEq H budA envA U v e [] Δ [] h).mpr
    exact ⟨hNatOk.1, hNatOk.2.1, hTS hEqDf.2.2 hNatOk.2.2.1, hNatOk.2.2.2.1,
      fun l hwl hBl hmL => ⟨hTS hEqDf.1 (hNatOk.2.2.2.2.1 l hwl hBl hmL).1,
        hTS hEqDf.2.1 (hNatOk.2.2.2.2.1 l hwl hBl hmL).2⟩,
      fun A B hEq Δ => hSS hEqDf.1 (hNatOk.2.2.2.2.2.1 A B hEq Δ),
      fun A B hEq Δ => hSS hEqDf.2.1 (hNatOk.2.2.2.2.2.2.1 A B hEq Δ),
      fun Δ => hSS hEqDf.2.2 (hNatOk.2.2.2.2.2.2.2.1 Δ),
      hNatOk.2.2.2.2.2.2.2.2.1, hNatOk.2.2.2.2.2.2.2.2.2⟩
  · intro decl' d hd ls argVals w hc hww hBw hm
    rcases vNat_nonInd_cases hc with ⟨hNm, _⟩ | hc0
    · rw [hNm] at hm ⊢
      cases ls with
      | cons _ _ =>
        simp only [M', ↓reduceIte, gApps_empty] at hm
        exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
      | nil => cases argVals with
        | cons _ _ =>
          simp only [M', ↓reduceIte, gApps_cons, gNatType, gApp_gType, gApps_empty] at hm
          exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm)
        | nil =>
          simp only [M', ↓reduceIte, gApps_nil, gTag_gNatType, gIndTag, H.fst_pair]
          exact ⟨fun h => absurd (H.natVal_inj h) (by decide),
            fun h => absurd (H.natVal_inj h) (by decide)⟩
    · exact hTag0'.ind_head_ne hc0 hww hBw hm
  · intro u αv rv hcQ hwu hBu hα hr
    have hQne : vNameQuot ≠ vNameNat ∧ vNameQuot ≠ vNameNatZero ∧
        vNameQuot ≠ vNameNatSucc ∧ vNameQuot ≠ vNameNat.mkRec :=
      ⟨vName_ne_str1 (by decide), VName.mkStr1_ne_mkStr2 "Quot" "Nat" "zero",
       VName.mkStr1_ne_mkStr2 "Quot" "Nat" "succ", VName.mkStr1_ne_mkStr2 "Quot" "Nat" "rec"⟩
    rw [vNatDecl_addInduct_const_eq] at hcQ
    simp only [hQne.1, hQne.2.1, hQne.2.2.1, hQne.2.2.2, ↓reduceIte] at hcQ
    exact hTag0'.quot_tag hcQ hwu hBu hα hr
  · intro decl' d hd us1 us2 args1 args2 w1 w2 hc hwu1 hwu2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 heq
    rcases vNat_nonInd_cases hc with ⟨hNm, hci⟩ | hc0
    · have hTeleNil : decl'.params ++ (decl'.types[d]'hd).indices = [] := by
        have hT := (VConstant.mk.inj hci).2; dsimp only [VInductDecl.indTypeExpr] at hT
        cases hL : decl'.params ++ (decl'.types[d]'hd).indices with
        | nil => rfl | cons _ _ => rw [hL] at hT; simp [VExpr.foralls] at hT
      have hLen0 : decl'.numParams + (decl'.types[d]'hd).indices.length = 0 := by
        have := congrArg List.length hTeleNil; simpa [VInductDecl.numParams] using this
      rw [hLen0] at ha1 ha2; rw [hNm] at hm1 hm2
      match us1, us2 with
      | _ :: _, _ =>
        simp only [M', ↓reduceIte, gApps_empty] at hm1
        exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm1)
      | [], _ :: _ =>
        simp only [M', ↓reduceIte, gApps_empty] at hm2
        exact False.elim (not_mem_empty_gSortCar H _ _ _ _ _ hm2)
      | [], [] => exact ⟨.nil, fun _ hk1 _ => by omega⟩
    · exact hTag0'.ind_inj_sem hc0 hwu1 hwu2 hww1 hBw1 hww2 hBw2 hm1 hm2 ha1 ha2 heq

/-- Shared freshness, well-formedness, and budget preconditions for non-inductive constant
declarations (`addAx`, `addThm`, `addOpaque`, `addDefn`) in `SfGEnvIndRecChainStep`. -/
structure SfGEnvConstBasePre (InBound : Nat → Prop) (bud bud' : VBudget) (env : Spec.VEnv)
    (name : VName) (uvars : Nat) (ty : VExpr) : Prop where
  fresh : env.constants name = none
  neQuot : name ≠ vNameQuot
  tyWF : ty.WF uvars 0
  tyUses : ty.hasConst (fun n => (env.constants n).isNone) = false
  notIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
    (decl.types[d]'hd).name = name → ty ≠ decl.indTypeExpr (decl.types[d]'hd)
  budOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us)
  budOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us)

/-- Value-bearing preconditions shared by `addThm` and `addOpaque` in `SfGEnvIndRecChainStep`. -/
structure SfGEnvValStepPre (InBound : Nat → Prop) (bud bud' : VBudget) (env : Spec.VEnv)
    (name : VName) (uvars : Nat) (ty val : VExpr) : Prop where
  base : SfGEnvConstBasePre InBound bud bud' env name uvars ty
  valWF : val.WF uvars 0
  valUses : val.hasConst (fun n => (env.constants n).isNone) = false
  valTy : ∀ us, us.length = uvars → bud'.okConst name us →
    HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty
  tySort : ∀ us, us.length = uvars → bud'.okConst name us →
    ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
      HasTypeSynB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)

/-- **Universal `#79 GEnvInd + #81 GEnvRecInd` Single-Step Declaration Relation
(`SfGEnvIndRecChainStep`):** uniformly packages ALL `7` verified environment extensions:
`addAx`, `addThm`, `addOpaque`, `addDefn`, `addQuot`, `addCustomInduct` (`#79`), AND recursive
`addNat` (`#81`, `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec` + iota defeqs)! -/
inductive SfGEnvIndRecChainStep {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    VBudget → Spec.VEnv → VBudget → Spec.VEnv → Prop where
  | addAx {bud bud' env name uvars ty}
      (hBase : SfGEnvConstBasePre InBound bud bud' env name uvars ty)
      (hTySort : ∀ us, us.length = uvars → bud'.okConst name us →
        ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
          HasTypeSynB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
      SfGEnvIndRecChainStep H bud env bud' (env.addConstRaw name ⟨uvars, ty⟩)
  | addThm {bud bud' env name uvars ty val}
      (hV : SfGEnvValStepPre InBound bud bud' env name uvars ty val) :
      SfGEnvIndRecChainStep H bud env bud' (env.addConstRaw name ⟨uvars, ty⟩)
  | addOpaque {bud bud' env name uvars ty val}
      (hV : SfGEnvValStepPre InBound bud bud' env name uvars ty val) :
      SfGEnvIndRecChainStep H bud env bud' (env.addConstRaw name ⟨uvars, ty⟩)
  | addDefn {bud bud' env name uvars ty val}
      (hBase : SfGEnvConstBasePre InBound bud bud' env name uvars ty)
      (hValWF : val.WF uvars 0)
      (hValUses : val.hasConst (fun n => (env.constants n).isNone) = false)
      (hConstImpDf : ∀ us, us.length = uvars → bud'.okConst name us →
        bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us)
      (hValTy : ∀ us, us.length = uvars →
        (bud'.okConst name us ∨
          bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
        HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty)
      (hTySort : ∀ us, us.length = uvars →
        (bud'.okConst name us ∨
          bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
        ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
          HasTypeSynB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u))
      (hRhsSyn : DefnRhsSynOk InBound bud env uvars
        (fun us => bud'.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) val ty) :
      SfGEnvIndRecChainStep H bud env bud'
        ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
          ⟨uvars, .const name (VLevel.params uvars), val, ty⟩)
  | addQuot {bud bud' env} (hp : QuotPrecond env) (hBud : QuotBudOk InBound bud bud' env) :
      SfGEnvIndRecChainStep H bud env bud' env.addQuot
  | addCustomInduct {bud bud' env decl} (P : InductPluginSpec H bud bud' env decl) :
      SfGEnvIndRecChainStep H bud env bud' (decl.addInduct env)
  | addNat {bud0 bud1 env0} (P : SfGEnvAddNatPre InBound bud0 bud1 env0) :
      SfGEnvIndRecChainStep H bud0 env0 bud1 (vNatDecl.addInduct env0)

/-- Finite multi-step `#79 + #81` environment-construction chain (`SfGEnvIndRecChain`). -/
inductive SfGEnvIndRecChain {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    VBudget → Spec.VEnv → VBudget → Spec.VEnv → Prop where
  | refl {bud : VBudget} {env : Spec.VEnv} : SfGEnvIndRecChain H bud env bud env
  | snoc {bud0 bud1 bud2 : VBudget} {env0 env1 env2 : Spec.VEnv} :
      SfGEnvIndRecChain H bud0 env0 bud1 env1 →
      SfGEnvIndRecChainStep H bud1 env1 bud2 env2 →
      SfGEnvIndRecChain H bud0 env0 bud2 env2

/-- **Universal Single-Step Preservation (`#79 + #81 → #69 CrMetaBaseWfB`):** -/
theorem sfGEnvIndRecChainStep_preserves {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env env' : Spec.VEnv}
    (S : GEnvIndState H bud env) (hStep : SfGEnvIndRecChainStep H bud env bud' env') :
    GEnvIndState H bud' env' ∧ ∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound bud' env' v := by
  have S' : GEnvIndState H bud' env' := by
    cases hStep with
    | addAx hB hTS => exact gEnvIndState_addAx S hB.1 hB.2 hB.3 hB.4 hB.5 hB.6 hB.7 hTS
    | addThm hV =>
        exact gEnvIndState_addThm S hV.1.1 hV.1.2 hV.1.3 hV.2 hV.1.4 hV.3 hV.1.5 hV.1.6 hV.1.7
          hV.4 hV.5
    | addOpaque hV =>
        exact gEnvIndState_addOpaque S hV.1.1 hV.1.2 hV.1.3 hV.2 hV.1.4 hV.3 hV.1.5 hV.1.6 hV.1.7
          hV.4 hV.5
    | addDefn hB hVW hVU hCD hVT hTS hRS =>
        exact gEnvIndState_addDefn S hB.1 hB.2 hB.3 hVW hB.4 hVU hB.5 hB.6 hB.7 hCD hVT hTS hRS
    | addQuot hp hB => exact gEnvIndState_addQuot S hp hB
    | addCustomInduct P => exact gEnvIndState_addCustomInduct S P
    | addNat P => exact gEnvIndState_addNat S P
  exact ⟨S', fun _ hv => gEnvIndState_to_crMetaBaseWfB S' hv⟩

/-- **Universal Multi-Step Chain Preservation (`#79 + #81 → #69 CrMetaBaseWfB`):** -/
theorem sfGEnvIndRecChain_preserves {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud0 bud' : VBudget} {env0 env' : Spec.VEnv}
    (S0 : GEnvIndState H bud0 env0) (hChain : SfGEnvIndRecChain H bud0 env0 bud' env') :
    GEnvIndState H bud' env' ∧ ∀ v, (∀ i, 1 ≤ v i) → CrMetaBaseWfB InBound bud' env' v := by
  induction hChain with
  | refl => exact ⟨S0, fun _ hv => gEnvIndState_to_crMetaBaseWfB S0 hv⟩
  | snoc _ hStep ih => exact sfGEnvIndRecChainStep_preserves (ih S0).1 hStep

/-- Headline `#79 + #81 + #69 + #82` multi-step chain convergence theorem: any `#79 + #81` chain
plus headroom-7 `SfMetaIndState7`, `ModeV`, and `SfCtxWfCbBridgeH` delivers `GEnvIndState`,
`CrMetaBaseWfB`, `SfCtxWfTcMetaBundleB`, and `SfTcFinalMetaPack` (`TcSoundOpsBCast InBound8`)! -/
theorem sfGEnvIndRec_chain_step_to_crMetaBaseWfB_and_tcCtxWfMetaB
    {bud0 budSub' bud' : VBudget} {env0 env' : Spec.VEnv} {lkenv' : LkEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {ro : RoState} {Ψ : CodeSpecEnv} {Γcb : Env}
    {rt pool st envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool} {Msem : VName → List Nat → boundedHierarchy8.Val}
    {cfg : SfUnifiedTcCfg InBound8 bud' env' (fun _ _ _ _ _ _ => False) lkenv' v okV}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (S0 : GEnvIndState boundedHierarchy8 bud0 env0)
    (hChain : SfGEnvIndRecChain boundedHierarchy8 bud0 env0 bud' env')
    (S7' : SfMetaIndState7 budSub' bud' env' (fun _ _ _ _ _ _ => False) lkenv' Msem)
    (hvPos : ∀ i, 1 ≤ v i)
    (hnm : NoMultiFieldStruct lkenv') (hNZI : NoZeroIndexOneCtor lkenv')
    (hnoEta : ∀ nm iv, lkenv'.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCb : SfCtxWfCbBridgeH InBound8 bud' env' (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv' lpsDecl pinOn) :
    GEnvIndState boundedHierarchy8 bud' env' ∧
    CrMetaBaseWfB InBound8 bud' env' v ∧
    SfCtxWfTcMetaBundleB InBound8 bud' env' lkenv' v ∧
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψ) (rt := rt) (envPtr := envPtr)
      (opsPtr := opsPtr) (addrs := addrs) (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame)
      (KeepMeta := KeepMeta) (lpsDecl := lpsDecl) (pinOn := pinOn) cfg := by
  obtain ⟨S', _⟩ := sfGEnvIndRecChain_preserves S0 hChain
  obtain ⟨hCr, hMetaB, hPack⟩ :=
    gEnvIndState_to_tcCtxWfMetaB_and_finalMetaPack hΨM S' S7' hvPos hnm hNZI hnoEta hModeV hCb
  exact ⟨S', hCr, hMetaB, hPack⟩

/-! ## 2. `#87 KissatGEnv + #90 TcEnvBridge → #77 LoopCastB7` Closed Mode-V `WithNb` Arena
Convergence -/

/-- `0`-hyp `#87 + #90` convergence fusing `wit_kissat10_crNorm_zero_hyp`,
`sfUnivStepStreamPolicyOk_kissat_uncond`, `sfUnivModeVArenaDomChecked_bs_mv_kissat`,
`sfKissat10_maxLevel_le7`, and unconditional `bvSolveVerifiedBin` `ModuleOk`. -/
theorem sfTcSnapKissat10_crNorm_and_policy_closed :
    WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
    (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    (∃ budSub8 bud8, budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 envKissat10 ocKissat10 lkenvKissat10Mk) ∧
    EnvFreshAligned lkenvKissat10Mk envKissat10 ∧
    (∀ U, ∃ M, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U (fun _ => 1) M) ∧
    DefEqsSynInvB InBound8 budKissat10 envKissat10 ∧
    DefEqsLamInvCastB InBound8 budKissat10 envKissat10 ocKissat10 ∧
    CastBTypeTo13Wf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
    IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
    sfDecodeFilePure bs_kissat = some bs_kissat_decls ∧
    sfUnivStepStreamPolicyOk LkAxiomIsCanonStd3 bs_kissat ∧
    sfUnivModeVArenaDomChecked #[bs_kissat, mv_kissat] = true ∧
    (∀ d ∈ bs_kissat_decls, sfCheckDeclLevelsLeBool 5 5 d = true) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) := by
  have hK := wit_kissat10_crNorm_zero_hyp
  exact ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1,
    hK.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.1,
    hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    sfDecodeFilePure_bs_kissat.1, sfUnivStepStreamPolicyOk_kissat_uncond,
    sfUnivModeVArenaDomChecked_bs_mv_kissat,
    fun d hd => (sfKissat10_maxLevel_le7.2.2 d hd).1,
    fun _ hmem =>
      nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
        bvSolve_universal_alignedSlabIndep hmem⟩

/-- Mode-V declaration-step total-safety predicate specialized to `#[bs_kissat, mv_kissat]`. -/
abbrev SfKissatMvDeclSafe
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (slabPtr pCb pExec : BitVec 64) : Prop :=
  ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64) (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
    blk ≠ 0#64 → univDecodeModeVBlobPure (#[bs_kissat, mv_kissat] : NativeInputs)[1]! = some mvM →
    1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
    SfDeclStepTotalSafe S_decl (fun _ => True) EnvInv TcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
      (lkDecodeModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins)

section KissatModeVWithNb
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
  {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
  {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
  {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
  {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
  (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
  (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
    "lk_sf_check_decl_hooks" S_declOut)
  {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
  (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
  (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
  (hnwi : ArenaNoWrap inBufs)
  (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
  (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
  (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
  (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
  (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
    stRaw ≠ 0#64 → envRaw ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
    TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
  (hMvTcInit : (inBufs[1]!).1 ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
    blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
    MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
  (hMvTcLoc : (inBufs[1]!).1 ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
    SfMvTcInvLocal (scrBufs[0]!).1 blk MvTcInv)
  (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
    SfDeclStepTotalSafe S_declIn (fun _ => True) EnvInv TcInv bagEmpty
      (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
  (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
    SfDeclStepTotalSafe S_declOut (fun _ => True) EnvInv TcInv bagEmpty
      (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
  (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
    SfKissatMvDeclSafe S_declIn EnvInv TcInv MvTcInv (scrBufs[0]!).1 pCb pExec)
  (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
    SfKissatMvDeclSafe S_declOut EnvInv TcInv MvTcInv (scrBufs[0]!).1 pCb pExec)
include deps api hL2Sub hL1Le hndRt hfl hsc hInM hOutM hDeclOut hin hscr hnwi hCb hEx hm
  hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

/-- **Headline `#87 + #90 → #77` Closed Pass-2 Mode-V `WithNb` Arena Convergence Theorem for
`#[bs_kissat, mv_kissat]`:** discharges `sfUnivModeVArenaDomChecked` & `sfUnivStepStreamPolicyOk`
with `0` hyps alongside `732`-fn `sfMasterTcIndCbClosedEnv → sfCanonΓWithNb`, `4/4` `lk_sf_ad_*` on
`sf3bAdCodeWithNb`, `bvSolveVerifiedBin` `ModuleOk`, and `#87` `envKissat10`! -/
theorem sfTcSnapKissat10_modeV_withNb_castB7_closed
    {Ψtc : CodeSpecEnv}
    (hL2 : Env.le (sfFullTcEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    (hL2Asm : Env.le (sfAssemblyFullEnv Ψtc sfMasterBotRemEnv)
      (sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro))
    {pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw : BitVec 64}
    (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI)
    {GEnvInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hG0 : GEnvInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastB7Step LkAxiomIsCanonStd3 (SfMetaInd7GEnvExtraInv GEnvInv) sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    let addrs := sfCallbackAddrsOfRo pChk pES pIP pDE pAI ctxRaw pW pI pC pS pT pD indCtxRaw
    let Ψnb := sf3bAdCodeWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin]) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundCastB7Ext (SfMetaInd7GEnvExtraInv GEnvInv) bs_kissat))
      (fun _ _ _ _ => False) ∧
    Env.le (sfMasterTcIndCbClosedEnv ro Ψtc)
      (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro) ∧
    ((∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_check"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_ensure_sort"
        [i64, i64, i32, i64, i64, i64] [i64] xs m Q X →
        Ψnb addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_prop"
        [i64, i64, i32, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isPropFn [i64, i64, i32, i64, i64] [i32] xs m Q X) ∧
      (∀ xs m Q X, sfMasterTcCbClosedEnv ro Ψtc "lk_sf_ad_is_def_eq"
        [i64, i64, i32, i64, i64, i64] [i32] xs m Q X →
        Ψnb addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32] xs m Q X)) ∧
    (WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
      (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
        (.const stdFalseName [])) ∧
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameKissatUnsatOk [])
        (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
        (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γ body xs m Q X)) := by
  have hWp := lk_sf_check_arena_native_modeV_hbody_castB7_metaGEnv_withNb_total_domChecked
    (CanonAxOk := LkAxiomIsCanonStd3) deps api hL2Sub ro [bvSolveVerifiedBin] hL1Le hndRt hfl hsc
    hInM hOutM hDeclOut sfUnivModeVArenaDomChecked_bs_mv_kissat hin hscr hnwi hCb hEx hm
    hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut hG0 hStep
  have hK := sfTcSnapKissat10_crNorm_and_policy_closed
  refine ⟨wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp,
    sfMasterTcIndCbClosedEnv_le_sfCanonΓWithNb deps [bvSolveVerifiedBin] ro Ψtc hL2 hL2Asm,
    sf3bAdCodeWithNb_has_all4_ad_of_master deps [bvSolveVerifiedBin] ro Ψtc hL2 hL2Asm
      (ctxRaw := ctxRaw) (pW := pW) (pI := pI) (pC := pC) (pS := pS) (pT := pT) (pD := pD)
      (indCtxRaw := indCtxRaw) hAd,
    ⟨hK.1, hK.2.1, hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
     hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  rintro rets m' ⟨outs, hRO, hSP, hNP, hB⟩
  exact ⟨outs, hRO, hSP, hNP, fun hrc => hB sfUnivStepStreamPolicyOk_kissat_uncond hrc⟩

/-- **Exact 10-Decl Prefix-Guided Companion (`sfTcSnapKissat10_modeV_withNb_prefixGuided_closed`):**
couples `lk_sf_check_arena_native.body` on `#[bs_kissat, mv_kissat]` directly to ALL `10` decoded
declarations `bs_kissat_decls` via `PrefixInv bs_kissat_decls.length` (with `0` policy or decode
hypotheses!). -/
theorem sfTcSnapKissat10_modeV_withNb_prefixGuided_closed
    {PrefixInv : Nat → VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    (hExtra0 : PrefixInv 0 VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
      {} Spec.VEnv.empty)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundPrefixGuided LkAxiomIsCanonStd3 bs_kissat_decls PrefixInv sfTcStateInitMem
        (sfScratchPad 216#64 stRaw) (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)])
        S_declIn S_declOut slabPtr 0#64 stRaw envRaw declsPtr hooks) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin] ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 [bvSolveVerifiedBin]) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          sfUnivNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfStreamSoundCastB7Ext (PrefixInv bs_kissat_decls.length)))
      (fun _ _ _ _ => False) := by
  have hWp := lk_sf_check_arena_native_modeV_hbody_castB7_prefixGuided_withNb_total_domChecked
    (CanonAxOk := LkAxiomIsCanonStd3) deps api hL2Sub ro [bvSolveVerifiedBin] hL1Le hndRt hfl hsc
    hInM hOutM hDeclOut sfUnivModeVArenaDomChecked_bs_mv_kissat hin hscr hnwi hCb hEx hm
    hEnvInit hTcInit hMvTcInit hMvTcLoc hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut hExtra0
    (fun ds hDec sp hk eR sR dp => by
      have hEq : ds = bs_kissat_decls :=
        Option.some.inj (hDec.symm.trans sfDecodeFilePure_bs_kissat.1)
      subst hEq; exact hStep sp hk eR sR dp)
  refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
  rintro rets m' ⟨outs, hRO, hSP, hNP, hB⟩
  refine ⟨outs, hRO, hSP, hNP, fun hrc => ?_⟩
  obtain ⟨ds, hDec, hStr⟩ := hB sfUnivStepStreamPolicyOk_kissat_uncond hrc
  have hEq : ds = bs_kissat_decls :=
    Option.some.inj (hDec.symm.trans sfDecodeFilePure_bs_kissat.1)
  rwa [hEq] at hStr

end KissatModeVWithNb

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gEnvIndState_to_crMetaBaseWfB
#assert_std3 gEnvIndState_to_tcCtxWfMetaB_and_finalMetaPack
#assert_std3 gEnvIndModelOn_to_recModelOn
#assert_std3 SfGEnvAddNatPre
#assert_std3 gEnvIndState_addNat
#assert_std3 SfGEnvConstBasePre
#assert_std3 SfGEnvValStepPre
#assert_std3 SfGEnvIndRecChainStep
#assert_std3 SfGEnvIndRecChain
#assert_std3 sfGEnvIndRecChainStep_preserves
#assert_std3 sfGEnvIndRecChain_preserves
#assert_std3 sfGEnvIndRec_chain_step_to_crMetaBaseWfB_and_tcCtxWfMetaB
#assert_std3 sfTcSnapKissat10_crNorm_and_policy_closed
#assert_std3 SfKissatMvDeclSafe
#assert_std3 sfTcSnapKissat10_modeV_withNb_castB7_closed
#assert_std3 sfTcSnapKissat10_modeV_withNb_prefixGuided_closed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
