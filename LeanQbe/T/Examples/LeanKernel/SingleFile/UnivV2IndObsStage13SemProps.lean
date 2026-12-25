/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemTc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundDeclContains
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFullyClosedTcEasy
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Stage-1/3 Semantic Close — Discharged Semantic Bridges & Decl-Containment Extraction
(`SingleFile/UnivV2IndObsStage13SemProps`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Stage-1 & Stage-3 Semantic Bridges (ALL Dischargable Conjuncts, ZERO Vacuous Preconditions):**
   - `v2Obs_okInd1`, `v2Obs_okInd1_nonempty`, `v2Obs_okInd1_pos`: discharges `hNE` and `hPos`
     (`1 ≤ us.getD i 0`) constructively (`0` extra hyps).
   - `v2Obs_noStructProj`, `v2Obs_noStructProj_setConst_ax`,
     `v2Obs_trExprS_noProj_of_noStructProj`, `v2Obs_trExprCohSub_of_noStructProj`,
     `v2Obs_trExprS_det_of_noStructProj`, `v2Obs_not_trProj_of_noStructProj`: discharges
     Stage-1/Stage-3 `TrExprCohSub`, `hTrDet`, AND `hProjNoOcc` on any environment with no
     1-ctor structure inductives (preserved across Stage 3's temporary `.axInfo` insertion!).
   - `v2Obs_nonLit_of_prelude_declared`: discharges all 7 literal-name inequalities (`hNonLit`)
     directly from `EnvFreshAligned` + `lkenv.find? lkIt.name = none` when prelude literals exist.
   - `v2Obs_ctorParamAlign_nil`: discharges `V2IndObsCtorParamAlign` for `params = []` (`0` hyps).
   - `v2Obs_vLevel_wf0_equiv_ofNat`, `v2Obs_tyEquiv_mono`, `v2Obs_dummyLvl_mono`: discharges
     Stage-3 `hTyEquiv` AND `hDummyLvl` for ALL monomorphic inductives (`lps = []`) directly from
     `v2Stage1CheckOk` + `resLvl + 1 ≤ 8` + `env.Closed`.
   - `v2ObsLctxFvarOk`, `v2Obs_lctxFvarOk_empty`, `v2Obs_lctxFvarOk_empty_of_chain`,
     `v2Obs_lctxFvarOk_par_nil`, `v2Obs_lctxFvarOk_mono`,
     `v2Obs_lctxFvarOk_mkLocalFor_of_canon`: concrete `lctxOk` predicate discharging `hLctxE`,
     `hLctxEmptyAll`, `hLctxPar` (`params = []`), `hLctxM`, and compiled `lk_v2_ind_mk_local_for`
     freshness (`vLCtxFreshFVar Δ fid ∧ v2ObsLctxFvarOk ... (Δ.pushLam (some fid) A)`) directly
     from `v2Obs_mkLocalForVal_of_canon`!
2. **Declaration-Containment Extraction & `WFStd3CastB` Bridge:**
   - `sfV2Capstone_indExtract_to_wfStd3_declContains`: upgrades
     `sfV2Capstone_indExtract_to_wfStd3` with `LkEnvContainsDecl lkenv' (.inductDecl ...) ∧
     VEnvContainsDecl env' (.inductDecl ...)` via MR 195's `vEnvContainsDecl_induct_of_addInduct`
     and `vEnvContainsDecl_to_lkEnv`.
   - `v2Obs_ad_add_inductive_extract_fullyClosed_declContains`: full 6-stage compiled
     `lk_sf_v2_ad_add_inductive` extraction producing BOTH `v2IndExtractOutcome.{10}` AND exact
     constructor/type name matching for declaration containment!
   - `v2Obs_ad_add_inductive_extract_zeroCtor_semClosed_declContains`: plugs ALL discharged
     Stage-1/Stage-3 semantic bridges (`v2Obs_tcCastMeta_of_gEnvIndState`,
     `v2Obs_tcCastMeta_stage3_of_gEnvIndState`, `v2Obs_okInd1`,
     `v2Obs_trExprCohSub_of_noStructProj`, `v2Obs_trExprS_det_of_noStructProj`,
     `v2Obs_not_trProj_of_noStructProj`, `v2Obs_tyEquiv_mono`, `v2Obs_dummyLvl_mono`,
     `v2Obs_ctorParamAlign_nil`, `v2Obs_canonHooksOk_of_noShadow`, and `0`-ctor
     `hCtorLvls`/`hFieldBr`/`hF8` elimination; `hNonEasy` remains an explicit hypothesis) directly
     into the 6-stage pipeline via `sp_stages_obs_guarded_ok` +
     `sp_v2AdPipeline_extract_declContains`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv
open Spec.Consistency Spec.TcEnvMetaSound
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase
open UnivAddDeclIndWpBase (LkInductNoHookShadow)
open UnivMetaCrNormEnc (isDefEqB_instL)
open UnivTcFullCicBase (WFStd3CastB TcCastMeta TcInferPreCastB TrExprCohSub LkExprLevelsBound
  lkExprLC trExprCohSub_of_noProj)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcFullCicCic (TcLowerCicInvH)
open UnivTcFullCicCic2 (TcLowerDeepInvH)
open UnivTcFullCicCic3 (TcLowerDefEqInvH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivGEnvIndBase (GEnvIndState)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeRecArg
open UnivV2SimpleIndSafeChecksBase (v2_ctor_obj_cell64)
open UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Walk
open UnivV2IndObsStage12 UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage3Main UnivV2IndObsStage4 UnivV2IndObsStage5Base UnivV2IndObsStage56
open UnivV2IndObsDischargeL1 (v2Obs_vLevelOfNat v2Obs_singleVd v2Obs_addIndTypes_closed_of_teleWFB)
open UnivV2IndObsDischargePos UnivV2IndObsDischargePass5Base UnivV2IndObsDischargePass5
open UnivV2IndObsDischargeTop UnivV2CapstoneSoundStepInd
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsCalleesCloseTop
open UnivV2IndObsFinalClosePass5Rule UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorStage UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFinalCloseTcBridge
open UnivV2IndObsFullyClosedTcEasy (v2Obs_mkLocalForVal_of_canon)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  vEnvContainsDecl_induct_of_addInduct vEnvContainsDecl_to_lkEnv)
open UnivV2IndObsStage13SemTc
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsStage13SemProps leaked arch imports: {arch.toList}"

/-! ## 1. Stage-1 & Stage-3 Semantic Bridges (`okInd1`, `noStructProj`, `nonLit`, Monomorphic) -/

public section

/-- Canonical all-`1` valuation predicate for `lps.length` universe parameters. -/
@[expose] def v2Obs_okInd1 (lps : List LkName) : List Nat → Prop :=
  fun us => us = List.replicate lps.length 1

theorem v2Obs_okInd1_nonempty (lps : List LkName) :
    ∃ us0, us0.length = lps.length ∧ v2Obs_okInd1 lps us0 :=
  ⟨List.replicate lps.length 1, List.length_replicate, rfl⟩

theorem v2Obs_okInd1_pos (lps : List LkName) :
    ∀ us, us.length = lps.length → v2Obs_okInd1 lps us → ∀ i < lps.length, 1 ≤ us.getD i 0 := by
  intro us _ hEq i hi
  subst hEq
  simp [List.getD, hi]

/-- Environment predicate asserting no declared inductive has exactly 1 constructor (so `TrProj`
never fires on `lkenv`). Covers empty environments and all `0`-ctor / `≥ 2`-ctor inductives
(`False`, `Empty`, `Bool`, `Nat`, `List`, `Option`, `Or`, `Sum`, `Ordering`). -/
@[expose] def v2Obs_noStructProj (lkenv : LkEnv) : Prop :=
  ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.ctors.length ≠ 1

private theorem sp_lkenv_setConst_ne {lkenv : LkEnv} {ci : LkConstInfo} {nm : LkName}
    (hne : nm ≠ ci.name) : (lkenv.setConst ci).find? nm = lkenv.find? nm := by
  unfold LkEnv.find? LkEnv.setConst
  simp only [List.find?_cons]
  have hbeq : (ci.name == nm) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [hbeq]
  congr 1
  generalize lkenv.constants = xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p.1 == ci.name
    · have hpeq : p.1 = ci.name := eq_of_beq hp
      have hne' : (p.1 == nm) = false := by rw [beq_eq_false_iff_ne, hpeq]; exact hne.symm
      simp only [List.filter_cons, List.find?_cons, bne, hp, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hne']
      exact ih
    · have hne' : (p.1 != ci.name) = true := by simp [bne, hp]
      simp only [List.filter_cons, hne', ↓reduceIte, List.find?_cons]
      by_cases hpm : p.1 == nm <;> simp [hpm, ih]

/-- `v2Obs_noStructProj` is preserved when Stage 3 inserts a temporary `.axInfo` into `lkenv`. -/
theorem v2Obs_noStructProj_setConst_ax {lkenv : LkEnv} {av : LkAxiomVal}
    (h : v2Obs_noStructProj lkenv) :
    v2Obs_noStructProj (lkenv.setConst (.axInfo av)) := by
  intro nm iv hfind
  by_cases hnm : nm = av.toConstantVal.name
  · subst hnm
    have hself : (lkenv.setConst (.axInfo av)).find? av.toConstantVal.name = some (.axInfo av) := by
      unfold LkEnv.find? LkEnv.setConst; simp [LkConstInfo.name, LkConstInfo.toConstantVal]
    rw [hself] at hfind; cases hfind
  · have hne : nm ≠ (LkConstInfo.axInfo av).name := hnm
    rw [sp_lkenv_setConst_ne hne] at hfind
    exact h nm iv hfind

/-- Under `v2Obs_noStructProj lkenv`, `TrProj` is uninhabited (discharging Stage-3 `hProjNoOcc`
directly!). -/
theorem v2Obs_not_trProj_of_noStructProj {env : Spec.VEnv} {lkenv : LkEnv}
    {U : Nat} {Γ : List VExpr} {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hNo : v2Obs_noStructProj lkenv)
    (hProj : TrProj env lkenv U Γ sname idx e' eTy projE projTy) : False := by
  rcases hProj with ⟨iv, ctorNm, _, _, _, _, _, _, _, hfind, hctors, _⟩
  exact hNo sname iv hfind (by rw [hctors]; rfl)

/-- Under `v2Obs_noStructProj lkenv`, every `TrExprS` derivation is `.proj`-free. -/
theorem v2Obs_trExprS_noProj_of_noStructProj {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hNo : v2Obs_noStructProj lkenv) :
    ∀ {Δ e v}, TrExprS env lkenv lps Δ e v → lkExprNoProj e := by
  intro Δ e v h
  induction h with
  | bvar _ | fvar _ | sort _ | const _ | lit => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | forallE _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | letE _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih => exact ih
  | proj _ _ hp => exact False.elim (v2Obs_not_trProj_of_noStructProj hNo hp)

/-- Under `v2Obs_noStructProj lkenv`, `TrExprCohSub` holds unconditionally for ALL `Δ` and `e`
(discharging Stage-1 `hCoh` and Stage-3 `hCohInd`!). -/
theorem v2Obs_trExprCohSub_of_noStructProj {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hNo : v2Obs_noStructProj lkenv) :
    ∀ Δ e, TrExprCohSub InBound bud env oc lkenv lps v Δ e := by
  intro Δ e
  have hTop : ∀ e' e1 e2, TrExprS env lkenv lps Δ e' e1 → TrExprS env lkenv lps Δ e' e2 →
      TrExprSCohB InBound bud env oc lkenv lps v Δ Δ e' e1 e2 := fun e' e1 e2 h1 h2 =>
    trExprSCohB_of_noProj (v2Obs_trExprS_noProj_of_noStructProj hNo h1) h1 h2
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨hTop _, trivial⟩
  | app f a ihf iha => exact ⟨hTop _, ihf, iha⟩
  | lam _ d _ _ ihd _ => exact ⟨hTop _, ihd⟩
  | forallE _ d _ _ ihd _ => exact ⟨hTop _, ihd⟩
  | letE _ t val _ _ iht ihv _ => exact ⟨hTop _, iht, ihv⟩
  | mdata _ ch ih => exact ⟨hTop _, ih⟩
  | proj _ _ pe ih => exact ⟨hTop _, ih⟩

/-- Under `v2Obs_noStructProj lkenv`, `TrExprS` is syntactically deterministic (discharging
Stage-3 `hTrDet`!). -/
theorem v2Obs_trExprS_det_of_noStructProj {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hNo : v2Obs_noStructProj lkenv) {Δ : VLCtx} {e : LkExpr} {v1 v2 : VExpr}
    (h1 : TrExprS env lkenv lps Δ e v1) (h2 : TrExprS env lkenv lps Δ e v2) : v1 = v2 :=
  trExprS_eq_of_noProj (v2Obs_trExprS_noProj_of_noStructProj hNo h1) h1 h2

/-- Discharges all 7 literal-name inequalities (`hNonLit`) directly from `EnvFreshAligned` +
`lkenv.find? lkIt.name = none` whenever the 7 prelude literal constants are declared in `env`. -/
theorem v2Obs_nonLit_of_prelude_declared {env : Spec.VEnv} {lkenv : LkEnv}
    {lkIt : LkInductiveType} (hFresh : EnvFreshAligned lkenv env)
    (hIndAbs : lkenv.find? lkIt.name = none)
    (hPre : env.constants vNameNatZero ≠ none ∧ env.constants vNameNatSucc ≠ none ∧
      env.constants vNameChar ≠ none ∧ env.constants vNameListNil ≠ none ∧
      env.constants vNameListCons ≠ none ∧ env.constants vNameCharOfNat ≠ none ∧
      env.constants vNameStringOfList ≠ none) :
    lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
    lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
    lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
    lkNameToVName lkIt.name ≠ vNameStringOfList := by
  have hNone : env.constants (lkNameToVName lkIt.name) = none := hFresh lkIt.name hIndAbs
  have hNe : ∀ c, env.constants c ≠ none → lkNameToVName lkIt.name ≠ c := fun c hc heq =>
    hc (heq ▸ hNone)
  exact ⟨hNe _ hPre.1, hNe _ hPre.2.1, hNe _ hPre.2.2.1, hNe _ hPre.2.2.2.1,
    hNe _ hPre.2.2.2.2.1, hNe _ hPre.2.2.2.2.2.1, hNe _ hPre.2.2.2.2.2.2⟩

/-- `0`-hypothesis discharge of `V2IndObsCtorParamAlign` for `0`-parameter inductives
(`params = []`). -/
theorem v2Obs_ctorParamAlign_nil (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (lkIt : LkInductiveType) (indices : List VExpr) (resLvl : VLevel) (isKB hasLEB : Bool) :
    V2IndObsCtorParamAlign env lkenv lps lkIt [] indices resLvl isKB hasLEB :=
  fun _ _ t0V _ => ⟨t0V, rfl⟩

private theorem sp_vLevelOfNat_eval (n : Nat) (v : Nat → Nat) :
    (v2Obs_vLevelOfNat n).eval v = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [v2Obs_vLevelOfNat, VLevel.eval, ih]

private theorem sp_vLevel_eval_inst (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, sp_vLevel_eval_inst v ls l]
  | .max a b => by
    simp [VLevel.inst, VLevel.eval, sp_vLevel_eval_inst v ls a, sp_vLevel_eval_inst v ls b]
  | .imax a b => by
    simp [VLevel.inst, VLevel.eval, sp_vLevel_eval_inst v ls a, sp_vLevel_eval_inst v ls b]
  | .param k => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]
    cases ls[k]? <;> rfl

/-- Every closed `VLevel` (`l.WF 0`) is equivalent to its constant numeral
`v2Obs_vLevelOfNat (l.eval v)`. -/
theorem v2Obs_vLevel_wf0_equiv_ofNat {l : VLevel} {v : Nat → Nat} (hwf : l.WF 0) :
    l.Equiv (v2Obs_vLevelOfNat (l.eval v)) := by
  intro v'
  rw [sp_vLevelOfNat_eval]
  induction l with
  | zero => rfl
  | succ a ih => simp only [VLevel.eval]; rw [ih hwf]
  | max a b iha ihb => simp only [VLevel.eval]; rw [iha hwf.1, ihb hwf.2]
  | imax a b iha ihb => simp only [VLevel.eval]; rw [iha hwf.1, ihb hwf.2]
  | param k => exact absurd hwf (Nat.not_lt_zero k)

private theorem sp_teleWFB_append {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ xs ys : List VExpr},
      VTelescopeWFB InBound bud env U v Γ xs →
      VTelescopeWFB InBound bud env U v (xs.reverse ++ Γ) ys →
      VTelescopeWFB InBound bud env U v Γ (xs ++ ys)
  | _, [], _, .nil, hy => hy
  | _, _ :: _, _, .cons hB hA hR, hy =>
    .cons hB hA (sp_teleWFB_append hR (by simpa [List.reverse_cons, List.append_assoc] using hy))

private theorem sp_teleWFB_to_foralls_hasTypeB {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {resLvl : VLevel}
    (hResWf : resLvl.WF U) (hResB1 : resLvl.eval v + 1 ≤ 8) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB (fun k => k ≤ 8) bud env U v Γ tele →
      ∃ u : VLevel, u.eval v ≤ 8 ∧
        HasTypeB (fun k => k ≤ 8) bud env U v Γ (VExpr.foralls tele (.sort resLvl)) (.sort u)
  | _, [], .nil =>
    ⟨.succ resLvl, hResB1, .sortDF hResWf hResWf (VLevel.equiv_refl _) hResB1⟩
  | _, A :: rest, .cons (u := uA) hBuA hA hR => by
    obtain ⟨uR, hBuR, hForall⟩ := sp_teleWFB_to_foralls_hasTypeB hResWf hResB1 hR
    have hImB : (VLevel.imax uA uR).eval v ≤ 8 := by
      simp only [VLevel.eval]; split
      · exact Nat.zero_le 8
      · exact Nat.max_le.mpr ⟨hBuA, hBuR⟩
    exact ⟨.imax uA uR, hImB, .forallEDF hBuA hBuR hA hForall⟩

/-- Discharges Stage-3 `hTyEquiv` for ALL monomorphic inductives (`lps = []`) directly from
`v2Stage1CheckOk` + `resLvl + 1 ≤ 8` (`0` extra hypotheses!). -/
theorem v2Obs_tyEquiv_mono {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lkIt : LkInductiveType} {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop}
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv [] lkIt params indices resLvl okInd)
    (hRes8 : ∀ us, us.length = 0 → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) :
    ∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = 0 → ls2.length = 0 →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, u.eval v' ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u) := by
  intro ls1 ls2 U' v' hl1 hl2 _ _ _ hok
  have h1Nil : ls1 = [] := List.eq_nil_of_length_eq_zero hl1
  have h2Nil : ls2 = [] := List.eq_nil_of_length_eq_zero hl2
  subst h1Nil; subst h2Nil
  have hokNil : okInd [] := hok
  obtain ⟨_, hP, hI⟩ := h1.2.2.2.2.2 [] rfl hokNil
  have hTele := sp_teleWFB_append hP (by simpa using hI)
  obtain ⟨u, hBu, hTy⟩ := sp_teleWFB_to_foralls_hasTypeB h1.2.1 (hRes8 [] rfl hokNil) hTele
  have hInst := isDefEqB_instL (ls := []) (U' := U') (v := v') (fun _ h => nomatch h) hTy
  have hEvalEq : (u.inst []).eval v' = u.eval (fun i => ([] : List Nat).getD i 0) := by
    have h := sp_vLevel_eval_inst v' [] u
    simpa [List.map] using h
  exact ⟨u.inst [], hEvalEq ▸ hBu, hInst⟩

/-- Discharges Stage-3 `hDummyLvl` for ALL monomorphic inductives (`lps = []`) directly from
`resLvl.WF 0` + `resLvl + 1 ≤ 8` (`0` extra hypotheses!). -/
theorem v2Obs_dummyLvl_mono {budSub : VBudget} {env : Spec.VEnv}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    (hResWf : resLvl.WF 0)
    (hRes8 : ∀ us, us.length = 0 → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) :
    (∀ us, us.length = 0 → okInd us →
      ([] : List LkName) = [] ∨
      (VTelescopeWFB (fun k => k ≤ 7) budSub env 0 (fun i => us.getD i 0) [] params ∧
       VTelescopeWFB (fun k => k ≤ 7) budSub env 0 (fun i => us.getD i 0)
         params.reverse indices)) ∧
    ∀ us, us.length = 0 → okInd us →
      let v := fun i => us.getD i 0
      ∀ ls1 : List VLevel, ls1.length = 0 → (∀ l ∈ ls1, l.WF 0) →
        okInd (ls1.map (VLevel.eval v)) →
        (resLvl.inst ls1).eval v = 0 ∨
        ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
         (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v))) := by
  refine ⟨fun _ _ _ => Or.inl rfl, fun us hlen hok ls1 hls1 _ _ => ?_⟩
  have hNil : ls1 = [] := List.eq_nil_of_length_eq_zero hls1
  subst hNil
  have hWfI : (resLvl.inst []).WF 0 := VLevel.inst_wf resLvl (fun _ h => nomatch h)
  have hEvEq : (resLvl.inst []).eval (fun i => us.getD i 0) =
      resLvl.eval (fun i => us.getD i 0) := by
    have h0 := v2Obs_vLevel_wf0_equiv_ofNat (v := fun i => us.getD i 0) hResWf
    have h1 := sp_vLevel_eval_inst (fun i => us.getD i 0) [] resLvl
    rw [h1]
    have hEqV := h0
      (fun i => (([] : List VLevel).map (VLevel.eval (fun i => us.getD i 0))).getD i 0)
    rw [sp_vLevelOfNat_eval] at hEqV
    exact hEqV
  exact Or.inr ⟨hEvEq ▸ hRes8 us hlen hok, v2Obs_vLevel_wf0_equiv_ofNat hWfI⟩

/-! ## 2. Concrete `lctxOk` (`v2ObsLctxFvarOk`) & Compiled `lk_v2_ind_mk_local_for` Discharge -/

/-- Concrete `lctxOk` invariant linking every named fvar binder in `Δ.entries` to a live
`v2ObsLctxFvarTy` entry in `lctxN`. -/
@[expose] def v2ObsLctxFvarOk (H : LkHeapMap) (lctxN : List (BitVec 64)) (lh : BitVec 64)
    (Δ : VLCtx) : Prop :=
  LiveLctxChainMemSafe H lctxN lh ∧
  ∀ entry ∈ Δ.entries, ∀ fid, entry.1 = some fid → ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE

theorem v2Obs_lctxFvarOk_empty (H : LkHeapMap) : v2ObsLctxFvarOk H [] 1#64 .empty :=
  ⟨.nil, fun _ h => nomatch h⟩

theorem v2Obs_lctxFvarOk_empty_of_chain {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    (hCh : LiveLctxChainMemSafe H lctxN lh) : v2ObsLctxFvarOk H lctxN lh .empty :=
  ⟨hCh, fun _ h => nomatch h⟩

theorem v2Obs_lctxFvarOk_par_nil {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {Δpar : VLCtx} (hCh : LiveLctxChainMemSafe H lctxN lh)
    (hVCtx : Δpar.toVCtx = ([] : List VExpr).reverse)
    (hOnlyLam : ∀ entry ∈ Δpar.entries,
      match entry.2 with | .vlam _ => True | .vlet _ _ => False) :
    v2ObsLctxFvarOk H lctxN lh Δpar := by
  refine ⟨hCh, fun entry hMem fid _ => ?_⟩
  rcases Δpar with ⟨entries⟩
  cases entries with
  | nil => cases hMem
  | cons e0 es =>
    rcases e0 with ⟨fv0, d0⟩
    have hLam0 := hOnlyLam (fv0, d0) List.mem_cons_self
    cases d0 with
    | vlam _ =>
      simp only [VLCtx.toVCtx, vLCtxToVCtx, List.reverse_nil] at hVCtx
      cases hVCtx
    | vlet _ _ => exact False.elim hLam0

private theorem sp_lctxChain_mem_S {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hcl : HeapClosed H S0) :
    ∀ {ns : List (BitVec 64)} {cur : BitVec 64},
      LiveLctxChainMemSafe H ns cur → S0 cur → ∀ q ∈ ns, S0 q
  | [], _, .nil, _, _, hq => nomatch hq
  | _ :: _, _, .cons _ hc0 _ hrest, hS, q, hq => by
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hS
    · have ⟨eNp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc0 (k := 1) (by simp) (by simp)
      exact sp_lctxChain_mem_S hcl hrest (hcl _ _ hS eNp) q htl

theorem v2Obs_lctxFvarOk_mono {S0 : BitVec 64 → Prop} {H H' : LkHeapMap}
    {lctxN : List (BitVec 64)} {lh : BitVec 64} {Δ : VLCtx}
    (hle : LkHeapLeOn S0 H H') (hcl : HeapClosed H S0) (hS : S0 lh)
    (hOk : v2ObsLctxFvarOk H lctxN lh Δ) :
    v2ObsLctxFvarOk H' lctxN lh Δ := by
  obtain ⟨hCh, hFvs⟩ := hOk
  refine ⟨liveLctxChainMemSafe_mono_on hle hcl hS hCh, fun entry hMem fid hEq => ?_⟩
  obtain ⟨tyE, p, dp, np, idxp, fidp, unp, typ, idx, un, bi, hpMem, hcP, hcDp, hIdx, hFid, hUn,
    hTyE⟩ := hFvs entry hMem fid hEq
  have hpS : S0 p := sp_lctxChain_mem_S hcl hCh hS p hpMem
  have ⟨eDp, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 0) (by simp) (by simp)
  have hDpS : S0 dp := hcl _ _ hpS eDp
  have ⟨e0, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 0) (by simp) (by simp)
  have ⟨e1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 1) (by simp) (by simp)
  have ⟨e2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 2) (by simp) (by simp)
  have ⟨e3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hcDp (k := 3) (by simp) (by simp)
  exact ⟨tyE, p, dp, np, idxp, fidp, unp, typ, idx, un, bi, hpMem,
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hpS hcP,
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hDpS hcDp,
    liveNatIn_mono_on hle (hcl _ _ hDpS e0) hIdx,
    liveNameIn_mono_on hle hcl (hcl _ _ hDpS e1) hFid,
    liveNameIn_mono_on hle hcl (hcl _ _ hDpS e2) hUn,
    liveExprIn_mono_on hle hcl (hcl _ _ hDpS e3) hTyE⟩

/-- **Compiled `lk_v2_ind_mk_local_for` Freshness & `v2ObsLctxFvarOk` Discharge
(`v2Obs_lctxFvarOk_mkLocalFor_of_canon`):**
constructively discharges `vLCtxFreshFVar Δ fid ∧ v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam
(some fid) A)` directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`
using `v2Obs_mkLocalForVal_of_canon` under the honest preconditions `ngIdx.toNat < 0xFFFFFFFF`,
`v2ObsLctxFreshAt`, and `v2ObsLctxNoDup`! -/
theorem v2Obs_lctxFvarOk_mkLocalFor_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool st piExpr lh ln ngPfx ngIdx : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {lctxN : List (BitVec 64)} {pfxNm un : LkName} {domE bdE : LkExpr}
    {bi : LkBinderInfo} {Δ : VLCtx} {A : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hst168 : st + 168#64 ≠ 0#64) (hst192 : st + 192#64 ≠ 0#64)
    (hngLt : ngIdx.toNat < 0xFFFFFFFF)
    (hLctxOk : v2ObsLctxFvarOk H lctxN lh Δ)
    (hFrAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNoDup : v2ObsLctxNoDup H lctxN)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H piExpr (.forallE un domE bdE bi))
    (hPiR : HeapReach H (rcSupp R) piExpr)
    (hInv : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)))
    (hFr : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
      (fun fv m' => fv ≠ 0#64 →
        ∃ (H' : LkHeapMap) (lh' : BitVec 64) (lctxN' : List (BitVec 64)) (fid : LkName),
          LiveExprIn H' fv (.fvar fid) ∧
          vLCtxFreshFVar Δ fid ∧
          v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A) ∧
          ∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
            cell64 (st + 168#64) lh' ⋆ R') m') m := by
  have hMk := v2Obs_mkLocalForVal_of_canon deps api hL2Sub ro hL1Le hB128
  refine v2Obs_call1_of_has hMk ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, R, lctxN, pfxNm, un,
    domE, bdE, bi, F, hst168, hst192, hngLt, hLctxOk.1, hPfx, hFrAt, hNoDup, hPi, hPiR, hInv,
    hFr, hm, fun fv lh' ln' ng' H' lctxN' m' hle _ hCh' _ _ _ _ hne hm' hfv => ?_⟩
  obtain ⟨fid, hFvL, hNodesEq, _, hFidTy, hFreshOld⟩ := hne hfv
  have hFreshΔ : vLCtxFreshFVar Δ fid := by
    intro entry hMem hEq
    obtain ⟨tyE, hOldTy⟩ := hLctxOk.2 entry hMem fid hEq
    exact hFreshOld fid tyE hOldTy rfl
  have hOk' : v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A) := by
    refine ⟨hCh', fun entry hMem fid0 hEq => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | htl
    · dsimp only at hEq; injection hEq with hEq'; subst hEq'
      exact ⟨domE, hFidTy⟩
    · obtain ⟨ty0, hOldTy0⟩ := hLctxOk.2 entry htl fid0 hEq
      have hLhR : lh ≠ 1#64 →
          HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R))) lh := by
        intro hne1
        have hlh0 : lh ≠ 0#64 := by
          cases hLctxOk.1 with
          | nil => exact absurd rfl hne1
          | cons _ hc _ _ => exact hc.1
        refine TwoZoneReach.root ?_
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hlh0, bagSingle, ↓reduceIte]; omega
      have hTyOld' := v2ObsLctxFvarTy_mono hle hLctxOk.1 hLhR hOldTy0
      rcases hTyOld' with ⟨p, dp, np, idxp, fidp, unp, typ, idx, un0, bi0, hpM, h1, h2, h3, h4,
        h5, h6⟩
      exact ⟨ty0, p, dp, np, idxp, fidp, unp, typ, idx, un0, bi0,
        hNodesEq ▸ List.mem_cons_of_mem _ hpM, h1, h2, h3, h4, h5, h6⟩
  refine ⟨H', lh', lctxN', fid, hFvL, hFreshΔ, hOk',
    cell64 st rt ⋆ cell64 (st + 168#64 + 8#64) ln' ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ng' ⋆ F,
    by unfold sfLocalCtxMem at hm'; fperm hm'⟩

/-! ## 3. Declaration-Containment Extraction & `WFStd3CastB` Bridge -/

/-- **Strengthened `v2IndExtractOutcome` → `WFStd3CastB` + Declaration Containment Bridge
(`sfV2Capstone_indExtract_to_wfStd3_declContains`):**
upgrades `sfV2Capstone_indExtract_to_wfStd3` with `LkEnvContainsDecl lkenv' (.inductDecl lps np
tys isU) ∧ VEnvContainsDecl env' (.inductDecl lps np tys isU)` via MR 195's
`vEnvContainsDecl_induct_of_addInduct` and `vEnvContainsDecl_to_lkEnv`! -/
theorem sfV2Capstone_indExtract_to_wfStd3_declContains {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {vd : VInductDecl} {okInd : List Nat → Prop} {lkenv' : LkEnv}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    (hOut : v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env oc vd okInd lkenv')
    (hRep : (vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true))
    (hMatch : ∀ it ∈ tys,
      ∃ vit ∈ vd.types,
        vit.name = lkNameToVName it.name ∧
        ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) :
    ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (env' : Spec.VEnv),
      WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
      TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
      EnvFreshAligned lkenv' env' ∧
      env.LE env' ∧
      LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
      VEnvContainsDecl env' (.inductDecl lps np tys isU) := by
  rcases hOut with hA | hD | hC
  · obtain ⟨_, _, _, hwf, htr, hle, hfr⟩ := hA
    have hVc : VEnvContainsDecl (vd.addInduct env) (.inductDecl lps np tys isU) :=
      vEnvContainsDecl_induct_of_addInduct hMatch
    exact ⟨_, _, _, vd.addInduct env, hwf, htr, hfr, hle, vEnvContainsDecl_to_lkEnv hfr hVc, hVc⟩
  · exact False.elim (hD.2.1 (hRep.1 hD.1))
  · obtain ⟨hCan, isKC, _, _, _, _, hwfC, hleC, hfrC, hTrOrSem⟩ := hC
    rcases hTrOrSem with ⟨_, htrC⟩ | ⟨hLeF, _⟩
    · have hVc : VEnvContainsDecl ({ vd with largeElim := true, isK := isKC }.addInduct env)
          (.inductDecl lps np tys isU) :=
        vEnvContainsDecl_induct_of_addInduct (vd := { vd with largeElim := true, isK := isKC })
          hMatch
      exact ⟨_, _, _, _, hwfC, htrC, hfrC, hleC, vEnvContainsDecl_to_lkEnv hfrC hVc, hVc⟩
    · exact absurd (hRep.2 hCan) (by rw [hLeF]; decide)

end

private theorem sp_v2Call0_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k k' : Mem 64 → Prop} {m : Mem 64}
    (h : v2Call0 Γc f as xs k m) (hm : ∀ m', k m' → k' m') : v2Call0 Γc f as xs k' m :=
  v2Call_mono h fun _ m' hk => hm m' hk

private theorem sp_v2AdRetErr_mono {out_err : BitVec 64} {rc : BitVec 32} {Q Q' : Post [i32]}
    {m : Mem 64} (h : v2AdRetErr out_err rc Q m) (hm : ∀ m', Q (rc, ()) m' → Q' (rc, ()) m') :
    v2AdRetErr out_err rc Q' m := by
  unfold v2AdRetErr at h ⊢
  by_cases ho : out_err ≠ 0#64
  · rw [ite_eq_left ho] at h ⊢; exact v2Wr32_mono h hm
  · rw [ite_eq_right ho] at h ⊢; exact hm m h

private theorem sp_v2Call1_strengthen {Γc : Env} {f : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {m : Mem 64} {k : Val b → Mem 64 → Prop} {P : Post [b]}
    (h : v2Call1 Γc f as b xs k m)
    (href : ∀ Q0 : Post [b],
      Γc f as [b] xs m Q0 (fun _ _ _ _ => False) →
      Γc f as [b] xs m (fun r m' => Q0 r m' ∧ P r m') (fun _ _ _ _ => False)) :
    v2Call1 Γc f as b xs (fun r m' => k r m' ∧ P (r, ()) m') m := by
  obtain ⟨Q0, hQ0, hk⟩ := h
  exact ⟨fun r m' => Q0 r m' ∧ P r m', href Q0 hQ0, fun r m' ⟨hq, hp⟩ => ⟨hk r m' hq, hp⟩⟩

private theorem sp_v2AdFin_mono {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q Q' : Post [i32]}
    {rc : BitVec 32} {m : Mem 64} (hm : ∀ r m', Q r m' → Q' r m')
    (h : v2AdFin Γc st rt envPtr out_err Q rc m) : v2AdFin Γc st rt envPtr out_err Q' rc m := by
  unfold v2AdFin at h ⊢
  by_cases h0 : rc = 0#32
  · rw [ite_eq_left h0] at h ⊢
    exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
      v2Call_mono h2 fun _ _ h3 => sp_v2Call0_mono h3 fun _ h4 =>
        sp_v2AdRetErr_mono h4 fun _ hq => hm _ _ hq
  · rw [ite_eq_right h0] at h ⊢
    exact sp_v2Call0_mono h fun _ h1 => sp_v2AdRetErr_mono h1 fun _ hq => hm _ _ hq

private theorem sp_v2AdPipeline_mono {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q Q' : Post [i32]} {m : Mem 64} (hm : ∀ r m', Q r m' → Q' r m')
    (h : v2AdPipeline Γc st rt envPtr out_err Q m) :
    v2AdPipeline Γc st rt envPtr out_err Q' m := by
  have h6 : ∀ rc mx, v2AdStage6 Γc st rt envPtr out_err Q rc mx →
      v2AdStage6 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage6 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => sp_v2AdFin_mono hm hf
    · rw [ite_eq_right h0] at hs ⊢; exact sp_v2AdFin_mono hm hs
  have h5 : ∀ rc mx, v2AdStage5 Γc st rt envPtr out_err Q rc mx →
      v2AdStage5 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage5 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h6 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h6 _ _ hs
  have h4 : ∀ rc mx, v2AdStage4 Γc st rt envPtr out_err Q rc mx →
      v2AdStage4 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage4 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h5 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h5 _ _ hs
  have h3 : ∀ rc mx, v2AdStage3 Γc st rt envPtr out_err Q rc mx →
      v2AdStage3 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage3 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h4 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h4 _ _ hs
  have h2 : ∀ rc mx, v2AdStage2 Γc st rt envPtr out_err Q rc mx →
      v2AdStage2 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage2 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h3 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h3 _ _ hs
  exact v2Call1_mono h fun _ _ hs => h2 _ _ hs

private theorem sp_v2AdFin_of_pure {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hP : rc = 0#32 → P)
    (h : v2AdFin Γc st rt envPtr out_err Q rc m) :
    v2AdFin Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdFin at h ⊢
  by_cases h0 : rc = 0#32
  · rw [ite_eq_left h0] at h ⊢
    exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
      v2Call_mono h2 fun _ _ h3 => sp_v2Call0_mono h3 fun _ h4 =>
        sp_v2AdRetErr_mono h4 fun _ hq => ⟨hq, fun _ => hP h0⟩
  · rw [ite_eq_right h0] at h ⊢
    exact sp_v2Call0_mono h fun _ h1 => v2Obs_retErr_nonzero h0 h1

private theorem sp_v2AdStage6_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage6 Γc st rt envPtr out_err Q rc m) :
    v2AdStage6 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage6 at h ⊢; rw [ite_eq_right hne] at h ⊢
  exact sp_v2AdFin_of_pure (fun h0 => absurd h0 hne) h

private theorem sp_v2AdStage5_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage5 Γc st rt envPtr out_err Q rc m) :
    v2AdStage5 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage5 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact sp_v2AdStage6_nz hne h

private theorem sp_v2AdStage4_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage4 Γc st rt envPtr out_err Q rc m) :
    v2AdStage4 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage4 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact sp_v2AdStage5_nz hne h

private theorem sp_v2AdStage3_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage3 Γc st rt envPtr out_err Q rc m) :
    v2AdStage3 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage3 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact sp_v2AdStage4_nz hne h

private theorem sp_v2AdStage2_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage2 Γc st rt envPtr out_err Q rc m) :
    v2AdStage2 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage2 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact sp_v2AdStage3_nz hne h

private theorem sp_v2AdPipeline_extract_declContains.{u} {InBound : Nat → Prop}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env) (hLpsNodup : lps.Nodup)
    (hStages : v2IndStagesObs InBound budSub env lkenv Γc St0 St1 St2 St3 St4 St5)
    {m0 : Mem 64} {Q : Post [i32]} (hSt0 : St0 st lps lkIt m0)
    (hPipe : v2AdPipeline Γc st rt envPtr out_err Q m0) :
    v2AdPipeline Γc st rt envPtr out_err
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv' ∧
          (∃ vit ∈ vd.types,
            vit.name = lkNameToVName lkIt.name ∧
            ∀ c ∈ lkIt.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name))) m0 := by
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩ := hStages
  unfold v2AdPipeline at hPipe ⊢
  apply v2Call1_mono (sp_v2Call1_strengthen hPipe (fun Q0 hq => hS1 st lps lkIt m0 Q0 hSt0 hq))
  intro rc1 m1 ⟨h2, h1Ok⟩
  by_cases hrc1 : rc1 = 0#32
  · subst hrc1
    obtain ⟨params, indices, resLvl, okInd, h1Chk, hSt1⟩ := h1Ok rfl
    unfold v2AdStage2 at h2 ⊢; rw [ite_eq_left rfl] at h2 ⊢
    apply v2Call1_mono (sp_v2Call1_strengthen h2
      (fun Q1 hq => hS2 st lps lkIt params indices resLvl okInd m1 Q1 hSt1 hq))
    intro rc2 m2 ⟨h3, h2Ok⟩
    by_cases hrc2 : rc2 = 0#32
    · subst hrc2
      obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ :=
        h2Ok rfl
      unfold v2AdStage3 at h3 ⊢; rw [ite_eq_left rfl] at h3 ⊢
      apply v2Call1_mono (sp_v2Call1_strengthen h3
        (fun Q2 hq => hS3 st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB
          hasEtaB hasLEB isNotZeroB m2 Q2 hSt2 hq))
      intro rc3 m3 ⟨h4, h3Ok⟩
      by_cases hrc3 : rc3 = 0#32
      · subst hrc3
        obtain ⟨vCtors, h3Chk, hSt3⟩ := h3Ok rfl
        unfold v2AdStage4 at h4 ⊢; rw [ite_eq_left rfl] at h4 ⊢
        apply v2Call1_mono (sp_v2Call1_strengthen h4
          (fun Q3 hq => hS4 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB
            hasProjsB hasEtaB hasLEB isNotZeroB m3 Q3 hSt3 hq))
        intro rc4 m4 ⟨h5, h4Ok⟩
        by_cases hrc4 : rc4 = 0#32
        · subst hrc4
          have hSt4 := h4Ok rfl
          unfold v2AdStage5 at h5 ⊢; rw [ite_eq_left rfl] at h5 ⊢
          apply v2Call1_mono (sp_v2Call1_strengthen h5
            (fun Q4 hq => hS5 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB
              hasProjsB hasEtaB hasLEB isNotZeroB m4 Q4 hSt4 hq))
          intro rc5 m5 ⟨h6, h5Ok⟩
          by_cases hrc5 : rc5 = 0#32
          · subst hrc5
            have hSt5 := h5Ok rfl
            unfold v2AdStage6 at h6 ⊢; rw [ite_eq_left rfl] at h6 ⊢
            apply v2Call1_mono (sp_v2Call1_strengthen h6
              (fun Q5 hq => hS6 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB
                isKB hasProjsB hasEtaB hasLEB isNotZeroB m5 Q5 hSt5 hq))
            intro rc6 m6 ⟨hFin, h6Ok⟩
            refine sp_v2AdFin_of_pure (fun hrc6 => ?_) hFin
            obtain ⟨lkenv', h6Decl⟩ := h6Ok hrc6
            have hOut := v2Ind_extract_sound_all_regimes.{u} lps lkIt params indices resLvl vCtors
              isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB okInd
              htr hFresh hLpsNodup h1Chk h2Chk h3Chk h6Decl
            refine ⟨_, okInd, lkenv', hOut.2, ⟨lkNameToVName lkIt.name, indices, vCtors⟩,
              List.mem_singleton_self _, rfl, fun c hc => ?_⟩
            have hMemMap : lkNameToVName c.name ∈ vCtors.map VInductCtor.name := by
              rw [h3Chk.1]; exact List.mem_map_of_mem hc
            obtain ⟨vc, hvcM, hvcEq⟩ := List.mem_map.mp hMemMap
            exact ⟨vc, hvcM, hvcEq⟩
          · exact sp_v2AdStage6_nz hrc5 h6
        · exact sp_v2AdStage5_nz hrc4 h5
      · exact sp_v2AdStage4_nz hrc3 h4
    · exact sp_v2AdStage3_nz hrc2 h3
  · exact sp_v2AdStage2_nz hrc1 h2

private theorem sp_stages_obs_guarded.{u} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {declV : LkDecl} {Γc : Env}
    (hFresh : EnvFreshAligned lkenv env)
    (hS1 : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage1Callees InBound budSub env (fun _ _ _ _ _ _ => False) lkenv rt pool lps
          okInd okV invH lctxOk Γc ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        V2IndObsStage1Model.{u} InBound budSub env lps okInd)
    (hCal2 : V2IndObsStage2Callees Γc) (hCal4 : V2IndObsStage4Callees rt pool Γc)
    (hS3 : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      ∃ (Frame : Type) (okV : List LkName → Prop)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage3ClosedCallees InBound budSub env lkenv rt pool lps lkIt params indices resLvl
          okInd okV isKB hasLEB invHInd lctxOkInd Γc ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty) ∧
        V2IndObsStage3Model.{u} InBound budSub env lkenv lps lkIt params indices resLvl okInd
          isRecB isKB hasLEB)
    (hS5 : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
      V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB Γc) :
    v2IndStagesObs InBound budSub env lkenv Γc
      (fun st lps lkIt m0 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
      (fun st lps lkIt params indices resLvl okInd m1 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
      (fun st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB m2 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB ∧
        V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd isRecB isImpredB
          isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m3 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m4 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
      (V2IndObsSt5 env lkenv rt pool) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st lps lkIt m0 Q0 ⟨hDecl, hSt0⟩ hQ0
    obtain ⟨_, okInd, _, _, _, hCal1, hLvlsB, hMod1⟩ := hS1 lps lkIt hDecl
    refine hCal1.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage1_check_type_castB hCal1 hLvlsB hSt0 hQ0)
    obtain ⟨params, indices, resLvl, h1Cast, hSt1⟩ := hok h0
    have h1Ok := v2Obs_stage1_checkOk_of_model.{u} hMod1 h1Cast
    exact ⟨params, indices, resLvl, okInd, h1Ok, hDecl, hMod1.1,
      fun us hl hok => (hMod1.2 us hl hok).1, h1Ok, hSt1⟩
  · intro st lps lkIt params indices resLvl okInd m1 Q1 ⟨hDecl, hEnvCl, hPos, h1Ok, hSt1⟩ hQ1
    refine hCal2.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage2_full_of_mr171 hCal2 h1Ok hSt1 hQ1)
    obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok, hFullSt2⟩ :=
      hok h0
    exact ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok,
      hDecl, hEnvCl, hPos, h1Ok, h2Ok, hFullSt2⟩
  · intro st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB m2 Q2 ⟨hDecl, hEnvCl, hPos, h1Ok, h2Ok, hFullSt2⟩ hQ2
    have hSt2Flags : isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
        TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) := by
      rcases hFullSt2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hKEq, hLEEq, _, _, _, _, _, _, _, hIndTr, _, _, _, _⟩
      exact ⟨hKEq, hLEEq, hIndTr⟩
    obtain ⟨_, _, _, _, hCal3Cl, hParAl, hLctxE, hMod3⟩ :=
      hS3 lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB hDecl h1Ok h2Ok hSt2Flags.1 hSt2Flags.2.1 hSt2Flags.2.2 hPos
    have hCal3 := v2Obs_stage3Callees_of_closed hCal3Cl
    refine hCal3.2.1.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hobs⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage3_check_ctors_castB hFresh hCal3 hParAl hLctxE hFullSt2 hQ2)
    obtain ⟨vCtors, h3Cast, hSt3⟩ := hobs h0
    exact ⟨vCtors, v2Obs_stage3_checkOk_of_model.{u} hFresh h1Ok hPos hMod3 h3Cast,
      hDecl, hEnvCl, h1Ok, hSt3⟩
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m3 Q3 ⟨hDecl, hEnvCl, h1Ok, hSt3⟩ hQ3
    refine hCal4.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 =>
      ⟨hDecl, hEnvCl, h1Ok, hok h0⟩⟩)
      (v2Obs_stage4_declare_ind_ctors hCal4 hSt3 hQ3)
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m4 Q4 ⟨hDecl, hEnvCl, h1Ok, hSt4⟩ hQ4
    obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1Ok
    have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := by
      have h := hFresh lkIt.name hIndAbs
      simpa [vNameToLkName_lkNameToVName] using h
    have hEnvIndCl :
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
        (vd.addIndTypes env).Closed := by
      obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
      exact v2Obs_addIndTypes_closed_of_teleWFB (vIt := ⟨lkNameToVName lkIt.name, indices, vCtors⟩)
        rfl hEnvCl hResWf hParWF0 hIdxWF0
    have ⟨lkenv4, hSt4Sem, _⟩ := hSt4
    have hCal5 := v2Obs_stage5Callees_of_pass5
      (hS5 lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem)
      hEnvFresh hEnvIndCl
    exact v2Obs_stage5_declare_rec hCal5 hSt4 hQ4
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m5 Q5 hSt5 hQ5
    exact v2Obs_stage6_check_rec hCal4.1 hSt5 hQ5

public section

/-- **Declaration-Containment Twin of `v2Obs_ad_add_inductive_extract_fullyClosed`
(`v2Obs_ad_add_inductive_extract_fullyClosed_declContains`):**
discharges `TcCastMeta` in BOTH Stage 1 AND Stage 3 directly from `S : GEnvIndState
boundedHierarchy8 budSub env` + `hConst : DefEqsConstInvB budSub env` AND strengthens the
extraction postcondition with exact inductive/constructor name matching for MR 195 declaration
containment (`vEnvContainsDecl_induct_of_addInduct`)! -/
theorem v2Obs_ad_add_inductive_extract_fullyClosed_declContains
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
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hS1Sem : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (stRaw0 : BitVec 64)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps.length ∧ okInd us0) ∧ okV lps ∧
        (∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ tc : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt pool stRaw0 tc (invH v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt pool stRaw0 tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt pool stRaw0 tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOk H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext ed lctxN Δ F m1},
          tc ≠ 0#64 → lctxOk H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt pool envRaw1 stRaw1 lh ln tc H ext ed F m1 →
          ∀ us, us.length = lps.length → okInd us →
            ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
        (∀ {st tc r us H_tc Fr Δ m2},
          tc ≠ 0#64 → us.length = lps.length → okInd us →
          invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2) ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0))
    (hS3Sem : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      (∃ (Frame : Type) (okV : List LkName → Prop) (stRawInd : BitVec 64)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps.length ∧ okInd us0) ∧ okV lps ∧
        (∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ tc : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt pool stRawInd tc (invHInd v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt pool stRawInd tc (invHInd v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
              lkenvTmp v okV rt pool stRawInd tc (invHInd v tc)
              (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            lps (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOkInd H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOkInd H lctxN lh Δ → lctxOkInd H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOkInd H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOkInd H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext ed lctxN Δ F m1},
          tc ≠ 0#64 → lctxOkInd H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt pool envRaw1 stRaw1 lh ln tc H ext ed F m1 →
          ∀ us, us.length = lps.length → okInd us →
            ∃ Fr, invHInd (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
        (∀ {st tc r us H_tc Fr Δ m2},
          tc ≠ 0#64 → us.length = lps.length → okInd us →
          invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2) ∧
        (∀ {Δ e v1 v2}, TrExprS envInd lkenvTmp lps Δ e v1 →
          TrExprS envInd lkenvTmp lps Δ e v2 → v1 = v2) ∧
        (∀ {Δ curE curV curFi},
          TrExprS envInd lkenvTmp lps Δ curE curV →
          v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
          ∀ {st envRaw1 stRaw1 lh ln te H ext ed td lctxN rest F m cur},
            v2IndTcPre st rt pool envRaw1 stRaw1 lh ln te H ext ed td lctxN rest F m →
            LiveExprIn H cur curE →
            HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur →
            sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
              (st, cur, ()) m
              (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
                v2IndTcPost st rt pool envRaw1 stRaw1 lh ln w.1 te1 H H1 ext ext1 ed td1 lctxN
                  rest F m1 →
                LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp lps Δ wE wV →
                vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
              (fun _ _ _ _ => False)) ∧
        (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
         lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
         lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
         lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
        (∀ {Δ' sname idx e e' eTy projE projTy},
          TrExprS envInd lkenvTmp lps Δ' e e' → vd0.hasIndOcc e' = false →
          TrProj envInd lkenvTmp lps.length Δ'.toVCtx sname idx e' eTy projE projTy →
          vd0.hasIndOcc projE = false) ∧
        (∀ {H lctxN lh Δpar},
          LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
          (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
          lctxOkInd H lctxN lh Δpar) ∧
        (∀ c ∈ lkIt.ctors,
          (∀ us, us.length = lps.length → okInd us →
            LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps (fun i => us.getD i 0) c.type) ∧
          (∀ Δ e, lkExprLC e →
            (∀ us, us.length = lps.length → okInd us →
              ∃ e' T, TrExprS envInd lkenvTmp lps Δ e e' ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                  (fun i => us.getD i 0) Δ.toVCtx e' T) →
            ∀ us, us.length = lps.length → okInd us →
              TcInferPreCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
                lps (fun i => us.getD i 0) Δ true e)) ∧
        (∀ (vCtors : List VInductCtor),
          vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
      (∀ us, us.length = lps.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = lps.length → ls2.length = lps.length →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
      (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
        v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
          params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
        ∀ us, us.length = lps.length → okInd us →
          ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (isRecB = false →
        (∀ us, us.length = lps.length → okInd us →
          lps = [] ∨
          (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
           VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0)
             params.reverse indices)) ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ ls1 : List VLevel, ls1.length = lps.length → (∀ l ∈ ls1, l.WF lps.length) →
            okInd (ls1.map (VLevel.eval v)) →
            (resLvl.inst ls1).eval v = 0 ∨
            ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
             (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))))
    (hFieldBr : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
      V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
            vd okInd lkenv' ∧
          ∀ lps np tys isU, declV = .inductDecl lps np tys isU →
            ∀ it ∈ tys, ∃ vit ∈ vd.types,
              vit.name = lkNameToVName it.name ∧
              ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name)) X := by
  have hmE1 : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv :=
    v2Obs_tcCastMeta_of_gEnvIndState S hConst
  have hCalH := v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCal4 := v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
    hSemA
  have hStages := sp_stages_obs_guarded.{10} (InBound := fun k => k ≤ 8) (budSub := budSub)
    (env := env) (lkenv := lkenv) (rt := rt) (pool := pool) (declV := declV) hFresh
    (fun lps lkIt hDecl => by
      obtain ⟨Frame, okInd, okV, stRaw0, invH, lctxOk, hNE, hOkV, hAllTc, hCoh, hLctxE, hLctxM,
        hMkLoc, hEnter, hExit, hLvlsB, hPos⟩ := hS1Sem lps lkIt hDecl
      exact ⟨Frame, okInd, okV, invH, lctxOk,
        v2Obs_stage1Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          (v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 (stRaw := stRaw0) hNE
            hOkV (fun us hlen hok => ⟨hmE1, hAllTc us hlen hok⟩))
          hCoh hLctxE hLctxM hMkLoc
          (v2Obs_allocFreeTc_bridge_of_canon deps api hL2Sub ro hL1Le hB128 hEnter hExit),
        hLvlsB, v2Obs_stage1Model_of_gEnvIndState S hPos⟩)
    hCal2 hCal4
    (fun lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB hDecl h1 h2 hKEq hLEEq hIndTr hPos => by
      have hmE3 := v2Obs_tcCastMeta_stage3_of_gEnvIndState (isKB := isKB) (hasLEB := hasLEB)
        S hConst hFresh h1
      obtain ⟨⟨Frame, okV, stRawInd, invHInd, lctxOkInd, hNEInd, hOkVInd, hAllTcInd, hCohInd,
        hLctxEInd, hLctxMInd, hMkLocInd, hEnterInd, hExitInd, hTrDet, hNonEasy, hNonLit,
        hProjNoOcc, hLctxPar, hCtorLvls, hCanonHooks, hParAl, hLctxEmptyAll⟩,
        hRes8, hTyEq, hF8, hDum⟩ :=
        hS3Sem lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB hDecl h1 h2 hKEq hLEEq hIndTr hPos
      exact ⟨Frame, okV, invHInd, lctxOkInd,
        v2Obs_stage3ClosedCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          h1.2.2.1
          (v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 (stRaw := stRawInd) hNEInd
            hOkVInd (fun us hlen hok => ⟨hmE3, hAllTcInd us hlen hok⟩))
          hCohInd hLctxEInd hLctxMInd hMkLocInd
          (v2Obs_allocFreeTc_bridge_of_canon deps api hL2Sub ro hL1Le hB128 hEnterInd hExitInd)
          (v2Obs_whnfPos_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hTrDet
            hNonEasy)
          hNonLit hProjNoOcc hLctxPar hCtorLvls hCanonHooks,
        hParAl, hLctxEmptyAll,
        v2Obs_stage3Model_of_gEnvIndState S hFresh hRes8 hTyEq hF8 hDum⟩)
    (fun lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem =>
      v2Obs_pass5Callees_fullyClosed_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        (hFieldBr lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem))
  exact sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X
    (v2Obs_header_walk_decl hCalH hEntry
      (fun st lps lkIt _ hDecl hNd hSt0 hPipe =>
        sp_v2AdPipeline_mono
          (fun r m' ⟨hq, hok⟩ => ⟨hq, fun hr0 => by
            obtain ⟨vd, okInd, lkenv', hOut, hM⟩ := hok hr0
            refine ⟨vd, okInd, lkenv', hOut, fun lps' np' tys' isU' hEq it hit => ?_⟩
            obtain ⟨np0, hEq0⟩ := hDecl
            rw [hEq0] at hEq; injection hEq with _ _ hTysEq _
            subst hTysEq
            rcases List.mem_singleton.mp hit with rfl
            exact hM⟩)
          (sp_v2AdPipeline_extract_declContains.{10} htr hFresh hNd hStages ⟨hDecl, hSt0⟩ hPipe))
      hPre)

private theorem sp_stages_obs_guarded_ok.{u} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {declV : LkDecl} {Γc : Env}
    (okInd0 : List LkName → LkInductiveType → List Nat → Prop)
    (hFresh : EnvFreshAligned lkenv env)
    (hS1 : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okV : List LkName → Prop)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage1Callees InBound budSub env (fun _ _ _ _ _ _ => False) lkenv rt pool lps
          (okInd0 lps lkIt) okV invH lctxOk Γc ∧
        (∀ us, us.length = lps.length → okInd0 lps lkIt us →
          LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        V2IndObsStage1Model.{u} InBound budSub env lps (okInd0 lps lkIt))
    (hCal2 : V2IndObsStage2Callees Γc) (hCal4 : V2IndObsStage4Callees rt pool Γc)
    (hS3 : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl (okInd0 lps lkIt) →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd0 lps lkIt us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      ∃ (Frame : Type) (okV : List LkName → Prop)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage3ClosedCallees InBound budSub env lkenv rt pool lps lkIt params indices resLvl
          (okInd0 lps lkIt) okV isKB hasLEB invHInd lctxOkInd Γc ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty) ∧
        V2IndObsStage3Model.{u} InBound budSub env lkenv lps lkIt params indices resLvl
          (okInd0 lps lkIt) isRecB isKB hasLEB)
    (hS5 : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
      V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB Γc) :
    v2IndStagesObs InBound budSub env lkenv Γc
      (fun st lps lkIt m0 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
      (fun st lps lkIt params indices resLvl okInd m1 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        okInd = okInd0 lps lkIt ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
      (fun st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB m2 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        okInd = okInd0 lps lkIt ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB ∧
        V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd isRecB isImpredB
          isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m3 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m4 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
      (V2IndObsSt5 env lkenv rt pool) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st lps lkIt m0 Q0 ⟨hDecl, hSt0⟩ hQ0
    obtain ⟨_, _, _, _, hCal1, hLvlsB, hMod1⟩ := hS1 lps lkIt hDecl
    refine hCal1.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage1_check_type_castB hCal1 hLvlsB hSt0 hQ0)
    obtain ⟨params, indices, resLvl, h1Cast, hSt1⟩ := hok h0
    have h1Ok := v2Obs_stage1_checkOk_of_model.{u} hMod1 h1Cast
    exact ⟨params, indices, resLvl, okInd0 lps lkIt, h1Ok, hDecl, rfl, hMod1.1,
      fun us hl hok => (hMod1.2 us hl hok).1, h1Ok, hSt1⟩
  · intro st lps lkIt params indices resLvl okInd m1 Q1 ⟨hDecl, hOkEq, hEnvCl, hPos, h1Ok, hSt1⟩ hQ1
    refine hCal2.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage2_full_of_mr171 hCal2 h1Ok hSt1 hQ1)
    obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok, hFullSt2⟩ :=
      hok h0
    exact ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok,
      hDecl, hOkEq, hEnvCl, hPos, h1Ok, h2Ok, hFullSt2⟩
  · intro st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB m2 Q2 ⟨hDecl, hOkEq, hEnvCl, hPos, h1Ok, h2Ok, hFullSt2⟩ hQ2
    subst hOkEq
    have hSt2Flags : isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
        TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) := by
      rcases hFullSt2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hKEq, hLEEq, _, _, _, _, _, _, _, hIndTr, _, _, _, _⟩
      exact ⟨hKEq, hLEEq, hIndTr⟩
    obtain ⟨_, _, _, _, hCal3Cl, hParAl, hLctxE, hMod3⟩ :=
      hS3 lps lkIt params indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB hDecl h1Ok h2Ok hSt2Flags.1 hSt2Flags.2.1 hSt2Flags.2.2 hPos
    have hCal3 := v2Obs_stage3Callees_of_closed hCal3Cl
    refine hCal3.2.1.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hobs⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage3_check_ctors_castB hFresh hCal3 hParAl hLctxE hFullSt2 hQ2)
    obtain ⟨vCtors, h3Cast, hSt3⟩ := hobs h0
    exact ⟨vCtors, v2Obs_stage3_checkOk_of_model.{u} hFresh h1Ok hPos hMod3 h3Cast,
      hDecl, hEnvCl, h1Ok, hSt3⟩
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m3 Q3 ⟨hDecl, hEnvCl, h1Ok, hSt3⟩ hQ3
    refine hCal4.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 =>
      ⟨hDecl, hEnvCl, h1Ok, hok h0⟩⟩)
      (v2Obs_stage4_declare_ind_ctors hCal4 hSt3 hQ3)
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m4 Q4 ⟨hDecl, hEnvCl, h1Ok, hSt4⟩ hQ4
    obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1Ok
    have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := by
      have h := hFresh lkIt.name hIndAbs
      simpa [vNameToLkName_lkNameToVName] using h
    have hEnvIndCl :
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
        (vd.addIndTypes env).Closed := by
      obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
      exact v2Obs_addIndTypes_closed_of_teleWFB (vIt := ⟨lkNameToVName lkIt.name, indices, vCtors⟩)
        rfl hEnvCl hResWf hParWF0 hIdxWF0
    have ⟨lkenv4, hSt4Sem, _⟩ := hSt4
    have hCal5 := v2Obs_stage5Callees_of_pass5
      (hS5 lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem)
      hEnvFresh hEnvIndCl
    exact v2Obs_stage5_declare_rec hCal5 hSt4 hQ4
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m5 Q5 hSt5 hQ5
    exact v2Obs_stage6_check_rec hCal4.1 hSt5 hQ5

/-- **Zero-Constructor Monomorphic Sort-Typed Semantic-Closed Extraction Capstone
(`v2Obs_ad_add_inductive_extract_zeroCtor_semClosed_declContains`):**
discharges EVERY Stage-1/Stage-3 semantic residual (`TcCastMeta`, `hNE`, `hOkV`, `hPos`,
`TrExprCohSub`, `hTrDet`, `hProjNoOcc`, `hParAl`, `hTyEquiv`, `hDum`, `hF8`, `hRes8`, `hCtorLvls`,
`hFieldBr`, `hCanonHooks`, `hLctxE`/`hLctxM`/`hLctxPar`/`hLctxEmptyAll`) directly from
`GEnvIndState`, `DefEqsConstInvB`, `v2Obs_noStructProj`, `LkInductNoHookShadow`, and
monomorphic `0`-ctor sort-typed shape (`lkIt.type = .sort uE`, `lkIt.ctors = []`, e.g., `Empty`,
`MyEmpty` etc.) with ZERO vacuous preconditions! -/
theorem v2Obs_ad_add_inductive_extract_zeroCtor_semClosed_declContains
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
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {lkIt : LkInductiveType} {uE : LkLevel}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hNoSP : v2Obs_noStructProj lkenv)
    (hSortTy : lkIt.type = .sort uE)
    (hNoCtors : lkIt.ctors = [])
    (hNonLit : lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
      lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
      lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
      lkNameToVName lkIt.name ≠ vNameStringOfList)
    (hNoSh : LkInductNoHookShadow [lkIt])
    (hLvlsB : LkExprLevelsBound (fun k => k ≤ 8) budSub env [] (fun _ => 0) (.sort uE))
    (hTc1 : ∃ (Frame : Type) (stRaw0 : BitVec 64)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop),
        (∀ tc : BitVec 64,
          TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv
            (fun _ => 0) (fun _ => True) rt pool stRaw0 tc (invH (fun _ => 0) tc) 0
            (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv
            (fun _ => 0) (fun _ => True) rt pool stRaw0 tc (invH (fun _ => 0) tc)
            (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv
            (fun _ => 0) (fun _ => True) rt pool stRaw0 tc (invH (fun _ => 0) tc)
            (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → v2ObsLctxFvarOk H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext ed lctxN Δ F m1},
          tc ≠ 0#64 → v2ObsLctxFvarOk H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt pool envRaw1 stRaw1 lh ln tc H ext ed F m1 →
          ∃ Fr, invH (fun _ => 0) tc H Fr Δ [] 128 m1) ∧
        (∀ {st tc r H_tc Fr Δ m2},
          tc ≠ 0#64 → invH (fun _ => 0) tc H_tc Fr Δ [] 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2))
    (hTc3 : ∀ (resLvl : VLevel) (isKB hasLEB : Bool),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, [], []⟩
      let vd0 : VInductDecl :=
        { uvars := 0, params := [], types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 (v2Obs_okInd1 [])
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, [], lkIt.type⟩, false⟩)
      ∃ (Frame : Type) (stRawInd : BitVec 64)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop),
        (∀ tc : BitVec 64,
          TcLowerCicInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            (fun _ => 0) (fun _ => True) rt pool stRawInd tc (invHInd (fun _ => 0) tc) 0
            (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDeepInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            (fun _ => 0) (fun _ => True) rt pool stRawInd tc (invHInd (fun _ => 0) tc)
            (sfTcCompiledExtEnv sfBotCodeSpec) ∧
          TcLowerDefEqInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
            lkenvTmp (fun _ => 0) (fun _ => True) rt pool stRawInd tc (invHInd (fun _ => 0) tc)
            (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → v2ObsLctxFvarOk H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ v2ObsLctxFvarOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext ed lctxN Δ F m1},
          tc ≠ 0#64 → v2ObsLctxFvarOk H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt pool envRaw1 stRaw1 lh ln tc H ext ed F m1 →
          ∃ Fr, invHInd (fun _ => 0) tc H Fr Δ [] 128 m1) ∧
        (∀ {st tc r H_tc Fr Δ m2},
          tc ≠ 0#64 → invHInd (fun _ => 0) tc H_tc Fr Δ [] 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2))
    (hNonEasy : ∀ (resLvl : VLevel) (isKB hasLEB : Bool),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, [], []⟩
      let vd0 : VInductDecl :=
        { uvars := 0, params := [], types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, [], lkIt.type⟩, false⟩)
      ∀ {Δ curE curV curFi},
        TrExprS envInd lkenvTmp [] Δ curE curV →
        v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
        ∀ {st envRaw1 stRaw1 lh ln te H ext ed td lctxN rest F m cur},
          v2IndTcPre st rt pool envRaw1 stRaw1 lh ln te H ext ed td lctxN rest F m →
          LiveExprIn H cur curE →
          HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur →
          sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
            (st, cur, ()) m
            (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
              v2IndTcPost st rt pool envRaw1 stRaw1 lh ln w.1 te1 H H1 ext ext1 ed td1 lctxN
                rest F m1 →
              LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp [] Δ wE wV →
              vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
            (fun _ _ _ _ => False))
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr
      (.inductDecl [] 0 [lkIt] false) m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
            vd okInd lkenv' ∧
          ∀ it ∈ [lkIt], ∃ vit ∈ vd.types,
            vit.name = lkNameToVName it.name ∧
            ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name)) X := by
  have hmE1 : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv :=
    v2Obs_tcCastMeta_of_gEnvIndState S hConst
  have hCalH := v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCal4 := v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
    hSemA
  have hStages := sp_stages_obs_guarded_ok.{10} (InBound := fun k => k ≤ 8) (budSub := budSub)
    (env := env) (lkenv := lkenv) (rt := rt) (pool := pool)
    (declV := .inductDecl [] 0 [lkIt] false) (fun lps _ => v2Obs_okInd1 lps) hFresh
    (fun lps lkIt' hDecl => by
      obtain ⟨np, hEq⟩ := hDecl; injection hEq with hLps _ hIt _; subst hLps
      injection hIt with hItEq _; subst hItEq
      obtain ⟨Frame, stRaw0, invH, hLow1, hMk1, hEnt1, hEx1⟩ := hTc1
      refine ⟨Frame, fun _ => True, invH, v2ObsLctxFvarOk,
        v2Obs_stage1Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          (v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 (stRaw := stRaw0)
            (v2Obs_okInd1_nonempty []) trivial (fun us _ hok => ⟨hmE1, by rw [hok]; exact hLow1⟩))
          (fun _ _ _ Δ e => v2Obs_trExprCohSub_of_noStructProj hNoSP Δ e)
          v2Obs_lctxFvarOk_empty v2Obs_lctxFvarOk_mono hMk1
          (v2Obs_allocFreeTc_bridge_of_canon deps api hL2Sub ro hL1Le hB128
            (fun htc hlc hm1 us _ hok => by rw [hok]; exact hEnt1 htc hlc hm1)
            (fun htc _ hok hInv2 => by rw [hok] at hInv2; exact hEx1 htc hInv2)),
        fun us _ hok => by rw [hok, hSortTy]; exact hLvlsB,
        v2Obs_stage1Model_of_gEnvIndState S (v2Obs_okInd1_pos [])⟩)
    hCal2 hCal4
    (fun lps lkIt' params indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB hDecl h1 _ _ _ hIndTr _ => by
      obtain ⟨np, hEq⟩ := hDecl; injection hEq with hLps _ hIt _; subst hLps
      injection hIt with hItEq _; subst hItEq
      rw [hSortTy] at hIndTr
      have hParIdxNil : params = [] ∧ indices = [] ∧ lkLevelToVLevel [] uE = some resLvl := by
        cases hpi : params ++ indices with
        | nil =>
          rw [hpi] at hIndTr; cases hIndTr with
          | sort huL =>
            have hE := List.append_eq_nil_iff.mp hpi
            exact ⟨hE.1, hE.2, huL⟩
        | cons _ _ => rw [hpi, VExpr.foralls] at hIndTr; cases hIndTr
      obtain ⟨rfl, rfl, huL⟩ := hParIdxNil
      have hRes8 : ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
          resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8 := by
        intro us _ hok; rw [hok]
        have h2 : resLvl.eval (fun _ => 0) + 2 ≤ 8 := hLvlsB resLvl huL
        have hEqFn : (fun i => (List.replicate ([] : List LkName).length 1).getD i 0) =
            fun _ => 0 := rfl
        rw [hEqFn]; omega
      have hNoSP3 := v2Obs_noStructProj_setConst_ax (av := ⟨⟨lkIt.name, [], lkIt.type⟩, false⟩)
        hNoSP
      have hmE3 := v2Obs_tcCastMeta_stage3_of_gEnvIndState (isKB := isKB) (hasLEB := hasLEB)
        S hConst hFresh h1
      obtain ⟨Frame, stRawInd, invHInd, hLow3, hMk3, hEnt3, hEx3⟩ :=
        hTc3 resLvl isKB hasLEB
      refine ⟨Frame, fun _ => True, invHInd, v2ObsLctxFvarOk,
        v2Obs_stage3ClosedCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          h1.2.2.1
          (v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 (stRaw := stRawInd)
            (v2Obs_okInd1_nonempty []) trivial
            (fun us _ hok => ⟨hmE3, by rw [hok]; exact hLow3⟩))
          (fun _ _ _ Δ e => v2Obs_trExprCohSub_of_noStructProj hNoSP3 Δ e)
          v2Obs_lctxFvarOk_empty v2Obs_lctxFvarOk_mono hMk3
          (v2Obs_allocFreeTc_bridge_of_canon deps api hL2Sub ro hL1Le hB128
            (fun htc hlc hm1 us _ hok => by rw [hok]; exact hEnt3 htc hlc hm1)
            (fun htc _ hok hInv2 => by rw [hok] at hInv2; exact hEx3 htc hInv2))
          (v2Obs_whnfPos_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
            (v2Obs_trExprS_det_of_noStructProj hNoSP3) (hNonEasy resLvl isKB hasLEB))
          hNonLit
          (fun _ _ hProj => False.elim (v2Obs_not_trProj_of_noStructProj hNoSP3 hProj))
          v2Obs_lctxFvarOk_par_nil
          (fun c hc => by rw [hNoCtors] at hc; cases hc)
          (fun vCtors hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl hMap hNoSh),
        v2Obs_ctorParamAlign_nil env lkenv [] lkIt [] resLvl isKB hasLEB,
        v2Obs_lctxFvarOk_empty_of_chain,
        v2Obs_stage3Model_of_gEnvIndState S hFresh hRes8 (v2Obs_tyEquiv_mono h1 hRes8)
          (fun vCtors _ _ h3 _ _ _ c hc => by
            have hMap := h3.1; rw [hNoCtors] at hMap
            have hNil : vCtors = [] := by cases vCtors <;> simp at hMap ⊢
            rw [hNil] at hc; cases hc)
          (fun _ => v2Obs_dummyLvl_mono h1.2.1 hRes8)⟩)
    (fun lps lkIt' params indices resLvl vCtors isKB hasLEB lkenv4 hDecl _ => by
      obtain ⟨np, hEq⟩ := hDecl; injection hEq with hLps _ hIt _; subst hLps
      injection hIt with hItEq _; subst hItEq
      exact v2Obs_pass5Callees_fullyClosed_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
        hSemA (by
          refine ⟨fun _ _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩ <;>
            (rw [hNoCtors] at h; cases h)))
  exact sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X
    (v2Obs_header_walk_decl hCalH hEntry
      (fun st lps lkIt' _ hDecl hNd hSt0 hPipe =>
        sp_v2AdPipeline_mono
          (fun r m' ⟨hq, hok⟩ => ⟨hq, fun hr0 => by
            obtain ⟨vd, okInd, lkenv', hOut, hM⟩ := hok hr0
            refine ⟨vd, okInd, lkenv', hOut, fun it hit => ?_⟩
            obtain ⟨np0, hEq0⟩ := hDecl; injection hEq0 with _ _ hItEq _; injection hItEq with hE _
            subst hE; rcases List.mem_singleton.mp hit with rfl; exact hM⟩)
          (sp_v2AdPipeline_extract_declContains.{10} htr hFresh hNd hStages ⟨hDecl, hSt0⟩ hPipe))
      hPre)

end

#assert_std3 v2Obs_okInd1
#assert_std3 v2Obs_okInd1_nonempty
#assert_std3 v2Obs_okInd1_pos
#assert_std3 v2Obs_noStructProj
#assert_std3 v2Obs_noStructProj_setConst_ax
#assert_std3 v2Obs_not_trProj_of_noStructProj
#assert_std3 v2Obs_trExprS_noProj_of_noStructProj
#assert_std3 v2Obs_trExprCohSub_of_noStructProj
#assert_std3 v2Obs_trExprS_det_of_noStructProj
#assert_std3 v2Obs_nonLit_of_prelude_declared
#assert_std3 v2Obs_ctorParamAlign_nil
#assert_std3 v2Obs_vLevel_wf0_equiv_ofNat
#assert_std3 v2Obs_tyEquiv_mono
#assert_std3 v2Obs_dummyLvl_mono
#assert_std3 v2ObsLctxFvarOk
#assert_std3 v2Obs_lctxFvarOk_empty
#assert_std3 v2Obs_lctxFvarOk_empty_of_chain
#assert_std3 v2Obs_lctxFvarOk_par_nil
#assert_std3 v2Obs_lctxFvarOk_mono
#assert_std3 v2Obs_lctxFvarOk_mkLocalFor_of_canon
#assert_std3 sfV2Capstone_indExtract_to_wfStd3_declContains
#assert_std3 v2Obs_ad_add_inductive_extract_fullyClosed_declContains
#assert_std3 v2Obs_ad_add_inductive_extract_zeroCtor_semClosed_declContains

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage13SemProps
