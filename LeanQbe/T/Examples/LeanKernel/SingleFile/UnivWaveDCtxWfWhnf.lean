/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB`-Guarded WHNF Master Constructors & Wave-D WP Lifts
(`SingleFile/UnivWaveDCtxWfWhnf`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `@[extern]`,
`0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of public declarations) master constructors
and Wave-D (`SF-D4b`) compiled WP adapters upgrading `WhnfRecCicRulesCastB` / `BetaOneSoundCastB`
to `CtxWfCastB`-guarded `WhnfRecCicRulesCastBWf` / `BetaOneSoundCastBWf` (**ZERO** unguarded-`Γ`
`→ False`!):

1. **Master Pure-CIC Constructors:**
   - `tcCastMeta_of_sfMetaIndCore` (uniform across BOTH `SfMetaIndState` and `SfMetaIndState7`).
   - `whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB` &
     `whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB7` (at exact `bud`, ZERO budget widening!).
   - `whnfRecCicRulesCastBWf_of_sfMetaIndState` (`SfMetaIndState` + `CrMetaBaseWf` →
     `WhnfRecCicRulesCastBWf` ∧ `BetaOneSoundCastBWf`).
   - `whnfRecCicRulesCastBWf_of_sfMetaIndState7` (`SfMetaIndState7` + `CrMetaBaseWf` →
     `WhnfRecCicRulesCastBWf` ∧ `BetaOneSoundCastBWf`).
   - `whnfRecCicRulesCastBWf_of_wfMetaBundle` (`SfMetaIndWfMetaBundle` →
     `WhnfRecCicRulesCastBWf` ∧ `BetaOneSoundCastBWf`).
   - `whnfRecCicRulesCastBWf_and_betaOneWf_of_gEnvModel` (`SF-E5-CicCrNorm` `GEnvModel` +
     `DefEqsSynInvB` + `DefEqsLamInvCastB` → `WhnfRecCicRulesCastBWf` ∧ `BetaOneSoundCastBWf`).
2. **Wave-D (`SF-D4b`) Compiled WP Lifts onto `invH → CtxWfCastB Δ.toVCtx`:**
   - `whnf_core_app_castB_wf_wp`: directly lifts compiled `whnf_core_app_castB_betaSafe_wp` onto
     `BetaOneSoundCastBWf` + `hInvWf` (**ZERO** unguarded `BetaOneSoundCastB`!).
   - `tcLowerDeepInvH_of_betaSafe_and_betaOneWf`: directly upgrades ANY `TcLowerDeepBetaSafeInvH`
     + `BetaOneSoundCastBWf` + `hInvWf` → **VERBATIM `UnivTcFullCicCic2.TcLowerDeepInvH`**!
   - `sfAssembly_tcLowerDeepInvH_of_betaSafe_and_betaOneWf`: specializes directly to
     `SfAssemblyInvH` (auto-discharging `hInvWf` via `sfAssemblyInvH_ctxWfCastB`!).
   - `whnfRecCicRulesCastBWf_at_invH` & `whnfRecCicRulesCastB_of_wf_of_allCtxWf`: runtime rule
     dispatch under `hInvWf` and exact bridge characterization.
-/

set_option autoImplicit false
set_option framecalc.check true

open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (LiveVLCtxChainWfCastB SfUnifiedTcCfg)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnfRules

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivWaveDCtxWfWhnf leaked arch imports: {arch.toList}"

private theorem rec_us_len_eq_of_constsTr {InBound bud env oc lkenv v}
    (hConstsTr : ∀ (nm : LkName) (ci : LkConstInfo), lkenv.find? nm = some ci →
      ∃ vc : VConstant, env.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧ vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type)
    (hConst : DefEqsConstInvB bud env)
    {lps : List LkName} {Δ : VLCtx} {recNm : LkName} {rv : LkRecursorVal}
    {recUs : List LkLevel} {recUs' : List VLevel} {T : VExpr}
    (hFind : lkenv.find? recNm = some (.recInfo rv))
    (hus : lkLevelsToVLevels lps recUs = some recUs')
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (.const (lkNameToVName recNm) recUs') T) :
    recUs.length = rv.toConstantVal.levelParams.length := by
  obtain ⟨vc, hvc, _, huv, _⟩ := hConstsTr recNm (.recInfo rv) hFind
  obtain ⟨ci, hci, hlen, _⟩ := isDefEqCastB_const_inv hConst hT
  rw [hvc] at hci; injection hci with hEq; subst hEq
  have huv' : vc.uvars = rv.toConstantVal.levelParams.length := huv
  have hwf := (lkLevelsToVLevels_wf hus).1; omega

private theorem rec_k_target_of_recWf_noWf {InBound bud env oc lkenv}
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal}
    (hFindR : lkenv.find? recNm = some (.recInfo rv))
    (hFindI : lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv))
    (hk : rv.k = true) :
    rv.numParams = iv.numParams ∧
    ∃ (decl : VInductDecl) (df : VDefEq),
      decl.numParams = iv.numParams ∧
      (∀ d ∈ decl.allDefEqs, env.defeqs d) ∧
      decl.kDefEq? = some df := by
  obtain ⟨decl, d, hd, _, hMajNm, hRvP, _, _, _, hRvK, ⟨_, _, hdwf⟩, hAllDF, hIndC, hRecC, _,
    _⟩ := hRecWf.rec_corr hFindR
  obtain ⟨decl0, d0, hd0, _, hIvNm, hIvP, _, _, _, _, _, _, hIndC0, hRecC0, _, _⟩ :=
    hRecWf.induct_corr hFindI
  have hIsK : decl.isK = true := hRvK.symm.trans hk
  have hKT := hdwf.isK_iff.mp hIsK
  unfold VInductDecl.IsKTarget at hKT
  cases hts : decl.types with
  | nil => rw [hts] at hKT; exact False.elim hKT.2
  | cons it rest =>
    cases rest with
    | cons _ _ => rw [hts] at hKT; exact False.elim hKT.2
    | nil =>
      rw [hts] at hKT; dsimp only at hKT
      cases hcs : it.ctors with
      | nil => rw [hcs] at hKT; exact False.elim hKT.2
      | cons c restC =>
        cases restC with
        | cons _ _ => rw [hcs] at hKT; exact False.elim hKT.2
        | nil =>
          have hKSome : ∃ df, decl.kDefEq? = some df := by
            unfold VInductDecl.kDefEq?; simp [hIsK, hts, hcs]
          obtain ⟨df, hKdf⟩ := hKSome
          have hd0z : d = 0 := by rw [hts] at hd; simp at hd; omega
          subst hd0z
          have hItNm : it.name = (decl0.types[d0]'hd0).name := by
            have h1 : it.name = (decl.types[0]'hd).name := by simp [hts]
            rw [h1, ← hMajNm, hIvNm]
          have hPeq : decl.numParams = decl0.numParams := by
            have hIndEq : some (VConstant.mk decl.uvars (decl.indTypeExpr it)) =
                some (VConstant.mk decl0.uvars (decl0.indTypeExpr (decl0.types[d0]'hd0))) := by
              have h1 := hIndC; simp only [hts, List.getElem_cons_zero] at h1
              exact h1.symm.trans (by rw [hItNm]; exact hIndC0)
            have hRecEq : some (VConstant.mk decl.recUvars (decl.recTypeExpr 0 it)) =
                some (VConstant.mk decl0.recUvars
                  (decl0.recTypeExpr d0 (decl0.types[d0]'hd0))) := by
              have h1 := hRecC; simp only [hts, List.getElem_cons_zero] at h1
              exact h1.symm.trans (by rw [hItNm]; exact hRecC0)
            injection hIndEq with hIC; injection hIC with _ hITy
            injection hRecEq with hRC; injection hRC with _ hRTy
            have hPI := congrArg List.length
              (by
                unfold VInductDecl.indTypeExpr at hITy
                have go : ∀ (ds1 ds2 : List VExpr) (b1 b2 : VExpr),
                    (∀ A B, b1 ≠ .forallE A B) → (∀ A B, b2 ≠ .forallE A B) →
                    VExpr.foralls ds1 b1 = VExpr.foralls ds2 b2 → ds1 = ds2 := by
                  intro ds1; induction ds1 with
                  | nil =>
                    intro ds2 _ _ h1 _ h; cases ds2 with
                    | nil => rfl | cons d2 rs2 => exact False.elim (h1 d2 _ h)
                  | cons d1 rs1 ih =>
                    intro ds2 _ _ h1 h2 h; cases ds2 with
                    | nil => exact False.elim (h2 d1 _ h.symm)
                    | cons d2 rs2 =>
                      simp only [VExpr.foralls, List.foldr_cons] at h; injection h with hd' htl
                      rw [hd', ih rs2 _ _ h1 h2 htl]
                exact go _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hITy)
            have hIeq : it.indices.length = (decl0.types[d0]'hd0).indices.length := by
              unfold VInductDecl.recTypeExpr at hRTy
              have goRet : ∀ (ds1 ds2 : List VExpr) (b1 b2 : VExpr),
                  (∀ A B, b1 ≠ .forallE A B) → (∀ A B, b2 ≠ .forallE A B) →
                  VExpr.foralls ds1 b1 = VExpr.foralls ds2 b2 → b1 = b2 := by
                intro ds1; induction ds1 with
                | nil =>
                  intro ds2 _ _ h1 _ h; cases ds2 with
                  | nil => exact h | cons d2 rs2 => exact False.elim (h1 d2 _ h)
                | cons d1 rs1 ih =>
                  intro ds2 _ _ h1 h2 h; cases ds2 with
                  | nil => exact False.elim (h2 d1 _ h.symm)
                  | cons d2 rs2 =>
                    simp only [VExpr.foralls, List.foldr_cons] at h; injection h with _ htl
                    exact ih rs2 _ _ h1 h2 htl
              have hne : ∀ (f : VExpr) (as : List VExpr), (∀ A B, f ≠ .forallE A B) →
                  ∀ A B, VExpr.apps f as ≠ .forallE A B := by
                intro f as; induction as generalizing f with
                | nil => intro hf; exact hf
                | cons a rs iha => intro _; exact iha (.app f a) (fun _ _ h => by cases h)
              have hRet := goRet _ _ _ _ (hne _ _ (fun _ _ h => by cases h))
                (hne _ _ (fun _ _ h => by cases h)) hRTy
              have hAppLen : ∀ (f : VExpr) (as : List VExpr), (∀ x y, f ≠ .app x y) →
                  (VExpr.apps f as).getAppArgs = as := by
                intro f as hf
                have goA : ∀ (g : VExpr) (xs acc : List VExpr),
                    (VExpr.apps g xs).getAppArgsAcc acc = g.getAppArgsAcc (xs ++ acc) := by
                  intro g xs; induction xs generalizing g with
                  | nil => intro _; rfl | cons a rs iha => intro acc; exact iha (.app g a) acc
                have h1 := goA f as []; simp only [List.append_nil] at h1
                cases f with
                | app x y => exact False.elim (hf x y rfl)
                | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ =>
                  simpa [VExpr.getAppArgs, VExpr.getAppArgsAcc] using h1
              have hArgs := (hAppLen _ _ (fun _ _ h => by cases h)).symm.trans
                ((congrArg VExpr.getAppArgs hRet).trans (hAppLen _ _ (fun _ _ h => by cases h)))
              have hlen := congrArg List.length hArgs
              simp only [List.length_append, VExpr.bvars_length, List.length_cons,
                List.length_nil] at hlen; omega
            simp only [List.length_append] at hPI
            unfold VInductDecl.numParams; omega
          exact ⟨by omega, decl, df, by omega, hAllDF, hKdf⟩

public section

/-! ## 1. Uniform `TcCastMeta` & Master `WhnfRecCicRulesCastBWf` Constructors -/

/-- Construct `TcCastMeta` directly from ANY `SfMetaIndCore` (uniform across BOTH `SfMetaIndState`
and `SfMetaIndState7`, requiring ONLY `hCl`, `hCur`, `hPi`, `hApp`, `hConst`, `hSort`!). -/
theorem tcCastMeta_of_sfMetaIndCore {InBound Hsem budSub bud env oc lkenv Msem}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem) :
    TcCastMeta InBound bud env oc lkenv where
  inBound_wf := S.hIB
  metaCast :=
    { closed := S.hCl
      embed_isDefEqB := fun h => isDefEqB_to_castB h
      defeq_cast := fun hd ht => .defeq_cast hd ht
      ctx_conv := fun hcc h => isDefEqCastB_ctxConv hcc h
      pi_inv := fun h => isDefEqCastB_pi_inv S.hCl S.hPi S.hCur h
      pi_inv_cod := fun h => isDefEqCastB_pi_inv_cod S.hCl S.hPi S.hCur h
      app_inv := fun h => isDefEqCastB_app_inv S.hCl S.hApp S.hCur h
      tr_defeq_noProj := fun _ hnp h1 h2 ht => by
        rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
      tr_defeq := fun _ hΔ h1 h2 hcoh ht =>
        trExprS_castB_coherent S.hCl S.hPi S.hApp S.hConst S.hCur hΔ h1 h2 hcoh ht
      tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2 h1
          h2 =>
        .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
          h1 h2
      tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1
          h2 =>
        proj_coherence_sort_of_hasType S.hCl S.hApp S.hConst S.hCur
          h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2
      tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1
          h2 =>
        proj_coherence_of_hasType S.hCl S.hApp S.hConst S.hCur
          h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2 }
  curIdx_lt := S.hCur
  sort_inv := fun h => isDefEqCastB_sort_inv S.hSort h

/-- **Master Pure-CIC Discharge of ALL 16 Fields of `WhnfRecCicRulesCastBLinkedWf`** directly from
`TrEnvCastB` + `LkEnvRecWf` + `NatOpsEnvSoundCastB` + `WhnfRecSpineMetaCastBWf` (**ZERO**
unguarded-`Γ` `PiDomTransferCastB`!). -/
theorem whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB {InBound budSub bud env oc lkenv v}
    (hIB : InBoundWf InBound) (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (happ : DefEqsAppInvCastB InBound bud env oc) (hConst : DefEqsConstInvB bud env)
    (hQSync : BudQuotSynced bud env) (hEtaBud : BudEtaSynced bud env)
    (hNatOps : NatOpsEnvSoundCastB InBound bud env oc)
    (hRecWf : LkEnvRecWf InBound bud env oc lkenv)
    (hProjAr : ProjArityOk env lkenv)
    (hSpine : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v) :
    WhnfRecCicRulesCastBLinkedWf InBound bud env oc lkenv v where
  natOps := natOpsDefEqSoundCastBWf_of_envSound htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) hNatOps
  rec_idx_lt := hRecWf.rec_idx_lt
  rec_lparams_len_lt := hRecWf.rec_lparams_len_lt
  rec_us_len_eq := fun _ => rec_us_len_eq_of_trEnvCastB htr hConst
  rec_rule_rhs_reduced := hRecWf.rec_rule_rhs_reduced
  rec_rule_rhs_lc := rec_rule_rhs_lc_of_recWf hRecWf
  rec_rule_rhs_noProj := fun hFind hRule =>
    lkExprNoProj_of_noProjNoLet (hRecWf.rec_rule_rhs_noProjNoLet hFind hRule)
  rec_major_sort_bound := rec_major_sort_bound_wf_of_wf htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) hRecWf hSpine
  proj_red_sound := proj_red_sound_wf_of_wf htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) hRecWf hProjAr hSpine
  quot_lift_red_sound := quot_lift_red_sound_wf_of_wf htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) htr.quot_tr
    (fun hqi _ _ hok => (wfStd3CastB_quot_inBound htr.wf_cast hqi).2 hok) hQSync hSpine
  quot_ind_red_sound := quot_ind_red_sound_wf_of_wf hIB htr.wf_cast.closed happ hConst
    (@htr.wf_cast.curIdx_lt) htr.quot_tr
    (fun hqi _ hok => (wfStd3CastB_quot_inBound htr.wf_cast hqi).1 hok) hSpine
  rec_k_target := rec_k_target_of_recWf htr.wf_cast hRecWf
  k_target_rule := k_target_rule_linked_wf_of_wf hIB htr.wf_cast happ hConst hRecWf hSpine
  ind_has_eta := ind_has_eta_of_recWf hRecWf
  eta_struct_rule :=
    eta_struct_rule_linked_wf_of_wf htr.wf_cast happ hConst hRecWf hEtaBud hSpine
  induct_iota_sound := induct_iota_sound_wf_of_wf htr.wf_cast.closed hmE happ hConst
    (@htr.wf_cast.curIdx_lt) hRecWf hSpine

/-- **Regime A Headroom-7 Master Constructor (`whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB7`):**
discharges ALL 16 fields of `WhnfRecCicRulesCastBLinkedWf` at the EXACT budget `bud` of a
`SfMetaIndState7` (using `wfStd3CastB7_to_wfStd3CastB8` internally without widening `bud`!). -/
theorem whnfRecCicRulesCastBLinkedWf_of_sfMetaIndState7 {budSub bud env lkenv Msem v}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hSpine : WhnfRecSpineMetaCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v) :
    WhnfRecCicRulesCastBLinkedWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v := by
  obtain ⟨budSub8, bud8, _, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 S.wf7
  have hmE := tcCastMeta_of_sfMetaIndCore S.toSfMetaIndCore
  have hRecWf : LkEnvRecWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv :=
    S.hRecWf.to_lkEnvRecWf
  exact
    { natOps := natOpsDefEqSoundCastBWf_of_envSound S.hCl S.hApp S.hConst (fun hc => False.elim hc)
        S.hNatOps
      rec_idx_lt := hRecWf.rec_idx_lt
      rec_lparams_len_lt := hRecWf.rec_lparams_len_lt
      rec_us_len_eq := fun _ => rec_us_len_eq_of_constsTr S.hConstsTr S.hConst
      rec_rule_rhs_reduced := hRecWf.rec_rule_rhs_reduced
      rec_rule_rhs_lc := rec_rule_rhs_lc_of_recWf hRecWf
      rec_rule_rhs_noProj := fun hFind hRule =>
        lkExprNoProj_of_noProjNoLet (hRecWf.rec_rule_rhs_noProjNoLet hFind hRule)
      rec_major_sort_bound :=
        rec_major_sort_bound_wf_of_wf S.hCl S.hApp S.hConst (fun hc => False.elim hc) hRecWf hSpine
      proj_red_sound :=
        proj_red_sound_wf_of_wf S.hCl S.hApp S.hConst (fun hc => False.elim hc) hRecWf
          S.to_projArityOk hSpine
      quot_lift_red_sound := quot_lift_red_sound_wf_of_wf S.hCl S.hApp S.hConst
        (fun hc => False.elim hc) S.hQuotTr
        (fun hqi _ _ hok => (wfStd3CastB_quot_inBound hwf8 hqi).2 (hBudLE.1 _ _ hok))
        S.hQSync hSpine
      quot_ind_red_sound := quot_ind_red_sound_wf_of_wf S.hIB S.hCl S.hApp S.hConst
        (fun hc => False.elim hc) S.hQuotTr
        (fun hqi _ hok => (wfStd3CastB_quot_inBound hwf8 hqi).1 (hBudLE.1 _ _ hok)) hSpine
      rec_k_target := rec_k_target_of_recWf_noWf hRecWf
      k_target_rule := k_target_rule_linked_wf_of_wf S.hIB hwf8 S.hApp S.hConst hRecWf hSpine
      ind_has_eta := ind_has_eta_of_recWf hRecWf
      eta_struct_rule :=
        eta_struct_rule_linked_wf_of_wf hwf8 S.hApp S.hConst hRecWf S.hEtaBud hSpine
      induct_iota_sound :=
        induct_iota_sound_wf_of_wf S.hCl hmE S.hApp S.hConst (fun hc => False.elim hc)
          hRecWf hSpine }

/-- **Direct `SF-E5-MetaInd` (`SfMetaIndWfMetaBundle`) → `WhnfRecCicRulesCastBWf` +
`BetaOneSoundCastBWf`**! -/
theorem whnfRecCicRulesCastBWf_of_wfMetaBundle {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  have hmE : TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv :=
    ⟨B.hIB, tcEnvMetaCastB_of_wfStd3CastB_exact B.htrEnv.wf_cast B.hPi B.hApp B.hConst,
     @B.htrEnv.wf_cast.curIdx_lt, fun h => isDefEqCastB_sort_inv B.hSort h⟩
  have hL := whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB B.hIB B.htrEnv hmE B.hApp B.hConst
    B.hQSync B.hEtaBud B.hNatOps B.hRecWf B.hProjAr B.hSpineWf
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL B.hKLink B.hNoEtaEnv, B.hBetaOneWf⟩

/-- **Direct `SF-E5-MetaInd` (`SfMetaIndState` + `CrMetaBaseWf`) → `WhnfRecCicRulesCastBWf` +
`BetaOneSoundCastBWf`**! -/
theorem whnfRecCicRulesCastBWf_of_sfMetaIndState {InBound Hsem budSub bud env lkenv Msem v}
    (S : SfMetaIndState InBound Hsem budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (C : CrMetaBaseWf InBound bud env v) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  have hmE := sfMetaIndState_to_castMeta S
  have hSpine := sfMetaIndState_to_whnfRecSpineWf S hNZI C
  have hL := whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB S.hIB S.to_trEnvCastB hmE S.hApp S.hConst
    S.hQSync S.hEtaBud S.hNatOps S.hRecWf.to_lkEnvRecWf S.to_projArityOk hSpine
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL hKLink hNoEtaEnv, C.to_betaOneWf S.hCl S.hApp S.hLam⟩

/-- **Direct `SF-E5-MetaInd` (`SfMetaIndState7` + `CrMetaBaseWf`) → `WhnfRecCicRulesCastBWf` +
`BetaOneSoundCastBWf`** at `Sort 0..8` (`<= std3`, ZERO `OmegaInaccessible`!)! -/
theorem whnfRecCicRulesCastBWf_of_sfMetaIndState7 {budSub bud env lkenv Msem v}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hNZI : NoZeroIndexOneCtor lkenv)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (C : CrMetaBaseWf InBound8 bud env v) :
    WhnfRecCicRulesCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound8 bud env (fun _ _ _ _ _ _ => False) v := by
  have hSpine := C.to_whnfRecSpineWf boundedHierarchy8 S.hCl S.hApp S.hConst S.hLam S.hDModel
    S.hRecWf.to_lkEnvRecWf hNZI
  have hL := whnfRecCicRulesCastBLinkedWf_of_sfMetaIndState7 S hSpine
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL hKLink hNoEtaEnv, C.to_betaOneWf S.hCl S.hApp S.hLam⟩

/-- **Direct `SF-E5-CicCrNorm` (`GEnvModel` + `DefEqsSynInvB` + `DefEqsLamInvCastB`) →
`WhnfRecCicRulesCastBWf` + `BetaOneSoundCastBWf`** (**ZERO** `CrMetaBaseWf`, **ZERO**
unguarded-`Γ` `→ False`!)! -/
theorem whnfRecCicRulesCastBWf_and_betaOneWf_of_gEnvModel {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {v : Nat → Nat}
    (hIB : InBoundWf InBound)
    (htr : TrEnvCastB InBound budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hmE : TcCastMeta InBound bud env (fun _ _ _ _ _ _ => False) lkenv)
    (happ : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hConst : DefEqsConstInvB bud env)
    (hQSync : BudQuotSynced bud env) (hEtaBud : BudEtaSynced bud env)
    (hNatOps : NatOpsEnvSoundCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hRecWf : LkEnvRecWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hProjAr : ProjArityOk env lkenv)
    (hKLink : ∀ {ivVal : LkInductiveVal} {decl : VInductDecl} {df : VDefEq},
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      decl.numParams = ivVal.numParams → (∀ d ∈ decl.allDefEqs, env.defeqs d) →
      decl.kDefEq? = some df →
      ∃ it, decl.types = [it] ∧ it.name = lkNameToVName ivVal.toConstantVal.name)
    (hNoEtaEnv : ∀ {decl : VInductDecl} {df : VDefEq},
      (∀ d ∈ decl.allDefEqs, env.defeqs d) → decl.structEtaDefEq? = some df → False)
    (hvPos : ∀ i, 1 ≤ v i)
    (hM : ∀ U, ∃ M, GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    (hPiInd : ∀ {U Γ e A B I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e (.forallE A B) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e
        (VExpr.apps (.const I ls) args) → False)
    (hSortInd : ∀ {U Γ u' I ls args},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (.sort u')
        (VExpr.apps (.const I ls) args) → False)
    (hQuotInj : ∀ {U Γ x u1 u2 α1 α2 r1 r2},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ → QuotInitialized env →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 (.sort u1) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α2 (.sort u2) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r2
        (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ r1 r2
        (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))))
    (hIndInj : ∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      (∀ df ∈ decl.allDefEqs, env.defeqs df) →
      env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (ps1[i]'hi) T) →
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (idxs1[j]'hj) T) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ x
        (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
          (idxs1[j]'hj) (idxs2[j]'(by omega)) T))
    (hNoOneCtor : ∀ (ivVal : LkInductiveVal) (ctorNm : LkName),
      lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
      ivVal.ctors = [ctorNm] → False) :
    WhnfRecCicRulesCastBWf InBound bud env (fun _ _ _ _ _ _ => False) lkenv v ∧
    BetaOneSoundCastBWf InBound bud env (fun _ _ _ _ _ _ => False) v := by
  have hSpine := whnfRecSpineMetaCastBWf_of_gEnvModel H htr.wf_cast.closed hvPos hM hSyn hLam
    hPiInd hSortInd hQuotInj hIndInj hNoOneCtor
  have hL := whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB hIB htr hmE happ hConst hQSync hEtaBud
    hNatOps hRecWf hProjAr hSpine
  exact ⟨whnfRecCicRulesCastBWf_of_linkedWf hL hKLink hNoEtaEnv,
    betaOneSoundCastBWf_of_gEnvModel H htr.wf_cast.closed hvPos hM hSyn⟩

/-! ## 2. Wave-D (`SF-D4b`) Compiled WHNF WP Lifting onto `CtxWfCastB`-Guarded Meta -/

/-- **Compiled `SF-D4b` Field 7 Lift (`whnf_core_app_castB_wf_wp`)**:
directly upgrades compiled `whnf_core_app_castB_betaSafe_wp` onto `CtxWfCastB`-guarded
`BetaOneSoundCastBWf` whenever `invH` guarantees `CtxWfCastB ... Δ.toVCtx` (auto-discharged for
`SfAssemblyInvH` via `sfAssemblyInvH_ctxWfCastB`, **ZERO** unguarded `BetaOneSoundCastB`!)! -/
theorem whnf_core_app_castB_wf_wp
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext Γc}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hbetaWf : BetaOneSoundCastBWf InBound bud env oc v)
    (hInvWf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hl : WhnfCastBLowerExtH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e cr cp cache fE aE e' A m Q}
    (hv : okV lps) (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.app fE aE))
    (htr : TrExprS env lkenv lps Δ (.app fE aE) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hWhnfCore : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWhnfCoreC : ∀ {H0 S0 Fr0 x x' T cr' cp' ca' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      ExpDefEqPostH InBound bud env oc lkenv v invH H0 S0 Fr0 k Δ lps x' T Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRedRec : ∀ {H0 S0 Fr0 x x' T cr' cp' m' Q'}, invH H0 Fr0 Δ lps k m' →
      LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
      (∀ r H1 m'', BorrowStepH S0 H0 H1 → invH H1 Fr0 Δ lps k m'' →
        (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
        Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqPostH InBound bud env oc lkenv v invH H S Fr k Δ lps e' A Q) :
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m :=
  whnf_core_app_castB_betaSafe_wp hmE hl hext hv hm hfp hSe hd hlc hcoh htr heT
    (fun hm' hfp' hS' hd' hT' hQ' => hWhnfCore hm' hfp' hS' hd' hT'
      fun ok r err H1 m'' hbr1 hm1 hok => hQ' ok r err H1 m'' hbr1 hm1 fun h1 =>
        let ⟨hfr, r', hdr', hdeq⟩ := hok h1
        ⟨hfr, r', hdr', hdeq, betaSafeExpr_of_betaOneWf hmE hbetaWf (hInvWf hm1)⟩)
    hWhnfCoreC hRedRec hQ

/-- **Direct 21/21 Verbatim `TcLowerDeepInvH` Lift from `TcLowerDeepBetaSafeInvH` +
`BetaOneSoundCastBWf` + `hInvWf`** (**ZERO** unguarded `BetaOneSoundCastB`!)! -/
theorem tcLowerDeepInvH_of_betaSafe_and_betaOneWf
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hInvWf : ∀ {H Fr Δ lps k m}, invH H Fr Δ lps k m →
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx)
    (hBS : TcLowerDeepBetaSafeInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hbetaWf : BetaOneSoundCastBWf InBound bud env oc v) :
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  infer_const_realizes := hBS.inferPart.infer_const_realizes
  infer_lambda_realizes := hBS.inferPart.infer_lambda_realizes
  infer_pi_realizes := hBS.inferPart.infer_pi_realizes
  infer_app_io_realizes := hBS.inferPart.infer_app_io_realizes
  infer_let_realizes := hBS.inferPart.infer_let_realizes
  infer_proj_realizes := hBS.inferPart.infer_proj_realizes
  inst1_app_sound := hBS.inferPart.inst1_app_sound
  inst1_let_sound := hBS.inferPart.inst1_let_sound
  reduce_proj_core_realizes := hBS.whnfPart.reduce_proj_core_realizes
  reduce_bin_nat_op_realizes := hBS.whnfPart.reduce_bin_nat_op_realizes
  reduce_pow_realizes := hBS.whnfPart.reduce_pow_realizes
  reduce_shiftLeft_realizes := hBS.whnfPart.reduce_shiftLeft_realizes
  reduce_bin_nat_pred_realizes := hBS.whnfPart.reduce_bin_nat_pred_realizes
  reduce_nat_realizes := hBS.whnfPart.reduce_nat_realizes
  whnf_core_app_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
      hok hinv hfp he hle hlc hcoh htr hT hWC hWCC hRR hQ =>
    hBS.whnfPart.whnf_core_app_betaSafe_realizes hext hok hinv hfp he hle hlc hcoh htr hT
      (fun {_ _ _ _ _ _ _ _ _ _} h0 hfp0 hx hd0 hT0 hQ0 =>
        hWC h0 hfp0 hx hd0 hT0 fun ok r err H1 m'' hst h1 hres =>
          hQ0 ok r err H1 m'' hst h1 fun hok1 =>
            let ⟨hfr, r', hdr', hde⟩ := hres hok1
            ⟨hfr, r', hdr', hde, betaSafeExpr_of_betaOneWf hmE hbetaWf (hInvWf h1)⟩)
      hWCC hRR hQ
  quot_rec_realizes := hBS.whnfPart.quot_rec_realizes
  mk_nullary_cnstr_realizes := hBS.whnfPart.mk_nullary_cnstr_realizes
  expand_eta_struct_realizes := hBS.whnfPart.expand_eta_struct_realizes
  to_cnstr_when_K_realizes := hBS.whnfPart.to_cnstr_when_K_sortSafe_realizes
  to_cnstr_when_structure_realizes := hBS.whnfPart.to_cnstr_when_structure_sortSafe_realizes
  induct_rec_realizes := hBS.whnfPart.induct_rec_realizes

/-- **`SfAssemblyInvH` Direct 21/21 Verbatim `TcLowerDeepInvH` Lift**:
automatically discharges `hInvWf` from `SfAssemblyInvH`'s `LiveVLCtxChainWfCastB` via
`sfAssemblyInvH_ctxWfCastB`! -/
theorem sfAssembly_tcLowerDeepInvH_of_betaSafe_and_betaOneWf
    {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hBS : TcLowerDeepBetaSafeInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg))
    (hbetaWf : BetaOneSoundCastBWf InBound bud env oc v) :
    TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  tcLowerDeepInvH_of_betaSafe_and_betaOneWf hmE sfAssemblyInvH_ctxWfCastB hBS hbetaWf

/-- Exact characterization: `WhnfRecCicRulesCastBWf` yields unguarded `WhnfRecCicRulesCastB` iff
every context in scope is `CtxWfCastB` (`allCtxWf`). -/
theorem whnfRecCicRulesCastB_of_wf_of_allCtxWf {InBound bud env oc lkenv v}
    (hrWf : WhnfRecCicRulesCastBWf InBound bud env oc lkenv v)
    (hAllWf : ∀ {lps : List LkName} {Δ : VLCtx},
      CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx) :
    WhnfRecCicRulesCastB InBound bud env oc lkenv v where
  natOps :=
    { nat_succ := fun h => hrWf.natOps.nat_succ hAllWf h
      nat_binop := fun hop h => hrWf.natOps.nat_binop hAllWf hop h
      nat_pred := fun hop h => hrWf.natOps.nat_pred hAllWf hop h }
  rec_idx_lt := hrWf.rec_idx_lt
  rec_lparams_len_lt := hrWf.rec_lparams_len_lt
  rec_us_len_eq := fun hf hus hT => hrWf.rec_us_len_eq hAllWf hf hus hT
  rec_rule_rhs_reduced := hrWf.rec_rule_rhs_reduced
  rec_rule_rhs_lc := hrWf.rec_rule_rhs_lc
  rec_rule_rhs_noProj := hrWf.rec_rule_rhs_noProj
  rec_major_sort_bound := fun hf hus hmaj hT hEq hTr hSt hLv =>
    hrWf.rec_major_sort_bound hAllWf hf hus hmaj hT hEq hTr hSt hLv
  proj_red_sound := fun hP hIn hT hus hCur hf hInd hIdx =>
    hrWf.proj_red_sound hAllWf hP hIn hT hus hCur hf hInd hIdx
  quot_lift_red_sound := fun hq hT hMaj => hrWf.quot_lift_red_sound hAllWf hq hT hMaj
  quot_ind_red_sound := fun hq hT hMaj => hrWf.quot_ind_red_sound hAllWf hq hT hMaj
  rec_k_target := hrWf.rec_k_target
  k_target_rule := fun hf hnp hdefs hk =>
    let ⟨c, hct, hprop⟩ := hrWf.k_target_rule hf hnp hdefs hk
    ⟨c, hct, fun hus hBw hT => hprop hAllWf hus hBw hT⟩
  ind_has_eta := hrWf.ind_has_eta
  eta_struct_rule := fun hf hdefs heta =>
    let ⟨c, cv, h1, h2, h3, h4, h5, hprop⟩ := hrWf.eta_struct_rule hf hdefs heta
    ⟨c, cv, h1, h2, h3, h4, h5, fun hus hcoh htr hT => hprop hAllWf hus hcoh htr hT⟩
  induct_iota_sound := fun hfr hfi hrm husl hus hmaj hnf hT hEq =>
    hrWf.induct_iota_sound hAllWf hfr hfi hrm husl hus hmaj hnf hT hEq

/-- Runtime dispatch theorem: at ANY compiled TypeChecker state satisfying `SfAssemblyInvH`,
every `CtxWfCastB`-guarded rule of `WhnfRecCicRulesCastBWf` AND `BetaOneSoundCastBWf` is
immediately unlocked for `(lps, Δ)` via `sfAssemblyInvH_ctxWfCastB`! -/
theorem sfAssembly_whnfRecCicRulesCastBWf_at_invH {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hrWf : WhnfRecCicRulesCastBWf InBound bud env oc lkenv v)
    (hbetaWf : BetaOneSoundCastBWf InBound bud env oc v) :
    CtxWfCastB InBound bud env oc lps.length v Δ.toVCtx ∧
    (∀ {D body a A : VExpr},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.app (.lam D body) a) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (.app (.lam D body) a) (body.inst a 0) A) ∧
    (∀ {recNm : LkName} {rv : LkRecursorVal} {iv : LkInductiveVal} {rule : LkRecursorRule}
      {recUs : List LkLevel} {recUs' : List VLevel} {recArgVs : List VExpr}
      {majUs' : List VLevel} {majArgVs : List VExpr} {Tmaj A : VExpr},
      lkenv.find? recNm = some (.recInfo rv) →
      lkenv.find? (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = some (.inductInfo iv) →
      rule ∈ rv.rules →
      recUs.length = rv.toConstantVal.levelParams.length →
      lkLevelsToVLevels lps recUs = some recUs' →
      (hmaj : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length) →
      rule.nfields ≤ majArgVs.length →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs) A →
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
        (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmaj)
        (VExpr.apps (.const (lkNameToVName rule.ctor) majUs') majArgVs) Tmaj →
      ∃ rhs',
        TrExprS env lkenv lps Δ
          (rule.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs) rhs' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps (.const (lkNameToVName recNm) recUs') recArgVs)
          (VExpr.apps rhs'
            (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
             majArgVs.drop (majArgVs.length - rule.nfields) ++
             recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)))
          A) :=
  let hWf := sfAssemblyInvH_ctxWfCastB hm
  ⟨hWf, fun hT => hbetaWf hWf hT,
   fun hfr hfi hrm husl hus hmaj hnf hT hEq =>
     hrWf.induct_iota_sound hWf hfr hfi hrm husl hus hmaj hnf hT hEq⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 tcCastMeta_of_sfMetaIndCore
#assert_std3 whnfRecCicRulesCastBLinkedWf_of_wfStd3CastB
#assert_std3 whnfRecCicRulesCastBLinkedWf_of_sfMetaIndState7
#assert_std3 whnfRecCicRulesCastBWf_of_wfMetaBundle
#assert_std3 whnfRecCicRulesCastBWf_of_sfMetaIndState
#assert_std3 whnfRecCicRulesCastBWf_of_sfMetaIndState7
#assert_std3 whnfRecCicRulesCastBWf_and_betaOneWf_of_gEnvModel
#assert_std3 whnf_core_app_castB_wf_wp
#assert_std3 tcLowerDeepInvH_of_betaSafe_and_betaOneWf
#assert_std3 sfAssembly_tcLowerDeepInvH_of_betaSafe_and_betaOneWf
#assert_std3 whnfRecCicRulesCastB_of_wf_of_allCtxWf
#assert_std3 sfAssembly_whnfRecCicRulesCastBWf_at_invH

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivWaveDCtxWfWhnf
