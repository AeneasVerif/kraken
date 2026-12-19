/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Inductive Meta-Invariant Core & Const/Defn Steps (`UnivMetaIndPreserveStepCore`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) inductive preservation of ALL non-CR
pure CIC meta-theory invariants across EVERY safe declaration step (`ax`, `thm`, `opaque`, `defn`,
`quot`, Phase-1 `induct`) from `VEnv.empty` in BOTH regimes:

- **Regime A (`SfMetaIndState7`, `Sort 0..8`, `<= std3`, `0` `OmegaInaccessible`):**
  Uses headroom-7 `WFStd3CastB7` (`elimUniv ≤ 7`) inside `boundedHierarchy8` (`Sort 0..8`),
  preserving `DefEqsLamInvCastB InBound8`, `DEnvModel boundedHierarchy8`, `DOneCtorProjSem`,
  `IndBudSyncedFor InBound8`, and `wfStd3CastB7_consistent` across every step — AND upgrading
  directly to **verbatim** `SfMetaIndState InBound8` / `SfZeroAlgMetaInput InBound8` right after
  any `defn`/`thm` step (`sfMetaIndState7_step_defn_to_verbatim8`,
  `sfMetaIndState7_step_thm_to_verbatim8`)!
- **Regime B (`SfMetaIndState (fun _ => True)`, `VBudget.top`, `0` `Sort 8` ceiling):**
  Preserves **verbatim** `SfMetaIndState (fun _ => True)` / `SfZeroAlgMetaInput (fun _ => True)`
  at EVERY single step over any `Hsem : SemHierarchy (fun _ => True)`.
- **Master Projections (in `SingleFile/UnivMetaIndPreserveStep`):**
  - `sfMetaIndState_to_castMeta`: unconditional `TcCastMeta` (`0` CR assumptions),
  - `sfMetaIndState_to_whnfRecSpineWf`: ALL `8/8` `CtxWfCastB`-guarded fields of
    `WhnfRecSpineMetaCastBWf` from `SfMetaIndState` + minimal 4-field `CrMetaBaseWf` +
    `NoZeroIndexOneCtor`,
  - `sfMetaIndState_to_wfMetaBundle`: 100% `CtxWfCastB`-guarded `SfMetaIndWfMetaBundle`
    (discharging all non-CR fields unconditionally + all CR fields under `CtxWfCastB`, with
    ZERO vacuous unguarded-`Γ` projections!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore

open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepthInd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaIndPreserveStepCore leaked arch imports: {arch.toList}"

private theorem hasConst_mono_le_st {env env' : Spec.VEnv} (hle : env.LE env') :
    ∀ {e : VExpr}, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => (env'.constants n).isNone) = false := by
  intro e; induction e with
  | bvar _ | sort _ => intro _; rfl
  | const c _ =>
    intro h; simp only [VExpr.hasConst] at h ⊢
    cases hc : env.constants c with
    | none => rw [hc] at h; cases h
    | some ci => rw [hle.1 c ci hc]; rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    intro h; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩

private theorem addConstRaw_pres_trEnv'_st {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {ci : LkConstInfo} {ty' : VExpr}
    (htr' : TrEnv' lkenv env) (hadd : lkenv.addConst ci = some lkenv')
    (hnd : ci.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type ty')
    (haddV : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName ci.name) ci.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩))
    (hNotDefn : ∀ dv, ci ≠ .defnInfo dv) :
    TrEnv' lkenv' (env.addConstRaw (lkNameToVName ci.name)
      ⟨ci.toConstantVal.levelParams.length, ty'⟩) := by
  obtain ⟨hFresh, hqi, _, _, hPres, _⟩ := lkEnv_addConst_props hadd
  have hle : env.LE (env.addConstRaw (lkNameToVName ci.name)
      ⟨ci.toConstantVal.levelParams.length, ty'⟩) := haddV.le
  have htyIs : ∃ u, (env.addConstRaw (lkNameToVName ci.name)
      ⟨ci.toConstantVal.levelParams.length, ty'⟩).HasType
      ci.toConstantVal.levelParams.length [] ty' (.sort u) := by
    cases haddV with
    | ax _ hTy _ => exact ⟨_, hTy.mono_env hle⟩
  have hadd' : lkenv' = LkEnv.mk ((ci.name, ci) :: lkenv.constants) lkenv.quotInit
      lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hFresh]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd; exact hadd.symm
  refine ⟨.decl htr'.env_wf haddV, ?_, fun hq => by
    have hq0 := htr'.quot_tr (hqi ▸ hq)
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf; rw [hadd'] at hf; unfold LkEnv.find? at hf
    by_cases hEq : ci.name = nm
    · subst hEq; simp at hf; subst hf
      exact ⟨⟨ci.toConstantVal.levelParams.length, ty'⟩, by simp [Spec.VEnv.addConstRaw],
        hnd, rfl, trExprS_mono_env hle hPres htrTy, htyIs⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0, hty0⟩ := htr'.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0,
      let ⟨u, hu⟩ := hty0; ⟨u, hu.mono_env hle⟩⟩
  · intro nm dv hfd hs; rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases hEq : ci.name = nm
    · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
      cases hci : ci with
      | defnInfo dv0 => exact False.elim (hNotDefn dv0 hci)
      | _ => simp [hci] at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
    obtain ⟨vc, val', hvc, htrV, hdeq⟩ := htr'.defns_tr nm dv hfd hs
    exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hdeq.mono_env hle⟩

private theorem addDefn_pres_trEnv'_st {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {dv : LkDefinitionVal} {ty' val' : VExpr}
    (htr' : TrEnv' lkenv env) (hadd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length),
          val', ty'⟩)) :
    TrEnv' lkenv'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length),
          val', ty'⟩) := by
  let nmV := lkNameToVName dv.toConstantVal.name
  let uvars := dv.toConstantVal.levelParams.length
  let df : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
  let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq df
  obtain ⟨hFresh, hqi, _, _, hPres, _⟩ := lkEnv_addConst_props hadd
  have hle : env.LE env' := haddV.le
  have htyIs : ∃ u, env'.HasType uvars [] ty' (.sort u) := by
    cases haddV with
    | defn _ hTy _ _ _ => exact ⟨_, hTy.mono_env hle⟩
  have hadd' : lkenv' = LkEnv.mk ((dv.toConstantVal.name, .defnInfo dv) :: lkenv.constants)
      lkenv.quotInit lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    change (if lkenv.contains dv.toConstantVal.name then none
      else some (LkEnv.mk ((dv.toConstantVal.name, .defnInfo dv) :: lkenv.constants)
        lkenv.quotInit lkenv.trustLevel)) = some lkenv' at hadd
    have hcF : lkenv.contains dv.toConstantVal.name = false := by
      unfold LkEnv.contains; rw [show lkenv.find? dv.toConstantVal.name = none from hFresh]; rfl
    rw [hcF] at hadd; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    exact hadd.symm
  refine ⟨.decl htr'.env_wf haddV, ?_, fun hq => by
    have hq0 := htr'.quot_tr (hqi ▸ hq)
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf; rw [hadd'] at hf; unfold LkEnv.find? at hf
    by_cases hEq : dv.toConstantVal.name = nm
    · subst hEq; simp at hf; subst hf
      exact ⟨⟨uvars, ty'⟩,
        by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, uvars],
        hnd, rfl, trExprS_mono_env hle hPres htrTy, htyIs⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0, hty0⟩ := htr'.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0,
      let ⟨u, hu⟩ := hty0; ⟨u, hu.mono_env hle⟩⟩
  · intro nm dv0 hfd hs; rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases hEq : dv.toConstantVal.name = nm
    · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hfd
      subst hfd
      have hdeq : env'.IsDefEq uvars [] (.const nmV (VLevel.params uvars)) val' ty' := by
        have hex := VEnv.IsDefEq.extra (env := env') (U := uvars) (Γ := []) (df := df)
          (ls := VLevel.params uvars) (Or.inr rfl) (by simp [df, VLevel.params])
          (fun l hl => by
            simp only [VLevel.params, List.mem_map, List.mem_range] at hl
            obtain ⟨i, hi, rfl⟩ := hl; exact hi)
        have hlv : ∀ (u : VLevel), u.WF uvars → u.inst (VLevel.params uvars) = u := by
          intro u; induction u with
          | zero => intro _; rfl
          | succ _ ih => intro h; exact congrArg VLevel.succ (ih h)
          | max _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
          | imax _ _ ih1 ih2 => intro h; simp [VLevel.inst, ih1 h.1, ih2 h.2]
          | param i => intro hi; simp [VLevel.inst, VLevel.params, List.getElem?_range hi]
        have heInst : ∀ (e : VExpr), e.LevelWF uvars → e.instL (VLevel.params uvars) = e := by
          intro e; induction e with
          | bvar _ => intro _; rfl
          | sort l => intro h; exact congrArg VExpr.sort (hlv l h)
          | const _ ls =>
            intro h; simp only [VExpr.instL]; congr 1
            induction ls with
            | nil => rfl
            | cons l rs ih =>
              simp only [List.map_cons, hlv l (h l List.mem_cons_self),
                ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
          | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
            intro h; simp [VExpr.instL, ih1 h.1, ih2 h.2]
        have hwf' := (VEnv.WF.decl htr'.env_wf haddV).closed.2 df (Or.inr rfl)
        simpa [df, heInst _ hwf'.1.1, heInst _ hwf'.2.1.1, heInst _ hwf'.2.2.1] using hex
      exact ⟨⟨uvars, ty'⟩, val',
        by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, uvars],
        trExprS_mono_env hle hPres htrVal, hdeq⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
    obtain ⟨vc, val0', hvc, htrV, hdeq⟩ := htr'.defns_tr nm dv0 hfd hs
    exact ⟨vc, val0', hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hdeq.mono_env hle⟩

private theorem quotInit_back_addConst_st {env : Spec.VEnv} {nm : VName} {ci : VConstant}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants nm = none)
    (hqi : QuotInitialized (env.addConstRaw nm ci)) :
    QuotInitialized env ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd := by
  have hL : env.defeqs vQuotLiftDefEq := hqi.2.2.2.2.1
  have hI : env.defeqs vQuotIndDefEq := hqi.2.2.2.2.2
  have huL := (huses.2 vQuotLiftDefEq hL).1
  have huI := (huses.2 vQuotIndDefEq hI).1
  have htyI := (huses.2 vQuotIndDefEq hI).2.2
  have hneQ : nm ≠ vNameQuot := fun h => by
    subst h; simp [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps,
      VExpr.hasConst, hfresh] at htyI
  have hneMk : nm ≠ vNameQuotMk := fun h => by
    subst h; simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
      VExpr.hasConst, hfresh] at huL
  have hneLift : nm ≠ vNameQuotLift := fun h => by
    subst h; simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
      VExpr.hasConst, hfresh] at huL
  have hneInd : nm ≠ vNameQuotInd := fun h => by
    subst h; simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps,
      VExpr.hasConst, hfresh] at huI
  refine ⟨⟨?_, ?_, ?_, ?_, hL, hI⟩, hneLift, hneInd⟩
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneQ] using hqi.1
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneMk] using hqi.2.1
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneLift] using hqi.2.2.1
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneInd] using hqi.2.2.2.1

private theorem isDefEqB_mono_inBound_st {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB IB1 bud env U v Γ e1 e2 T) : IsDefEqB IB2 bud env U v Γ e1 e2 T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hb => exact .sortDF h1 h2 heq (hIB _ hb)
  | constDF hc h1 h2 hw1 hw2 heq hok => exact .constDF hc h1 h2 hw1 hw2 heq hok
  | appDF _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lamDF hb _ _ ih1 ih2 => exact .lamDF (hIB _ hb) ih1 ih2
  | forallEDF h1 h2 _ _ ih1 ih2 => exact .forallEDF (hIB _ h1) (hIB _ h2) ih1 ih2
  | defeq hb _ _ ih1 ih2 => exact .defeq (hIB _ hb) ih1 ih2
  | beta hb _ _ _ ih1 ih2 ih3 => exact .beta (hIB _ hb) ih1 ih2 ih3
  | eta hb _ _ ih1 ih2 => exact .eta (hIB _ hb) ih1 ih2
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | extra hd hl hwf hok => exact .extra hd hl hwf hok

private theorem inductWFB_mono_inBound_bud_st {IB1 IB2 : Nat → Prop} (hIB : ∀ k, IB1 k → IB2 k)
    {bud1 bud2 : VBudget} (hble : bud1.LE bud2) {env : Spec.VEnv} {decl : VInductDecl}
    {okInd : List Nat → Prop} (hwfb : InductWFB IB1 bud1 env decl okInd) :
    InductWFB IB2 bud2 env decl okInd := by
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB IB1 bud1 env U v Γ tele →
      VTelescopeWFB IB2 bud2 env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hb hA _ ih =>
      exact .cons (hIB _ hb) (isDefEqB_mono_inBound_st hIB (hA.mono_env hble (Spec.VEnv.le_refl _)))
        ih
  have hIndLE : (addIndTypesBudget bud1 decl okInd).LE (addIndTypesBudget bud2 decl okInd) := by
    refine ⟨fun c us h => ?_, hble.2⟩
    simp only [addIndTypesBudget] at h ⊢
    by_cases hm : c ∈ decl.indNames
    · simpa [hm] using h
    · simpa [hm] using hble.1 c us (by simpa [hm] using h)
  have hFields : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB IB1 (addIndTypesBudget bud1 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB IB2 (addIndTypesBudget bud2 decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss h; induction h with
    | nil => exact .nil
    | cons h1 h2 h3 hF hpos _ ih =>
      exact .cons h1 h2 (hIB _ h3)
        (isDefEqB_mono_inBound_st hIB (hF.mono_env hIndLE (Spec.VEnv.le_refl _))) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB IB1 (addIndTypesBudget bud1 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB IB2 (addIndTypesBudget bud2 decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih =>
      exact .cons (isDefEqB_mono_inBound_st hIB (ha.mono_env hIndLE (Spec.VEnv.le_refl _))) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hIB _ hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

public section

theorem defEqs_inv_lift_old_st {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : Spec.VEnv} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hoc : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → oc' I np ni nf nrecs curIdx)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    {df : VDefEq} {us : List Nat}
    (hdf : env.defeqs df) (hl : us.length = df.uvars) (hok : bud.okDefEq df us) :
    SingleDefEqAllInvCastB InBound bud' env' oc' df us := by
  obtain ⟨hp1, hp2⟩ := hPi df us hdf hl hok
  obtain ⟨ha1, ha2⟩ := hApp df us hdf hl hok
  obtain ⟨hc1, hc2⟩ := hConst df us hdf hl hok
  obtain ⟨hs1, hs2⟩ := hSort df us hdf hl hok
  obtain ⟨hl1, hl2⟩ := hLam df us hdf hl hok
  refine ⟨⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := hp1 A B h
      ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hB⟩,
    fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := hp2 A B h
      ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hB⟩⟩,
    ⟨fun f a h => let ⟨A, B, hf, ha⟩ := ha1 f a h
      ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hoc hf,
        isDefEqCastB_mono_env hle hOldC hOldD hoc ha⟩,
    fun f a h => let ⟨A, B, hf, ha⟩ := ha2 f a h
      ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hoc hf,
        isDefEqCastB_mono_env hle hOldC hOldD hoc ha⟩⟩,
    ⟨fun c ls h => let ⟨ci, hc, hl0, ho⟩ := hc1 c ls h
      ⟨ci, hle.1 _ _ hc, hl0, hOldC _ _ (by simp [hc]) ho⟩,
    fun c ls h => let ⟨ci, hc, hl0, ho⟩ := hc2 c ls h
      ⟨ci, hle.1 _ _ hc, hl0, hOldC _ _ (by simp [hc]) ho⟩⟩,
    ⟨hs1, hs2⟩,
    ⟨fun A b h => let ⟨uA, B, b1, hA, hb⟩ := hl1 A b h
      ⟨uA, B, b1, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hb⟩,
    fun A b h => let ⟨uA, B, b1, hA, hb⟩ := hl2 A b h
      ⟨uA, B, b1, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hb⟩⟩⟩

@[expose] def peelLamsSt : VExpr → VExpr
  | .lam _ b => peelLamsSt b
  | e => e

theorem peelLamsSt_lams (ts : List VExpr) (b : VExpr) (hnb : ∀ A B, b ≠ .lam A B) :
    peelLamsSt (VExpr.lams ts b) = b := by
  induction ts with
  | nil => cases b with | lam A B => exact absurd rfl (hnb A B) | _ => rfl
  | cons _ _ ih => exact ih

theorem apps_ne_lam_st (f : VExpr) (as : List VExpr) (A B : VExpr)
    (hnf : ∀ A' B', f ≠ .lam A' B') : VExpr.apps f as ≠ .lam A B := by
  induction as generalizing f with
  | nil => exact hnf A B
  | cons a rs ih => exact ih (.app f a) (fun _ _ h => by cases h)

theorem apps_getAppFn_st (f : VExpr) (as : List VExpr)
    (hnf : ∀ f1 a1, f ≠ .app f1 a1) : (VExpr.apps f as).getAppFn = f := by
  induction as generalizing f with
  | nil => cases f with | app f1 a1 => exact absurd rfl (hnf f1 a1) | _ => rfl
  | cons a rs ih =>
    have hstep : ∀ (x y : VExpr) (zs : List VExpr),
        (VExpr.apps (.app x y) zs).getAppFn = (VExpr.app x y).getAppFn := by
      intro x y zs; induction zs generalizing x y with
      | nil => rfl
      | cons b bs ihb => exact ihb (.app x y) b
    rw [VExpr.apps, List.foldl_cons]
    change (VExpr.apps (.app f a) rs).getAppFn = f
    rw [hstep]; simp only [VExpr.getAppFn]

theorem induct_iota_k_head_uvars_st {decl : VInductDecl} {df : VDefEq}
    (h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) :
    df.uvars = decl.recUvars ∧
    ∃ nm ls, (peelLamsSt df.lhs).getAppFn = .const nm ls := by
  rcases h1 with hiota | hk
  · have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
        df ∈ VInductDecl.iotaDefEqs.go decl mi cs →
        df.uvars = decl.recUvars ∧ ∃ nm ls, (peelLamsSt df.lhs).getAppFn = .const nm ls := by
      intro mi cs; induction cs generalizing mi with
      | nil => intro h; cases h
      | cons p rs ih =>
        intro h; rcases p with ⟨d, c⟩; simp only [VInductDecl.iotaDefEqs.go] at h
        split at h
        · rename_i it _
          rcases List.mem_cons.mp h with rfl | htl
          · refine ⟨rfl, it.name.mkRec, VLevel.params decl.recUvars, ?_⟩
            simp only [VInductDecl.mkIotaDefEq]
            rw [peelLamsSt_lams _ _ (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h)),
                apps_getAppFn_st _ _ (fun _ _ h => by cases h)]
          · exact ih (mi + 1) htl
        · exact ih (mi + 1) h
    exact hgo 0 decl.allCtors hiota
  · unfold VInductDecl.kDefEq? at hk
    cases hK : decl.isK with
    | false => simp [hK] at hk
    | true =>
      simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
      match hts : decl.types with
      | [it] =>
        rw [hts] at hk; dsimp only at hk
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at hk; simp only [Option.mem_toList, Option.some.injEq] at hk; subst hk
          refine ⟨rfl, it.name.mkRec, VLevel.params decl.recUvars, ?_⟩
          rw [peelLamsSt_lams _ _ (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h)),
              apps_getAppFn_st _ _ (fun _ _ h => by cases h)]
        | [] | _ :: _ :: _ => rw [hcs] at hk; simp at hk
      | [] | _ :: _ :: _ => rw [hts] at hk; simp at hk

theorem induct_struct_disj_iota_st {decl : VInductDecl} {df : VDefEq}
    (h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList)
    (h2 : df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
      df ∈ decl.unitEqDefEq?.toList) : False := by
  obtain ⟨huv1, _, _, hfn1⟩ := induct_iota_k_head_uvars_st h1
  rcases h2 with heta | hproj | hunit
  · unfold VInductDecl.structEtaDefEq? at heta
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at heta
    | true =>
      have hLE : decl.largeElim = true := ((Bool.and_eq_true _ _).mp hnr).2
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
      match hts : decl.types with
      | [it] =>
        rw [hts] at heta; dsimp only at heta
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at heta; simp only [Option.mem_toList, Option.some.injEq] at heta; subst heta
          have hrecU : decl.recUvars = decl.uvars + 1 := by simp [VInductDecl.recUvars, hLE]
          dsimp only at huv1; omega
        | [] | _ :: _ :: _ => rw [hcs] at heta; simp at heta
      | [] | _ :: _ :: _ => rw [hts] at heta; simp at heta
  · unfold VInductDecl.projRedDefEqs at hproj
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at hproj
    | true =>
      have hLE : decl.largeElim = true := ((Bool.and_eq_true _ _).mp hnr).2
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hproj
      match hts : decl.types with
      | [it] =>
        rw [hts] at hproj; dsimp only at hproj
        match hcs : it.ctors with
        | [c] =>
          rw [hcs] at hproj; simp only [List.mem_map] at hproj
          obtain ⟨_, _, rfl⟩ := hproj
          have hrecU : decl.recUvars = decl.uvars + 1 := by simp [VInductDecl.recUvars, hLE]
          dsimp only at huv1; omega
        | [] | _ :: _ :: _ => rw [hcs] at hproj; simp at hproj
      | [] | _ :: _ :: _ => rw [hts] at hproj; simp at hproj
  · unfold VInductDecl.unitEqDefEq? at hunit
    cases hu : decl.isUnitStruct with
    | false => simp [hu] at hunit
    | true =>
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
      match hts : decl.types with
      | [it] =>
        rw [hts] at hunit; simp only [Option.mem_toList, Option.some.injEq] at hunit; subst hunit
        rw [peelLamsSt_lams _ _ (fun _ _ h => by cases h)] at hfn1
        simp only [VExpr.getAppFn] at hfn1; cases hfn1
      | [] | _ :: _ :: _ => rw [hts] at hunit; simp at hunit

theorem quotDefEq_not_in_allDefEqs_st (decl : VInductDecl) :
    vQuotLiftDefEq ∉ decl.allDefEqs ∧ vQuotIndDefEq ∉ decl.allDefEqs := by
  have hcheck : ∀ (qdf : VDefEq) (qnm : VName) (qls : List VLevel),
      (peelLamsSt qdf.lhs).getAppFn = .const qnm qls →
      (∀ nm : VName, nm.mkRec ≠ qnm) →
      qdf ∉ decl.allDefEqs := by
    intro qdf qnm qls hQfn hneRec hmem
    simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem
    rcases hmem with (((hiota | hk) | heta) | hpr) | hunit
    · obtain ⟨_, nm, ls, hfn⟩ := induct_iota_k_head_uvars_st (Or.inl hiota)
      -- Every iota defeq's head is `it.name.mkRec`!
      have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
          qdf ∈ VInductDecl.iotaDefEqs.go decl mi cs → False := by
        intro mi cs; induction cs generalizing mi with
        | nil => intro h; cases h
        | cons p rs ih =>
          intro h; rcases p with ⟨d, c⟩; simp only [VInductDecl.iotaDefEqs.go] at h
          split at h
          · rename_i it _
            rcases List.mem_cons.mp h with heq | htl
            · have h1 := congrArg (fun d => (peelLamsSt d.lhs).getAppFn) heq
              rw [hQfn] at h1; simp only [VInductDecl.mkIotaDefEq] at h1
              rw [peelLamsSt_lams _ _ (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h)),
                  apps_getAppFn_st _ _ (fun _ _ h => by cases h)] at h1
              injection h1 with hnm _; exact hneRec it.name hnm.symm
            · exact ih (mi + 1) htl
          · exact ih (mi + 1) h
      exact hgo 0 decl.allCtors hiota
    · unfold VInductDecl.kDefEq? at hk
      cases hK : decl.isK with
      | false => simp [hK] at hk
      | true =>
        simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
        match hts : decl.types with
        | [it] =>
          rw [hts] at hk; dsimp only at hk
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at hk; injection hk with heq
            have h1 := congrArg (fun d => (peelLamsSt d.lhs).getAppFn) heq
            rw [hQfn, peelLamsSt_lams _ _
              (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h)),
              apps_getAppFn_st _ _ (fun _ _ h => by cases h)] at h1
            injection h1 with hnm _; exact hneRec it.name hnm
          | [] | _ :: _ :: _ => rw [hcs] at hk; cases hk
        | [] | _ :: _ :: _ => rw [hts] at hk; cases hk
    · unfold VInductDecl.structEtaDefEq? at heta
      cases hnr : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hnr] at heta
      | true =>
        simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
        match hts : decl.types with
        | [it] =>
          rw [hts] at heta; dsimp only at heta
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at heta; injection heta with heq
            have h1 := congrArg (fun d => (peelLamsSt d.lhs).getAppFn) heq
            rw [hQfn, peelLamsSt_lams _ _ (fun _ _ h => by cases h)] at h1
            simp only [VExpr.getAppFn] at h1; cases h1
          | [] | _ :: _ :: _ => rw [hcs] at heta; cases heta
        | [] | _ :: _ :: _ => rw [hts] at heta; cases heta
    · unfold VInductDecl.projRedDefEqs at hpr
      cases hnr : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hnr] at hpr
      | true =>
        simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
        match hts : decl.types with
        | [it] =>
          rw [hts] at hpr; dsimp only at hpr
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at hpr; simp only [List.mem_map] at hpr
            obtain ⟨i, _, heq⟩ := hpr
            have h1 := congrArg (fun d => (peelLamsSt d.lhs).getAppFn) heq
            rw [hQfn] at h1; simp only [mkStructProj] at h1
            rw [peelLamsSt_lams _ _ (fun A B => apps_ne_lam_st _ _ A B (fun _ _ h => by cases h)),
                apps_getAppFn_st _ _ (fun _ _ h => by cases h)] at h1
            injection h1 with hnm _; exact hneRec it.name hnm
          | [] | _ :: _ :: _ => rw [hcs] at hpr; cases hpr
        | [] | _ :: _ :: _ => rw [hts] at hpr; cases hpr
    · unfold VInductDecl.unitEqDefEq? at hunit
      cases hu : decl.isUnitStruct with
      | false => simp [hu] at hunit
      | true =>
        simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
        match hts : decl.types with
        | [it] =>
          rw [hts] at hunit; injection hunit with heq
          have h1 := congrArg (fun d => (peelLamsSt d.lhs).getAppFn) heq
          rw [hQfn, peelLamsSt_lams _ _ (fun _ _ h => by cases h)] at h1
          simp only [VExpr.getAppFn] at h1; cases h1
        | [] | _ :: _ :: _ => rw [hts] at hunit; cases hunit
  exact ⟨hcheck vQuotLiftDefEq vNameQuotLift [.param 0, .param 1] rfl
      (fun _ h => by
        unfold VName.mkRec vNameQuotLift VName.mkStr2 at h
        injection h with _ hs; exact (by decide : "rec" ≠ "lift") (String.toUTF8_toList_inj hs)),
    hcheck vQuotIndDefEq vNameQuotInd [.param 0] rfl
      (fun _ h => by
        unfold VName.mkRec vNameQuotInd VName.mkStr2 at h
        injection h with _ hs; exact (by decide : "rec" ≠ "ind") (String.toUTF8_toList_inj hs))⟩


/-! ## 1. Covariant `LkEnvRecWfStrong` & Unified Inductive Meta-States -/

/-- Fully covariant strengthening of `LkEnvRecWf`: adds `∀ nm ∈ decl.allDeclaredNames,
env.constants nm ≠ none` and exact `TrExprS ... rule.rhs vRule.rhs`, enabling unconditional
monotone lifting across every future environment extension (`ax`, `thm`, `opaque`, `defn`, `quot`,
`induct`) while projecting directly to verbatim `LkEnvRecWf`! -/
structure LkEnvRecWfStrong (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) : Prop where
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  rec_rule_rhs_noProjNoLet :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprNoProjNoLet rule.rhs
  ctor_nfields_lt :
    ∀ {ctorNm : LkName} {cv : LkConstructorVal},
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      cv.numFields < 2 ^ 63
  induct_corr :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        let it := decl.types[d]'hd
        iv.toConstantVal.name = indNm ∧
        lkNameToVName indNm = it.name ∧
        iv.numParams = decl.numParams ∧
        iv.numIndices = it.indices.length ∧
        iv.isRec = decl.isRec ∧
        iv.ctors.length = it.ctors.length ∧
        (iv.hasEta = true → decl.isNonRecStruct = true ∧ decl.largeElim = true) ∧
        (∃ env0, env0.LE env ∧ decl.WF env0) ∧
        (∀ nm ∈ decl.allDeclaredNames, env.constants nm ≠ none) ∧
        (∀ df ∈ decl.allDefEqs, env.defeqs df) ∧
        env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ ∧
        env.constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr d it⟩ ∧
        IndBudSyncedFor InBound bud env decl ∧
        (∀ (ci : Nat) (hci : ci < it.ctors.length) (hci' : ci < iv.ctors.length),
          let cNm := iv.ctors[ci]'hci'
          ∃ cv : LkConstructorVal,
            lkenv.find? cNm = some (.ctorInfo cv) ∧
            lkNameToVName cNm = (it.ctors[ci]'hci).name ∧
            cv.induct = indNm ∧
            cv.numParams = decl.numParams ∧
            cv.numFields = (it.ctors[ci]'hci).fields.length ∧
            env.constants (it.ctors[ci]'hci).name =
              some ⟨decl.uvars, decl.ctorTypeExpr it (it.ctors[ci]'hci)⟩)
  ctor_in_induct :
    ∀ {mkNm : LkName} {cv : LkConstructorVal} {iv : LkInductiveVal},
      lkenv.find? mkNm = some (.ctorInfo cv) →
      lkenv.find? cv.induct = some (.inductInfo iv) →
      mkNm ∈ iv.ctors
  rec_corr :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        let it := decl.types[d]'hd
        lkNameToVName recNm = it.name.mkRec ∧
        lkNameToVName (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = it.name ∧
        rv.numParams = decl.numParams ∧
        rv.numMotives = decl.types.length ∧
        rv.numMinors = decl.allCtors.length ∧
        rv.numIndices = it.indices.length ∧
        rv.k = decl.isK ∧
        (∃ env0, env0.LE env ∧ decl.WF env0) ∧
        (∀ nm ∈ decl.allDeclaredNames, env.constants nm ≠ none) ∧
        (∀ df ∈ decl.allDefEqs, env.defeqs df) ∧
        env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ ∧
        env.constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr d it⟩ ∧
        IndBudSyncedFor InBound bud env decl ∧
        ∀ rule ∈ rv.rules,
          ∃ (ci : Nat) (hci : ci < it.ctors.length),
            let vC := it.ctors[ci]'hci
            let vRule := decl.mkRecRule (decl.minorIdxOf d ci) vC
            lkNameToVName rule.ctor = vC.name ∧
            rule.nfields = vC.fields.length ∧
            env.constants vC.name = some ⟨decl.uvars, decl.ctorTypeExpr it vC⟩ ∧
            TrExprS env lkenv rv.toConstantVal.levelParams .empty rule.rhs vRule.rhs

theorem LkEnvRecWfStrong.to_lkEnvRecWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (R : LkEnvRecWfStrong InBound bud env lkenv) :
    LkEnvRecWf InBound bud env oc lkenv where
  rec_idx_lt := R.rec_idx_lt
  rec_lparams_len_lt := R.rec_lparams_len_lt
  rec_rule_rhs_reduced := R.rec_rule_rhs_reduced
  rec_rule_rhs_noProjNoLet := R.rec_rule_rhs_noProjNoLet
  ctor_nfields_lt := R.ctor_nfields_lt
  induct_corr := fun hf => by
    obtain ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, _, h9, h10, h11, h12, h13⟩ :=
      R.induct_corr hf
    exact ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  ctor_in_induct := R.ctor_in_induct
  rec_corr := fun hf => by
    obtain ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, _, h9, h10, h11, h12, hrules⟩ :=
      R.rec_corr hf
    refine ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun rule hr => ?_⟩
    obtain ⟨ci, hci, hc1, hc2, hc3, htr⟩ := hrules rule hr
    exact ⟨ci, hci, _, hc1, hc2, hc3, htr, fun _ _ _ _ _ _ _ hT => hT⟩

theorem lkEnvRecWfStrong_empty {InBound : Nat → Prop} {bud : VBudget} :
    LkEnvRecWfStrong InBound bud Spec.VEnv.empty {} where
  rec_idx_lt := fun h => by cases h
  rec_lparams_len_lt := fun h => by cases h
  rec_rule_rhs_reduced := fun h => by cases h
  rec_rule_rhs_noProjNoLet := fun h => by cases h
  ctor_nfields_lt := fun h => by cases h
  induct_corr := fun h => by cases h
  ctor_in_induct := fun h => by cases h
  rec_corr := fun h => by cases h

/-- Covariant 1-constructor non-mutual non-recursive guard (restricted to field-bearing structures
`0 < cv.numFields`, matching `TrProj`!), projecting directly to `ProjArityOk`, implied in 1 line by
`NoMultiFieldStruct`, and preserved monotonically across every extension! -/
@[expose] def OneCtorNonMutNonRec (env : Spec.VEnv) (lkenv : LkEnv) : Prop :=
  ∀ {snN : LkName} {iv : LkInductiveVal} {cNm : LkName} {cv : LkConstructorVal}
      {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length},
    lkenv.find? snN = some (.inductInfo iv) → iv.ctors = [cNm] →
    lkenv.find? cNm = some (.ctorInfo cv) → 0 < cv.numFields →
    (decl.types[d]'hd).name = lkNameToVName snN →
    env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩ →
    decl.types = [decl.types[d]'hd] ∧ decl.isRec = false

theorem oneCtorNonMutNonRec_of_noMultiFieldStruct {env : Spec.VEnv} {lkenv : LkEnv}
    (hnm : NoMultiFieldStruct lkenv) : OneCtorNonMutNonRec env lkenv := by
  intro snN iv cNm cv _ _ _ hFind hct hFindC hpos _ _
  have h0 := hnm snN iv cNm cv hFind hct hFindC
  omega

/-- Shared non-Church-Rosser pure CIC meta-invariant carried across every declaration step in BOTH
Regime A (`WFStd3CastB7`, `Sort 0..8`) and Regime B (`InBound := fun _ => True`, `VBudget.top`). -/
structure SfMetaIndCore (InBound : Nat → Prop) (Hsem : SemHierarchy InBound)
    (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (Msem : VName → List Nat → Hsem.Val) : Prop where
  hIB : InBoundWf InBound
  hSubC : budSub.okConst = bud.okConst
  hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us
  hCl : env.Closed
  hUses : EnvUsesOnlyDeclared env
  hCur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf
  h1cDecl : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx →
    env.constants I ≠ none ∧ env.constants I.mkRec ≠ none
  hConstsTr : ∀ (nm : LkName) (ci : LkConstInfo),
    lkenv.find? nm = some ci →
    ∃ vc : VConstant,
      env.constants (lkNameToVName nm) = some vc ∧
      ci.toConstantVal.levelParams.Nodup ∧
      vc.uvars = ci.toConstantVal.levelParams.length ∧
      TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type
  hQuotTr : lkenv.quotInit = true → QuotInitialized env
  hDefnsTr : ∀ (nm : LkName) (dv : LkDefinitionVal),
    lkenv.findDefn? nm = some dv → dv.safety = .safeDef →
    ∃ (vc : VConstant) (val' : VExpr),
      env.constants (lkNameToVName nm) = some vc ∧
      TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
      env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩
  hTrEnv' : TrEnv' lkenv env
  hPi : DefEqsPiInvCastB InBound bud env oc
  hApp : DefEqsAppInvCastB InBound bud env oc
  hConst : DefEqsConstInvB bud env
  hSort : DefEqsSortInvCastB InBound bud env
  hLam : DefEqsLamInvCastB InBound bud env oc
  hLam13 : DefEqsLamInv13 env
  hDefnBud : DefnConstImpliesDefEqB bud env
  hQSync : BudQuotSynced bud env
  hEtaBud : BudEtaSynced bud env
  hNatOps : NatOpsEnvSoundCastB InBound bud env oc
  hRecWf : LkEnvRecWfStrong InBound bud env lkenv
  hOneCtorNM : OneCtorNonMutNonRec env lkenv
  hLit : StdLitPreludeOk bud env
  hSafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef
  hNoLP : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → lkExprNoLetProj dv.value
  hDModel : DEnvModel Hsem bud env Msem
  hD1c : DOneCtorProjSem Hsem Msem oc

theorem SfMetaIndCore.to_projArityOk {InBound Hsem budSub bud env oc lkenv Msem}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem) :
    ProjArityOk env lkenv := by
  intro _ _ snN idxN _ _ _ _ iv decl d hd hTrP hFind hNm hRec
  obtain ⟨iv', cNm, cv, _, _, _, _, _, _, hFind', hct, hFindC, _, _, hlt, _⟩ := hTrP
  rw [hFind] at hFind'; injection hFind' with hiv; injection hiv with hiv'; subst hiv'
  have h1 := S.hOneCtorNM hFind hct hFindC (Nat.lt_of_le_of_lt (Nat.zero_le idxN) hlt) hNm hRec
  exact ⟨h1.1, fun _ => h1.2⟩

/-- **Verbatim Inductive Meta-State (`SfMetaIndState`)**: `SfMetaIndCore` + `WFStd3CastB`, valid
inductively at EVERY step in Regime B (`InBound := fun _ => True`, `VBudget.top`) AND in Regime A
after any budget-tightening `defn`/`thm` step (`sfMetaIndState7_step_defn_to_verbatim8`). -/
structure SfMetaIndState (InBound : Nat → Prop) (Hsem : SemHierarchy InBound)
    (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (Msem : VName → List Nat → Hsem.Val) : Prop extends
    SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem where
  wf_cast : WFStd3CastB InBound budSub bud env oc

theorem SfMetaIndState.to_trEnvCastB {InBound Hsem budSub bud env oc lkenv Msem}
    (S : SfMetaIndState InBound Hsem budSub bud env oc lkenv Msem) :
    TrEnvCastB InBound budSub bud env oc lkenv :=
  ⟨S.wf_cast, S.hConstsTr, S.hQuotTr, S.hDefnsTr⟩

/-- **Regime A Headroom-7 Inductive Meta-State (`SfMetaIndState7`, `Sort 0..8`, `<= std3`, `0`
`OmegaInaccessible`)**: `SfMetaIndCore InBound8 boundedHierarchy8` + `WFStd3CastB7`, valid
inductively across EVERY step including `Eq`, `Quot`, `Nat`, `Bool`, `False`, `String`,
`ByteArray`, `defn`, `thm`, `ax`, `opaque`! -/
structure SfMetaIndState7 (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (Msem : VName → List Nat → boundedHierarchy8.Val) : Prop extends
    SfMetaIndCore InBound8 boundedHierarchy8 budSub bud env oc lkenv Msem where
  wf7 : WFStd3CastB7 budSub bud env oc

theorem SfMetaIndState7.consistent {budSub bud env oc lkenv Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ¬ ∃ t, HasTypeCastB InBound8 bud env oc 0 (fun _ => 0) [] t (.const stdFalseName []) :=
  wfStd3CastB7_consistent S.wf7 hFalse

theorem SfMetaIndState7.pi_spine_bound {budSub bud env oc lkenv Msem}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB InBound8 bud env oc U v d Γ T :=
  pi_spine_bound_of_dEnvModel_oc boundedHierarchy8 S.hCl S.hDModel S.hD1c

/-! ## 2. Standard Budget Constructors & Empty Base Cases (`0` Hyps!) -/

@[expose] def budAddConst (bud : VBudget) (nm : VName) (okC : List Nat → Prop) : VBudget where
  okConst := fun c us => if c = nm then okC us else bud.okConst c us
  okDefEq := bud.okDefEq

@[expose] def budAddDefn (bud : VBudget) (nm : VName) (df : VDefEq)
    (okC : List Nat → Prop) : VBudget where
  okConst := fun c us => if c = nm then okC us else bud.okConst c us
  okDefEq := fun d us => if d = df then okC us else bud.okDefEq d us

@[expose] def budQuotBound (P : Nat → Prop) (bud : VBudget) : VBudget where
  okConst := fun c us =>
    if c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd then ∃ u, us = [u] ∧ P u
    else if c = vNameQuotLift then ∃ u w, us = [u, w] ∧ P u ∧ P w
    else bud.okConst c us
  okDefEq := fun df us =>
    if df = vQuotIndDefEq then ∃ u, us = [u] ∧ P u
    else if df = vQuotLiftDefEq then ∃ u w, us = [u, w] ∧ P u ∧ P w
    else bud.okDefEq df us

theorem sfMetaIndCore_empty {InBound : Nat → Prop} (Hsem : SemHierarchy InBound)
    (hIB : InBoundWf InBound) {budSub bud : VBudget}
    (hSubC : budSub.okConst = bud.okConst)
    (hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us) :
    SfMetaIndCore InBound Hsem budSub bud Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} (fun _ _ => dDefault Hsem) where
  hIB := hIB
  hSubC := hSubC
  hSubD := hSubD
  hCl := Spec.VEnv.closed_empty
  hUses := envUsesOnlyDeclared_empty
  hCur := fun h => False.elim h
  h1cDecl := fun h => False.elim h
  hConstsTr := fun _ _ hf => by simp [LkEnv.find?] at hf
  hQuotTr := fun h => by simp at h
  hDefnsTr := fun _ _ hf => by simp [LkEnv.findDefn?, LkEnv.find?] at hf
  hTrEnv' := trEnv'_empty
  hPi := fun _ _ h => False.elim h
  hApp := fun _ _ h => False.elim h
  hConst := fun _ _ h => False.elim h
  hSort := fun _ _ h => False.elim h
  hLam := fun _ _ h => False.elim h
  hLam13 := fun _ h => False.elim h
  hDefnBud := fun _ _ _ _ _ h => False.elim h
  hQSync := fun hq => by cases hq.1
  hEtaBud := fun _ _ _ _ _ _ h => False.elim h
  hNatOps := ⟨fun _ _ _ h => False.elim (h rfl), fun _ _ _ h => False.elim (h rfl)⟩
  hRecWf := lkEnvRecWfStrong_empty
  hOneCtorNM := fun h => by simp [LkEnv.find?] at h
  hLit := stdLitPreludeOk_of_absent rfl rfl rfl rfl (fun _ h => by cases h)
  hSafe := fun _ _ h => by simp [LkEnv.findDefn?, LkEnv.find?] at h
  hNoLP := fun _ _ h => by simp [LkEnv.find?] at h
  hDModel := dEnvModel_empty Hsem bud
  hD1c := fun h => False.elim h

theorem sfMetaIndState_empty {InBound : Nat → Prop} (Hsem : SemHierarchy InBound)
    (hIB : InBoundWf InBound) {budSub bud : VBudget}
    (hSubC : budSub.okConst = bud.okConst)
    (hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us) :
    SfMetaIndState InBound Hsem budSub bud Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} (fun _ _ => dDefault Hsem) where
  toSfMetaIndCore := sfMetaIndCore_empty Hsem hIB hSubC hSubD
  wf_cast := .empty hSubC hSubD

theorem sfMetaIndState7_empty :
    SfMetaIndState7 VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} (fun _ _ => dDefault boundedHierarchy8) where
  toSfMetaIndCore := sfMetaIndCore_empty boundedHierarchy8 inBoundWf_le8 rfl (fun _ _ h => h)
  wf7 := .empty rfl (fun _ _ h => h)

theorem sfMetaIndState_empty_top (Hsem : SemHierarchy (fun _ => True)) :
    SfMetaIndState (fun _ => True) Hsem VBudget.top VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} (fun _ _ => dDefault Hsem) :=
  sfMetaIndState_empty Hsem ⟨trivial, trivial, fun _ _ => trivial⟩ rfl (fun _ _ h => h)

/-! ## 3. General `IndBudSyncedFor` & `LkEnvRecWfStrong` Preservation -/

theorem indBudSyncedFor_mono_ext {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : Spec.VEnv} {decl : VInductDecl}
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us)
    (hAllDecl : ∀ nm ∈ decl.allDeclaredNames, env.constants nm ≠ none)
    (hAllDef : ∀ df ∈ decl.allDefEqs, env.defeqs df)
    (hsync : IndBudSyncedFor InBound bud env decl) :
    IndBudSyncedFor InBound bud' env' decl := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hsync
  have hMemInd : ∀ it ∈ decl.types, it.name ∈ decl.allDeclaredNames := fun it hit =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
  have hMemCtor : ∀ it ∈ decl.types, ∀ c ∈ it.ctors, c.name ∈ decl.allDeclaredNames :=
    fun it hit c hc =>
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨it, hit, List.mem_map.mpr ⟨c, hc, rfl⟩⟩))
  have hMemRec : ∀ it ∈ decl.types, it.name.mkRec ∈ decl.allDeclaredNames := fun it hit =>
    List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩)
  refine ⟨fun it hit c hc us hok => ?_, fun it hit df hdf us hok => ?_,
    fun it hit df hdf us hok => ?_, fun it hit us hok => ?_, fun it hit us hl hok => ?_⟩
  · have hok0 := hBackC it.name us (hAllDecl _ (hMemInd it hit)) hok
    exact hOldC c.name us (hAllDecl _ (hMemCtor it hit c hc)) (h1 it hit c hc us hok0)
  · have hok0 := hBackC it.name us (hAllDecl _ (hMemInd it hit)) hok
    have hdfAll : df ∈ decl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append] at hdf ⊢
      rcases hdf with (h | h) | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact hOldD df us (hAllDef df hdfAll) (h2 it hit df hdf us hok0)
  · have hok0 := hBackC it.name.mkRec us (hAllDecl _ (hMemRec it hit)) hok
    have hdfAll : df ∈ decl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append] at hdf ⊢
      rcases hdf with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    exact hOldD df us (hAllDef df hdfAll) (h3 it hit df hdf us hok0)
  · have hok0 := hBackC it.name.mkRec us (hAllDecl _ (hMemRec it hit)) hok
    obtain ⟨hb, hc⟩ := h4 it hit us hok0
    exact ⟨hb, hOldC it.name _ (hAllDecl _ (hMemInd it hit)) hc⟩
  · have hok0 := hBackC it.name us (hAllDecl _ (hMemInd it hit)) hok
    obtain ⟨bud0, env0, okInd, hle0, hC0, hD0, hwfb, hokI⟩ := h5 it hit us hl hok0
    exact ⟨bud0, env0, okInd, Spec.VEnv.le_trans hle0 hle,
      fun c vs hne hok0' => hOldC c vs (by
        cases hc0 : env0.constants c with
        | none => exact False.elim (hne hc0)
        | some ci0 => rw [hle0.1 c ci0 hc0]; simp) (hC0 c vs hne hok0'),
      fun df vs hdf0 hok0' => hOldD df vs (hle0.2 df hdf0) (hD0 df vs hdf0 hok0'),
      hwfb, hokI⟩

theorem indBudSyncedFor_addInductBudget {InBoundInd InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {decl : VInductDecl} {okInd : List Nat → Prop}
    (hIBsub : ∀ k, InBoundInd k → InBound k)
    (huses : EnvUsesOnlyDeclared env)
    (hSubC : budSub.okConst = bud.okConst)
    (hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hwfb : InductWFB InBoundInd budSub env decl okInd) :
    IndBudSyncedFor InBound (addInductBudget (InBound := InBoundInd) bud decl okInd)
      (decl.addInduct env) decl := by
  have hwf := hwfb.wf
  have hnd := hwf.names_nodup
  have hDisj : ∀ it ∈ decl.types,
      (it.name ∈ decl.indNames) ∧
      (∀ c ∈ it.ctors, c.name ∉ decl.indNames ∧
        c.name ∈ (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name)) ∧
      (it.name.mkRec ∉ decl.indNames ∧
        it.name.mkRec ∉ (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name) ∧
        it.name.mkRec ∈ (decl.types.map fun it' => it'.name.mkRec)) := by
    intro it hit
    have hnd1 := List.nodup_append.mp hnd
    have hnd2 := List.nodup_append.mp hnd1.1
    refine ⟨List.mem_map.mpr ⟨it, hit, rfl⟩, fun c hc => ?_, ?_⟩
    · have hcm : c.name ∈ decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name :=
        List.mem_flatMap.mpr ⟨it, hit, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
      exact ⟨fun hm => hnd2.2.2 _ hm _ hcm rfl, hcm⟩
    · have hrm : it.name.mkRec ∈ decl.types.map fun it' => it'.name.mkRec :=
        List.mem_map.mpr ⟨it, hit, rfl⟩
      exact ⟨fun hm => hnd1.2.2 _ (List.mem_append_left _ hm) _ hrm rfl,
             fun hm => hnd1.2.2 _ (List.mem_append_right _ hm) _ hrm rfl, hrm⟩
  have hOkInd_of_ind : ∀ it ∈ decl.types, ∀ us,
      (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst it.name us → okInd us := by
    intro it hit us hok
    have hm : decl.indNames.contains it.name = true := List.elem_iff.mpr (hDisj it hit).1
    dsimp only [addInductBudget] at hok; rw [hm] at hok; simpa using hok
  have hInd_of_okInd : ∀ it ∈ decl.types, ∀ us,
      okInd us → (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst it.name us := by
    intro it hit us hok
    have hm : decl.indNames.contains it.name = true := List.elem_iff.mpr (hDisj it hit).1
    dsimp only [addInductBudget]; rw [hm]; simpa using hok
  have hOkRec_of_rec : ∀ it ∈ decl.types, ∀ us_rec,
      (addInductBudget (InBound := InBoundInd) bud decl okInd).okConst it.name.mkRec us_rec →
      okInd (usIndOfRec decl us_rec) ∧ InBoundInd (elimUnivOfRec decl us_rec) := by
    intro it hit us_rec hok
    obtain ⟨h1, h2, h3⟩ := (hDisj it hit).2.2
    have c1 : decl.indNames.contains it.name.mkRec = false := by
      cases h : decl.indNames.contains it.name.mkRec
      · rfl
      · exact False.elim (h1 (List.elem_iff.mp h))
    have c2 : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains
        it.name.mkRec = false := by
      cases h : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains
          it.name.mkRec
      · rfl
      · exact False.elim (h2 (List.elem_iff.mp h))
    have c3 : (decl.types.map fun it' => it'.name.mkRec).contains it.name.mkRec = true :=
      List.elem_iff.mpr h3
    dsimp only [addInductBudget] at hok; rw [c1, c2, c3] at hok; simpa using hok
  refine ⟨fun it hit c hc us hok => ?_, fun it hit df hdf us hok => ?_,
    fun it hit df hdf us_rec hok => ?_, fun it hit us_rec hok => ?_, fun it hit us _ hok => ?_⟩
  · have hokI := hOkInd_of_ind it hit us hok
    have hm : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c.name =
        true := List.elem_iff.mpr ((hDisj it hit).2.1 c hc).2
    dsimp only [addInductBudget]; rw [hm]; simpa using hokI
  · have hokI := hOkInd_of_ind it hit us hok
    have h2 : df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
        df ∈ decl.unitEqDefEq?.toList := by
      simp only [List.mem_append] at hdf
      rcases hdf with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h1 : ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) :=
      fun hi => induct_struct_disj_iota_st hi h2
    dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_left h2]; exact hokI
  · obtain ⟨hokI, hIBI⟩ := hOkRec_of_rec it hit us_rec hok
    have h1 : df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList := List.mem_append.mp hdf
    dsimp only [addInductBudget]; rw [ite_eq_left h1]; exact ⟨hokI, hIBI⟩
  · obtain ⟨hokI, hIBI⟩ := hOkRec_of_rec it hit us_rec hok
    exact ⟨hIBsub _ hIBI, hInd_of_okInd it hit _ hokI⟩
  · have hokI := hOkInd_of_ind it hit us hok
    have hle := VInductDecl.le_addInduct hwf
    refine ⟨budSub, env, okInd, hle, fun c vs hne hok0 => ?_, fun df vs hdf0 hok0 => ?_,
      inductWFB_mono_inBound_bud_st hIBsub ⟨fun _ _ h => h, fun _ _ h => h⟩ hwfb, hokI⟩
    · have hnm : c ∉ decl.allDeclaredNames := fun hm => hne (hwf.names_fresh c hm)
      have h1 : decl.indNames.contains c = false := by
        cases h : decl.indNames.contains c
        · rfl
        · exact False.elim
            (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
      have h2 : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c =
          false := by
        cases h : (decl.types.flatMap fun it' => it'.ctors.map VInductCtor.name).contains c
        · rfl
        · exact False.elim
            (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
      have h3 : (decl.types.map fun it' => it'.name.mkRec).contains c = false := by
        cases h : (decl.types.map fun it' => it'.name.mkRec).contains c
        · rfl
        · exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
      dsimp only [addInductBudget]; rw [h1, h2, h3]; rw [← hSubC]; exact hok0
    · obtain ⟨_, hn1, hn2⟩ := dAddInduct_old_defeq_not_mem huses hwf hdf0
      dsimp only [addInductBudget]; rw [ite_eq_right hn1, ite_eq_right hn2]; exact hSubD df vs hok0

/-- Unconditional monotone lifting of `LkEnvRecWfStrong` across any extension adding no new
inductives/constructors/recursors (`ax`, `thm`, `opaque`, `defn`, `quot`)! -/
theorem lkEnvRecWfStrong_mono_noNewInd {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : Spec.VEnv} {lkenv lkenv' : LkEnv}
    (hle : env.LE env') (hPresLk : ∀ nm c, lkenv.find? nm = some c → lkenv'.find? nm = some c)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us)
    (hNoNewInd : ∀ nm iv, lkenv'.find? nm = some (.inductInfo iv) →
      lkenv.find? nm = some (.inductInfo iv))
    (hNoNewCtor : ∀ nm cv, lkenv'.find? nm = some (.ctorInfo cv) →
      lkenv.find? nm = some (.ctorInfo cv))
    (hNoNewRec : ∀ nm rv, lkenv'.find? nm = some (.recInfo rv) →
      lkenv.find? nm = some (.recInfo rv))
    (R : LkEnvRecWfStrong InBound bud env lkenv) :
    LkEnvRecWfStrong InBound bud' env' lkenv' where
  rec_idx_lt := fun hf => R.rec_idx_lt (hNoNewRec _ _ hf)
  rec_lparams_len_lt := fun hf => R.rec_lparams_len_lt (hNoNewRec _ _ hf)
  rec_rule_rhs_reduced := fun hf hr => R.rec_rule_rhs_reduced (hNoNewRec _ _ hf) hr
  rec_rule_rhs_noProjNoLet := fun hf hr => R.rec_rule_rhs_noProjNoLet (hNoNewRec _ _ hf) hr
  ctor_nfields_lt := fun hf => R.ctor_nfields_lt (hNoNewCtor _ _ hf)
  induct_corr := fun hf => by
    obtain ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, ⟨e0, hle0, hwf0⟩, hAllD, hAllDf, hI, hR,
      hSync, hCtors⟩ := R.induct_corr (hNoNewInd _ _ hf)
    refine ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, ⟨e0, Spec.VEnv.le_trans hle0 hle, hwf0⟩,
      fun nm hnm => by
        cases hc : env.constants nm with
        | none => exact False.elim (hAllD nm hnm hc)
        | some ci => rw [hle.1 nm ci hc]; simp,
      fun df hdf => hle.2 df (hAllDf df hdf), hle.1 _ _ hI, hle.1 _ _ hR,
      indBudSyncedFor_mono_ext hle hOldC hOldD hBackC hAllD hAllDf hSync,
      fun ci hci hci' => by
        obtain ⟨cv, hcvF, hc1, hc2, hc3, hc4, hc5⟩ := hCtors ci hci hci'
        exact ⟨cv, hPresLk _ _ hcvF, hc1, hc2, hc3, hc4, hle.1 _ _ hc5⟩⟩
  ctor_in_induct := fun hfC hfI =>
    R.ctor_in_induct (hNoNewCtor _ _ hfC) (hNoNewInd _ _ hfI)
  rec_corr := fun hf => by
    obtain ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, ⟨e0, hle0, hwf0⟩, hAllD, hAllDf, hI, hR,
      hSync, hRules⟩ := R.rec_corr (hNoNewRec _ _ hf)
    refine ⟨decl, d, hd, h1, h2, h3, h4, h5, h6, h7, ⟨e0, Spec.VEnv.le_trans hle0 hle, hwf0⟩,
      fun nm hnm => by
        cases hc : env.constants nm with
        | none => exact False.elim (hAllD nm hnm hc)
        | some ci => rw [hle.1 nm ci hc]; simp,
      fun df hdf => hle.2 df (hAllDf df hdf), hle.1 _ _ hI, hle.1 _ _ hR,
      indBudSyncedFor_mono_ext hle hOldC hOldD hBackC hAllD hAllDf hSync,
      fun rule hr => by
        obtain ⟨ci, hci, hc1, hc2, hc3, htr⟩ := hRules rule hr
        exact ⟨ci, hci, hc1, hc2, hle.1 _ _ hc3, trExprS_mono_env hle hPresLk htr⟩⟩

/-- Monotone preservation of `OneCtorNonMutNonRec` across any extension adding no new inductives! -/
theorem oneCtorNonMutNonRec_mono_noNewInd {env env' : Spec.VEnv} {lkenv lkenv' : LkEnv}
    (hle : env.LE env')
    (hNoNewInd : ∀ nm iv, lkenv'.find? nm = some (.inductInfo iv) →
      lkenv.find? nm = some (.inductInfo iv))
    (hNoNewCtor : ∀ nm cv, lkenv'.find? nm = some (.ctorInfo cv) →
      lkenv.find? nm = some (.ctorInfo cv))
    (hRecOld : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) →
      env.constants (lkNameToVName nm).mkRec ≠ none)
    (hNM : OneCtorNonMutNonRec env lkenv) :
    OneCtorNonMutNonRec env' lkenv' := by
  intro snN iv cNm cv decl d hd hFind hct hFindC hpos hNm hRec
  have hFind0 := hNoNewInd snN iv hFind
  have hFindC0 := hNoNewCtor cNm cv hFindC
  have hRec0 : env.constants (decl.types[d]'hd).name.mkRec =
      some ⟨decl.recUvars, decl.recTypeExpr d (decl.types[d]'hd)⟩ := by
    cases hc : env.constants (decl.types[d]'hd).name.mkRec with
    | none =>
      have hne := hRecOld snN iv hFind0
      rw [← hNm] at hne; exact False.elim (hne hc)
    | some ci0 =>
      have h1 := hle.1 _ _ hc; rw [hRec] at h1; exact h1.symm
  exact hNM hFind0 hct hFindC0 hpos hNm hRec0

/-! ## 4. Inductive Step Preservation Across ALL 6 Safe Declaration Kinds -/

theorem budEtaSynced_mono_noNewDefEq_st {bud bud' : VBudget} {env env' : Spec.VEnv}
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us)
    (hSameD : ∀ df, env'.defeqs df → env.defeqs df)
    (hUses : EnvUsesOnlyDeclared env)
    (hEta : BudEtaSynced bud env) :
    BudEtaSynced bud' env' := by
  intro decl it df us hts heta hdf' hokC'
  have hdf := hSameD df hdf'
  have hIin : env.constants it.name ≠ none := by
    unfold VInductDecl.structEtaDefEq? at heta
    cases hnr : (decl.isNonRecStruct && decl.largeElim) with
    | false => simp [hnr] at heta
    | true =>
      simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts] at heta
      match hcs : it.ctors with
      | [c] =>
        rw [hcs] at heta; injection heta with heq; subst heq
        have htyU := (hUses.2 _ hdf).2.2
        have haux : ∀ (ts : List VExpr) (r : VExpr),
            (VExpr.foralls ts r).hasConst (fun n => (env.constants n).isNone) = false →
            r.hasConst (fun n => (env.constants n).isNone) = false := by
          intro ts r; induction ts with
          | nil => intro h; exact h
          | cons _ _ ih =>
            intro h; simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst,
              Bool.or_eq_false_iff] at h; exact ih h.2
        have hret := haux _ _ htyU
        have happs : ∀ (f : VExpr) (as : List VExpr),
            (VExpr.apps f as).hasConst (fun n => (env.constants n).isNone) = false →
            f.hasConst (fun n => (env.constants n).isNone) = false := by
          intro f as; induction as generalizing f with
          | nil => intro h; exact h
          | cons a rs ih =>
            intro h; have h1 := ih (.app f a) h
            simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h1; exact h1.1
        have hfI := happs _ _ hret
        simp only [VExpr.hasConst] at hfI
        intro hn; rw [hn] at hfI; cases hfI
      | [] | _ :: _ :: _ => rw [hcs] at heta; cases heta
  exact hOldD df us hdf (hEta decl it df us hts heta hdf (hBackC it.name us hIin hokC'))

/-! ### 4A. Constant Step (`axPropext`, `axQuotSound`, `axClassicalChoice`, `thm`, `opaque`) -/

/-- **Shared Core Step for Non-DefEq Declarations (`ax`, `thm`, `opaque`)**: preserves EVERY
invariant in `SfMetaIndCore` across adding a single fresh constant `ci`! -/
theorem sfMetaIndCore_step_const {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → Hsem.Val} {ci : LkConstInfo} {ty' : VExpr}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst ci = some lkenv')
    (hnd : ci.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type ty')
    (hNotDefn : ∀ dv, ci ≠ .defnInfo dv)
    (hNotInd : ∀ iv, ci ≠ .inductInfo iv)
    (hNotCtor : ∀ cv, ci ≠ .ctorInfo cv)
    (hNotRec : ∀ rv, ci ≠ .recInfo rv)
    (hfresh : env.constants (lkNameToVName ci.name) = none)
    (htwf : ty'.WF ci.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName ci.name) ci.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName ci.name → bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hNatOps' : NatOpsEnvSoundCastB InBound bud'
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩)) :
    let nmV := lkNameToVName ci.name
    let env' := env.addConstRaw nmV ⟨ci.toConstantVal.levelParams.length, ty'⟩
    let Msem' := fun c us =>
      if c = nmV then effPt Hsem (dEval Hsem Msem (fun i => us.getD i 0) [] ty') else Msem c us
    SfMetaIndCore InBound Hsem budSub' bud' env' oc lkenv' Msem' := by
  intro nmV env' Msem'
  obtain ⟨hFreshLk, hqiLk, _, _, hPresLk, _⟩ := lkEnv_addConst_props hadd
  have hle : env.LE env' := Spec.VEnv.le_addConstRaw hfresh
  have hadd' : lkenv' = LkEnv.mk ((ci.name, ci) :: lkenv.constants) lkenv.quotInit
      lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hFreshLk]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd; exact hadd.symm
  have hBackCOld : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us :=
    fun c us hne hok => hBackC c us (fun h => hne (h ▸ hfresh)) hok
  have hNoNewInd : ∀ nm iv, lkenv'.find? nm = some (.inductInfo iv) →
      lkenv.find? nm = some (.inductInfo iv) := fun nm iv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : ci.name = nm
    · subst hEq; simp at hf; exact False.elim (hNotInd iv hf)
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hNoNewCtor : ∀ nm cv, lkenv'.find? nm = some (.ctorInfo cv) →
      lkenv.find? nm = some (.ctorInfo cv) := fun nm cv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : ci.name = nm
    · subst hEq; simp at hf; exact False.elim (hNotCtor cv hf)
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hNoNewRec : ∀ nm rv, lkenv'.find? nm = some (.recInfo rv) →
      lkenv.find? nm = some (.recInfo rv) := fun nm rv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : ci.name = nm
    · subst hEq; simp at hf; exact False.elim (hNotRec rv hf)
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hInv : ∀ df us, env'.defeqs df → us.length = df.uvars → bud'.okDefEq df us →
      SingleDefEqAllInvCastB InBound bud' env' oc df us := fun df us hd hl hok =>
    defEqs_inv_lift_old_st hle hOldC hOldD (fun h => h) S.hPi S.hApp S.hConst S.hSort S.hLam
      hd hl (hBackD df us hok)
  refine
    { hIB := S.hIB
    , hSubC := hSubC'
    , hSubD := hSubD'
    , hCl := Spec.VEnv.closed_addConstRaw S.hCl htwf
    , hUses := envUsesOnlyDeclared_addConstRaw S.hUses hfresh (hasConst_mono_le_st hle htyU)
    , hCur := S.hCur
    , h1cDecl := fun hoc =>
        let ⟨h1, h2⟩ := S.h1cDecl hoc
        ⟨(by
            cases hc : env.constants _ with
            | none => exact False.elim (h1 hc)
            | some c0 => rw [hle.1 _ c0 hc]; simp),
         (by
            cases hc : env.constants _ with
            | none => exact False.elim (h2 hc)
            | some c0 => rw [hle.1 _ c0 hc]; simp)⟩
    , hConstsTr := fun nm c hf => by
        rw [hadd'] at hf; unfold LkEnv.find? at hf
        by_cases hEq : ci.name = nm
        · subst hEq; simp at hf; subst hf
          exact ⟨⟨ci.toConstantVal.levelParams.length, ty'⟩,
            by simp [env', nmV, Spec.VEnv.addConstRaw],
            hnd, rfl, trExprS_mono_env hle hPresLk htrTy⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0⟩ := S.hConstsTr nm c hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPresLk htr0⟩
    , hQuotTr := fun hq => by
        have hq0 := S.hQuotTr (hqiLk ▸ hq)
        exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
          hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    , hDefnsTr := fun nm dv hfd hs => by
        rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
        by_cases hEq : ci.name = nm
        · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
          cases hci : ci with
          | defnInfo dv0 => exact False.elim (hNotDefn dv0 hci)
          | _ => simp [hci] at hfd
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
        obtain ⟨vc, val', hvc, htrV, hdf0⟩ := S.hDefnsTr nm dv hfd hs
        exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPresLk htrV, hle.2 _ hdf0⟩
    , hTrEnv' := addConstRaw_pres_trEnv'_st S.hTrEnv' hadd hnd htrTy haddV hNotDefn
    , hPi := fun df us hd hl hok => (hInv df us hd hl hok).1
    , hApp := fun df us hd hl hok => (hInv df us hd hl hok).2.1
    , hConst := fun df us hd hl hok => (hInv df us hd hl hok).2.2.1
    , hSort := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.1
    , hLam := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.2
    , hLam13 := fun df hd =>
        let ⟨hL, hR⟩ := S.hLam13 df hd
        ⟨fun A b h => let ⟨B, hB⟩ := hL A b h; ⟨B, hB.mono_env hle⟩,
         fun A b h => let ⟨B, hB⟩ := hR A b h; ⟨B, hB.mono_env hle⟩⟩
    , hDefnBud := fun nm uvars val ty us hdf hokC => by
        have hne : nm ≠ nmV := fun h => by
          subst h; have hu := (S.hUses.2 _ hdf).1; simp [nmV, VExpr.hasConst, hfresh] at hu
        exact hOldD _ us hdf (S.hDefnBud nm uvars val ty us hdf (hBackC nm us hne hokC))
    , hQSync := fun hqi' => by
        obtain ⟨hqi0, hneL, hneI⟩ := quotInit_back_addConst_st S.hUses hfresh hqi'
        obtain ⟨hL0, hI0⟩ := S.hQSync hqi0
        exact ⟨fun u w h => hOldD _ _ hqi0.2.2.2.2.1 (hL0 u w (hBackC _ _ (Ne.symm hneL) h)),
               fun u h => hOldD _ _ hqi0.2.2.2.2.2 (hI0 u (hBackC _ _ (Ne.symm hneI) h))⟩
    , hEtaBud := budEtaSynced_mono_noNewDefEq_st hOldD hBackCOld (fun _ h => h) S.hUses S.hEtaBud
    , hNatOps := hNatOps'
    , hRecWf := lkEnvRecWfStrong_mono_noNewInd hle hPresLk hOldC hOldD hBackCOld
        hNoNewInd hNoNewCtor hNoNewRec S.hRecWf
    , hOneCtorNM := oneCtorNonMutNonRec_mono_noNewInd hle hNoNewInd hNoNewCtor
        (fun nm iv hf => by
          obtain ⟨decl, d, hd, _, hnm, _, _, _, _, _, _, _, _, _, hR, _, _⟩ :=
            S.hRecWf.induct_corr hf
          rw [hnm, hR]; simp) S.hOneCtorNM
    , hLit := hLit'
    , hSafe := fun nm dv hfd => by
        rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
        by_cases hEq : ci.name = nm
        · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
          cases hci : ci with
          | defnInfo dv0 => exact False.elim (hNotDefn dv0 hci)
          | _ => simp [hci] at hfd
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
        exact S.hSafe nm dv hfd
    , hNoLP := fun nm dv hf => by
        rw [hadd'] at hf; unfold LkEnv.find? at hf
        by_cases hEq : ci.name = nm
        · subst hEq; simp at hf; exact False.elim (hNotDefn dv hf)
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        exact S.hNoLP nm dv hf
    , hDModel := dEnvModel_addConst_fresh Hsem S.hUses S.hDModel hfresh htyU hBackC hBackD
    , hD1c := by
        refine dOneCtorProjSem_mono_M Hsem S.hD1c (fun {I1 _ _ _ _ _} hoc => ?_)
        obtain ⟨h1, h2⟩ := S.h1cDecl hoc
        have hne1 : I1 ≠ nmV := fun h => h1 (by rw [h]; exact hfresh)
        have hne2 : I1.mkRec ≠ nmV := fun h => h2 (by rw [h]; exact hfresh)
        exact ⟨fun _ => by simp only [Msem', hne1, ↓reduceIte],
               fun _ => by simp only [Msem', hne2, ↓reduceIte]⟩ }

/-- Verbatim `SfMetaIndState` constant step (`ax`, `thm`, `opaque`) — Regime B / general `InBound`.
-/
theorem sfMetaIndState_step_const {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → Hsem.Val} {ci : LkConstInfo} {ty' : VExpr} {d : VDecl}
    (S : SfMetaIndState InBound Hsem budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst ci = some lkenv') (hnd : ci.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type ty')
    (hNotDefn : ∀ dv, ci ≠ .defnInfo dv) (hNotInd : ∀ iv, ci ≠ .inductInfo iv)
    (hNotCtor : ∀ cv, ci ≠ .ctorInfo cv) (hNotRec : ∀ rv, ci ≠ .recInfo rv)
    (hfresh : env.constants (lkNameToVName ci.name) = none)
    (htwf : ty'.WF ci.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName ci.name) ci.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩))
    (hstep : AddDeclCastB InBound budSub bud env oc d budSub' bud'
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩))
    (hNo1c : ∀ I np ni nf nrecs curIdx, ¬ DeclOneCtorField d I np ni nf nrecs curIdx)
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName ci.name → bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hNatOps' : NatOpsEnvSoundCastB InBound bud'
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      (env.addConstRaw (lkNameToVName ci.name) ⟨ci.toConstantVal.levelParams.length, ty'⟩)) :
    let nmV := lkNameToVName ci.name
    let env' := env.addConstRaw nmV ⟨ci.toConstantVal.levelParams.length, ty'⟩
    let Msem' := fun c us =>
      if c = nmV then effPt Hsem (dEval Hsem Msem (fun i => us.getD i 0) [] ty') else Msem c us
    SfMetaIndState InBound Hsem budSub' bud' env' oc lkenv' Msem' := by
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx
    exact propext ⟨fun h => h.elim id (False.elim ∘ hNo1c _ _ _ _ _ _), Or.inl⟩
  exact ⟨sfMetaIndCore_step_const S.toSfMetaIndCore hadd hnd htrTy hNotDefn hNotInd hNotCtor
      hNotRec hfresh htwf htyU haddV hSubC' hSubD' hOldC hOldD hBackC hBackD hNatOps' hLit',
    hocEq ▸ .decl S.wf_cast hstep⟩

/-- **Regime A (`SfMetaIndState7`) → Verbatim `SfMetaIndState InBound8` Upgrade on ANY `thm` Step**
(`<= std3`, `0` `OmegaInaccessible`!): tightens the `WFStd3CastB InBound8` super-budget back down
to headroom-7 `(budSub', bud')`! -/
theorem sfMetaIndState7_step_thm_to_verbatim8 {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val} {tv : LkTheoremVal} {ty' val' : VExpr}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst (.thmInfo tv) = some lkenv')
    (hnd : tv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty')
    (hfresh : env.constants (lkNameToVName tv.toConstantVal.name) = none)
    (hstd : RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name)
      tv.toConstantVal.levelParams.length ty' val'))
    (htwf : ty'.WF tv.toConstantVal.levelParams.length 0)
    (hvwf : val'.WF tv.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName tv.toConstantVal.name →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hBackDSub : ∀ df us, budSub'.okDefEq df us → budSub.okDefEq df us)
    (hvalTy : ∀ us, us.length = tv.toConstantVal.levelParams.length →
      bud'.okConst (lkNameToVName tv.toConstantVal.name) us →
      HasTypeCastB InBound8 bud env oc tv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound8 bud'
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩)) :
    let nmV := lkNameToVName tv.toConstantVal.name
    let env' := env.addConstRaw nmV ⟨tv.toConstantVal.levelParams.length, ty'⟩
    let Msem' := fun c us =>
      if c = nmV then effPt boundedHierarchy8
        (dEval boundedHierarchy8 Msem (fun i => us.getD i 0) [] ty') else Msem c us
    SfMetaIndState InBound8 boundedHierarchy8 budSub' bud' env' oc lkenv' Msem' := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 S.wf7
  have hstep8 : AddDeclCastB InBound8 budSub8 bud8 env oc
      (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
      budSub' bud'
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩) :=
    .thm hfresh hstd htwf hvwf htyU hvalU hSubC' hSubD'
      (fun c us hc h => hBudLE.1 c us (hBackC c us hc h))
      (fun df us h => hBudLE.2 df us (hBackD df us h))
      (fun df us h => hSubLE.2 df us (hBackDSub df us h))
      (fun us hl hok => isDefEqCastB_mono_env (Spec.VEnv.le_refl _)
        (fun c vs _ h => hBudLE.1 c vs h) (fun df vs _ h => hBudLE.2 df vs h) (fun h => h)
        (hvalTy us hl hok))
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.thm (lkNameToVName tv.toConstantVal.name)
          tv.toConstantVal.levelParams.length ty' val') I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨sfMetaIndCore_step_const S.toSfMetaIndCore hadd hnd htrTy
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) hfresh htwf htyU haddV hSubC' hSubD' hOldC hOldD hBackC hBackD
      hNatOps' hLit',
    hocEq ▸ .decl hwf8 hstep8⟩

/-! ### 4B. Definition Step (`defn`) — Unconditional `DefEqsLamInvCastB` & `DefEqsLamInv13`! -/

/-- **General `defn` Step on `SfMetaIndCore`**: discharges ALL 5 19-rule inversion obligations
(including **`DefEqsLamInvCastB`** via `isDefEqCastB_lam_inv`!), 13-rule **`DefEqsLamInv13`** (via
`isDefEq13_lam_inv`!), `DefnConstImpliesDefEqB`, AND `DEnvModel` (`dEnvModel_addDefn_oc`)
UNCONDITIONALLY! -/
theorem sfMetaIndCore_step_defn {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → Hsem.Val} {dv : LkDefinitionVal} {ty' val' : VExpr}
    (S : SfMetaIndCore InBound Hsem budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hsafe : dv.safety = .safeDef) (hnoLP : lkExprNoLetProj dv.value)
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (hfresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (htwf : ty'.WF dv.toConstantVal.levelParams.length 0)
    (hvwf : val'.WF dv.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length),
          val', ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName dv.toConstantVal.name →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hSyncNew : ∀ us,
      bud'.okConst (lkNameToVName dv.toConstantVal.name) us ↔
      bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us)
    (hvalTy : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      (bud'.okConst (lkNameToVName dv.toConstantVal.name) us ∨
        bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us) →
      HasTypeCastB InBound bud env oc dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName dv.toConstantVal.name
    let uvars := dv.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
    let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq dfNew
    let Msem' := fun c us =>
      if c = nmV then dEval Hsem Msem (fun i => us.getD i 0) [] val' else Msem c us
    SfMetaIndCore InBound Hsem budSub' bud' env' oc lkenv' Msem' := by
  intro nmV uvars dfNew env' Msem'
  obtain ⟨hFreshLk, hqiLk, _, _, hPresLk, _⟩ := lkEnv_addConst_props hadd
  have hle : env.LE env' := haddV.le
  have hadd' : lkenv' = LkEnv.mk ((dv.toConstantVal.name, .defnInfo dv) :: lkenv.constants)
      lkenv.quotInit lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    change (if lkenv.contains dv.toConstantVal.name then none
      else some (LkEnv.mk ((dv.toConstantVal.name, .defnInfo dv) :: lkenv.constants)
        lkenv.quotInit lkenv.trustLevel)) = some lkenv' at hadd
    have hcF : lkenv.contains dv.toConstantVal.name = false := by
      unfold LkEnv.contains; rw [show lkenv.find? dv.toConstantVal.name = none from hFreshLk]; rfl
    rw [hcF] at hadd; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    exact hadd.symm
  have hBackCOld : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us :=
    fun c us hne hok => hBackC c us (fun h => hne (h ▸ hfresh)) hok
  have hVal13 : env.HasType uvars [] val' ty' := by
    cases haddV with | defn _ _ hv _ _ => exact hv
  have hNoNewInd : ∀ nm iv, lkenv'.find? nm = some (.inductInfo iv) →
      lkenv.find? nm = some (.inductInfo iv) := fun nm iv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : dv.toConstantVal.name = nm
    · subst hEq; simp at hf
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hNoNewCtor : ∀ nm cv, lkenv'.find? nm = some (.ctorInfo cv) →
      lkenv.find? nm = some (.ctorInfo cv) := fun nm cv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : dv.toConstantVal.name = nm
    · subst hEq; simp at hf
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hNoNewRec : ∀ nm rv, lkenv'.find? nm = some (.recInfo rv) →
      lkenv.find? nm = some (.recInfo rv) := fun nm rv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : dv.toConstantVal.name = nm
    · subst hEq; simp at hf
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hParamsEval : ∀ (us : List Nat), us.length = uvars →
      (VLevel.params uvars).map (VLevel.eval (fun i => us.getD i 0)) = us := fun us hl => by
    apply List.ext_getElem (by simp [VLevel.params, hl])
    intro i _ hi2; simp [VLevel.params, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2]
  have hInv : ∀ df us, env'.defeqs df → us.length = df.uvars → bud'.okDefEq df us →
      SingleDefEqAllInvCastB InBound bud' env' oc df us := fun df us hd hl hok => by
    rcases hd with hdOld | rfl
    · change env.defeqs df at hdOld
      have hne : df ≠ dfNew := fun h => by
        subst h; have hu := (S.hUses.2 _ hdOld).1
        simp [dfNew, nmV, VExpr.hasConst, hfresh] at hu
      exact defEqs_inv_lift_old_st hle hOldC hOldD (fun h => h) S.hPi S.hApp S.hConst S.hSort
        S.hLam hdOld hl (hBackD df us hne hok)
    · have hvT : HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0) [] val' ty' :=
        hvalTy us hl (Or.inr hok)
      have hLift : ∀ {Γ e1 T}, HasTypeCastB InBound bud env oc uvars (fun i => us.getD i 0)
          Γ e1 T → HasTypeCastB InBound bud' env' oc uvars (fun i => us.getD i 0) Γ e1 T :=
        fun h => isDefEqCastB_mono_env hle hOldC hOldD (fun x => x) h
      refine ⟨⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun A B h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨uA, uB, b1, b2, hA, hB⟩ :=
            (isDefEqCastB_pi_inv_both S.hCl S.hPi S.hCur hvT).1 A B rfl
          exact ⟨uA, uB, b1, b2, hLift hA, hLift hB⟩⟩,
        ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun f a h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨A, B, hf, ha⟩ := isDefEqCastB_app_inv S.hCl S.hApp S.hCur hvT
          exact ⟨A, B, hLift hf, hLift ha⟩⟩,
        ⟨fun c ls h => by
          dsimp only [dfNew] at h; injection h with hc hls; subst hc; subst hls
          exact ⟨⟨uvars, ty'⟩, by simp [env', nmV, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
            by simp [VLevel.params], by rw [hParamsEval us hl]; exact (hSyncNew us).mpr hok⟩,
         fun c ls h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨ci, hc, hl0, ho⟩ := isDefEqCastB_const_inv S.hConst hvT
          exact ⟨ci, hle.1 _ _ hc, hl0, hOldC _ _ (by simp [hc]) ho⟩⟩,
        ⟨fun _ h => (by dsimp only [dfNew] at h; cases h), fun u h => by
          dsimp only [dfNew] at h; rw [h] at hvT; exact isDefEqCastB_sort_inv S.hSort hvT⟩,
        ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun A b h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨uA, B, b1, hA, hb⟩ := isDefEqCastB_lam_inv S.hCl S.hLam S.hCur hvT
          exact ⟨uA, B, b1, hLift hA, hLift hb⟩⟩⟩
  have hNeQ : dfNew ≠ vQuotLiftDefEq ∧ dfNew ≠ vQuotIndDefEq :=
    ⟨fun h => (by injection h with _ hL; cases hL),
     fun h => (by injection h with _ hL; cases hL)⟩
  refine
    { hIB := S.hIB
    , hSubC := hSubC'
    , hSubD := hSubD'
    , hCl := Spec.VEnv.closed_addDefEq (df := dfNew) (Spec.VEnv.closed_addConstRaw S.hCl htwf)
        ⟨fun l hl => by
            simp only [VLevel.params, List.mem_map, List.mem_range] at hl
            obtain ⟨i, hi, rfl⟩ := hl; exact hi, trivial⟩ hvwf htwf
    , hUses := by
        have h1 := envUsesOnlyDeclared_addConstRaw (ci := ⟨uvars, ty'⟩) S.hUses hfresh
          (hasConst_mono_le_st (Spec.VEnv.le_addConstRaw hfresh) htyU)
        refine ⟨h1.1, fun df hd => ?_⟩
        rcases hd with hdOld | rfl
        · exact h1.2 df hdOld
        · exact ⟨by simp [dfNew, env', VExpr.hasConst, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
            hasConst_mono_le_st (Spec.VEnv.le_addConstRaw hfresh) hvalU,
            hasConst_mono_le_st (Spec.VEnv.le_addConstRaw hfresh) htyU⟩
    , hCur := S.hCur
    , h1cDecl := fun hoc =>
        let ⟨h1, h2⟩ := S.h1cDecl hoc
        ⟨(by
            cases hc : env.constants _ with
            | none => exact False.elim (h1 hc)
            | some c0 => rw [hle.1 _ c0 hc]; simp),
         (by
            cases hc : env.constants _ with
            | none => exact False.elim (h2 hc)
            | some c0 => rw [hle.1 _ c0 hc]; simp)⟩
    , hConstsTr := fun nm c hf => by
        rw [hadd'] at hf; unfold LkEnv.find? at hf
        by_cases hEq : dv.toConstantVal.name = nm
        · subst hEq; simp at hf; subst hf
          exact ⟨⟨uvars, ty'⟩, by simp [env', nmV, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
            hnd, rfl, trExprS_mono_env hle hPresLk htrTy⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0⟩ := S.hConstsTr nm c hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPresLk htr0⟩
    , hQuotTr := fun hq => by
        have hq0 := S.hQuotTr (hqiLk ▸ hq)
        exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
          hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    , hDefnsTr := fun nm dv0 hfd hs => by
        rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
        by_cases hEq : dv.toConstantVal.name = nm
        · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.some.injEq] at hfd; subst hfd
          exact ⟨⟨uvars, ty'⟩, val', by simp [env', nmV, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
            trExprS_mono_env hle hPresLk htrVal, Or.inr rfl⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
        obtain ⟨vc, val0', hvc, htrV, hdf0⟩ := S.hDefnsTr nm dv0 hfd hs
        exact ⟨vc, val0', hle.1 _ _ hvc, trExprS_mono_env hle hPresLk htrV, hle.2 _ hdf0⟩
    , hTrEnv' := addDefn_pres_trEnv'_st S.hTrEnv' hadd hnd htrTy htrVal haddV
    , hPi := fun df us hd hl hok => (hInv df us hd hl hok).1
    , hApp := fun df us hd hl hok => (hInv df us hd hl hok).2.1
    , hConst := fun df us hd hl hok => (hInv df us hd hl hok).2.2.1
    , hSort := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.1
    , hLam := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.2
    , hLam13 := fun df hd => by
        rcases hd with hdOld | rfl
        · obtain ⟨hL, hR⟩ := S.hLam13 df hdOld
          exact ⟨fun A b h => let ⟨B, hB⟩ := hL A b h; ⟨B, hB.mono_env hle⟩,
                 fun A b h => let ⟨B, hB⟩ := hR A b h; ⟨B, hB.mono_env hle⟩⟩
        · exact ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun A b h => by
            dsimp only [dfNew] at h; rw [h] at hVal13
            obtain ⟨B, hB⟩ := isDefEq13_lam_inv S.hCl S.hLam13 hVal13
            exact ⟨B, hB.mono_env hle⟩⟩
    , hDefnBud := fun nm u0 val0 ty0 us hdf hokC => by
        rcases hdf with hdOld | hEqDf
        · have hne : nm ≠ nmV := fun h => by
            subst h; have hu := (S.hUses.2 _ hdOld).1; simp [nmV, VExpr.hasConst, hfresh] at hu
          exact hOldD _ us hdOld (S.hDefnBud nm u0 val0 ty0 us hdOld (hBackC nm us hne hokC))
        · have hNmEq : nm = nmV := by
            have h1 := congrArg VDefEq.lhs hEqDf; injection h1 with hnm _
          subst hNmEq; rw [hEqDf]; exact (hSyncNew us).mp hokC
    , hQSync := fun hqi' => by
        have hLold : env.defeqs vQuotLiftDefEq :=
          hqi'.2.2.2.2.1.elim id (False.elim ∘ hNeQ.1 ∘ Eq.symm)
        have hIold : env.defeqs vQuotIndDefEq :=
          hqi'.2.2.2.2.2.elim id (False.elim ∘ hNeQ.2 ∘ Eq.symm)
        obtain ⟨hqi0, hneL, hneI⟩ := quotInit_back_addConst_st S.hUses hfresh
          ⟨hqi'.1, hqi'.2.1, hqi'.2.2.1, hqi'.2.2.2.1, hLold, hIold⟩
        obtain ⟨hL0, hI0⟩ := S.hQSync hqi0
        exact ⟨fun u w h => hOldD _ _ hLold (hL0 u w (hBackC _ _ (Ne.symm hneL) h)),
               fun u h => hOldD _ _ hIold (hI0 u (hBackC _ _ (Ne.symm hneI) h))⟩
    , hEtaBud := fun decl it df us hts heta hdf' hokC' => by
        rcases hdf' with hdOld | rfl
        · exact budEtaSynced_mono_noNewDefEq_st hOldD hBackCOld (fun _ h => h) S.hUses S.hEtaBud
            decl it df us hts heta hdOld hokC'
        · exfalso
          unfold VInductDecl.structEtaDefEq? at heta
          cases hnr : (decl.isNonRecStruct && decl.largeElim) with
          | false => simp [hnr] at heta
          | true =>
            simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts] at heta
            match hcs : it.ctors with
            | [c] =>
              rw [hcs] at heta; injection heta with heq
              have h1 := congrArg VDefEq.lhs heq
              cases hp : decl.params with
              | nil => simp [hp, VExpr.lams, dfNew] at h1
              | cons _ _ => simp [hp, VExpr.lams, dfNew] at h1
            | [] | _ :: _ :: _ => rw [hcs] at heta; simp at heta
    , hNatOps := hNatOps'
    , hRecWf := lkEnvRecWfStrong_mono_noNewInd hle hPresLk hOldC hOldD hBackCOld
        hNoNewInd hNoNewCtor hNoNewRec S.hRecWf
    , hOneCtorNM := oneCtorNonMutNonRec_mono_noNewInd hle hNoNewInd hNoNewCtor
        (fun nm iv hf => by
          obtain ⟨decl, d, hd, _, hnm, _, _, _, _, _, _, _, _, _, hR, _, _⟩ :=
            S.hRecWf.induct_corr hf
          rw [hnm, hR]; simp) S.hOneCtorNM
    , hLit := hLit'
    , hSafe := fun nm dv0 hfd => by
        rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
        by_cases hEq : dv.toConstantVal.name = nm
        · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.some.injEq] at hfd; subst hfd; exact hsafe
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
        exact S.hSafe nm dv0 hfd
    , hNoLP := fun nm dv0 hf => by
        rw [hadd'] at hf; unfold LkEnv.find? at hf
        by_cases hEq : dv.toConstantVal.name = nm
        · subst hEq; simp at hf; subst hf; exact hnoLP
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        exact S.hNoLP nm dv0 hf
    , hDModel := dEnvModel_addDefn_oc Hsem S.hCl S.hUses S.hDModel S.hD1c hfresh htyU hvalU
        hBackC hBackD hvalTy
    , hD1c := by
        refine dOneCtorProjSem_mono_M Hsem S.hD1c (fun {I1 _ _ _ _ _} hoc => ?_)
        obtain ⟨h1, h2⟩ := S.h1cDecl hoc
        have hne1 : I1 ≠ nmV := fun h => h1 (by rw [h]; exact hfresh)
        have hne2 : I1.mkRec ≠ nmV := fun h => h2 (by rw [h]; exact hfresh)
        exact ⟨fun _ => by simp only [Msem', hne1, ↓reduceIte],
               fun _ => by simp only [Msem', hne2, ↓reduceIte]⟩ }

/-- Verbatim `SfMetaIndState` `defn` step (Regime B / general `InBound`). -/
theorem sfMetaIndState_step_defn {InBound : Nat → Prop} {Hsem : SemHierarchy InBound}
    {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → Hsem.Val} {dv : LkDefinitionVal} {ty' val' : VExpr}
    (S : SfMetaIndState InBound Hsem budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hsafe : dv.safety = .safeDef) (hnoLP : lkExprNoLetProj dv.value)
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (hfresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hstd : RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
      dv.toConstantVal.levelParams.length ty' val'))
    (htwf : ty'.WF dv.toConstantVal.levelParams.length 0)
    (hvwf : val'.WF dv.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName dv.toConstantVal.name →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hBackDSub : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      budSub'.okDefEq df us → budSub.okDefEq df us)
    (hSyncNew : ∀ us,
      bud'.okConst (lkNameToVName dv.toConstantVal.name) us ↔
      bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us)
    (hvalTy : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      (bud'.okConst (lkNameToVName dv.toConstantVal.name) us ∨
        bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us) →
      HasTypeCastB InBound bud env oc dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hvalSub : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      budSub'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us →
      HasTypeB InBound budSub env dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName dv.toConstantVal.name
    let uvars := dv.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
    let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq dfNew
    let Msem' := fun c us =>
      if c = nmV then dEval Hsem Msem (fun i => us.getD i 0) [] val' else Msem c us
    SfMetaIndState InBound Hsem budSub' bud' env' oc lkenv' Msem' := by
  have hstep : AddDeclCastB InBound budSub bud env oc
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      budSub' bud' _ :=
    .defn hfresh hstd htwf hvwf htyU hvalU hSubC' hSubD' hBackC hBackD hBackDSub hvalTy hvalSub
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val') I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨sfMetaIndCore_step_defn S.toSfMetaIndCore hadd hsafe hnoLP hnd htrTy htrVal hfresh
      htwf hvwf htyU hvalU haddV hSubC' hSubD' hOldC hOldD hBackC hBackD hSyncNew hvalTy
      hNatOps' hLit',
    hocEq ▸ .decl S.wf_cast hstep⟩

/-- **Regime A (`SfMetaIndState7`) `defn` Step** — stays inside `SfMetaIndState7` (`<= std3`). -/
theorem sfMetaIndState7_step_defn {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val} {dv : LkDefinitionVal} {ty' val' : VExpr}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hsafe : dv.safety = .safeDef) (hnoLP : lkExprNoLetProj dv.value)
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (hfresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hstd : RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
      dv.toConstantVal.levelParams.length ty' val'))
    (htwf : ty'.WF dv.toConstantVal.levelParams.length 0)
    (hvwf : val'.WF dv.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName dv.toConstantVal.name →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hBackDSub : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      budSub'.okDefEq df us → budSub.okDefEq df us)
    (hSyncNew : ∀ us,
      bud'.okConst (lkNameToVName dv.toConstantVal.name) us ↔
      bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us)
    (hvalTy : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      (bud'.okConst (lkNameToVName dv.toConstantVal.name) us ∨
        bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us) →
      HasTypeCastB InBound8 bud env oc dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hvalSub : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      budSub'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us →
      HasTypeB InBound7 budSub env dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound8 bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName dv.toConstantVal.name
    let uvars := dv.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
    let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq dfNew
    let Msem' := fun c us =>
      if c = nmV then dEval boundedHierarchy8 Msem (fun i => us.getD i 0) [] val' else Msem c us
    SfMetaIndState7 budSub' bud' env' oc lkenv' Msem' := by
  have hstep7 : AddDeclCastB7 budSub bud env oc
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      budSub' bud' _ :=
    .defn hfresh hstd htwf hvwf htyU hvalU hSubC' hSubD' hBackC hBackD hBackDSub hvalTy hvalSub
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val') I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨sfMetaIndCore_step_defn S.toSfMetaIndCore hadd hsafe hnoLP hnd htrTy htrVal hfresh
      htwf hvwf htyU hvalU haddV hSubC' hSubD' hOldC hOldD hBackC hBackD hSyncNew hvalTy
      hNatOps' hLit',
    hocEq ▸ .decl S.wf7 hstep7⟩

/-- **Regime A (`SfMetaIndState7`) → Verbatim `SfMetaIndState InBound8` Upgrade on ANY `defn` Step**
(`<= std3`, `0` `OmegaInaccessible`!): tightens `WFStd3CastB InBound8` back down to headroom-7
`(budSub', bud')` so **VERBATIM `SfZeroAlgMetaInput InBound8`** holds with `<= std3`! -/
theorem sfMetaIndState7_step_defn_to_verbatim8 {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val} {dv : LkDefinitionVal} {ty' val' : VExpr}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hsafe : dv.safety = .safeDef) (hnoLP : lkExprNoLetProj dv.value)
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (hfresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hstd : RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name)
      dv.toConstantVal.levelParams.length ty' val'))
    (htwf : ty'.WF dv.toConstantVal.levelParams.length 0)
    (hvwf : val'.WF dv.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName dv.toConstantVal.name →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hBackDSub : ∀ df us,
      df ≠ ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ →
      budSub'.okDefEq df us → budSub.okDefEq df us)
    (hSyncNew : ∀ us,
      bud'.okConst (lkNameToVName dv.toConstantVal.name) us ↔
      bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us)
    (hvalTy : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      (bud'.okConst (lkNameToVName dv.toConstantVal.name) us ∨
        bud'.okDefEq ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us) →
      HasTypeCastB InBound8 bud env oc dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hvalSub : ∀ us, us.length = dv.toConstantVal.levelParams.length →
      budSub'.okDefEq ⟨dv.toConstantVal.levelParams.length,
        .const (lkNameToVName dv.toConstantVal.name)
          (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩ us →
      HasTypeB InBound7 budSub env dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound8 bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName dv.toConstantVal.name
    let uvars := dv.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
    let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq dfNew
    let Msem' := fun c us =>
      if c = nmV then dEval boundedHierarchy8 Msem (fun i => us.getD i 0) [] val' else Msem c us
    SfMetaIndState InBound8 boundedHierarchy8 budSub' bud' env' oc lkenv' Msem' := by
  obtain ⟨budSub8, bud8, hSubLE, hBudLE, hwf8⟩ := wfStd3CastB7_to_wfStd3CastB8 S.wf7
  have hstep8 : AddDeclCastB InBound8 budSub8 bud8 env oc
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      budSub' bud' _ :=
    .defn hfresh hstd htwf hvwf htyU hvalU hSubC' hSubD'
      (fun c us hc h => hBudLE.1 c us (hBackC c us hc h))
      (fun df us hd h => hBudLE.2 df us (hBackD df us hd h))
      (fun df us hd h => hSubLE.2 df us (hBackDSub df us hd h))
      (fun us hl hor => isDefEqCastB_mono_env (Spec.VEnv.le_refl _)
        (fun c vs _ h => hBudLE.1 c vs h) (fun df vs _ h => hBudLE.2 df vs h) (fun h => h)
        (hvalTy us hl hor))
      (fun us hl hok =>
        isDefEqB_mono_inBound_st (fun _ => inBound7_to_inBound8)
          ((hvalSub us hl hok).mono_env hSubLE (Spec.VEnv.le_refl _)))
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn (lkNameToVName dv.toConstantVal.name)
          dv.toConstantVal.levelParams.length ty' val') I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨sfMetaIndCore_step_defn S.toSfMetaIndCore hadd hsafe hnoLP hnd htrTy htrVal hfresh
      htwf hvwf htyU hvalU haddV hSubC' hSubD' hOldC hOldD hBackC hBackD hSyncNew hvalTy
      hNatOps' hLit',
    hocEq ▸ .decl hwf8 hstep8⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 defEqs_inv_lift_old_st
#assert_std3 peelLamsSt
#assert_std3 peelLamsSt_lams
#assert_std3 apps_ne_lam_st
#assert_std3 apps_getAppFn_st
#assert_std3 induct_iota_k_head_uvars_st
#assert_std3 induct_struct_disj_iota_st
#assert_std3 quotDefEq_not_in_allDefEqs_st
#assert_std3 LkEnvRecWfStrong
#assert_std3 LkEnvRecWfStrong.to_lkEnvRecWf
#assert_std3 lkEnvRecWfStrong_empty
#assert_std3 OneCtorNonMutNonRec
#assert_std3 oneCtorNonMutNonRec_of_noMultiFieldStruct
#assert_std3 SfMetaIndCore
#assert_std3 SfMetaIndCore.to_projArityOk
#assert_std3 SfMetaIndState
#assert_std3 SfMetaIndState.to_trEnvCastB
#assert_std3 SfMetaIndState7
#assert_std3 SfMetaIndState7.consistent
#assert_std3 SfMetaIndState7.pi_spine_bound
#assert_std3 budAddConst
#assert_std3 budAddDefn
#assert_std3 budQuotBound
#assert_std3 sfMetaIndCore_empty
#assert_std3 sfMetaIndState_empty
#assert_std3 sfMetaIndState7_empty
#assert_std3 sfMetaIndState_empty_top
#assert_std3 indBudSyncedFor_mono_ext
#assert_std3 indBudSyncedFor_addInductBudget
#assert_std3 lkEnvRecWfStrong_mono_noNewInd
#assert_std3 oneCtorNonMutNonRec_mono_noNewInd
#assert_std3 budEtaSynced_mono_noNewDefEq_st
#assert_std3 sfMetaIndCore_step_const
#assert_std3 sfMetaIndState_step_const
#assert_std3 sfMetaIndState7_step_thm_to_verbatim8
#assert_std3 sfMetaIndCore_step_defn
#assert_std3 sfMetaIndState_step_defn
#assert_std3 sfMetaIndState7_step_defn
#assert_std3 sfMetaIndState7_step_defn_to_verbatim8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
