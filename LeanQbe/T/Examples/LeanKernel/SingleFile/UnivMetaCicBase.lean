/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Pure CIC Meta-Theory Foundation (`SingleFile/UnivMetaCicBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared pure CIC meta-theory foundation
powering the Wave-E3 discharge of all 6 Wave-D/E CIC meta structures (`SfUnifiedCicMeta`,
`TcDeltaCastMeta`, `TcInferCastBMeta`, `TcEnvProjCastBMeta`, `TcDefEqStructCastBMetaCore`,
`TcDefEqStructCastBMeta`):

1. **Enhanced Cumulative-Budget Lifting (`wfStd3CastB_to_cum_full_lam`, `wfStd3CastB_to_cum_full`,
   `DefnConstImpliesDefEqB`, `DefEqsConstHeaded`)**:
   - Lifts ANY `WFStd3CastB InBound budSub bud env oc` to sound cumulative super-budgets
     `(budSubC, budC)` simultaneously satisfying `WFStd3CastB`, `EnvUsesOnlyDeclared`,
     `DefEqsPiInvCastB`, `DefEqsAppInvCastB`, `DefEqsConstInvB`, `DefEqsSortInvCastB`, AND
     `DefnConstImpliesDefEqB` (every `defn`-headed `df ∈ env.defeqs` satisfies
     `budC.okConst nm us → budC.okDefEq df us`, closing the δ-unfold budget gap unconditionally!).
   - Under `DefEqsConstHeaded env` (automatically satisfied by every `empty`, `ax`, `thm`, `defn`
     chain and empty inductives), `wfStd3CastB_to_cum_full_lam` additionally discharges BOTH
     `DefEqsLamInvCastB InBound budC env oc` AND `oc = (fun _ _ _ _ _ _ => False)` automatically!
2. **Projection-Free `NoMultiFieldStruct`, `Std3DeclPolicy` Safe-Defn Chains, & Translation Laws**:
   - `NoMultiFieldStruct lkenv` (strictly generalizing `noStruct`: covers `{}`, `Eq`, `Quot`, `Nat`,
     `Bool`, `PUnit`, `False`, `True`, `defn`, `thm`, `ax`),
   - `DeclChainCastB` / `declChainCastB_safe_defns` proving `safe_defns` unconditionally on every
     `Std3DeclPolicy`-governed `DeclAddOutcomeCastB` chain from empty,
   - `trExprS_of_levelEquiv_noLetProj` (powering `delta_defn_castB` without `TrExprS.letE` gap),
   - `isDefEq_ctxConv_prefix_noWf` (zero-`CtxWF` arbitrary-depth context conversion on 13-rule
     `VEnv.IsDefEq`),
   - `trExprCastB_ctxConv_head` (100% unconditional head context conversion across all 11
     constructors of 19-rule `TrExprCastB`),
   - `trExprS_ctxConv_head_noLetProj` (arbitrary `WFStd3CastB`, generalizing `VEnv.empty`) and
     `trExprS_strengthen_lc_of_inh` (unconditional `strengthen_lc` for inhabited `A` on any
     `WFStd3CastB`).
3. **19-Rule/13-Rule Translation & Context Laws**:
   - `trExprS_of_levelEquiv_noLetProj`, `isDefEq_ctxConv_prefix_noWf`, `trExprCastB_ctxConv_head`,
     `trExprS_ctxConv_head_noLetProj`, `trExprS_drop_pushLam_noLetProj`, and
     `trExprS_strengthen_lc_of_inh` (the pointed discrete spine-depth model `DepthModel` for
     `pi_spine_bound` lives in companion `UnivMetaCicDepth.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCicBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem params_map_eval_getD_mb {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem vLevel_eval_inst_mb (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_mb v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_mb v ls a, vLevel_eval_inst_mb v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem inductWFB_mono_budget_mb {InBound : Nat → Prop} {bud bud' : VBudget}
    {env : Spec.VEnv} {decl : VInductDecl} {okInd : List Nat → Prop}
    (hC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (hD : ∀ df us, bud.okDefEq df us → bud'.okDefEq df us)
    (hwfb : InductWFB InBound bud env decl okInd) :
    InductWFB InBound bud' env decl okInd := by
  have hble : bud.LE bud' := ⟨hC, hD⟩
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB InBound bud env U v Γ tele →
      VTelescopeWFB InBound bud' env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hB hA _ ih => exact .cons hB (hA.mono_env hble (Spec.VEnv.le_refl _)) ih
  have hIndLE : (addIndTypesBudget bud decl okInd).LE (addIndTypesBudget bud' decl okInd) := by
    refine ⟨fun c us h => ?_, hD⟩
    simp only [addIndTypesBudget] at h ⊢
    by_cases hm : c ∈ decl.indNames
    · simpa [hm] using h
    · simpa [hm] using hC c us (by simpa [hm] using h)
  have hFields : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB InBound (addIndTypesBudget bud' decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss h; induction h with
    | nil => exact .nil
    | cons h1 h2 h3 hF hpos _ ih =>
      exact .cons h1 h2 h3 (hF.mono_env hIndLE (Spec.VEnv.le_refl _)) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB InBound (addIndTypesBudget bud' decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (ha.mono_env hIndLE (Spec.VEnv.le_refl _)) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

private theorem defeqs_inv_lift_old_mb {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : Spec.VEnv} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hoc : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → oc' I np ni nf nrecs curIdx)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    {df : VDefEq} {us : List Nat}
    (hdf : env.defeqs df) (hlen : us.length = df.uvars) (hok : bud.okDefEq df us) :
    let v := fun i => us.getD i 0
    ((∀ A B, df.lhs = .forallE A B →
        ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] A (.sort uA) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [A] B (.sort uB)) ∧
     (∀ A B, df.rhs = .forallE A B →
        ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] A (.sort uA) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [A] B (.sort uB))) ∧
    ((∀ f a, df.lhs = .app f a →
        ∃ A B, HasTypeCastB InBound bud' env' oc' df.uvars v [] f (.forallE A B) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] a A) ∧
     (∀ f a, df.rhs = .app f a →
        ∃ A B, HasTypeCastB InBound bud' env' oc' df.uvars v [] f (.forallE A B) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] a A)) ∧
    ((∀ c ls0, df.lhs = .const c ls0 →
        ∃ ci, env'.constants c = some ci ∧ ls0.length = ci.uvars ∧
          bud'.okConst c (ls0.map (VLevel.eval v))) ∧
     (∀ c ls0, df.rhs = .const c ls0 →
        ∃ ci, env'.constants c = some ci ∧ ls0.length = ci.uvars ∧
          bud'.okConst c (ls0.map (VLevel.eval v)))) ∧
    ((∀ u, df.lhs = .sort u → InBound (u.eval v + 1)) ∧
     (∀ u, df.rhs = .sort u → InBound (u.eval v + 1))) := by
  obtain ⟨hp1, hp2⟩ := hPi df us hdf hlen hok
  obtain ⟨ha1, ha2⟩ := hApp df us hdf hlen hok
  obtain ⟨hc1, hc2⟩ := hConst df us hdf hlen hok
  obtain ⟨hs1, hs2⟩ := hSort df us hdf hlen hok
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
    ⟨fun c ls h => let ⟨ci, hc, hl, ho⟩ := hc1 c ls h
      ⟨ci, hle.1 _ _ hc, hl, hOldC _ _ (by simp [hc]) ho⟩,
    fun c ls h => let ⟨ci, hc, hl, ho⟩ := hc2 c ls h
      ⟨ci, hle.1 _ _ hc, hl, hOldC _ _ (by simp [hc]) ho⟩⟩,
    ⟨hs1, hs2⟩⟩

public section

/-! ## 1. Enhanced Cumulative-Budget Lifting (`wfStd3CastB_to_cum_full`) -/

/-- Definition budget-coherence invariant: whenever a `defn`-headed rule
`df = ⟨uv, .const nm (VLevel.params uv), val, ty⟩` lies in `env.defeqs`, any universe instance `us`
permitted for the constant `nm` (`bud.okConst nm us`) is also permitted for its δ-unfolding rule
`bud.okDefEq df us`! Unconditionally discharged for every `WFStd3CastB` by
`wfStd3CastB_to_cum_full`. -/
@[expose] def DefnConstImpliesDefEqB (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ (nm : VName) (uv : Nat) (val ty : VExpr) (us : List Nat),
    env.defeqs ⟨uv, .const nm (VLevel.params uv), val, ty⟩ →
    bud.okConst nm us →
    bud.okDefEq ⟨uv, .const nm (VLevel.params uv), val, ty⟩ us

/-- Environment predicate asserting that every extra `VDefEq` rule in `env` has a constant-headed
`lhs` (no `.induct` iota/eta/proj/unit rules and no `Quot` lift/ind rules; automatically satisfied
by every `empty` / `ax` / `thm` / `defn` chain and empty inductives). -/
@[expose] def DefEqsConstHeaded (env : Spec.VEnv) : Prop :=
  ∀ df, env.defeqs df → ∃ c ls, df.lhs = .const c ls

private theorem defeqs_lam_inv_lift_old_mb {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : Spec.VEnv} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hoc : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → oc' I np ni nf nrecs curIdx)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    {df : VDefEq} {us : List Nat}
    (hdf : env.defeqs df) (hlen : us.length = df.uvars) (hok : bud.okDefEq df us) :
    let v := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud' env' oc' df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud' env' oc' df.uvars v [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud' env' oc' df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud' env' oc' df.uvars v [A] b B) := by
  obtain ⟨hl1, hl2⟩ := hLam df us hdf hlen hok
  exact ⟨fun A b h => let ⟨uA, B, hBu, hA, hb⟩ := hl1 A b h
      ⟨uA, B, hBu, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hb⟩,
    fun A b h => let ⟨uA, B, hBu, hA, hb⟩ := hl2 A b h
      ⟨uA, B, hBu, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hb⟩⟩

private theorem wfStd3CastB_to_cum_full_addConst {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {ci : VConstant}
    (huses0 : EnvUsesOnlyDeclared env0)
    (hfresh : env0.constants nm = none)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (hbudC : ∀ c us, c ≠ nm → bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us, bud1.okDefEq df us → bud0.okDefEq df us)
    (hbudDSub : ∀ df us, budSub1.okDefEq df us → budSub0.okDefEq df us)
    (hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
      oc1 I np ni nf nrecs curIdx)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hDefn0 : DefnConstImpliesDefEqB budC env0)
    (hLam0 : DefEqsConstHeaded env0 → DefEqsLamInvCastB InBound budC env0 oc0) :
    let budC' : VBudget :=
      { okConst := fun c us => if c = nm then bud1.okConst c us else budC.okConst c us
      , okDefEq := budC.okDefEq }
    let budSubC' : VBudget :=
      { okConst := budC'.okConst, okDefEq := budSubC.okDefEq }
    (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
    (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
    (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
    DefEqsPiInvCastB InBound budC' (env0.addConstRaw nm ci) oc1 ∧
    DefEqsAppInvCastB InBound budC' (env0.addConstRaw nm ci) oc1 ∧
    DefEqsConstInvB budC' (env0.addConstRaw nm ci) ∧
    DefEqsSortInvCastB InBound budC' (env0.addConstRaw nm ci) ∧
    DefnConstImpliesDefEqB budC' (env0.addConstRaw nm ci) ∧
    (DefEqsConstHeaded (env0.addConstRaw nm ci) →
      DefEqsLamInvCastB InBound budC' (env0.addConstRaw nm ci) oc1) := by
  intro budC' budSubC'
  have hle := Spec.VEnv.le_addConstRaw (ci := ci) hfresh
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok; have hcne : c ≠ nm := fun heq => hne (heq ▸ hfresh)
    simpa [budC', hcne] using hok
  refine ⟨fun c us h => by
      by_cases hc : c = nm
      · subst hc; simpa [budC'] using h
      · simp [budC', hc, hC0 c us (hbudC c us hc h)],
    fun df us h => hD0 df us (hbudD df us h),
    fun df us h => hDsub0 df us (hbudDSub df us h),
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.2.2,
    fun c uv val ty us hdf hok => by
      have hne : c ≠ nm := fun heq => by
        subst heq; have hl := (huses0.2 _ hdf).1; simp [VExpr.hasConst, hfresh] at hl
      exact hDefn0 c uv val ty us hdf (by simpa [budC', hne] using hok),
    fun hch df us hdf hlen hok =>
      defeqs_lam_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift (hLam0 hch) hdf hlen hok⟩

private theorem wfStd3CastB_to_cum_full_defn {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {name : VName} {uvars : Nat} {ty val : VExpr}
    (hwf0 : WFStd3CastB InBound budSub0 bud0 env0 oc0)
    (hwfC : WFStd3CastB InBound budSubC budC env0 oc0)
    (huses0 : EnvUsesOnlyDeclared env0)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hDefn0 : DefnConstImpliesDefEqB budC env0)
    (hLam0 : DefEqsConstHeaded env0 → DefEqsLamInvCastB InBound budC env0 oc0)
    (hoc0F : DefEqsConstHeaded env0 → oc0 = (fun _ _ _ _ _ _ => False))
    (hfresh : env0.constants name = none)
    (hstd : RespectsStdHooks (.defn name uvars ty val))
    (htwf : ty.WF uvars 0) (hvwf : val.WF uvars 0)
    (htyU : ty.hasConst (fun n => (env0.constants n).isNone) = false)
    (hvalU : val.hasConst (fun n => (env0.constants n).isNone) = false)
    (hSubD1 : ∀ df us, budSub1.okDefEq df us → bud1.okDefEq df us)
    (hbudC : ∀ c us, c ≠ name → bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
      bud1.okDefEq df us → bud0.okDefEq df us)
    (hbudDSub : ∀ df us, df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
      budSub1.okDefEq df us → budSub0.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      (bud1.okConst name us ∨
        bud1.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
      HasTypeCastB InBound bud0 env0 oc0 uvars (fun i => us.getD i 0) [] val ty)
    (hvalTySub : ∀ us, us.length = uvars →
      budSub1.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us →
      HasTypeB InBound budSub0 env0 uvars (fun i => us.getD i 0) [] val ty) :
    let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
    let env1 := (env0.addConstRaw name ⟨uvars, ty⟩).addDefEq dfNew
    let oc1 := fun I np ni nf nrecs curIdx =>
      oc0 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn name uvars ty val) I np ni nf nrecs curIdx
    ∃ budSubC' budC' : VBudget,
      (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
      (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
      (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
      WFStd3CastB InBound budSubC' budC' env1 oc1 ∧
      EnvUsesOnlyDeclared env1 ∧
      DefEqsPiInvCastB InBound budC' env1 oc1 ∧
      DefEqsAppInvCastB InBound budC' env1 oc1 ∧
      DefEqsConstInvB budC' env1 ∧
      DefEqsSortInvCastB InBound budC' env1 ∧
      DefnConstImpliesDefEqB budC' env1 ∧
      (DefEqsConstHeaded env1 → DefEqsLamInvCastB InBound budC' env1 oc1) ∧
      (DefEqsConstHeaded env1 → oc1 = (fun _ _ _ _ _ _ => False)) := by
  intro dfNew env1 oc1
  obtain ⟨hSubC, hSubD⟩ := hwfC.sub_le
  have hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
      oc1 I np ni nf nrecs curIdx := fun h => Or.inl h
  let budC' : VBudget :=
    { okConst := fun c us =>
        if c = name then bud1.okConst name us ∨ bud1.okDefEq dfNew us else budC.okConst c us
    , okDefEq := fun df us =>
        if df = dfNew then bud1.okConst name us ∨ bud1.okDefEq dfNew us else budC.okDefEq df us }
  let budSubC' : VBudget :=
    { okConst := budC'.okConst
    , okDefEq := fun df us =>
        if df = dfNew then budSub1.okDefEq dfNew us else budSubC.okDefEq df us }
  have hle1 := Spec.VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
  have hle : env0.LE env1 := ⟨hle1.1, fun df hdf => Or.inl hdf⟩
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok; have hcne : c ≠ name := fun heq => hne (heq ▸ hfresh)
    simpa [budC', hcne] using hok
  have hDfNeOld : ∀ df, env0.defeqs df → df ≠ dfNew := fun df hdf heq => by
    have hl := (huses0.2 df hdf).1; rw [heq] at hl
    simp [dfNew, VExpr.hasConst, hfresh] at hl
  have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
    fun df us hdf hok => by simpa [budC', hDfNeOld df hdf] using hok
  have hSubD' : ∀ df us, budSubC'.okDefEq df us → budC'.okDefEq df us := fun df us h => by
    by_cases hd : df = dfNew
    · subst hd; simp only [budSubC', budC', ↓reduceIte] at h ⊢; exact Or.inr (hSubD1 dfNew us h)
    · simp only [budSubC', budC', hd, ↓reduceIte] at h ⊢; exact hSubD df us h
  have hvalC : ∀ us, us.length = uvars →
      (budC'.okConst name us ∨ budC'.okDefEq dfNew us) →
      HasTypeCastB InBound budC env0 oc0 uvars (fun i => us.getD i 0) [] val ty := by
    intro us hlen hok
    have hok1 : bud1.okConst name us ∨ bud1.okDefEq dfNew us := by
      rcases hok with h | h <;> simpa [budC'] using h
    exact isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hC0 c vs ho)
      (fun df vs _ ho => hD0 df vs ho) (fun x => x) (hvalTy us hlen hok1)
  have hvalSubC : ∀ us, us.length = uvars → budSubC'.okDefEq dfNew us →
      HasTypeB InBound budSubC env0 uvars (fun i => us.getD i 0) [] val ty := by
    intro us hlen hok
    have hok1 : budSub1.okDefEq dfNew us := by simpa [budSubC'] using hok
    have hCsub0 : ∀ c vs, budSub0.okConst c vs → budSubC.okConst c vs := fun c vs h => by
      rw [hSubC]; exact hC0 c vs (hwf0.sub_le.1 ▸ h)
    exact (hvalTySub us hlen hok1).mono_env ⟨hCsub0, hDsub0⟩ (Spec.VEnv.le_refl _)
  have huses1 := envUsesOnlyDeclared_addConstRaw huses0 hfresh (hasConst_le_env hle1 htyU)
  have huses' := envUsesOnlyDeclared_addDefEq (df := dfNew) huses1
    (by simp [dfNew, VExpr.hasConst, Spec.VEnv.addConstRaw])
    (hasConst_le_env hle1 hvalU) (hasConst_le_env hle1 htyU)
  have hLiftD : ∀ df us, env0.defeqs df → us.length = df.uvars → budC'.okDefEq df us → _ :=
    fun df us hdf hlen hok => defeqs_inv_lift_old_mb hle hOldC hOldD hocLift hPi0 hApp0 hConst0
      hSort0 hdf hlen (by simpa [budC', hDfNeOld df hdf] using hok)
  refine ⟨budSubC', budC',
    fun c us h => by
      by_cases hc : c = name
      · subst hc; simp [budC', h]
      · simp [budC', hc, hC0 c us (hbudC c us hc h)],
    fun df us h => by
      by_cases hd : df = dfNew
      · subst hd; simp [budC', h]
      · simp [budC', hd, hD0 df us (hbudD df us hd h)],
    fun df us h => by
      by_cases hd : df = dfNew
      · subst hd; simp [budSubC', h]
      · simp [budSubC', hd, hDsub0 df us (hbudDSub df us hd h)],
    .decl hwfC (.defn hfresh hstd htwf hvwf htyU hvalU rfl hSubD'
      (fun c us hc h => by simpa [budC', hc] using h)
      (fun df us hd h => by have hd' : df ≠ dfNew := hd; simpa [budC', hd'] using h)
      (fun df us hd h => by have hd' : df ≠ dfNew := hd; simpa [budSubC', hd'] using h)
      hvalC hvalSubC),
    huses',
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftD df us ho hlen hok).1) fun heq => by
      subst heq; refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
      obtain ⟨uA, uB, b1, b2, hA, hB⟩ := (isDefEqCastB_pi_inv_both hwfC.closed hPi0
        hwfC.curIdx_lt (hvalC us hlen (Or.inr hok))).1 A B hc
      exact ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hocLift hA,
        isDefEqCastB_mono_env hle hOldC hOldD hocLift hB⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftD df us ho hlen hok).2.1) fun heq => by
      subst heq; refine ⟨(fun _ _ hc => nomatch hc), fun f a hc => ?_⟩
      obtain ⟨A, B, hf, ha⟩ := (isDefEqCastB_app_inv_both hwfC.closed hApp0
        hwfC.curIdx_lt (hvalC us hlen (Or.inr hok))).1 f a hc
      exact ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hocLift hf,
        isDefEqCastB_mono_env hle hOldC hOldD hocLift ha⟩,
    fun df us hdf hlen hok =>
      hdf.elim (fun ho => (hLiftD df us ho hlen hok).2.2.1) fun heq => by
      subst heq; refine ⟨fun c ls hc => ?_, fun c ls hc => ?_⟩
      · injection hc with hceq hleq; subst hceq; subst hleq
        refine ⟨⟨uvars, ty⟩, by simp [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
          by simp [VLevel.params], ?_⟩
        rw [params_map_eval_getD_mb hlen]
        have hok1 : bud1.okConst name us ∨ bud1.okDefEq dfNew us := by
          change (if dfNew = dfNew then bud1.okConst name us ∨ bud1.okDefEq dfNew us
            else budC.okDefEq dfNew us) at hok
          simpa using hok
        simp [budC', hok1]
      · obtain ⟨ci, hc0, hl0, ho0⟩ :=
          (isDefEqCastB_const_inv_both hConst0 (hvalC us hlen (Or.inr hok))).1 c ls hc
        exact ⟨ci, hle.1 _ _ hc0, hl0, hOldC _ _ (by simp [hc0]) ho0⟩,
    fun df us hdf hlen hok =>
      hdf.elim (fun ho => (hLiftD df us ho hlen hok).2.2.2) fun heq => by
      subst heq; exact ⟨(fun _ hc => nomatch hc), fun u hc =>
        (isDefEqCastB_sort_inv_both hSort0 (hvalC us hlen (Or.inr hok))).1 u hc⟩,
    fun c uv0 val0 ty0 us hdf hok => by
      rcases hdf with hdfOld | hEq
      · have hne : c ≠ name := fun heq => by
          subst heq; have hl := (huses0.2 _ hdfOld).1; simp [VExpr.hasConst, hfresh] at hl
        have hok0 : budC.okConst c us := by simpa [budC', hne] using hok
        have hdne : (⟨uv0, .const c (VLevel.params uv0), val0, ty0⟩ : VDefEq) ≠ dfNew :=
          hDfNeOld _ hdfOld
        simpa [budC', hdne] using hDefn0 c uv0 val0 ty0 us hdfOld hok0
      · injection hEq with huv hL hV hT
        have hceq : c = name := by injection hL
        subst huv; subst hceq; subst hV; subst hT
        have hok1 : bud1.okConst c us ∨ bud1.okDefEq dfNew us := by simpa [budC'] using hok
        simpa [budC', dfNew] using hok1,
    fun hch =>
      have hch0 : DefEqsConstHeaded env0 := fun df hd => hch df (Or.inl hd)
      have hLam0' := hLam0 hch0
      fun df us hdf hlen hok => hdf.elim
        (fun ho => defeqs_lam_inv_lift_old_mb hle hOldC hOldD hocLift hLam0' ho hlen
          (by simpa [budC', hDfNeOld df ho] using hok))
        fun heq => by
          subst heq; refine ⟨(fun _ _ hc => nomatch hc), fun A b hc => ?_⟩
          obtain ⟨uA, B, hBu, hA, hb⟩ := (isDefEqCastB_lam_inv_both hwfC.closed hLam0'
            hwfC.curIdx_lt (hvalC us hlen (Or.inr hok))).1 A b hc
          exact ⟨uA, B, hBu, isDefEqCastB_mono_env hle hOldC hOldD hocLift hA,
            isDefEqCastB_mono_env hle hOldC hOldD hocLift hb⟩,
    fun hch => by
      have hocF := hoc0F (fun df hd => hch df (Or.inl hd))
      funext I np ni nf nrecs curIdx; simp [oc1, hocF, DeclOneCtorField]⟩

private theorem wfStd3CastB_to_cum_full_quot {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwfC : WFStd3CastB InBound budSubC budC env0 oc0)
    (huses0 : EnvUsesOnlyDeclared env0)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hDefn0 : DefnConstImpliesDefEqB budC env0)
    (hp : QuotPrecond env0)
    (hSubD1 : ∀ df us, budSub1.okDefEq df us → bud1.okDefEq df us)
    (hbudC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud1.okDefEq df us → bud0.okDefEq df us)
    (hbudDSub : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      budSub1.okDefEq df us → budSub0.okDefEq df us)
    (hbudQ : ∀ u, bud1.okConst vNameQuot [u] ∨ bud1.okConst vNameQuotMk [u] ∨
      bud1.okConst vNameQuotInd [u] ∨ bud1.okDefEq vQuotIndDefEq [u] → InBound u)
    (hbudL : ∀ u w, bud1.okConst vNameQuotLift [u, w] ∨ bud1.okDefEq vQuotLiftDefEq [u, w] →
      InBound u ∧ InBound w) :
    let oc1 := fun I np ni nf nrecs curIdx =>
      oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx
    ∃ budSubC' budC' : VBudget,
      (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
      (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
      (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
      WFStd3CastB InBound budSubC' budC' env0.addQuot oc1 ∧
      EnvUsesOnlyDeclared env0.addQuot ∧
      DefEqsPiInvCastB InBound budC' env0.addQuot oc1 ∧
      DefEqsAppInvCastB InBound budC' env0.addQuot oc1 ∧
      DefEqsConstInvB budC' env0.addQuot ∧
      DefEqsSortInvCastB InBound budC' env0.addQuot ∧
      DefnConstImpliesDefEqB budC' env0.addQuot ∧
      (DefEqsConstHeaded env0.addQuot → DefEqsLamInvCastB InBound budC' env0.addQuot oc1) ∧
      (DefEqsConstHeaded env0.addQuot → oc1 = (fun _ _ _ _ _ _ => False)) := by
  intro oc1
  obtain ⟨_, hSubD⟩ := hwfC.sub_le
  have hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
      oc1 I np ni nf nrecs curIdx := fun h => Or.inl h
  let isQConst (c : VName) : Bool :=
    c == vNameQuot || c == vNameQuotMk || c == vNameQuotLift || c == vNameQuotInd
  let isQDefEq (df : VDefEq) : Prop := df = vQuotLiftDefEq ∨ df = vQuotIndDefEq
  let budC' : VBudget :=
    { okConst := fun c us => if isQConst c then bud1.okConst c us else budC.okConst c us
    , okDefEq := fun df us =>
        @ite _ (isQDefEq df) (Classical.propDecidable _) (bud1.okDefEq df us)
          (budC.okDefEq df us) }
  let budSubC' : VBudget :=
    { okConst := budC'.okConst
    , okDefEq := fun df us =>
        @ite _ (isQDefEq df) (Classical.propDecidable _) (budSub1.okDefEq df us)
          (budSubC.okDefEq df us) }
  have hle := Spec.VEnv.le_addQuot hp
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok
    have hnq : isQConst c = false := by
      simp only [isQConst, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨fun h => hne (h ▸ hp.2.2.1), fun h => hne (h ▸ hp.2.2.2.1)⟩,
        fun h => hne (h ▸ hp.2.2.2.2.1)⟩, fun h => hne (h ▸ hp.2.2.2.2.2)⟩
    simp [budC', hnq, hok]
  have hNotQDF : ∀ df, env0.defeqs df → ¬ isQDefEq df := fun df hdf h => by
    have hl := (huses0.2 df hdf).1
    rcases h with rfl | rfl
    · simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at hl
    · simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at hl
  have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
    fun df us hdf hok => by simp [budC', hNotQDF df hdf, hok]
  have hSubD' : ∀ df us, budSubC'.okDefEq df us → budC'.okDefEq df us := fun df us h => by
    by_cases hq : isQDefEq df
    · simp only [budSubC', budC', hq, ↓reduceIte] at h ⊢; exact hSubD1 df us h
    · simp only [budSubC', budC', hq, ↓reduceIte] at h ⊢; exact hSubD df us h
  have hQ1 : isQConst vNameQuot = true := by simp [isQConst]
  have hQ2 : isQConst vNameQuotMk = true := by simp [isQConst]
  have hQ3 : isQConst vNameQuotLift = true := by simp [isQConst]
  have hQ4 : isQConst vNameQuotInd = true := by simp [isQConst]
  have hLiftQ : ∀ df us, env0.defeqs df → us.length = df.uvars → budC'.okDefEq df us → _ :=
    fun df us hdf hlen hok => defeqs_inv_lift_old_mb hle hOldC hOldD hocLift hPi0 hApp0 hConst0
      hSort0 hdf hlen (by simpa [budC', hNotQDF df hdf] using hok)
  have hNotCH : ¬ DefEqsConstHeaded env0.addQuot := fun hch => by
    obtain ⟨_, _, hL⟩ := hch vQuotLiftDefEq (Or.inr (List.mem_cons_self))
    cases hL
  refine ⟨budSubC', budC',
    fun c us h => by
      by_cases hq : isQConst c = true
      · simp [budC', hq, h]
      · simp only [isQConst, Bool.or_eq_true, beq_iff_eq, not_or] at hq
        have hnf : isQConst c = false := by simp [isQConst, hq.1.1.1, hq.1.1.2, hq.1.2, hq.2]
        simp [budC', hnf, hC0 c us (hbudC c us hq.1.1.1 hq.1.1.2 hq.1.2 hq.2 h)],
    fun df us h => by
      by_cases hq : isQDefEq df
      · simp [budC', hq, h]
      · simp only [isQDefEq, not_or] at hq
        simp [budC', show ¬ isQDefEq df from fun hx => hx.elim hq.1 hq.2,
          hD0 df us (hbudD df us hq.1 hq.2 h)],
    fun df us h => by
      by_cases hq : isQDefEq df
      · simp [budSubC', hq, h]
      · simp only [isQDefEq, not_or] at hq
        simp [budSubC', show ¬ isQDefEq df from fun hx => hx.elim hq.1 hq.2,
          hDsub0 df us (hbudDSub df us hq.1 hq.2 h)],
    .decl hwfC (.quot hp rfl hSubD'
      (fun c us h1 h2 h3 h4 h => by
        have hnf : isQConst c = false := by simp [isQConst, h1, h2, h3, h4]
        simpa [budC', hnf] using h)
      (fun df us h1 h2 h => by
        have hnq : ¬ isQDefEq df := fun hx => hx.elim h1 h2; simpa [budC', hnq] using h)
      (fun df us h1 h2 h => by
        have hnq : ¬ isQDefEq df := fun hx => hx.elim h1 h2; simpa [budSubC', hnq] using h)
      (fun u h => hbudQ u (by
        rcases h with h | h | h | h
        · exact Or.inl (by simpa [budC', hQ1] using h)
        · exact Or.inr (Or.inl (by simpa [budC', hQ2] using h))
        · exact Or.inr (Or.inr (Or.inl (by simpa [budC', hQ4] using h)))
        · exact Or.inr (Or.inr (Or.inr (by
            have hq : isQDefEq vQuotIndDefEq := Or.inr rfl; simpa [budC', hq] using h)))))
      (fun u w h => hbudL u w (by
        rcases h with h | h
        · exact Or.inl (by simpa [budC', hQ3] using h)
        · exact Or.inr (by
            have hq : isQDefEq vQuotLiftDefEq := Or.inl rfl; simpa [budC', hq] using h)))),
    envUsesOnlyDeclared_addQuot hp huses0,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).1) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.1) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.2.1) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.2.2) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    fun c uv0 val0 ty0 us hdf hok => by
      rcases hdf with hdfOld | hmem
      · have hnq : isQConst c = false := by
          have hl := (huses0.2 _ hdfOld).1
          have hne : env0.constants c ≠ none := fun h0 => by simp [VExpr.hasConst, h0] at hl
          simp only [isQConst, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨⟨fun h => hne (h ▸ hp.2.2.1), fun h => hne (h ▸ hp.2.2.2.1)⟩,
            fun h => hne (h ▸ hp.2.2.2.2.1)⟩, fun h => hne (h ▸ hp.2.2.2.2.2)⟩
        have hok0 : budC.okConst c us := by simpa [budC', hnq] using hok
        exact hOldD _ us hdfOld (hDefn0 c uv0 val0 ty0 us hdfOld hok0)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h1 <;> (injection h1 with _ hL; cases hL),
    fun hch => False.elim (hNotCH hch),
    fun hch => False.elim (hNotCH hch)⟩

private theorem wfStd3CastB_to_cum_full_induct {InBound : Nat → Prop}
    {budSub0 bud0 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf0 : WFStd3CastB InBound budSub0 bud0 env0 oc0)
    (hwfC : WFStd3CastB InBound budSubC budC env0 oc0)
    (huses0 : EnvUsesOnlyDeclared env0)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hDefn0 : DefnConstImpliesDefEqB budC env0)
    (hLam0 : DefEqsConstHeaded env0 → DefEqsLamInvCastB InBound budC env0 oc0)
    (hoc0F : DefEqsConstHeaded env0 → oc0 = (fun _ _ _ _ _ _ => False))
    (hwfb : InductWFB InBound budSub0 env0 decl okInd)
    (hstd : RespectsStdHooks (.induct decl)) :
    let budSub1 := addInductBudget (InBound := InBound) budSub0 decl okInd
    let bud1 := addInductBudget (InBound := InBound) bud0 decl okInd
    let env1 := decl.addInduct env0
    let oc1 := fun I np ni nf nrecs curIdx =>
      oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx
    ∃ budSubC' budC' : VBudget,
      (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
      (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
      (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
      WFStd3CastB InBound budSubC' budC' env1 oc1 ∧
      EnvUsesOnlyDeclared env1 ∧
      DefEqsPiInvCastB InBound budC' env1 oc1 ∧
      DefEqsAppInvCastB InBound budC' env1 oc1 ∧
      DefEqsConstInvB budC' env1 ∧
      DefEqsSortInvCastB InBound budC' env1 ∧
      DefnConstImpliesDefEqB budC' env1 ∧
      (DefEqsConstHeaded env1 → DefEqsLamInvCastB InBound budC' env1 oc1) ∧
      (DefEqsConstHeaded env1 → oc1 = (fun _ _ _ _ _ _ => False)) := by
  intro budSub1 bud1 env1 oc1
  obtain ⟨hSubC, _⟩ := hwfC.sub_le
  have hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
      oc1 I np ni nf nrecs curIdx := fun h => Or.inl h
  let budSubC' := addInductBudget (InBound := InBound) budSubC decl okInd
  let budC' := addInductBudget (InBound := InBound) budC decl okInd
  have hCsub0 : ∀ c us, budSub0.okConst c us → budSubC.okConst c us := fun c us h => by
    rw [hSubC]; exact hC0 c us (hwf0.sub_le.1 ▸ h)
  have hwfbC := inductWFB_mono_budget_mb hCsub0 hDsub0 hwfb
  have hle := VInductDecl.le_addInduct hwfb.wf
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok
    have hnotMem : c ∉ decl.allDeclaredNames := fun hmem => hne (hwfb.wf.names_fresh c hmem)
    have h1 : ¬ (c ∈ decl.indNames ∨
        ∃ a, a ∈ decl.types ∧ ∃ b, b ∈ a.ctors ∧ b.name = c) := fun hm =>
      hnotMem (by
        simp only [VInductDecl.allDeclaredNames, VInductDecl.indNames, List.mem_append,
          List.mem_map, List.mem_flatMap] at hm ⊢
        rcases hm with hm | hm
        · exact Or.inl (Or.inl hm)
        · exact Or.inl (Or.inr hm))
    have h2 : ¬ (∃ a, a ∈ decl.types ∧ a.name.mkRec = c) := fun hm =>
      hnotMem (by simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
                  exact Or.inr hm)
    simp [budC', addInductBudget, h1, h2, hok]
  have hNotNewDF : ∀ df, env0.defeqs df →
      ¬ (df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df) ∧
      ¬ (decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
         decl.unitEqDefEq? = some df) := by
    intro df hdf
    have hnf := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).2 df hdf
    simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hnf
    exact ⟨fun h => hnf (Or.inl (Or.inl (Or.inl h))), fun h => by
      rcases h with h | h | h
      · exact hnf (Or.inl (Or.inl (Or.inr h)))
      · exact hnf (Or.inl (Or.inr h))
      · exact hnf (Or.inr h)⟩
  have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
    fun df us hdf hok => by
      obtain ⟨h1, h2⟩ := hNotNewDF df hdf; simp [budC', addInductBudget, h1, h2, hok]
  have hLam := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).1
  have hLiftI := fun (df : VDefEq) (us : List Nat) (hdf : env0.defeqs df)
      (hlen : us.length = df.uvars) (hok : budC'.okDefEq df us) => by
    obtain ⟨hn1, hn2⟩ := hNotNewDF df hdf
    exact defeqs_inv_lift_old_mb hle hOldC hOldD hocLift hPi0 hApp0 hConst0 hSort0
      hdf hlen (by simpa [budC', addInductBudget, hn1, hn2] using hok)
  refine ⟨budSubC', budC',
    fun c us h => by
      dsimp only [budC', bud1, addInductBudget] at h ⊢
      split at h
      · next h1 => simp only [h1]; exact h
      · next h1 =>
        simp only [h1]; split at h
        · next h2 => simp only [h2]; exact h
        · next h2 => simp only [h2]; exact hC0 c us h,
    fun df us h => by
      simp only [budC', bud1, addInductBudget] at h ⊢
      by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
      · simpa [h1] using h
      · by_cases h2 : decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
            decl.unitEqDefEq? = some df
        · simpa [h1, h2] using h
        · simpa [h1, h2] using hD0 df us (by simpa [h1, h2] using h),
    fun df us h => by
      simp only [budSubC', budSub1, addInductBudget] at h ⊢
      by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
      · simpa [h1] using h
      · by_cases h2 : decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
            decl.unitEqDefEq? = some df
        · simpa [h1, h2] using h
        · simpa [h1, h2] using hDsub0 df us (by simpa [h1, h2] using h),
    .decl hwfC (.induct hwfbC hstd), envUsesOnlyDeclared_addInduct huses0 hwfb.wf,
    fun df us hdf hlen hok => hdf.elim
      (fun ho => (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).1)
      fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
        ⟨(fun _ _ h => by rw [hL] at h; cases h), (fun _ _ h => by rw [hR] at h; cases h)⟩,
    fun df us hdf hlen hok => hdf.elim
      (fun ho => (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).2.1)
      fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
        ⟨(fun _ _ h => by rw [hL] at h; cases h), (fun _ _ h => by rw [hR] at h; cases h)⟩,
    fun df us hdf hlen hok => hdf.elim
      (fun ho => (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).2.2.1)
      fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
        ⟨(fun _ _ h => by rw [hL] at h; cases h), (fun _ _ h => by rw [hR] at h; cases h)⟩,
    fun df us hdf hlen hok => hdf.elim
      (fun ho => (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).2.2.2)
      fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
        ⟨(fun _ h => by rw [hL] at h; cases h), (fun _ h => by rw [hR] at h; cases h)⟩,
    (fun c uv0 val0 ty0 us hdf hok => by
      rcases hdf with hdfOld | hmem
      · rw [addInduct_prefix_defeqs] at hdfOld
        have hne : env0.constants c ≠ none := fun h0 => by
          have hl := (huses0.2 _ hdfOld).1; simp [VExpr.hasConst, h0] at hl
        have hnotMem : c ∉ decl.allDeclaredNames := fun hm => hne (hwfb.wf.names_fresh c hm)
        have h1 : ¬ (c ∈ decl.indNames ∨
            ∃ a, a ∈ decl.types ∧ ∃ b, b ∈ a.ctors ∧ b.name = c) := fun hm =>
          hnotMem (by
            simp only [VInductDecl.allDeclaredNames, VInductDecl.indNames, List.mem_append,
              List.mem_map, List.mem_flatMap] at hm ⊢
            rcases hm with hm | hm
            · exact Or.inl (Or.inl hm)
            · exact Or.inl (Or.inr hm))
        have h2 : ¬ (∃ a, a ∈ decl.types ∧ a.name.mkRec = c) := fun hm =>
          hnotMem (by simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
                      exact Or.inr hm)
        have hok0 : budC.okConst c us := by simpa [budC', addInductBudget, h1, h2] using hok
        exact hOldD _ us hdfOld (hDefn0 c uv0 val0 ty0 us hdfOld hok0)
      · obtain ⟨⟨_, _, hL⟩, _⟩ := hLam _ hmem; cases hL),
    (fun hch =>
      have hch0 : DefEqsConstHeaded env0 := fun df hd =>
        hch df (Or.inl (by rw [addInduct_prefix_defeqs]; exact hd))
      have hLam0' := hLam0 hch0
      fun df us hdf hlen hok => hdf.elim
        (fun ho => by
          have ho0 : env0.defeqs df := by rw [addInduct_prefix_defeqs] at ho; exact ho
          obtain ⟨hn1, hn2⟩ := hNotNewDF df ho0
          exact defeqs_lam_inv_lift_old_mb hle hOldC hOldD hocLift hLam0' ho0 hlen
            (by simpa [budC', addInductBudget, hn1, hn2] using hok))
        (fun hm => by
          obtain ⟨⟨_, _, hL⟩, _⟩ := hLam df hm
          obtain ⟨_, _, hC⟩ := hch df (Or.inr hm); rw [hL] at hC; cases hC)),
    fun hch => by
      have hch0 : DefEqsConstHeaded env0 := fun df hd =>
        hch df (Or.inl (by rw [addInduct_prefix_defeqs]; exact hd))
      have hocF := hoc0F hch0
      funext I np ni nf nrecs curIdx
      simp only [oc1, hocF, false_or, eq_iff_iff, iff_false]
      rintro ⟨it, c, hts, hct, _⟩
      have hall : decl.allCtors = [(0, c)] := by
        simp [VInductDecl.allCtors, VInductDecl.allCtors.go, hts, hct]
      have hiota : decl.iotaDefEqs = [decl.mkIotaDefEq 0 0 it c] := by
        simp [VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go, hall, hts]
      have hmem : decl.mkIotaDefEq 0 0 it c ∈ decl.allDefEqs := by
        simp [VInductDecl.allDefEqs, hiota]
      obtain ⟨⟨_, _, hL⟩, _⟩ := hLam _ hmem
      obtain ⟨_, _, hC⟩ := hch _ (Or.inr hmem); rw [hL] at hC; cases hC⟩

/-- **Enhanced Cumulative-Budget Lifting Theorem with `DefEqsLamInvCastB` & `oc = False` on
`DefEqsConstHeaded` (`wfStd3CastB_to_cum_full_lam`)**:
lifts ANY `WFStd3CastB InBound budSub bud env oc` to sound cumulative super-budgets
`(budSubC, budC)` preserving `WFStd3CastB`, `EnvUsesOnlyDeclared`, `DefEqsPiInvCastB`,
`DefEqsAppInvCastB`, `DefEqsConstInvB`, `DefEqsSortInvCastB`, and `DefnConstImpliesDefEqB`, AND
automatically discharging BOTH `DefEqsLamInvCastB InBound budC env oc` and
`oc = (fun _ _ _ _ _ _ => False)` whenever `DefEqsConstHeaded env` holds! -/
theorem wfStd3CastB_to_cum_full_lam {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      EnvUsesOnlyDeclared env ∧
      DefEqsPiInvCastB InBound budC env oc ∧
      DefEqsAppInvCastB InBound budC env oc ∧
      DefEqsConstInvB budC env ∧
      DefEqsSortInvCastB InBound budC env ∧
      DefnConstImpliesDefEqB budC env ∧
      (DefEqsConstHeaded env → DefEqsLamInvCastB InBound budC env oc) ∧
      (DefEqsConstHeaded env → oc = (fun _ _ _ _ _ _ => False)) := by
  induction hwf with
  | @empty budSub0 bud0 hC hD =>
    exact ⟨budSub0, bud0, fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, .empty hC hD,
      envUsesOnlyDeclared_empty, fun _ _ h => False.elim h, fun _ _ h => False.elim h,
      fun _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h,
      fun _ _ _ h => False.elim h, fun _ => rfl⟩
  | @decl budSub0 bud0 budSub1 bud1 env0 env1 d oc0 hwf0 hadd ih =>
    obtain ⟨budSubC, budC, hC0, hD0, hDsub0, hwfC, huses0, hPi0, hApp0, hConst0, hSort0, hDefn0,
      hLam0, hoc0F⟩ := ih
    obtain ⟨_, hSubD⟩ := hwfC.sub_le
    have hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
        oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx :=
      fun h => Or.inl h
    cases hadd with
    | axPropext hfresh hEq hIff _ _ hbudC hbudD hbudDSub =>
      have htyU : vPropextType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vPropextType, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameIff with
        | none => exact False.elim (hIff h1)
        | some _ => cases h2 : env0.constants vNameEq with
          | none => exact False.elim (hEq h2) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1⟩ :=
        wfStd3CastB_to_cum_full_addConst (ci := ⟨0, vPropextType⟩) huses0 hfresh hC0 hD0 hDsub0
          hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hDefn0 hLam0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axPropext hfresh hEq hIff rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1, fun hch => by
          have hocF := hoc0F hch
          funext I np ni nf nrecs curIdx; simp [hocF, DeclOneCtorField]⟩
    | axQuotSound hfresh hEq hQ hQMk _ _ hbudC hbudD hbudDSub hInB =>
      have htyU : vQuotSoundType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
          List.foldl_nil, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameEq with
        | none => exact False.elim (hEq h1)
        | some _ => cases h2 : env0.constants vNameQuot with
          | none => exact False.elim (hQ h2)
          | some _ => cases h3 : env0.constants vNameQuotMk with
            | none => exact False.elim (hQMk h3) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1⟩ :=
        wfStd3CastB_to_cum_full_addConst (ci := ⟨1, vQuotSoundType⟩) huses0 hfresh hC0 hD0 hDsub0
          hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hDefn0 hLam0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axQuotSound hfresh hEq hQ hQMk rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1, fun hch => by
          have hocF := hoc0F hch
          funext I np ni nf nrecs curIdx; simp [hocF, DeclOneCtorField]⟩
    | axClassicalChoice hfresh hNE _ _ hbudC hbudD hbudDSub hInB =>
      have htyU : vClassicalChoiceType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameNonempty with
        | none => exact False.elim (hNE h1) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1⟩ :=
        wfStd3CastB_to_cum_full_addConst (ci := ⟨1, vClassicalChoiceType⟩) huses0 hfresh hC0 hD0
          hDsub0 hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hDefn0 hLam0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axClassicalChoice hfresh hNE rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1, fun hch => by
          have hocF := hoc0F hch
          funext I np ni nf nrecs curIdx; simp [hocF, DeclOneCtorField]⟩
    | thm hfresh hstd htwf hvwf htyU hvalU _hSubC1 _hSubD1 hbudC hbudD hbudDSub hvalTy =>
      rename_i name uvars ty val
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1⟩ :=
        wfStd3CastB_to_cum_full_addConst (ci := ⟨uvars, ty⟩) huses0 hfresh hC0 hD0 hDsub0
          hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hDefn0 hLam0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.thm hfresh hstd htwf hvwf htyU hvalU rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun us hlen h =>
            isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hC0 c vs ho)
              (fun df vs _ ho => hD0 df vs ho) (fun x => x) (hvalTy us hlen (by simpa using h)))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hDefn1, hLam1, fun hch => by
          have hocF := hoc0F hch
          funext I np ni nf nrecs curIdx; simp [hocF, DeclOneCtorField]⟩
    | defn hfresh hstd htwf hvwf htyU hvalU _ hSubD1 hbudC hbudD hbudDSub hvalTy hvalTySub =>
      exact wfStd3CastB_to_cum_full_defn hwf0 hwfC huses0 hC0 hD0 hDsub0 hPi0 hApp0 hConst0 hSort0
        hDefn0 hLam0 hoc0F hfresh hstd htwf hvwf htyU hvalU hSubD1 hbudC hbudD hbudDSub hvalTy
        hvalTySub
    | quot hp _ hSubD1 hbudC hbudD hbudDSub hbudQ hbudL =>
      exact wfStd3CastB_to_cum_full_quot hwfC huses0 hC0 hD0 hDsub0 hPi0 hApp0 hConst0 hSort0
        hDefn0 hp hSubD1 hbudC hbudD hbudDSub hbudQ hbudL
    | induct hwfb hstd =>
      exact wfStd3CastB_to_cum_full_induct hwf0 hwfC huses0 hC0 hD0 hDsub0 hPi0 hApp0 hConst0
        hSort0 hDefn0 hLam0 hoc0F hwfb hstd

/-- **Enhanced Cumulative-Budget Lifting Theorem (`wfStd3CastB_to_cum_full`)**:
lifts ANY `WFStd3CastB InBound budSub bud env oc` to sound cumulative super-budgets
`(budSubC, budC)` preserving `WFStd3CastB` AND simultaneously satisfying `EnvUsesOnlyDeclared`,
`DefEqsPiInvCastB`, `DefEqsAppInvCastB`, `DefEqsConstInvB`, `DefEqsSortInvCastB`, AND
`DefnConstImpliesDefEqB` (`budC.okConst nm us → budC.okDefEq df_defn us`)! -/
theorem wfStd3CastB_to_cum_full {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      EnvUsesOnlyDeclared env ∧
      DefEqsPiInvCastB InBound budC env oc ∧
      DefEqsAppInvCastB InBound budC env oc ∧
      DefEqsConstInvB budC env ∧
      DefEqsSortInvCastB InBound budC env ∧
      DefnConstImpliesDefEqB budC env := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, hu, hPi, hApp, hConst, hSort, hDefn, _, _⟩ :=
    wfStd3CastB_to_cum_full_lam hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC, hu, hPi, hApp, hConst, hSort, hDefn⟩

/-! ## 2. `NoMultiFieldStruct`, `Std3DeclPolicy` Chains, & Pure Translation Lemmas -/

/-- Environment predicate asserting that every 1-constructor inductive in `lkenv` has `0` fields
(strictly generalizing `noStruct`: satisfied by `{}`, `Eq`, `Quot`, `Nat`, `Bool`, `PUnit`,
`False`, `True`, `def id`, `thm id_rfl`!). -/
@[expose] def NoMultiFieldStruct (lkenv : LkEnv) : Prop :=
  ∀ sn iv c cv,
    lkenv.find? sn = some (.inductInfo iv) →
    iv.ctors = [c] →
    lkenv.find? c = some (.ctorInfo cv) →
    cv.numFields = 0

theorem trProj_false_of_noMultiFieldStruct {env lkenv U Γ sn idx e' eTy projE projTy}
    (hnm : NoMultiFieldStruct lkenv)
    (h : TrProj env lkenv U Γ sn idx e' eTy projE projTy) : False := by
  obtain ⟨iv, c, cv, _, _, _, _, _, _, hfi, hct, hfc, _, _, hlt, _⟩ := h
  have hz := hnm sn iv c cv hfi hct hfc
  omega

theorem trProjCastB_false_of_noMultiFieldStruct {InBound bud env oc lkenv U v Γ sn idx e' eTy
    projE projTy} (hnm : NoMultiFieldStruct lkenv)
    (h : TrProjCastB InBound bud env oc lkenv U v Γ sn idx e' eTy projE projTy) : False := by
  obtain ⟨iv, c, cv, _, _, _, _, _, _, hfi, hct, hfc, _, _, hlt, _⟩ := h
  have hz := hnm sn iv c cv hfi hct hfc
  omega

theorem trExprS_noProj_of_noMultiFieldStruct {env lkenv lps Δ e e'}
    (hnm : NoMultiFieldStruct lkenv) (htr : TrExprS env lkenv lps Δ e e') : lkExprNoProj e := by
  induction htr with
  | bvar _ | fvar _ | sort _ | const _ | lit => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih => exact ih
  | proj _ _ hpr => exact False.elim (trProj_false_of_noMultiFieldStruct hnm hpr)

theorem trExprCastB_noProj_of_noMultiFieldStruct {InBound bud env oc lkenv lps v Δ e e'}
    (hnm : NoMultiFieldStruct lkenv)
    (htr : TrExprCastB InBound bud env oc lkenv lps v Δ e e') : lkExprNoProj e := by
  induction htr with
  | bvar _ | fvar _ | sort _ | const _ | lit => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih => exact ih
  | proj _ _ hpr => exact False.elim (trProjCastB_false_of_noMultiFieldStruct hnm hpr)

/-- Inductive `Std3DeclPolicy`-governed declaration chain under `DeclAddOutcomeCastB` starting from
empty `({}, Spec.VEnv.empty)`. -/
inductive DeclChainCastB :
    VBudget → VBudget → Spec.VEnv → (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop
  where
  | empty {budSub bud : VBudget} :
      budSub.okConst = bud.okConst →
      (∀ df us, budSub.okDefEq df us → bud.okDefEq df us) →
      DeclChainCastB budSub bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {}
  | step {budSub bud budSub' bud' : VBudget} {env env' : Spec.VEnv}
      {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
      {decl : LkDecl} :
      DeclChainCastB budSub bud env oc lkenv →
      Std3DeclPolicy env lkenv decl →
      DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc' →
      (match decl with
       | .inductDecl _ _ tys _ => AddInductDomainClosed lkenv lkenv' tys
       | .quotDecl =>
           lkenv.quotInit = true ∨
           ∀ nm dv, lkenv'.findDefn? nm = some dv → lkenv.findDefn? nm = some dv
       | _ => True) →
      DeclChainCastB budSub' bud' env' oc' lkenv'

private theorem safe_defns_addConst {lkenv lkenv' : LkEnv} {ci : LkConstInfo}
    (hsafe : ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef)
    (hadd : lkenv.addConst ci = some lkenv')
    (hci : ∀ dv, ci = .defnInfo dv → dv.safety = .safeDef) :
    ∀ nm dv, lkenv'.findDefn? nm = some dv → dv.safety = .safeDef := by
  intro nm dv hfd
  unfold LkEnv.addConst at hadd
  cases hc : lkenv.contains ci.name with
  | true => rw [hc] at hadd; cases hadd
  | false =>
    rw [hc] at hadd; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    subst hadd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases hEq : ci.name = nm
    · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
      cases ci with
      | defnInfo dv0 => simp only [Option.some.injEq] at hfd; subst hfd; exact hci dv0 rfl
      | _ => simp at hfd
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
      exact hsafe nm dv hfd

/-- **Unconditional `safe_defns` Discharge from `Std3DeclPolicy` Declaration Chains**:
every `defnInfo` in any `DeclChainCastB` environment satisfies `dv.safety = .safeDef`! -/
theorem declChainCastB_safe_defns {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (h : DeclChainCastB budSub bud env oc lkenv) :
    ∀ nm dv, lkenv.findDefn? nm = some dv → dv.safety = .safeDef := by
  induction h with
  | empty _ _ => intro nm dv hf; simp [LkEnv.findDefn?, LkEnv.find?] at hf
  | @step _ _ _ _ _ _ _ _ lkenv0 lkenv1 decl _ hpol hout hdom ih =>
    obtain ⟨_, _, _, _, hcase⟩ := hout
    cases decl with
    | axDecl av =>
      exact safe_defns_addConst ih hcase.2.2.1 (fun _ hc => by cases hc)
    | defnDecl dv =>
      exact safe_defns_addConst ih hcase.2.2.1 (fun dv0 hc => by
        injection hc with hEq; subst hEq; exact hpol.1)
    | thmDecl tv =>
      exact safe_defns_addConst ih hcase.2.1 (fun _ hc => by cases hc)
    | opaqueDecl ov =>
      exact safe_defns_addConst ih hcase.2.2.1 (fun _ hc => by cases hc)
    | mutualDefnDecl _ => exact False.elim hcase
    | quotDecl =>
      rcases hcase with ⟨_, rfl, _⟩ | ⟨hqi0, _, _⟩
      · exact ih
      · rcases hdom with hqT | hpres
        · rw [hqi0] at hqT; cases hqT
        · exact fun nm dv hfd => ih nm dv (hpres nm dv hfd)
    | inductDecl _ _ _ _ =>
      intro nm dv hfd; unfold LkEnv.findDefn? at hfd
      cases hf : lkenv1.find? nm with
      | none => simp [hf] at hfd
      | some ci =>
        rw [hf] at hfd
        cases ci with
        | defnInfo dv0 =>
          simp only [Option.some.injEq] at hfd; subst dv0
          rcases hdom nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
          · exact ih nm dv (by unfold LkEnv.findDefn?; simp [hold])
          · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
        | _ => simp at hfd

/-- **Zero-`CtxWF` Arbitrary-Depth Context Conversion on 13-Rule `VEnv.IsDefEq`**:
transports 13-rule `env.IsDefEq U (pre ++ A1 :: Γ) e1 e2 T` across `env.IsDefEq U Γ A1 A2 (.sort u)`
with ZERO `CtxWF` assumption! -/
theorem isDefEq_ctxConv_prefix_noWf {env : Spec.VEnv} (hcl : env.Closed) {U : Nat}
    {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hAA : env.IsDefEq U Γ A1 A2 (.sort u)) :
    ∀ {pre : List VExpr} {e1 e2 T : VExpr},
      env.IsDefEq U (pre ++ A1 :: Γ) e1 e2 T →
      env.IsDefEq U (pre ++ A2 :: Γ) e1 e2 T := by
  have haux : ∀ {Γ0 e1 e2 T}, env.IsDefEq U Γ0 e1 e2 T →
      ∀ pre, Γ0 = pre ++ A1 :: Γ → env.IsDefEq U (pre ++ A2 :: Γ) e1 e2 T := by
    intro Γ0 e1 e2 T h; induction h with
    | @bvar Γ' i A hv =>
      intro pre hEq; subst hEq
      have hget := (VLookup.iff_getElem? (pre ++ A1 :: Γ) i A).mp hv
      obtain ⟨B, hB, rfl⟩ := hget
      by_cases hlt : i < pre.length
      · rw [List.getElem?_append_left hlt] at hB
        exact .bvar ((VLookup.iff_getElem? _ i _).mpr
          ⟨B, by rw [List.getElem?_append_left hlt]; exact hB, rfl⟩)
      · by_cases heq : i = pre.length
        · subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at hB
          injection hB with hB1; subst hB1
          have hbv : env.HasType U (pre ++ A2 :: Γ) (.bvar pre.length)
              (A2.liftN (pre.length + 1) 0) :=
            .bvar ((VLookup.iff_getElem? _ pre.length _).mpr
              ⟨A2, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl⟩)
          have hlift := hAA.weakenN (Δ := pre ++ [A2]) hcl
          simp only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append, VExpr.liftN] at hlift
          exact .defeq (.symm hlift) hbv
        · have hgt : pre.length < i := by omega
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hB
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - pre.length ≠ 0 by omega)
          rw [hj, List.getElem?_cons_succ] at hB
          exact .bvar ((VLookup.iff_getElem? _ i _).mpr
            ⟨B, by rw [List.getElem?_append_right (Nat.le_of_lt hgt), hj,
              List.getElem?_cons_succ]; exact hB, rfl⟩)
    | symm _ ih => intro pre hEq; exact .symm (ih pre hEq)
    | trans _ _ ih1 ih2 => intro pre hEq; exact .trans (ih1 pre hEq) (ih2 pre hEq)
    | sortDF h1 h2 heq => intro _ _; exact .sortDF h1 h2 heq
    | constDF hc hl1 hl2 h1 h2 heq => intro _ _; exact .constDF hc hl1 hl2 h1 h2 heq
    | appDF _ _ ihf iha => intro pre hEq; exact .appDF (ihf pre hEq) (iha pre hEq)
    | lamDF _ _ ihA ihb =>
      intro pre hEq; exact .lamDF (ihA pre hEq) (ihb (_ :: pre) (by rw [hEq]; rfl))
    | forallEDF _ _ ihA ihB =>
      intro pre hEq; exact .forallEDF (ihA pre hEq) (ihB (_ :: pre) (by rw [hEq]; rfl))
    | defeq _ _ ihAB ihe => intro pre hEq; exact .defeq (ihAB pre hEq) (ihe pre hEq)
    | beta _ _ _ ihA ihb iha =>
      intro pre hEq; exact .beta (ihA pre hEq) (ihb (_ :: pre) (by rw [hEq]; rfl)) (iha pre hEq)
    | eta _ _ ihf ihA => intro pre hEq; exact .eta (ihf pre hEq) (ihA pre hEq)
    | proofIrrel _ _ _ ihp ih1 ih2 =>
      intro pre hEq; exact .proofIrrel (ihp pre hEq) (ih1 pre hEq) (ih2 pre hEq)
    | extra hdf hlen hw => intro _ _; exact .extra hdf hlen hw
  intro pre _ _ _ h; exact haux h pre rfl

/-- **100% Unconditional Head Context Conversion for 19-Rule `TrExprCastB` (ALL 11 Constructors!)**:
for ANY `env`, `lkenv`, `e` (including `.letE` and `.proj`!), `TrExprCastB` transports cleanly
across `IsDefEqCastB ... A1 A2 (.sort u)`! -/
theorem trExprCastB_ctxConv_head {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    TrExprCastB InBound bud env oc lkenv lps v (Δ.pushLam (some fid) A2) e e' ∧
    HasTypeCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' T := by
  have haux : ∀ {Δ1 : VLCtx} {x : LkExpr} {x' : VExpr},
      TrExprCastB InBound bud env oc lkenv lps v Δ1 x x' →
      ∀ (pre : List (Option LkName × VLocalDecl)),
        Δ1 = ⟨pre ++ (some fid, .vlam A1) :: Δ.entries⟩ →
        TrExprCastB InBound bud env oc lkenv lps v
          ⟨pre ++ (some fid, .vlam A2) :: Δ.entries⟩ x x' := by
    intro Δ1 x x' hx; induction hx with
    | @bvar _ i _ hlu =>
      intro pre hEq; subst hEq; apply TrExprCastB.bvar
      by_cases hlt : i < pre.length
      · rw [VLCtx.lookupBVar, vLCtxLookupBVar_prefix_lt pre _ _ hlt] at hlu; exact hlu
      · rw [VLCtx.lookupBVar, show i = pre.length + (i - pre.length) by omega,
          vLCtxLookupBVar_skip_prefix] at hlu ⊢
        cases h0 : i - pre.length with
        | zero => rw [h0] at hlu; exact hlu
        | succ j => rw [h0] at hlu; exact hlu
    | @fvar _ id _ hlu =>
      intro pre hEq; subst hEq; apply TrExprCastB.fvar
      have hfv : ∀ ps : List (Option LkName × VLocalDecl),
          vLCtxLookupFVar (ps ++ (some fid, .vlam A1) :: Δ.entries) id =
            vLCtxLookupFVar (ps ++ (some fid, .vlam A2) :: Δ.entries) id := fun ps => by
        induction ps with
        | nil => simp [vLCtxLookupFVar]
        | cons entry _ ih =>
          rcases entry with ⟨fv?, d⟩
          cases fv? <;> cases d <;> simp [vLCtxLookupFVar, ih]
      rw [VLCtx.lookupFVar, ← hfv pre]; exact hlu
    | sort hu => intro _ _; exact .sort hu
    | const hus => intro _ _; exact .const hus
    | app _ _ ihf iha => intro pre hEq; exact .app (ihf pre hEq) (iha pre hEq)
    | lam _ _ iht ihb =>
      intro pre hEq; exact .lam (iht pre hEq) (ihb ((none, .vlam _) :: pre) (by rw [hEq]; rfl))
    | forallE _ _ iht ihb =>
      intro pre hEq; exact .forallE (iht pre hEq) (ihb ((none, .vlam _) :: pre) (by rw [hEq]; rfl))
    | letE _ _ hB htyT hvalT _ iht ihv ihb =>
      intro pre hEq; subst hEq
      have hcc : CtxConvCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (pre ++ (some fid, .vlam A1) :: Δ.entries))
          (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries)) := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_append]; dsimp only [vLCtxToVCtx]
        have hlift : ∀ xs : List VExpr,
            CtxConvCastB InBound bud env oc lps.length v
              (xs ++ A1 :: Δ.toVCtx) (xs ++ A2 :: Δ.toVCtx) :=
          fun xs => by
            induction xs with
            | nil => exact .consConv (CtxConvCastB.refl _) hBu hdom
            | cons _ _ ih => exact .consEq ih
        exact hlift (vLCtxToVCtx pre)
      exact .letE (iht pre rfl) (ihv pre rfl) hB
        (isDefEqCastB_ctxConv hcc htyT) (isDefEqCastB_ctxConv hcc hvalT)
        (ihb ((none, .vlet _ _) :: pre) rfl)
    | lit => intro _ _; exact .lit
    | mdata _ ih => intro pre hEq; exact .mdata (ih pre hEq)
    | proj _ heT htrP ih =>
      intro pre hEq; subst hEq
      have hcc : CtxConvCastB InBound bud env oc lps.length v
          (vLCtxToVCtx (pre ++ (some fid, .vlam A1) :: Δ.entries))
          (vLCtxToVCtx (pre ++ (some fid, .vlam A2) :: Δ.entries)) := by
        rw [vLCtxToVCtx_append, vLCtxToVCtx_append]; dsimp only [vLCtxToVCtx]
        have hlift : ∀ xs : List VExpr,
            CtxConvCastB InBound bud env oc lps.length v
              (xs ++ A1 :: Δ.toVCtx) (xs ++ A2 :: Δ.toVCtx) :=
          fun xs => by
            induction xs with
            | nil => exact .consConv (CtxConvCastB.refl _) hBu hdom
            | cons _ _ ih => exact .consEq ih
        exact hlift (vLCtxToVCtx pre)
      exact .proj (ih pre rfl) (isDefEqCastB_ctxConv hcc heT) (trProjCastB_ctxConv hcc htrP)
  exact ⟨haux htr [] (by cases Δ; rfl),
    isDefEqCastB_ctxConv (.consConv (CtxConvCastB.refl _) hBu hdom) hT⟩

/-- **Unconditional `.letE`/`.proj`-Free Head Context Conversion for `TrExprS` on ANY `env`**
(generalizing `SF-D5a`'s `trExprS_ctxConv_head_empty_noLet` from `VEnv.empty` to any `env`!). -/
theorem trExprS_ctxConv_head_noLetProj {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hnp : lkExprNoLetProj e) (hBu : InBound (u.eval v))
    (hdom : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A1 :: Δ.toVCtx) e' T) :
    TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e' ∧
    HasTypeCastB InBound bud env oc lps.length v (A2 :: Δ.toVCtx) e' T := by
  have h1 := (trExprCastB_iff_trExprS_of_noLetProj (InBound := InBound) (bud := bud) (oc := oc)
    (v := v) hnp).mpr htr
  obtain ⟨h2, hT2⟩ := trExprCastB_ctxConv_head hBu hdom h1 hT
  exact ⟨(trExprCastB_iff_trExprS_of_noLetProj hnp).mp h2, hT2⟩

/-- Lift `TrExprS` backwards across a pushed anonymous `.vlam A` for any `.letE`/`.proj`-free
locally-closed `e` (`e' = e0'.liftN 1 0`). -/
theorem trExprS_drop_pushLam_noLetProj {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' : VExpr}
    (hnp : lkExprNoLetProj e) (hlc : lkExprLC e)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e') :
    ∃ e0', TrExprS env lkenv lps Δ e e0' ∧ e' = e0'.liftN 1 0 := by
  let mkPre (ps : List VExpr) : List (Option LkName × VLocalDecl) :=
    ps.map (fun B => (none, .vlam B))
  have hmkLen : ∀ ps : List VExpr, (mkPre ps).length = ps.length := fun ps => List.length_map ..
  have hbvPre : ∀ (ps : List VExpr) (j : Nat) (x' : VExpr),
      j < ps.length → vLCtxLookupBVar (mkPre ps ++ (none, .vlam A) :: Δ.entries) j = some x' →
      ∃ x0', vLCtxLookupBVar (mkPre ps ++ Δ.entries) j = some x0' ∧ x' = x0'.liftN 1 ps.length := by
    intro ps; induction ps with
    | nil => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | cons B rest ih =>
      intro j x' hlt hv
      cases j with
      | zero =>
        simp only [mkPre, List.map_cons, List.cons_append, vLCtxLookupBVar,
          Option.some.injEq] at hv; subst hv
        exact ⟨.bvar 0, rfl, by simp [VExpr.liftN]⟩
      | succ k =>
        simp only [mkPre, List.map_cons, List.cons_append, vLCtxLookupBVar,
          Option.map_eq_some_iff] at hv
        obtain ⟨r, hr, rfl⟩ := hv
        obtain ⟨r0, hr0, rfl⟩ := ih k r (Nat.lt_of_succ_lt_succ hlt) hr
        exact ⟨r0.liftN 1 0, by simp [mkPre, vLCtxLookupBVar, hr0],
          (VExpr.liftN_liftN_comm r0 1 1 0 rest.length (Nat.zero_le _)).symm⟩
  have hfvPre : ∀ (ps : List VExpr) (id : LkName) (x' : VExpr),
      vLCtxLookupFVar (mkPre ps ++ (none, .vlam A) :: Δ.entries) id = some x' →
      ∃ x0', vLCtxLookupFVar (mkPre ps ++ Δ.entries) id = some x0' ∧
        x' = x0'.liftN 1 ps.length := by
    intro ps; induction ps with
    | nil =>
      intro id x' hv
      simp only [mkPre, List.map_nil, List.nil_append, vLCtxLookupFVar,
        Option.map_eq_some_iff] at hv
      obtain ⟨r, hr, rfl⟩ := hv; exact ⟨r, hr, rfl⟩
    | cons B rest ih =>
      intro id x' hv
      simp only [mkPre, List.map_cons, List.cons_append, vLCtxLookupFVar,
        Option.map_eq_some_iff] at hv
      obtain ⟨r, hr, rfl⟩ := hv
      obtain ⟨r0, hr0, rfl⟩ := ih id r hr
      exact ⟨r0.liftN 1 0, by simp [mkPre, vLCtxLookupFVar, hr0],
        (VExpr.liftN_liftN_comm r0 1 1 0 rest.length (Nat.zero_le _)).symm⟩
  have htrB : ∀ {y : LkExpr} {Δ1 Δ2 : VLCtx} {y' : VExpr}, lkExprNoLetProj y →
      (∀ i, Δ1.lookupBVar i = Δ2.lookupBVar i) →
      (∀ id, Δ1.lookupFVar id = Δ2.lookupFVar id) →
      TrExprS env lkenv lps Δ1 y y' → TrExprS env lkenv lps Δ2 y y' := by
    intro y; induction y with
    | bvar i => intro _ _ _ _ hbv _ hy; cases hy with | bvar h => exact .bvar (hbv i ▸ h)
    | fvar id => intro _ _ _ _ _ hfv hy; cases hy with | fvar h => exact .fvar (hfv id ▸ h)
    | mvar _ => intro _ _ _ _ _ _ hy; cases hy
    | sort _ => intro _ _ _ _ _ _ hy; cases hy with | sort h => exact .sort h
    | const _ _ => intro _ _ _ _ _ _ hy; cases hy with | const h => exact .const h
    | lit _ => intro _ _ _ _ _ _ hy; cases hy; exact .lit
    | app _ _ i1 i2 =>
      intro _ _ _ ⟨a1, a2⟩ hbv hfv hy; cases hy with | app h1 h2 =>
        exact .app (i1 a1 hbv hfv h1) (i2 a2 hbv hfv h2)
    | lam _ _ _ _ i1 i2 =>
      intro _ _ _ ⟨a1, a2⟩ hbv hfv hy; cases hy with | lam h1 h2 =>
        exact .lam (i1 a1 hbv hfv h1) (i2 a2
          (fun i => by
            cases i with
            | zero => rfl
            | succ k =>
              simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar]
              exact congrArg (Option.map _) (hbv k))
          (fun id => by
            simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]
            exact congrArg (Option.map _) (hfv id)) h2)
    | forallE _ _ _ _ i1 i2 =>
      intro _ _ _ ⟨a1, a2⟩ hbv hfv hy; cases hy with | forallE h1 h2 =>
        exact .forallE (i1 a1 hbv hfv h1) (i2 a2
          (fun i => by
            cases i with
            | zero => rfl
            | succ k =>
              simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar]
              exact congrArg (Option.map _) (hbv k))
          (fun id => by
            simp only [VLCtx.lookupFVar, VLCtx.pushLam, vLCtxLookupFVar]
            exact congrArg (Option.map _) (hfv id)) h2)
    | mdata _ _ i1 =>
      intro _ _ _ a1 hbv hfv hy; cases hy with | mdata h1 => exact .mdata (i1 a1 hbv hfv h1)
    | letE _ _ _ _ _ | proj _ _ _ => intro _ _ _ h; exact False.elim h
  have haux : ∀ (x : LkExpr) (ps : List VExpr) (x' : VExpr),
      lkExprNoLetProj x → x.structLooseBVarRange ≤ ps.length →
      TrExprS env lkenv lps ⟨mkPre ps ++ (none, .vlam A) :: Δ.entries⟩ x x' →
      ∃ x0', TrExprS env lkenv lps ⟨mkPre ps ++ Δ.entries⟩ x x0' ∧ x' = x0'.liftN 1 ps.length := by
    intro x; induction x with
    | bvar i =>
      intro ps x' _ hle h; cases h with | bvar hlu =>
      obtain ⟨x0', hx0, rfl⟩ := hbvPre ps i x' (by simp [LkExpr.structLooseBVarRange] at hle; omega)
        hlu
      exact ⟨x0', .bvar hx0, rfl⟩
    | fvar id =>
      intro ps x' _ _ h; cases h with | fvar hlu =>
      obtain ⟨x0', hx0, rfl⟩ := hfvPre ps id x' hlu
      exact ⟨x0', .fvar hx0, rfl⟩
    | mvar _ => intro _ _ _ _ h; cases h
    | sort _ => intro ps x' _ _ h; cases h with | sort hu => exact ⟨.sort _, .sort hu, rfl⟩
    | const _ _ => intro ps x' _ _ h; cases h with | const hu => exact ⟨.const _ _, .const hu, rfl⟩
    | lit l =>
      intro ps x' _ _ h; cases h
      have hnl : ∀ m : Nat, (trNatLit m).liftN 1 ps.length = trNatLit m := fun m => by
        induction m with | zero => rfl | succ _ ih => simp [trNatLit, vNatSucc, VExpr.liftN, ih]
      have hll : (trLit l).liftN 1 ps.length = trLit l := by
        cases l with
        | natVal m => exact hnl m
        | strVal bs =>
          unfold trLit trStrLit; simp only [VExpr.liftN]; congr 1
          generalize lkUtf8CodePoints bs = cps
          induction cps with | nil => rfl | cons _ _ ih => simp [VExpr.liftN, hnl, ih]
      exact ⟨trLit l, .lit, hll.symm⟩
    | app f a ihf iha =>
      intro ps x' ⟨hf, ha⟩ hle h; cases h with | app h1 h2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      obtain ⟨f0, hf0, rfl⟩ := ihf ps _ hf hle.1 h1
      obtain ⟨a0, ha0, rfl⟩ := iha ps _ ha hle.2 h2
      exact ⟨.app f0 a0, .app hf0 ha0, rfl⟩
    | lam nm ty b bi iht ihb =>
      intro ps x' ⟨ht, hb⟩ hle h; cases h with | lam h1 h2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      obtain ⟨t0, ht0, rfl⟩ := iht ps _ ht hle.1 h1
      have h2' : TrExprS env lkenv lps ⟨mkPre (t0.liftN 1 ps.length :: ps) ++
          (none, .vlam A) :: Δ.entries⟩ b _ := h2
      obtain ⟨b0, hb0, rfl⟩ := ihb (t0.liftN 1 ps.length :: ps) _ hb (by simp; omega) h2'
      have hb0' : TrExprS env lkenv lps (VLCtx.pushLam ⟨mkPre ps ++ Δ.entries⟩ none t0) b b0 :=
        htrB hb (fun i => by cases i <;> rfl)
          (fun id => by simp [VLCtx.lookupFVar, VLCtx.pushLam, mkPre, vLCtxLookupFVar]) hb0
      exact ⟨.lam t0 b0, .lam ht0 hb0', rfl⟩
    | forallE nm ty b bi iht ihb =>
      intro ps x' ⟨ht, hb⟩ hle h; cases h with | forallE h1 h2 =>
      simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      obtain ⟨t0, ht0, rfl⟩ := iht ps _ ht hle.1 h1
      have h2' : TrExprS env lkenv lps ⟨mkPre (t0.liftN 1 ps.length :: ps) ++
          (none, .vlam A) :: Δ.entries⟩ b _ := h2
      obtain ⟨b0, hb0, rfl⟩ := ihb (t0.liftN 1 ps.length :: ps) _ hb (by simp; omega) h2'
      have hb0' : TrExprS env lkenv lps (VLCtx.pushLam ⟨mkPre ps ++ Δ.entries⟩ none t0) b b0 :=
        htrB hb (fun i => by cases i <;> rfl)
          (fun id => by simp [VLCtx.lookupFVar, VLCtx.pushLam, mkPre, vLCtxLookupFVar]) hb0
      exact ⟨.forallE t0 b0, .forallE ht0 hb0', rfl⟩
    | mdata _ ch ih =>
      intro ps x' hch hle h; cases h with | mdata h1 =>
      obtain ⟨c0, hc0, rfl⟩ := ih ps _ hch hle h1; exact ⟨c0, .mdata hc0, rfl⟩
    | letE _ _ _ _ _ | proj _ _ _ => intro _ _ h; exact False.elim h
  have h1 := haux e [] e' hnp (by unfold lkExprLC at hlc; simp [hlc]) (by cases Δ; exact htr)
  simpa [mkPre] using h1

/-- **Unconditional `strengthen_lc` for Inhabited `A` (`.letE`/`.proj`-Free, ANY `WFStd3CastB`)**:
whenever `∃ a, HasTypeCastB ... Δ.toVCtx a A`, `IsDefEqCastB.subst0` discharges `strengthen_lc`
in 3 lines with ZERO Church-Rosser! -/
theorem trExprS_strengthen_lc_of_inh {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T a : VExpr}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hnp : lkExprNoLetProj e) (hlc : lkExprLC e)
    (ha : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a A)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) e e')
    (hT : HasTypeCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' T) :
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e0' T0 ∧
      IsDefEqCastB InBound bud env oc lps.length v (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T := by
  obtain ⟨e0', htr0, rfl⟩ := trExprS_drop_pushLam_noLetProj hnp hlc htr
  have hs := hT.subst0 hcl hcur ha
  rw [VExpr.inst_liftN] at hs
  exact ⟨e0', T.inst a 0, htr0, hs, hT⟩

/-- Level-equivalence soundness for `.letE`/`.proj`-free `TrExprS` directly under 19-rule
`IsDefEqCastB` (powering `delta_defn_castB` from `TcCastMeta` + `const_inv` + `lam_inv`!). -/
theorem trExprS_of_levelEquiv_noLetProj {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hConst : DefEqsConstInvB bud env)
    (hLam : DefEqsLamInvCastB InBound bud env oc)
    {lps : List LkName} {v : Nat → Nat} :
    ∀ {Δ2 Δ1 : VLCtx} {e1 e2 : LkExpr} {e2' T : VExpr},
      lkExprNoLetProj e2 →
      VLCtxDefEqCastB InBound bud env oc lps.length v Δ2 Δ1 →
      LkExprLevelEquiv lps e1 e2 →
      TrExprS env lkenv lps Δ2 e2 e2' →
      HasTypeCastB InBound bud env oc lps.length v Δ2.toVCtx e2' T →
      ∃ e1', TrExprS env lkenv lps Δ1 e1 e1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx e2' e1' T := by
  intro Δ2 Δ1 e1 e2 e2' T hnp2 hΔ hEq htr2 hT2
  have hlistRel : ∀ {us1 us2 : List LkLevel} {us2' : List VLevel},
      ListRel (LkLevelEquivIn lps) us1 us2 → lkLevelsToVLevels lps us2 = some us2' →
      ∃ us1', lkLevelsToVLevels lps us1 = some us1' ∧ VLevel.ListEquiv us2' us1' := by
    intro us1; induction us1 with
    | nil => intro us2 us2' hr h; cases hr; cases h; exact ⟨[], rfl, .nil⟩
    | cons u1 r1 ih =>
      intro us2 us2' hr h; cases hr with | @cons _ b _ bs h1 hr' =>
      simp only [lkLevelsToVLevels] at h
      cases hu2 : lkLevelToVLevel lps b with
      | none => rw [hu2] at h; cases h
      | some u2' =>
        cases hrr : lkLevelsToVLevels lps bs with
        | none => rw [hu2, hrr] at h; cases h
        | some rest2' =>
          rw [hu2, hrr] at h; cases h
          obtain ⟨rest1', hrest1, hreq⟩ := ih hr' hrr
          rcases h1 with rfl | ⟨heval, ⟨u1', hu1⟩, _⟩
          · exact ⟨u2' :: rest1', by simp [lkLevelsToVLevels, hu2, hrest1],
              .cons (VLevel.equiv_refl _) hreq⟩
          · exact ⟨u1' :: rest1', by simp [lkLevelsToVLevels, hu1, hrest1],
              .cons (lkLevelToVLevel_eval_equiv hu2 hu1 fun ρ => (heval ρ).symm) hreq⟩
  have hbv : ∀ {r1 r2 : List (Option LkName × VLocalDecl)},
      VLCtxEntriesDefEqCastB InBound bud env oc lps.length v r1 r2 →
      ∀ {i : Nat} {e1 : VExpr}, vLCtxLookupBVar r1 i = some e1 →
        ∃ e2, vLCtxLookupBVar r2 i = some e2 ∧
          (e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc lps.length v
            (vLCtxToVCtx r1) e1 e2 T0) := by
    intro r1 r2 hr; induction hr with
    | nil => intro _ _ h1; cases h1
    | @vlamEq _ ty _ _ _ ih =>
      intro i e1 h1; cases i with
      | zero =>
        simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
      | succ j =>
        simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupBVar, he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hmE.metaCast.closed hmE.curIdx_lt
            (CtxLift.zero (Δ := [ty]) rfl)⟩
    | @vlamConv _ ty1 _ _ _ _ _ _ _ ih =>
      intro i e1 h1; cases i with
      | zero =>
        simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
      | succ j =>
        simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupBVar, he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hmE.metaCast.closed hmE.curIdx_lt
            (CtxLift.zero (Δ := [ty1]) rfl)⟩
    | vletEq _ ih =>
      intro i e1 h1; cases i with
      | zero =>
        simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
      | succ j => exact ih h1
    | vletConv _ hval ih =>
      intro i e1 h1; cases i with
      | zero =>
        simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1
        exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
      | succ j => exact ih h1
  have hfv : ∀ {r1 r2 : List (Option LkName × VLocalDecl)},
      VLCtxEntriesDefEqCastB InBound bud env oc lps.length v r1 r2 →
      ∀ {id : LkName} {e1 : VExpr}, vLCtxLookupFVar r1 id = some e1 →
        ∃ e2, vLCtxLookupFVar r2 id = some e2 ∧
          (e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc lps.length v
            (vLCtxToVCtx r1) e1 e2 T0) := by
    intro r1 r2 hr; induction hr with
    | nil => intro _ _ h1; cases h1
    | @vlamEq fv? ty _ _ _ ih =>
      intro id e1 h1; cases fv? with
      | none =>
        simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupFVar, he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hmE.metaCast.closed hmE.curIdx_lt
            (CtxLift.zero (Δ := [ty]) rfl)⟩
      | some fv =>
        simp only [vLCtxLookupFVar] at h1 ⊢
        by_cases hfe : (fv == id) = true
        · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
        · rw [ite_eq_right hfe] at h1 ⊢
          obtain ⟨e1', he1', rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨e2', he2', hrel⟩ := ih he1'
          refine ⟨e2'.liftN 1 0, by simp [he2'], ?_⟩
          rcases hrel with rfl | ⟨T0, hd0⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hmE.metaCast.closed hmE.curIdx_lt
              (CtxLift.zero (Δ := [ty]) rfl)⟩
    | @vlamConv fv? ty1 _ _ _ _ _ _ _ ih =>
      intro id e1 h1; cases fv? with
      | none =>
        simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1
        obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupFVar, he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hmE.metaCast.closed hmE.curIdx_lt
            (CtxLift.zero (Δ := [ty1]) rfl)⟩
      | some fv =>
        simp only [vLCtxLookupFVar] at h1 ⊢
        by_cases hfe : (fv == id) = true
        · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
        · rw [ite_eq_right hfe] at h1 ⊢
          obtain ⟨e1', he1', rfl⟩ := Option.map_eq_some_iff.mp h1
          obtain ⟨e2', he2', hrel⟩ := ih he1'
          refine ⟨e2'.liftN 1 0, by simp [he2'], ?_⟩
          rcases hrel with rfl | ⟨T0, hd0⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hmE.metaCast.closed hmE.curIdx_lt
              (CtxLift.zero (Δ := [ty1]) rfl)⟩
    | @vletEq fv? _ _ _ _ _ _ ih =>
      intro id e1 h1; cases fv? with
      | none => exact ih h1
      | some fv =>
        simp only [vLCtxLookupFVar] at h1 ⊢
        by_cases hfe : (fv == id) = true
        · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
        · rw [ite_eq_right hfe] at h1 ⊢; exact ih h1
    | @vletConv fv? _ _ _ _ _ _ _ hval ih =>
      intro id e1 h1; cases fv? with
      | none => exact ih h1
      | some fv =>
        simp only [vLCtxLookupFVar] at h1 ⊢
        by_cases hfe : (fv == id) = true
        · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
        · rw [ite_eq_right hfe] at h1 ⊢; exact ih h1
  induction hEq generalizing Δ2 Δ1 e2' T with
  | bvar _ =>
    cases htr2 with | bvar hlu2 =>
    obtain ⟨e1', hlu1, hrel⟩ := hbv hΔ hlu2
    exact ⟨e1', .bvar hlu1, hrel.elim (fun h => h ▸ hT2) (fun ⟨_, hd⟩ => .defeq_cast hd hT2)⟩
  | fvar _ =>
    cases htr2 with | fvar hlu2 =>
    obtain ⟨e1', hlu1, hrel⟩ := hfv hΔ hlu2
    exact ⟨e1', .fvar hlu1, hrel.elim (fun h => h ▸ hT2) (fun ⟨_, hd⟩ => .defeq_cast hd hT2)⟩
  | mvar _ => cases htr2
  | sort hlu =>
    cases htr2 with | sort hu2 =>
    rcases hlu with rfl | ⟨heval, ⟨u1', hu1⟩, _⟩
    · exact ⟨_, .sort hu2, hT2⟩
    · have hB := hmE.sort_inv hT2
      exact ⟨.sort u1', .sort hu1, .defeq_cast
        (.sortDF (lkLevelToVLevel_wf hu2) (lkLevelToVLevel_wf hu1)
          (lkLevelToVLevel_eval_equiv hu2 hu1 fun ρ => (heval ρ).symm) hB) hT2⟩
  | const nm hrel =>
    cases htr2 with | const hus2 =>
    obtain ⟨us1', hus1, hleq⟩ := hlistRel hrel hus2
    obtain ⟨ci, hc, hlen2, hok2⟩ := isDefEqCastB_const_inv hConst hT2
    have hlen1 : us1'.length = ci.uvars := (VLevel.listEquiv_length hleq).symm.trans hlen2
    exact ⟨.const (lkNameToVName nm) us1', .const hus1, .defeq_cast
      (.constDF hc hlen2 hlen1 (lkLevelsToVLevels_wf hus2).2 (lkLevelsToVLevels_wf hus1).2
        hleq hok2) hT2⟩
  | app _ _ ihf iha =>
    cases htr2 with | app hf2 ha2 =>
    obtain ⟨A, B, hTf2, hTa2⟩ := hmE.metaCast.app_inv hT2
    obtain ⟨f1', htrF1, hdeqF⟩ := ihf hnp2.1 hΔ hf2 hTf2
    obtain ⟨a1', htrA1, hdeqA⟩ := iha hnp2.2 hΔ ha2 hTa2
    exact ⟨.app f1' a1', .app htrF1 htrA1, .defeq_cast (.appDF hdeqF hdeqA) hT2⟩
  | lam _ _ _ _ iht ihb =>
    cases htr2 with | lam ht2 hb2 =>
    obtain ⟨uA, B, hBuA, hAT, hBT⟩ :=
      isDefEqCastB_lam_inv hmE.metaCast.closed hLam hmE.curIdx_lt hT2
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hnp2.1 hΔ ht2 hAT
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb hnp2.2 (.vlamConv hΔ hBuA hdeqT) hb2 hBT
    exact ⟨.lam t1' b1', .lam htrT1 htrB1, .defeq_cast (.lamDF hBuA hdeqT hdeqB) hT2⟩
  | forallE _ _ _ _ iht ihb =>
    cases htr2 with | forallE ht2 hb2 =>
    obtain ⟨uA, hBuA, hAT⟩ := hmE.metaCast.pi_inv hT2
    obtain ⟨uB, hBuB, hBT⟩ := hmE.metaCast.pi_inv_cod hT2
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hnp2.1 hΔ ht2 hAT
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb hnp2.2 (.vlamConv hΔ hBuA hdeqT) hb2 hBT
    exact ⟨.forallE t1' b1', .forallE htrT1 htrB1,
      .defeq_cast (.forallEDF hBuA hBuB hdeqT hdeqB) hT2⟩
  | lit _ => cases htr2; exact ⟨_, .lit, hT2⟩
  | mdata _ _ ih =>
    cases htr2 with | mdata h2 =>
    obtain ⟨e1', htr1, hdeq⟩ := ih hnp2 hΔ h2 hT2; exact ⟨e1', .mdata htr1, hdeq⟩
  | letE _ _ _ _ _ _ _ _ | proj _ _ _ _ => exact False.elim hnp2


end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 DefnConstImpliesDefEqB
#assert_std3 DefEqsConstHeaded
#assert_std3 wfStd3CastB_to_cum_full_lam
#assert_std3 wfStd3CastB_to_cum_full
#assert_std3 NoMultiFieldStruct
#assert_std3 trProj_false_of_noMultiFieldStruct
#assert_std3 trProjCastB_false_of_noMultiFieldStruct
#assert_std3 trExprS_noProj_of_noMultiFieldStruct
#assert_std3 trExprCastB_noProj_of_noMultiFieldStruct
#assert_std3 DeclChainCastB
#assert_std3 declChainCastB_safe_defns
#assert_std3 isDefEq_ctxConv_prefix_noWf
#assert_std3 trExprCastB_ctxConv_head
#assert_std3 trExprS_ctxConv_head_noLetProj
#assert_std3 trExprS_drop_pushLam_noLetProj
#assert_std3 trExprS_strengthen_lc_of_inh
#assert_std3 trExprS_of_levelEquiv_noLetProj

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
