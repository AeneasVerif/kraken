/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Bounded Inversion, Cumulative Budgets, & Projection Coherence (`Spec/TcEnvMetaCastInv`)

Architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`)
bounded metatheory for `TcEnvMetaCastCore`'s 19-rule `IsDefEqCastB`:
- `isDefEqCastB_mono_env` & `isDefEqCastB_instL`: environment/budget/`oneCtor` monotonicity and
  bounded level instantiation across all 19 rules,
- `DefEqsPiInvCastB`, `DefEqsAppInvCastB`, `DefEqsConstInvB`, and unconditional
  `wfStd3BOneCtor_to_cum`: lifts ANY `WFStd3BOneCtor InBound bud env oc` to a sound cumulative
  super-budget `budCum ≥ bud` still valid in `boundedHierarchy8` (`Sort 0..8`, `0`
  `OmegaInaccessible`) satisfying all three defeq inversion invariants simultaneously (and exact
  at `VBudget.top` via `wfStd3StdHooksOneCtor_defeqs_inv`),
- `isDefEqCastB_pi_inv_both`, `isDefEqCastB_pi_inv`, `isDefEqCastB_pi_inv_cod`,
  `isDefEqCastB_app_inv_both`, `isDefEqCastB_app_inv`, `isDefEqCastB_apps_head_inv`,
  `isDefEqCastB_apps_prefix_inv`, `isDefEqCastB_const_inv_both`, `isDefEqCastB_const_inv`,
  and unbounded `isDefEqCast_pi_inv_both` / `isDefEqCast_pi_inv` (`0` Church-Rosser!),
- `proj_coherence_sort_of_hasType` & `proj_coherence_of_hasType`: zero-partial-application,
  zero-constant-lookup projection coherence lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Spec.TcEnvMetaCastInv leaked arch imports: {arch.toList}"

public section

/-! ## 1. Monotonicity & Bounded Level Instantiation on 19-Rule `IsDefEqCastB` -/

private theorem vLevel_eval_inst (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst v ls l]
  | .max a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst v ls a, vLevel_eval_inst v ls b]
  | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst v ls a, vLevel_eval_inst v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]
    cases ls[i]? <;> rfl

private theorem vLevel_list_map_eval_inst (v : Nat → Nat) (ls ls0 : List VLevel) :
    (ls0.map (·.inst ls)).map (VLevel.eval v) =
      ls0.map (VLevel.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)) := by
  rw [List.map_map]
  exact List.map_congr_left fun l _ => vLevel_eval_inst v ls l

private theorem vLookup_instL_tc {Γ : List VExpr} {i : Nat} {A : VExpr} (ls : List VLevel)
    (hl : VLookup Γ i A) : VLookup (Γ.map (·.instL ls)) i (A.instL ls) := by
  induction hl with
  | zero => simp only [List.map_cons, VExpr.instL_liftN]; exact .zero
  | succ _ ih => simp only [List.map_cons, VExpr.instL_liftN]; exact .succ ih

private theorem lams_instL_tc (ls : List VLevel) :
    ∀ (ts : List VExpr) (b : VExpr),
      (VExpr.lams ts b).instL ls = VExpr.lams (ts.map (·.instL ls)) (b.instL ls)
  | [], _ => rfl
  | _ :: rs, b => by
    simp only [VExpr.lams, List.foldr_cons, List.map_cons, VExpr.instL]
    exact congrArg (VExpr.lam _) (lams_instL_tc ls rs b)

private theorem apps_ne_const {f : VExpr} {as : List VExpr} (hne : as ≠ []) {c : VName}
    {ls : List VLevel} : VExpr.apps f as ≠ .const c ls := by
  induction as generalizing f with
  | nil => exact False.elim (hne rfl)
  | cons a rs ih =>
    cases rs with
    | nil => simp [VExpr.apps]
    | cons _ _ => exact ih (List.cons_ne_nil _ _)

private theorem map_eval_of_listEquiv_tc {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [List.map_cons, heq v, ih]

/-- Adding inductive types, constructors, and recursors preserves `defeqs` before `addDefEqs`. -/
theorem addInduct_prefix_defeqs (decl : VInductDecl) (env0 : VEnv) :
    (decl.addRecs (decl.addCtors (decl.addIndTypes env0))).defeqs = env0.defeqs := by
  have h1 : ∀ (ts : List VInductType) (acc : VEnv), (ts.foldl (fun a (it : VInductType) =>
      a.addConstRaw it.name ⟨decl.uvars, decl.indTypeExpr it⟩) acc).defeqs = acc.defeqs := by
    intro ts; induction ts with | nil => intro _; rfl | cons _ _ iht => intro acc; exact iht _
  have h2 : ∀ (ts : List VInductType) (acc : VEnv), (ts.foldl (fun a (it : VInductType) =>
      it.ctors.foldl (fun a' c => a'.addConstRaw c.name ⟨decl.uvars, decl.ctorTypeExpr it c⟩)
        a) acc).defeqs = acc.defeqs := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons it _ iht =>
      intro acc; rw [List.foldl_cons, iht]; generalize it.ctors = cs
      induction cs generalizing acc with | nil => rfl | cons _ _ ihc => exact ihc _
  have h3 : ∀ d (ts : List VInductType) (acc : VEnv),
      (VInductDecl.addRecs.go decl d acc ts).defeqs = acc.defeqs := by
    intro d ts; induction ts generalizing d with
    | nil => intro _; rfl | cons _ _ ihr => intro acc; exact ihr _ _
  exact (h3 0 decl.types _).trans ((h2 decl.types _).trans (h1 decl.types env0))

/-- Monotonicity of bounded 19-rule `IsDefEqCastB` across environment, budget, and `oneCtor`
extensions! -/
theorem isDefEqCastB_mono_env {InBound : Nat → Prop} {bud bud' : VBudget} {env env' : VEnv}
    {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hle : env.LE env')
    (hbudC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hbudD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hoc : ∀ {I np ni nf nrecs curIdx},
      oc I np ni nf nrecs curIdx → oc' I np ni nf nrecs curIdx)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud' env' oc' U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 hw1 hw2 heq hok =>
    exact .constDF (hle.1 _ _ hc) hl1 hl2 hw1 hw2 heq (hbudC _ _ (by simp [hc]) hok)
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hw hok => exact .extra (hle.2 _ hdf) hlen hw (hbudD _ _ hdf hok)
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast ih1 ih2
  | ctx_conv hB _ _ ihA ihe => exact .ctx_conv hB ihA ihe
  | lam_congr_dom hB _ _ ihA ihL => exact .lam_congr_dom hB ihA ihL
  | proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 _ _ _ _ _
      ihe1 iheTy1 ihT1 ihT2 ihp1 ihp2 =>
    exact .proj_coherence_prop (hoc h1c) hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      ihe1 hBu1 iheTy1 ihT1 ihT2 ihp1 ihp2
  | proj_coherence_sort h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 hB1 hB2 _ _ _ _ _ _ _
      ihe1 iheTy1 ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    exact .proj_coherence_sort (hoc h1c) (hle.1 _ _ hI) hls1 (hbudC _ _ (by simp [hI]) hokI1)
      (hle.1 _ _ hRec) hrls1 (hbudC _ _ (by simp [hRec]) hokR1) hrls2
      (hbudC _ _ (by simp [hRec]) hokR2) hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      ihe1 hBu1 hB1 hB2 iheTy1 ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2
  | proj_coherence_eqTy h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 hBs _ _ _ _ _ _ _ _
      ihe1 iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    exact .proj_coherence_eqTy (hoc h1c) (hle.1 _ _ hI) hls1 (hbudC _ _ (by simp [hI]) hokI1)
      (hle.1 _ _ hRec) hrls1 (hbudC _ _ (by simp [hRec]) hokR1) hrls2
      (hbudC _ _ (by simp [hRec]) hokR2) hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      ihe1 hBu1 hBs iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2

/-- Bounded level instantiation across all 19 rules of `IsDefEqCastB`. -/
theorem isDefEqCastB_instL {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {U U' : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr} {ls : List VLevel}
    (hwfL : ∀ l ∈ ls, l.WF U')
    (h : IsDefEqCastB InBound bud env oc U
      (fun i => (ls.map (VLevel.eval v)).getD i 0) Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oc U' v (Γ.map (·.instL ls))
      (e1.instL ls) (e2.instL ls) (A.instL ls) := by
  induction h with
  | bvar hl => exact .bvar (vLookup_instL_tc ls hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF _ _ heq hB =>
    exact .sortDF (VLevel.inst_wf _ hwfL) (VLevel.inst_wf _ hwfL) (VLevel.equiv_inst heq ls)
      (by rwa [vLevel_eval_inst])
  | constDF hc hl1 hl2 _ _ heq hok =>
    rw [VExpr.instL, VExpr.instL, VExpr.instL_instL]
    refine .constDF hc (by simp [hl1]) (by simp [hl2])
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hwfL)
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hwfL)
      (VLevel.listEquiv_map_inst ls heq) ?_
    rwa [vLevel_list_map_eval_inst]
  | appDF _ _ ihf iha => simp only [VExpr.instL, VExpr.instL_inst]; exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb =>
    simp only [VExpr.instL]; exact .lamDF (by rwa [vLevel_eval_inst]) ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    simp only [VExpr.instL]
    exact .forallEDF (by rwa [vLevel_eval_inst]) (by rwa [vLevel_eval_inst]) ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq (by rwa [vLevel_eval_inst]) ihAB ihe
  | beta hB _ _ _ ihA ihb iha =>
    simp only [VExpr.instL, VExpr.instL_inst]
    exact .beta (by rwa [vLevel_eval_inst]) ihA ihb iha
  | eta hB _ _ ihf ihA =>
    simp only [VExpr.instL, VExpr.instL_liftN]
    exact .eta (by rwa [vLevel_eval_inst]) ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen _ hok =>
    rw [VExpr.instL_instL, VExpr.instL_instL, VExpr.instL_instL]
    refine .extra hdf (by simp [hlen])
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hwfL) ?_
    rwa [vLevel_list_map_eval_inst]
  | defeq_cast _ _ ih1 ih2 => exact .defeq_cast ih1 ih2
  | @ctx_conv pre _ _ _ _ _ _ _ hB _ _ ihA ihe =>
    simp only [List.map_append, List.map_cons] at ihe ⊢
    exact .ctx_conv (pre := pre.map (·.instL ls)) (by rwa [vLevel_eval_inst]) ihA ihe
  | lam_congr_dom hB _ _ ihA ihL =>
    simp only [VExpr.instL] at ihL ⊢
    exact .lam_congr_dom (by rwa [vLevel_eval_inst]) ihA ihL
  | @proj_coherence_prop _ I np ni nf nrecs curIdx ls1 recLs1 recLs2 ps1 ps2 idxs1 idxs2
      fT1 iT1 fT2 iT2 m1 m2 min1 min2 e1' e2' eTy1 pTy1 pTy2 uTy1 h1c hp1 hi1 hp2 hi2
      hf1 hir1 hf2 hir2 hmin1 hmin2 _ hBu1 _ _ _ _ _ ihe1 iheTy1 ihT1 ihT2 ihp1 ihp2 =>
    have hmi : ∀ (fT iT : List VExpr) (min : VExpr),
        min = VExpr.lams (fT ++ iT) (.bvar (iT.length + (nf - 1 - curIdx))) →
        min.instL ls = VExpr.lams (fT.map (·.instL ls) ++ iT.map (·.instL ls))
          (.bvar ((iT.map (·.instL ls)).length + (nf - 1 - curIdx))) := by
      intro fT iT min hm
      rw [hm, lams_instL_tc, List.map_append]; simp [VExpr.instL]
    rw [VExpr.instL_apps] at iheTy1 ihp1 ihp2
    rw [VExpr.instL_apps, VExpr.instL_apps]
    simp only [VExpr.instL, List.map_append, List.map_cons, List.map_nil] at iheTy1 ihp1 ihp2 ⊢
    exact .proj_coherence_prop h1c (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      (by simp [hf1]) (by simp [hir1]) (by simp [hf2]) (by simp [hir2])
      (hmi fT1 iT1 min1 hmin1) (hmi fT2 iT2 min2 hmin2) ihe1 (by rwa [vLevel_eval_inst])
      iheTy1 ihT1 ihT2 ihp1 ihp2
  | @proj_coherence_sort _ I np ni nf nrecs curIdx ls1 recLs1 recLs2
      ps1 ps2 idxs1 idxs2 m1 m2 min1 min2 _ _ _ _ fT1 iT1 fT2 iT2
      e1' e2' eTy1 uTy1 u1 u2 ici rci h1c hI hls1 hokI1 hRec
      hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      _ hBu1 hB1 hB2 _ _ _ _ _ _ _ ihe1 iheTy1 ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    have hmi : ∀ (fT iT : List VExpr) (min : VExpr),
        min = VExpr.lams (fT ++ iT) (.bvar (iT.length + (nf - 1 - curIdx))) →
        min.instL ls = VExpr.lams (fT.map (·.instL ls) ++ iT.map (·.instL ls))
          (.bvar ((iT.map (·.instL ls)).length + (nf - 1 - curIdx))) := by
      intro fT iT min hm
      rw [hm, lams_instL_tc, List.map_append]; simp [VExpr.instL]
    rw [VExpr.instL_apps] at iheTy1 ihHd1 ihHd2 ihp1 ihp2
    rw [VExpr.instL_apps, VExpr.instL_apps]
    simp only [VExpr.instL, List.map_append, List.map_cons, List.map_nil] at iheTy1 ihHd1 ihHd2
    simp only [VExpr.instL, List.map_append, List.map_cons, List.map_nil] at ihp1 ihp2 ⊢
    exact .proj_coherence_sort h1c hI (by simp [hls1]) (by rwa [vLevel_list_map_eval_inst])
      hRec (by simp [hrls1]) (by rwa [vLevel_list_map_eval_inst])
      (by simp [hrls2]) (by rwa [vLevel_list_map_eval_inst])
      (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      (by simp [hf1]) (by simp [hir1]) (by simp [hf2]) (by simp [hir2])
      (hmi fT1 iT1 min1 hmin1) (hmi fT2 iT2 min2 hmin2)
      ihe1 (by rwa [vLevel_eval_inst]) (by rwa [vLevel_eval_inst]) (by rwa [vLevel_eval_inst])
      iheTy1 ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2
  | @proj_coherence_eqTy _ I np ni nf nrecs curIdx ls1 recLs1 recLs2
      ps1 ps2 idxs1 idxs2 m1 m2 min1 min2 _ _ _ _ fT1 iT1 fT2 iT2
      e1' e2' eTy1 pTy1 pTy2 uTy1 s ici rci h1c hI hls1 hokI1 hRec
      hrls1 hokR1 hrls2 hokR2 hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
      _ hBu1 hBs _ _ _ _ _ _ _ _ ihe1 iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2 =>
    have hmi : ∀ (fT iT : List VExpr) (min : VExpr),
        min = VExpr.lams (fT ++ iT) (.bvar (iT.length + (nf - 1 - curIdx))) →
        min.instL ls = VExpr.lams (fT.map (·.instL ls) ++ iT.map (·.instL ls))
          (.bvar ((iT.map (·.instL ls)).length + (nf - 1 - curIdx))) := by
      intro fT iT min hm
      rw [hm, lams_instL_tc, List.map_append]; simp [VExpr.instL]
    rw [VExpr.instL_apps] at iheTy1 ihHd1 ihHd2 ihp1 ihp2
    rw [VExpr.instL_apps, VExpr.instL_apps]
    simp only [VExpr.instL, List.map_append, List.map_cons, List.map_nil] at iheTy1 ihHd1 ihHd2
    simp only [VExpr.instL, List.map_append, List.map_cons, List.map_nil] at ihp1 ihp2 ⊢
    exact .proj_coherence_eqTy h1c hI (by simp [hls1]) (by rwa [vLevel_list_map_eval_inst])
      hRec (by simp [hrls1]) (by rwa [vLevel_list_map_eval_inst])
      (by simp [hrls2]) (by rwa [vLevel_list_map_eval_inst])
      (by simp [hp1]) (by simp [hi1]) (by simp [hp2]) (by simp [hi2])
      (by simp [hf1]) (by simp [hir1]) (by simp [hf2]) (by simp [hir2])
      (hmi fT1 iT1 min1 hmin1) (hmi fT2 iT2 min2 hmin2)
      ihe1 (by rwa [vLevel_eval_inst]) (by rwa [vLevel_eval_inst])
      iheTy1 ihTy ihHd1 ihMin1 ihHd2 ihMin2 ihp1 ihp2

/-! ## 2. Bounded Inversion (`pi_inv`, `app_inv`, `const_inv`) on 19-Rule `IsDefEqCastB` -/

/-- Bounded `Π`-inversion invariant on `env.defeqs` (domain AND codomain!). -/
@[expose] def DefEqsPiInvCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ A B, df.lhs = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] B (.sort uB)) ∧
    (∀ A B, df.rhs = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] B (.sort uB))

/-- Bounded `app`-inversion invariant on `env.defeqs`. -/
@[expose] def DefEqsAppInvCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ f a, df.lhs = .app f a →
      ∃ A B, HasTypeCastB InBound bud env oc df.uvars v [] f (.forallE A B) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] a A) ∧
    (∀ f a, df.rhs = .app f a →
      ∃ A B, HasTypeCastB InBound bud env oc df.uvars v [] f (.forallE A B) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] a A)

/-- Bounded `const`-inversion invariant on `env.defeqs`. -/
@[expose] def DefEqsConstInvB (bud : VBudget) (env : VEnv) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ c ls0, df.lhs = .const c ls0 →
      ∃ ci, env.constants c = some ci ∧ ls0.length = ci.uvars ∧
        bud.okConst c (ls0.map (VLevel.eval v))) ∧
    (∀ c ls0, df.rhs = .const c ls0 →
      ∃ ci, env.constants c = some ci ∧ ls0.length = ci.uvars ∧
        bud.okConst c (ls0.map (VLevel.eval v)))

/-- Bounded both-endpoint `Π`-inversion (domain AND codomain!) across ALL 19 rules of
`IsDefEqCastB` (`0` Church-Rosser, `0` `OmegaInaccessible`, works directly for `Sort 0..8`!). -/
theorem isDefEqCastB_pi_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsPiInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 T) :
    (∀ A B, e1 = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) B (.sort uB)) ∧
    (∀ A B, e2 = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) B (.sort uB)) := by
  induction h with
  | bvar _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | constDF _ _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | appDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | lamDF _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | forallEDF hBu hBw hA hB _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAeq hBeq; subst hAeq; subst hBeq
      exact ⟨_, _, hBu, hBw, .trans hA (.symm hA), .trans hB (.symm hB)⟩
    · injection hc with hAeq hBeq; subst hAeq; subst hBeq
      exact ⟨_, _, hBu, hBw, .trans (.symm hA) hA,
        .ctx_conv (pre := []) hBu hA (.trans (.symm hB) hB)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A B hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | lam _ _ => cases hc
    | forallE A' B' =>
      simp only [VExpr.inst] at hc
      injection hc with hAeq hBeq; subst hAeq; subst hBeq
      obtain ⟨uA, uB, hBuA, hBuB, hA', hB'⟩ := ihb.1 A' B' rfl
      refine ⟨uA, uB, hBuA, hBuB, hA'.subst0 hcl hcur ha, ?_⟩
      exact hB'.subst hcl hcur (.succ (.zero ha))
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem hlen hwfL hok =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df (ls.map (VLevel.eval v)) hdfMem (by simp [hlen]) hok
    refine ⟨fun A B hc => ?_, fun A B hc => ?_⟩
    · cases hl : df.lhs with
      | forallE A0 B0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hBeq; subst hAeq; subst hBeq
        obtain ⟨uA, uB, hBuA, hBuB, hA0, hB0⟩ := hinv.1 A0 B0 hl
        have hA1 := (isDefEqCastB_instL hwfL hA0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have hB1 := (isDefEqCastB_instL hwfL hB0).liftN hcl hcur
          (.succ (CtxLift.zero (Δ := Γ0) rfl))
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).1
        have hclB : (B0.instL ls).ClosedN 1 := VExpr.closedN_instL (hl ▸ hclD.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclB] at hA1 hB1
        exact ⟨uA.inst ls, uB.inst ls, by rwa [vLevel_eval_inst], by rwa [vLevel_eval_inst],
          hA1, hB1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | forallE A0 B0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hBeq; subst hAeq; subst hBeq
        obtain ⟨uA, uB, hBuA, hBuB, hA0, hB0⟩ := hinv.2 A0 B0 hr
        have hA1 := (isDefEqCastB_instL hwfL hA0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have hB1 := (isDefEqCastB_instL hwfL hB0).liftN hcl hcur
          (.succ (CtxLift.zero (Δ := Γ0) rfl))
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).1
        have hclB : (B0.instL ls).ClosedN 1 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclB] at hA1 hB1
        exact ⟨uA.inst ls, uB.inst ls, by rwa [vLevel_eval_inst], by rwa [vLevel_eval_inst],
          hA1, hB1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hr] at hc; cases hc
  | defeq_cast _ _ ih1 _ => exact ih1
  | @ctx_conv pre _ _ _ _ _ _ _ hBu hA _ _ ihe =>
    refine ⟨fun A B hc => ?_, fun A B hc => ?_⟩
    · obtain ⟨uA, uB, h1, h2, hA', hB'⟩ := ihe.1 A B hc
      exact ⟨uA, uB, h1, h2, .ctx_conv hBu hA hA', .ctx_conv (pre := A :: pre) hBu hA hB'⟩
    · obtain ⟨uA, uB, h1, h2, hA', hB'⟩ := ihe.2 A B hc
      exact ⟨uA, uB, h1, h2, .ctx_conv hBu hA hA', .ctx_conv (pre := A :: pre) hBu hA hB'⟩
  | lam_congr_dom _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc)⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc)⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_forallE (by simp) hc)⟩

/-- Bounded both-endpoint `app`-inversion across ALL 19 rules of `IsDefEqCastB` (`0` Church-Rosser,
eliminating partial-application typing premises on `proj_coherence`!). -/
theorem isDefEqCastB_app_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 T) :
    (∀ f a, e1 = .app f a →
      ∃ A B, HasTypeCastB InBound bud env oc U v Γ f (.forallE A B) ∧
        HasTypeCastB InBound bud env oc U v Γ a A) ∧
    (∀ f a, e2 = .app f a →
      ∃ A B, HasTypeCastB InBound bud env oc U v Γ f (.forallE A B) ∧
        HasTypeCastB InBound bud env oc U v Γ a A) := by
  induction h with
  | bvar _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | constDF _ _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | appDF hf ha _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hfeq haeq; subst hfeq; subst haeq
      exact ⟨_, _, .trans hf (.symm hf), .trans ha (.symm ha)⟩
    · injection hc with hfeq haeq; subst hfeq; subst haeq
      exact ⟨_, _, .trans (.symm hf) hf, .trans (.symm ha) ha⟩
  | lamDF _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | forallEDF _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ hBu hA hb ha _ ihb iha =>
    refine ⟨fun f a' hc => ?_, fun f a' hc => ?_⟩
    · injection hc with hfeq haeq; subst hfeq; subst haeq
      exact ⟨Adom, _, .lamDF hBu hA hb, ha⟩
    · cases b with
      | bvar j =>
        cases j with
        | zero =>
          simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
          exact iha.1 f a' hc
        | succ _ =>
          simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
      | sort _ | const _ _ | lam _ _ | forallE _ _ => cases hc
      | app f' a0' =>
        simp only [VExpr.inst] at hc
        injection hc with hfeq haeq; subst hfeq; subst haeq
        obtain ⟨A', B', hf', ha'⟩ := ihb.1 f' a0' rfl
        exact ⟨A'.inst a 0, B'.inst a 1, hf'.subst0 hcl hcur ha, ha'.subst0 hcl hcur ha⟩
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem hlen hwfL hok =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df (ls.map (VLevel.eval v)) hdfMem (by simp [hlen]) hok
    refine ⟨fun f a hc => ?_, fun f a hc => ?_⟩
    · cases hl : df.lhs with
      | app f0 a0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hfeq haeq; subst hfeq; subst haeq
        obtain ⟨A0, B0, hf0, ha0⟩ := hinv.1 f0 a0 hl
        have hf1 := (isDefEqCastB_instL hwfL hf0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have ha1 := (isDefEqCastB_instL hwfL ha0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have hclf : (f0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).1
        have hcla : (a0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclf, VExpr.liftN_closed hcla] at hf1 ha1
        exact ⟨(A0.instL ls).liftN Γ0.length 0, (B0.instL ls).liftN Γ0.length 1, hf1, ha1⟩
      | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | app f0 a0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hfeq haeq; subst hfeq; subst haeq
        obtain ⟨A0, B0, hf0, ha0⟩ := hinv.2 f0 a0 hr
        have hf1 := (isDefEqCastB_instL hwfL hf0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have ha1 := (isDefEqCastB_instL hwfL ha0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have hclf : (f0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).1
        have hcla : (a0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclf, VExpr.liftN_closed hcla] at hf1 ha1
        exact ⟨(A0.instL ls).liftN Γ0.length 0, (B0.instL ls).liftN Γ0.length 1, hf1, ha1⟩
      | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => rw [hr] at hc; cases hc
  | defeq_cast _ _ ih1 _ => exact ih1
  | @ctx_conv _ _ _ _ _ _ _ _ hBu hA _ _ ihe =>
    refine ⟨fun f a hc => ?_, fun f a hc => ?_⟩
    · obtain ⟨A, B, hf, ha⟩ := ihe.1 f a hc
      exact ⟨A, B, .ctx_conv hBu hA hf, .ctx_conv hBu hA ha⟩
    · obtain ⟨A, B, hf, ha⟩ := ihe.2 f a hc
      exact ⟨A, B, .ctx_conv hBu hA hf, .ctx_conv hBu hA ha⟩
  | lam_congr_dom _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp1 ihp2 =>
    exact ⟨ihp1.1, ihp2.1⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ ihp1 ihp2 => exact ⟨ihp1.1, ihp2.1⟩

/-- Bounded both-endpoint `const`-inversion across ALL 19 rules of `IsDefEqCastB`
(`0` Church-Rosser, eliminating constant-lookup and budget premises on `proj_coherence`!). -/
theorem isDefEqCastB_const_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hdf : DefEqsConstInvB bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 T) :
    (∀ c ls, e1 = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        bud.okConst c (ls.map (VLevel.eval v))) ∧
    (∀ c ls, e2 = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        bud.okConst c (ls.map (VLevel.eval v))) := by
  induction h with
  | bvar _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | constDF hc hl1 hl2 _ _ heq hok =>
    refine ⟨fun _ _ hEq => ?_, fun _ _ hEq => ?_⟩
    · injection hEq with hceq hleq; subst hceq; subst hleq
      exact ⟨_, hc, hl1, hok⟩
    · injection hEq with hceq hleq; subst hceq; subst hleq
      exact ⟨_, hc, hl2, by rwa [← map_eval_of_listEquiv_tc heq]⟩
  | appDF _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | lamDF _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | forallEDF _ _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta _ _ b _ _ _ _ _ _ _ _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun c ls hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 c ls hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | const c0 ls0 =>
      simp only [VExpr.inst] at hc; injection hc with hceq hleq; subst hceq; subst hleq
      exact ihb.1 c0 ls0 rfl
    | sort _ | app _ _ | lam _ _ | forallE _ _ => cases hc
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra _ df ls hdfMem hlen _ hok =>
    have hinv := hdf df (ls.map (VLevel.eval v)) hdfMem (by simp [hlen]) hok
    refine ⟨fun c ls' hc => ?_, fun c ls' hc => ?_⟩
    · cases hl : df.lhs with
      | const c0 ls0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hceq hleq; subst hceq; subst hleq
        obtain ⟨ci, hci, hl0, hok0⟩ := hinv.1 c0 ls0 hl
        exact ⟨ci, hci, by simp [hl0], by rwa [vLevel_list_map_eval_inst]⟩
      | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | const c0 ls0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hceq hleq; subst hceq; subst hleq
        obtain ⟨ci, hci, hl0, hok0⟩ := hinv.2 c0 ls0 hr
        exact ⟨ci, hci, by simp [hl0], by rwa [vLevel_list_map_eval_inst]⟩
      | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hr] at hc; cases hc
  | defeq_cast _ _ ih1 _ => exact ih1
  | ctx_conv _ _ _ _ ihe => exact ihe
  | lam_congr_dom _ _ _ _ _ => exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_const (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_const (by simp) hc)⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_const (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_const (by simp) hc)⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_const (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_const (by simp) hc)⟩

/-- Bounded `Π`-domain inversion on `HasTypeCastB`. -/
theorem isDefEqCastB_pi_inv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsPiInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A B T : VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (.forallE A B) T) :
    ∃ uA, InBound (uA.eval v) ∧ HasTypeCastB InBound bud env oc U v Γ A (.sort uA) := by
  obtain ⟨uA, _, hBuA, _, hA, _⟩ := (isDefEqCastB_pi_inv_both hcl hdf hcur h).1 A B rfl
  exact ⟨uA, hBuA, hA⟩

/-- Bounded `Π`-codomain inversion on `HasTypeCastB`. -/
theorem isDefEqCastB_pi_inv_cod {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsPiInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A B T : VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (.forallE A B) T) :
    ∃ uB, InBound (uB.eval v) ∧ HasTypeCastB InBound bud env oc U v (A :: Γ) B (.sort uB) := by
  obtain ⟨_, uB, _, hBuB, _, hB⟩ := (isDefEqCastB_pi_inv_both hcl hdf hcur h).1 A B rfl
  exact ⟨uB, hBuB, hB⟩

/-- Bounded `app`-inversion on `HasTypeCastB`. -/
theorem isDefEqCastB_app_inv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {f a T : VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (.app f a) T) :
    ∃ A B, HasTypeCastB InBound bud env oc U v Γ f (.forallE A B) ∧
      HasTypeCastB InBound bud env oc U v Γ a A :=
  (isDefEqCastB_app_inv_both hcl hdf hcur h).1 f a rfl

/-- Bounded `const`-inversion on `HasTypeCastB`. -/
theorem isDefEqCastB_const_inv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hdf : DefEqsConstInvB bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {c : VName} {ls : List VLevel} {T : VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (.const c ls) T) :
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
      bud.okConst c (ls.map (VLevel.eval v)) :=
  (isDefEqCastB_const_inv_both hdf h).1 c ls rfl

/-- Extract head typing from any `VExpr.apps f args` typing via `isDefEqCastB_app_inv`. -/
theorem isDefEqCastB_apps_head_inv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ {f : VExpr} {args : List VExpr} {T : VExpr},
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) T →
      ∃ T', HasTypeCastB InBound bud env oc U v Γ f T'
  | _, [], _, h => ⟨_, h⟩
  | f, a :: rs, _, h => by
    obtain ⟨T', hfa⟩ := isDefEqCastB_apps_head_inv hcl hdf hcur (f := .app f a) (args := rs) h
    obtain ⟨A, B, hf, _⟩ := isDefEqCastB_app_inv hcl hdf hcur hfa
    exact ⟨.forallE A B, hf⟩

/-- Extract prefix function and argument typing at any split `pre ++ a :: rest` inside
`VExpr.apps f (pre ++ a :: rest)` (eliminating partial-app premises on `proj_coherence`!). -/
theorem isDefEqCastB_apps_prefix_inv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {f a T : VExpr} {pre rest : List VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f (pre ++ a :: rest)) T) :
    ∃ A B, HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f pre) (.forallE A B) ∧
      HasTypeCastB InBound bud env oc U v Γ a A := by
  rw [VExpr.apps_append] at h
  obtain ⟨T', hfa⟩ := isDefEqCastB_apps_head_inv hcl hdf hcur
    (f := .app (VExpr.apps f pre) a) (args := rest) h
  exact isDefEqCastB_app_inv hcl hdf hcur hfa

/-! ## 3. Cumulative-Budget Lifting (`wfStd3BOneCtor_to_cum`) & Zero-Partial-App Projections -/

private theorem inductWFB_mono_budget {InBound : Nat → Prop} {bud bud' : VBudget} {env : VEnv}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (hD : ∀ df us, bud.okDefEq df us → bud'.okDefEq df us)
    (hwfb : InductWFB InBound bud env decl okInd) :
    InductWFB InBound bud' env decl okInd := by
  have hble : bud.LE bud' := ⟨hC, hD⟩
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB InBound bud env U v Γ tele →
      VTelescopeWFB InBound bud' env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hB hA _ ih => exact .cons hB (hA.mono_env hble (VEnv.le_refl _)) ih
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
      exact .cons h1 h2 h3 (hF.mono_env hIndLE (VEnv.le_refl _)) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB InBound (addIndTypesBudget bud' decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (ha.mono_env hIndLE (VEnv.le_refl _)) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

private theorem params_map_eval_getD {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem
  · simp [VLevel.params, hlen]
  · intro i hi1 hi2
    simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2,
      Option.getD_some]

private theorem addDeclB_defn_fresh_df {env : VEnv} {name : VName} {uvars : Nat} {ty val : VExpr}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants name = none)
    {df : VDefEq} (hdf : env.defeqs df) :
    df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ := by
  intro heq; have hl := (huses.2 df hdf).1; rw [heq] at hl
  simp [VExpr.hasConst, hfresh] at hl

private theorem addDeclB_quot_fresh_df {env : VEnv}
    (huses : EnvUsesOnlyDeclared env) (hp : QuotPrecond env)
    {df : VDefEq} (hdf : env.defeqs df) :
    df ≠ vQuotLiftDefEq ∧ df ≠ vQuotIndDefEq := by
  have hl := (huses.2 df hdf).1
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · rw [heq] at hl
    simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at hl
  · rw [heq] at hl
    simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at hl

private theorem defeqs_inv_lift_old {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : VEnv} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hoc : ∀ {I np ni nf nrecs curIdx},
      oc I np ni nf nrecs curIdx → oc' I np ni nf nrecs curIdx)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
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
          bud'.okConst c (ls0.map (VLevel.eval v)))) := by
  obtain ⟨hp1, hp2⟩ := hPi df us hdf hlen hok
  obtain ⟨ha1, ha2⟩ := hApp df us hdf hlen hok
  obtain ⟨hc1, hc2⟩ := hConst df us hdf hlen hok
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
      ⟨ci, hle.1 _ _ hc, hl, hOldC _ _ (by simp [hc]) ho⟩⟩⟩

private theorem wfStd3BOneCtor_to_cum_addConst {InBound : Nat → Prop} {bud0 bud1 budC : VBudget}
    {env0 : VEnv} {oc0 oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {nm : VName} {ci : VConstant}
    (hfresh : env0.constants nm = none)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hbudC : ∀ c us, c ≠ nm → bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us, bud1.okDefEq df us → bud0.okDefEq df us)
    (hocLift : ∀ {I np ni nf nrecs curIdx},
      oc0 I np ni nf nrecs curIdx → oc1 I np ni nf nrecs curIdx)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0) :
    let budC' : VBudget :=
      { okConst := fun c us => if c = nm then bud1.okConst c us else budC.okConst c us
      , okDefEq := budC.okDefEq }
    (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
    (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
    DefEqsPiInvCastB InBound budC' (env0.addConstRaw nm ci) oc1 ∧
    DefEqsAppInvCastB InBound budC' (env0.addConstRaw nm ci) oc1 ∧
    DefEqsConstInvB budC' (env0.addConstRaw nm ci) := by
  intro budC'
  have hle := VEnv.le_addConstRaw (ci := ci) hfresh
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok
    have hcne : c ≠ nm := fun heq => hne (heq ▸ hfresh)
    simpa [budC', hcne] using hok
  refine ⟨fun c us h => by
      by_cases hc : c = nm
      · subst hc; simpa [budC'] using h
      · simp [budC', hc, hC0 c us (hbudC c us hc h)],
    fun df us h => hD0 df us (hbudD df us h),
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0
        hdf hlen hok).1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0
        hdf hlen hok).2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0
        hdf hlen hok).2.2⟩

/-- **Cumulative-Budget Lifting Theorem (`wfStd3BOneCtor_to_cum`):**
for ANY `WFStd3BOneCtor InBound bud env oc` (even with non-monotone intermediate budgets!), there
exists a sound cumulative super-budget `budCum ≥ bud` still satisfying `WFStd3BOneCtor InBound
budCum env oc` (hence still sound in `boundedHierarchy8` with `0` `OmegaInaccessible`!) AND
simultaneously satisfying `DefEqsPiInvCastB`, `DefEqsAppInvCastB`, and `DefEqsConstInvB`! -/
theorem wfStd3BOneCtor_to_cum {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3BOneCtor InBound bud env oc) :
    ∃ budCum : VBudget,
      (∀ c us, bud.okConst c us → budCum.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budCum.okDefEq df us) ∧
      WFStd3BOneCtor InBound budCum env oc ∧
      EnvUsesOnlyDeclared env ∧
      DefEqsPiInvCastB InBound budCum env oc ∧
      DefEqsAppInvCastB InBound budCum env oc ∧
      DefEqsConstInvB budCum env := by
  induction hwf with
  | @empty bud0 =>
    exact ⟨bud0, fun _ _ h => h, fun _ _ h => h, .empty, envUsesOnlyDeclared_empty,
      fun _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
  | @decl bud0 bud1 env0 env1 d oc0 hwf0 hadd ih =>
    obtain ⟨budC, hC0, hD0, hwfC, huses0, hPi0, hApp0, hConst0⟩ := ih
    have hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
        oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx :=
      fun h => Or.inl h
    cases hadd with
    | axPropext hfresh hEq hIff hbudC hbudD =>
      have htyU : vPropextType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vPropextType, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameIff with
        | none => exact False.elim (hIff h1)
        | some _ => cases h2 : env0.constants vNameEq with
          | none => exact False.elim (hEq h2) | some _ => rfl
      obtain ⟨hC1, hD1, hPi1, hApp1, hConst1⟩ := wfStd3BOneCtor_to_cum_addConst
        (ci := ⟨0, vPropextType⟩) hfresh hC0 hD0 hbudC hbudD hocLift hPi0 hApp0 hConst0
      exact ⟨_, hC1, hD1,
        .decl hwfC (.axPropext hfresh hEq hIff (fun c us hc h => by simpa [hc] using h)
          (fun _ _ h => h)),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1⟩
    | axQuotSound hfresh hEq hQ hQMk hbudC hbudD hInB =>
      have htyU : vQuotSoundType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
          List.foldl_nil, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameEq with
        | none => exact False.elim (hEq h1)
        | some _ => cases h2 : env0.constants vNameQuot with
          | none => exact False.elim (hQ h2)
          | some _ => cases h3 : env0.constants vNameQuotMk with
            | none => exact False.elim (hQMk h3) | some _ => rfl
      obtain ⟨hC1, hD1, hPi1, hApp1, hConst1⟩ := wfStd3BOneCtor_to_cum_addConst
        (ci := ⟨1, vQuotSoundType⟩) hfresh hC0 hD0 hbudC hbudD hocLift hPi0 hApp0 hConst0
      exact ⟨_, hC1, hD1,
        .decl hwfC (.axQuotSound hfresh hEq hQ hQMk (fun c us hc h => by simpa [hc] using h)
          (fun _ _ h => h) (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1⟩
    | axClassicalChoice hfresh hNE hbudC hbudD hInB =>
      have htyU : vClassicalChoiceType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameNonempty with
        | none => exact False.elim (hNE h1) | some _ => rfl
      obtain ⟨hC1, hD1, hPi1, hApp1, hConst1⟩ := wfStd3BOneCtor_to_cum_addConst
        (ci := ⟨1, vClassicalChoiceType⟩) hfresh hC0 hD0 hbudC hbudD hocLift hPi0 hApp0 hConst0
      exact ⟨_, hC1, hD1,
        .decl hwfC (.axClassicalChoice hfresh hNE (fun c us hc h => by simpa [hc] using h)
          (fun _ _ h => h) (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1⟩
    | thm hfresh hstd htwf hvwf htyU hvalU hbudC hbudD hvalTy =>
      rename_i name uvars ty val
      obtain ⟨hC1, hD1, hPi1, hApp1, hConst1⟩ := wfStd3BOneCtor_to_cum_addConst
        (ci := ⟨uvars, ty⟩) hfresh hC0 hD0 hbudC hbudD hocLift hPi0 hApp0 hConst0
      exact ⟨_, hC1, hD1,
        .decl hwfC (.thm hfresh hstd htwf hvwf htyU hvalU
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h)
          (fun us hlen h =>
            (hvalTy us hlen (by simpa using h)).mono_env ⟨hC0, hD0⟩ (VEnv.le_refl _))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1⟩
    | defn hfresh hstd htwf hvwf htyU hvalU hbudC hbudD hvalTy =>
      rename_i name uvars ty val
      let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
      let budC' : VBudget :=
        { okConst := fun c us =>
            if c = name then bud1.okConst name us ∨ bud1.okDefEq dfNew us else budC.okConst c us
        , okDefEq := fun df us =>
            if df = dfNew then bud1.okDefEq dfNew us else budC.okDefEq df us }
      have hle1 := VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have hle : env0.LE ((env0.addConstRaw name ⟨uvars, ty⟩).addDefEq dfNew) :=
        ⟨hle1.1, fun df hdf => Or.inl hdf⟩
      have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
        intro c us hne hok; have hcne : c ≠ name := fun heq => hne (heq ▸ hfresh)
        simpa [budC', hcne] using hok
      have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us := by
        intro df us hdf hok
        have hdne : df ≠ dfNew := addDeclB_defn_fresh_df huses0 hfresh hdf
        simpa [budC', hdne] using hok
      have hvalC : ∀ us, us.length = uvars →
          (budC'.okConst name us ∨ budC'.okDefEq dfNew us) →
          HasTypeB InBound budC env0 uvars (fun i => us.getD i 0) [] val ty := by
        intro us hlen hok
        have hok1 : bud1.okConst name us ∨ bud1.okDefEq dfNew us := by
          rcases hok with h | h
          · simpa [budC'] using h
          · exact Or.inr (by simpa [budC'] using h)
        exact (hvalTy us hlen hok1).mono_env ⟨hC0, hD0⟩ (VEnv.le_refl _)
      have huses1 := envUsesOnlyDeclared_addConstRaw huses0 hfresh (hasConst_le_env hle1 htyU)
      have huses' := envUsesOnlyDeclared_addDefEq (df := dfNew) huses1
        (by simp [dfNew, VExpr.hasConst, VEnv.addConstRaw])
        (hasConst_le_env hle1 hvalU) (hasConst_le_env hle1 htyU)
      refine ⟨budC',
        fun c us h => by
          by_cases hc : c = name
          · subst hc; simp [budC', h]
          · simp [budC', hc, hC0 c us (hbudC c us hc h)],
        fun df us h => by
          by_cases hd : df = dfNew
          · subst hd; simp [budC', h]
          · simp [budC', hd, hD0 df us (hbudD df us hd h)],
        .decl hwfC (.defn hfresh hstd htwf hvwf htyU hvalU
          (fun c us hc h => by simpa [budC', hc] using h)
          (fun df us hd h => by
            have hd' : df ≠ dfNew := hd
            simpa [budC', hd'] using h) hvalC),
        huses', ?_, ?_, ?_⟩
      · intro df us hdf hlen hok
        rcases hdf with hdfOld | rfl
        · have hdne : df ≠ dfNew := addDeclB_defn_fresh_df huses0 hfresh hdfOld
          exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
            hdfOld hlen (by simpa [budC', hdne] using hok)).1
        · refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
          have hvC : HasTypeCastB InBound budC env0 oc0 uvars (fun i => us.getD i 0) [] val ty :=
            isDefEqB_to_castB (hvalC us hlen (Or.inr hok))
          obtain ⟨uA, uB, b1, b2, hA, hB⟩ :=
            (isDefEqCastB_pi_inv_both hwfC.closed hPi0 hwfC.curIdx_lt hvC).1 A B hc
          exact ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hocLift hA,
            isDefEqCastB_mono_env hle hOldC hOldD hocLift hB⟩
      · intro df us hdf hlen hok
        rcases hdf with hdfOld | rfl
        · have hdne : df ≠ dfNew := addDeclB_defn_fresh_df huses0 hfresh hdfOld
          exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
            hdfOld hlen (by simpa [budC', hdne] using hok)).2.1
        · refine ⟨(fun _ _ hc => nomatch hc), fun f a hc => ?_⟩
          have hvC : HasTypeCastB InBound budC env0 oc0 uvars (fun i => us.getD i 0) [] val ty :=
            isDefEqB_to_castB (hvalC us hlen (Or.inr hok))
          obtain ⟨A, B, hf, ha⟩ :=
            (isDefEqCastB_app_inv_both hwfC.closed hApp0 hwfC.curIdx_lt hvC).1 f a hc
          exact ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hocLift hf,
            isDefEqCastB_mono_env hle hOldC hOldD hocLift ha⟩
      · intro df us hdf hlen hok
        rcases hdf with hdfOld | rfl
        · have hdne : df ≠ dfNew := addDeclB_defn_fresh_df huses0 hfresh hdfOld
          exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
            hdfOld hlen (by simpa [budC', hdne] using hok)).2.2
        · refine ⟨fun c ls hc => ?_, fun c ls hc => ?_⟩
          · injection hc with hceq hleq; subst hceq; subst hleq
            refine ⟨⟨uvars, ty⟩, by simp [VEnv.addDefEq, VEnv.addConstRaw],
              by simp [VLevel.params], ?_⟩
            rw [params_map_eval_getD hlen]
            have hok1 : bud1.okDefEq dfNew us := by
              change (if dfNew = dfNew then bud1.okDefEq dfNew us else budC.okDefEq dfNew us) at hok
              simpa using hok
            simp [budC', hok1]
          · have hvC : HasTypeCastB InBound budC env0 oc0 uvars (fun i => us.getD i 0) [] val ty :=
              isDefEqB_to_castB (hvalC us hlen (Or.inr hok))
            obtain ⟨ci, hc0, hl0, ho0⟩ := (isDefEqCastB_const_inv_both hConst0 hvC).1 c ls hc
            exact ⟨ci, hle.1 _ _ hc0, hl0, hOldC _ _ (by simp [hc0]) ho0⟩
    | quot hp hbudC hbudD hbudQ hbudL =>
      let isQConst (c : VName) : Bool :=
        c == vNameQuot || c == vNameQuotMk || c == vNameQuotLift || c == vNameQuotInd
      let isQDefEq (df : VDefEq) : Prop := df = vQuotLiftDefEq ∨ df = vQuotIndDefEq
      let budC' : VBudget :=
        { okConst := fun c us => if isQConst c then bud1.okConst c us else budC.okConst c us
        , okDefEq := fun df us =>
            @ite _ (isQDefEq df) (Classical.propDecidable _) (bud1.okDefEq df us)
              (budC.okDefEq df us) }
      have hle := VEnv.le_addQuot hp
      have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
        intro c us hne hok
        have hnq : isQConst c = false := by
          simp only [isQConst, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨⟨fun h => hne (h ▸ hp.2.2.1), fun h => hne (h ▸ hp.2.2.2.1)⟩,
            fun h => hne (h ▸ hp.2.2.2.2.1)⟩, fun h => hne (h ▸ hp.2.2.2.2.2)⟩
        simp [budC', hnq, hok]
      have hNotQDF : ∀ df, env0.defeqs df → ¬ isQDefEq df := fun df hdf h => by
        obtain ⟨h1, h2⟩ := addDeclB_quot_fresh_df huses0 hp hdf
        rcases h with rfl | rfl; exact h1 rfl; exact h2 rfl
      have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
        fun df us hdf hok => by simp [budC', hNotQDF df hdf, hok]
      have hQ1 : isQConst vNameQuot = true := by simp [isQConst]
      have hQ2 : isQConst vNameQuotMk = true := by simp [isQConst]
      have hQ3 : isQConst vNameQuotLift = true := by simp [isQConst]
      have hQ4 : isQConst vNameQuotInd = true := by simp [isQConst]
      refine ⟨budC',
        fun c us h => by
          by_cases hq : isQConst c = true
          · simp [budC', hq, h]
          · simp only [isQConst, Bool.or_eq_true, beq_iff_eq, not_or] at hq
            have hnf : isQConst c = false := by
              simp [isQConst, hq.1.1.1, hq.1.1.2, hq.1.2, hq.2]
            simp [budC', hnf, hC0 c us (hbudC c us hq.1.1.1 hq.1.1.2 hq.1.2 hq.2 h)],
        fun df us h => by
          by_cases hq : isQDefEq df
          · simp [budC', hq, h]
          · simp only [isQDefEq, not_or] at hq
            have hnq : ¬ isQDefEq df := fun hx => by
              rcases hx with rfl | rfl; exact hq.1 rfl; exact hq.2 rfl
            simp [budC', hnq, hD0 df us (hbudD df us hq.1 hq.2 h)],
        .decl hwfC (.quot hp
          (fun c us h1 h2 h3 h4 h => by
            have hnf : isQConst c = false := by simp [isQConst, h1, h2, h3, h4]
            simpa [budC', hnf] using h)
          (fun df us h1 h2 h => by
            have hnq : ¬ isQDefEq df := fun hx => by
              rcases hx with rfl | rfl; exact h1 rfl; exact h2 rfl
            simpa [budC', hnq] using h)
          (fun u h => hbudQ u (by
            rcases h with h | h | h | h
            · exact Or.inl (by simpa [budC', hQ1] using h)
            · exact Or.inr (Or.inl (by simpa [budC', hQ2] using h))
            · exact Or.inr (Or.inr (Or.inl (by simpa [budC', hQ4] using h)))
            · exact Or.inr (Or.inr (Or.inr (by
                have hq : isQDefEq vQuotIndDefEq := Or.inr rfl
                simpa [budC', hq] using h)))))
          (fun u w h => hbudL u w (by
            rcases h with h | h
            · exact Or.inl (by simpa [budC', hQ3] using h)
            · exact Or.inr (by
                have hq : isQDefEq vQuotLiftDefEq := Or.inl rfl
                simpa [budC', hq] using h)))),
        envUsesOnlyDeclared_addQuot hp huses0,
        fun df us hdf hlen hok => by
          rcases hdf with hdfOld | hmem
          · exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
              hdfOld hlen (by simpa [budC', hNotQDF df hdfOld] using hok)).1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;>
              exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩,
        fun df us hdf hlen hok => by
          rcases hdf with hdfOld | hmem
          · exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
              hdfOld hlen (by simpa [budC', hNotQDF df hdfOld] using hok)).2.1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;>
              exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩,
        fun df us hdf hlen hok => by
          rcases hdf with hdfOld | hmem
          · exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
              hdfOld hlen (by simpa [budC', hNotQDF df hdfOld] using hok)).2.2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;>
              exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩⟩
    | induct hwfb hstd =>
      rename_i decl okInd
      let budC' := addInductBudget (InBound := InBound) budC decl okInd
      have hwfbC := inductWFB_mono_budget hC0 hD0 hwfb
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
          hnotMem (by
            simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
            exact Or.inr hm)
        simp [budC', addInductBudget, h1, h2, hok]
      have hNotNewDF : ∀ df, env0.defeqs df →
          ¬ (df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df) ∧
          ¬ (decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
             decl.unitEqDefEq? = some df) := by
        intro df hdf
        have hnf := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).2 df hdf
        simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hnf
        exact ⟨fun h => hnf (Or.inl (Or.inl (Or.inl h))),
          fun h => by
            rcases h with h | h | h
            · exact hnf (Or.inl (Or.inl (Or.inr h)))
            · exact hnf (Or.inl (Or.inr h))
            · exact hnf (Or.inr h)⟩
      have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
        fun df us hdf hok => by
          obtain ⟨h1, h2⟩ := hNotNewDF df hdf
          simp [budC', addInductBudget, h1, h2, hok]
      have hLam := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).1
      refine ⟨budC',
        fun c us h => by
          dsimp only [budC', addInductBudget] at h ⊢
          split at h
          · next h1 => simp only [h1]; exact h
          · next h1 =>
            simp only [h1]
            split at h
            · next h2 => simp only [h2]; exact h
            · next h2 => simp only [h2]; exact hC0 c us h,
        fun df us h => by
          simp only [budC', addInductBudget] at h ⊢
          by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
          · simpa [h1] using h
          · by_cases h2 : decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
                decl.unitEqDefEq? = some df
            · simpa [h1, h2] using h
            · simpa [h1, h2] using hD0 df us (by simpa [h1, h2] using h),
        .decl hwfC (.induct hwfbC hstd),
        envUsesOnlyDeclared_addInduct huses0 hwfb.wf,
        fun df us hdf hlen hok => by
          rcases hdf with hdfOld | hmem
          · rw [addInduct_prefix_defeqs] at hdfOld
            obtain ⟨hn1, hn2⟩ := hNotNewDF df hdfOld
            exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
              hdfOld hlen (by simpa [budC', addInductBudget, hn1, hn2] using hok)).1
          · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hmem
            exact ⟨(fun _ _ hc => by rw [hL] at hc; cases hc),
                   (fun _ _ hc => by rw [hR] at hc; cases hc)⟩,
        fun df us hdf hlen hok => by
          rcases hdf with hdfOld | hmem
          · rw [addInduct_prefix_defeqs] at hdfOld
            obtain ⟨hn1, hn2⟩ := hNotNewDF df hdfOld
            exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
              hdfOld hlen (by simpa [budC', addInductBudget, hn1, hn2] using hok)).2.1
          · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hmem
            exact ⟨(fun _ _ hc => by rw [hL] at hc; cases hc),
                   (fun _ _ hc => by rw [hR] at hc; cases hc)⟩,
        fun df us hdf hlen hok => by
          rcases hdf with hdfOld | hmem
          · rw [addInduct_prefix_defeqs] at hdfOld
            obtain ⟨hn1, hn2⟩ := hNotNewDF df hdfOld
            exact (defeqs_inv_lift_old hle hOldC hOldD hocLift hPi0 hApp0 hConst0
              hdfOld hlen (by simpa [budC', addInductBudget, hn1, hn2] using hok)).2.2
          · obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hmem
            exact ⟨(fun _ _ hc => by rw [hL] at hc; cases hc),
                   (fun _ _ hc => by rw [hR] at hc; cases hc)⟩⟩

/-- Unbounded `WFStd3StdHooksOneCtor` directly satisfies `DefEqsPiInvCastB`, `DefEqsAppInvCastB`,
and `DefEqsConstInvB` at the exact top budget `VBudget.top`! -/
theorem wfStd3StdHooksOneCtor_defeqs_inv {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) :
    DefEqsPiInvCastB (fun _ => True) VBudget.top env oc ∧
    DefEqsAppInvCastB (fun _ => True) VBudget.top env oc ∧
    DefEqsConstInvB VBudget.top env := by
  obtain ⟨_, hB⟩ := wfStd3StdHooksOneCtor_to_wfStd3BOneCtor hwf
  obtain ⟨budC, hC, hD, _, _, hPi, hApp, hConst⟩ := wfStd3BOneCtor_to_cum hB
  have hEqTop : budC = VBudget.top := by
    cases budC with
    | mk okC okD =>
      simp only [VBudget.top]
      congr 1
      · funext c us; exact propext ⟨fun _ => trivial, fun _ => hC c us trivial⟩
      · funext df us; exact propext ⟨fun _ => trivial, fun _ => hD df us trivial⟩
  subst hEqTop
  exact ⟨hPi, hApp, hConst⟩

/-- Unbounded both-endpoint `Π`-inversion across ALL 19 rules of `IsDefEqCast`
(`0` Church-Rosser!). -/
theorem isDefEqCast_pi_inv_both {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) {U : Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCast env oc U Γ e1 e2 T) :
    (∀ A B, e1 = .forallE A B →
      ∃ uA uB, HasTypeCast env oc U Γ A (.sort uA) ∧
        HasTypeCast env oc U (A :: Γ) B (.sort uB)) ∧
    (∀ A B, e2 = .forallE A B →
      ∃ uA uB, HasTypeCast env oc U Γ A (.sort uA) ∧
        HasTypeCast env oc U (A :: Γ) B (.sort uB)) := by
  have hInv := isDefEqCastB_pi_inv_both hwf.closed (wfStd3StdHooksOneCtor_defeqs_inv hwf).1
    hwf.curIdx_lt h
  exact ⟨fun A B heq => let ⟨uA, uB, _, _, hA, hB⟩ := hInv.1 A B heq; ⟨uA, uB, hA, hB⟩,
         fun A B heq => let ⟨uA, uB, _, _, hA, hB⟩ := hInv.2 A B heq; ⟨uA, uB, hA, hB⟩⟩

/-- Unconditional `Π`-domain inversion on all 19 rules of `IsDefEqCast` for any
`WFStd3StdHooksOneCtor` environment (`0` Church-Rosser!). -/
theorem isDefEqCast_pi_inv {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3StdHooksOneCtor env oc) {U : Nat} {Γ : List VExpr} {A B T : VExpr}
    (h : HasTypeCast env oc U Γ (.forallE A B) T) :
    ∃ uA, HasTypeCast env oc U Γ A (.sort uA) := by
  obtain ⟨uA, _, hA, _⟩ := (isDefEqCast_pi_inv_both hwf h).1 A B rfl
  exact ⟨uA, hA⟩

/-- **Zero-Partial-App, Zero-Constant-Lookup `Sort`-Valued Projection Coherence:**
eliminates ALL 4 partial-application typing premises AND ALL 8 constant-lookup/budget premises
via `isDefEqCastB_apps_prefix_inv` + `isDefEqCastB_const_inv` (and requires `0`
`projTy1 ≡ projTy2`)! -/
theorem proj_coherence_sort_of_hasType {InBound : Nat → Prop} {bud : VBudget}
    {env : VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {I : VName} {np ni nf nrecs curIdx : Nat}
    {ls1 recLs1 recLs2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    {m1 m2 min1 min2 : VExpr} {fT1 iT1 fT2 iT2 : List VExpr}
    {e1' e2' eTy1 : VExpr} {uTy1 u1 u2 : VLevel}
    (h1c : oc I np ni nf nrecs curIdx)
    (hp1 : ps1.length = np) (hi1 : idxs1.length = ni)
    (hp2 : ps2.length = np) (hi2 : idxs2.length = ni)
    (hf1 : fT1.length = nf) (hir1 : iT1.length = nrecs)
    (hf2 : fT2.length = nf) (hir2 : iT2.length = nrecs)
    (hmin1 : min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))))
    (hmin2 : min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))))
    (he12 : IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1)
    (hBu1 : InBound (uTy1.eval v)) (hB1 : InBound (u1.eval v)) (hB2 : InBound (u2.eval v))
    (heTy1 : IsDefEqCastB InBound bud env oc U v Γ eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1))
    (hproj1 : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) (.sort u1))
    (hproj2 : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) (.sort u2)) :
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) (.sort u1) := by
  have hIApps : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) := .trans (.symm heTy1) heTy1
  obtain ⟨_, hIConst⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hIApps
  obtain ⟨ici, hI, hls1, hokI1⟩ := isDefEqCastB_const_inv hconst hIConst
  obtain ⟨_, hR1Const⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hproj1
  obtain ⟨rci, hRec, hrls1, hokR1⟩ := isDefEqCastB_const_inv hconst hR1Const
  obtain ⟨_, hR2Const⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hproj2
  obtain ⟨rci2, hRec2, hrls2, hokR2⟩ := isDefEqCastB_const_inv hconst hR2Const
  rw [hRec] at hRec2; injection hRec2 with hrciEq; subst hrciEq
  have hsp1 : ps1 ++ [m1, min1] ++ idxs1 ++ [e1'] = (ps1 ++ [m1]) ++ min1 :: (idxs1 ++ [e1']) := by
    simp [List.append_assoc]
  have hsp2 : ps2 ++ [m2, min2] ++ idxs2 ++ [e2'] = (ps2 ++ [m2]) ++ min2 :: (idxs2 ++ [e2']) := by
    simp [List.append_assoc]
  obtain ⟨_, _, hHd1, hMin1⟩ := isDefEqCastB_apps_prefix_inv hcl happ hcur (hsp1 ▸ hproj1)
  obtain ⟨_, _, hHd2, hMin2⟩ := isDefEqCastB_apps_prefix_inv hcl happ hcur (hsp2 ▸ hproj2)
  exact .proj_coherence_sort h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2
    hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
    he12 hBu1 hB1 hB2 heTy1 hHd1 hMin1 hHd2 hMin2 hproj1 hproj2

/-- **Zero-Partial-App, Zero-Constant-Lookup General `Type`-Valued Projection Coherence:**
eliminates ALL 4 partial-application typing premises AND ALL 8 constant-lookup/budget premises
via `isDefEqCastB_apps_prefix_inv` + `isDefEqCastB_const_inv`! -/
theorem proj_coherence_of_hasType {InBound : Nat → Prop} {bud : VBudget}
    {env : VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {I : VName} {np ni nf nrecs curIdx : Nat}
    {ls1 recLs1 recLs2 : List VLevel} {ps1 ps2 idxs1 idxs2 : List VExpr}
    {m1 m2 min1 min2 : VExpr} {fT1 iT1 fT2 iT2 : List VExpr}
    {e1' e2' eTy1 pTy1 pTy2 : VExpr} {uTy1 s : VLevel}
    (h1c : oc I np ni nf nrecs curIdx)
    (hp1 : ps1.length = np) (hi1 : idxs1.length = ni)
    (hp2 : ps2.length = np) (hi2 : idxs2.length = ni)
    (hf1 : fT1.length = nf) (hir1 : iT1.length = nrecs)
    (hf2 : fT2.length = nf) (hir2 : iT2.length = nrecs)
    (hmin1 : min1 = VExpr.lams (fT1 ++ iT1) (.bvar (iT1.length + (nf - 1 - curIdx))))
    (hmin2 : min2 = VExpr.lams (fT2 ++ iT2) (.bvar (iT2.length + (nf - 1 - curIdx))))
    (he12 : IsDefEqCastB InBound bud env oc U v Γ e1' e2' eTy1)
    (hBu1 : InBound (uTy1.eval v)) (hBs : InBound (s.eval v))
    (heTy1 : IsDefEqCastB InBound bud env oc U v Γ eTy1
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1))
    (hTyEq : IsDefEqCastB InBound bud env oc U v Γ pTy1 pTy2 (.sort s))
    (hproj1 : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1'])) pTy1)
    (hproj2 : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) pTy2) :
    IsDefEqCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I.mkRec recLs1) (ps1 ++ [m1, min1] ++ idxs1 ++ [e1']))
      (VExpr.apps (.const I.mkRec recLs2) (ps2 ++ [m2, min2] ++ idxs2 ++ [e2'])) pTy1 := by
  have hIApps : HasTypeCastB InBound bud env oc U v Γ
      (VExpr.apps (.const I ls1) (ps1 ++ idxs1)) (.sort uTy1) := .trans (.symm heTy1) heTy1
  obtain ⟨_, hIConst⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hIApps
  obtain ⟨ici, hI, hls1, hokI1⟩ := isDefEqCastB_const_inv hconst hIConst
  obtain ⟨_, hR1Const⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hproj1
  obtain ⟨rci, hRec, hrls1, hokR1⟩ := isDefEqCastB_const_inv hconst hR1Const
  obtain ⟨_, hR2Const⟩ := isDefEqCastB_apps_head_inv hcl happ hcur hproj2
  obtain ⟨rci2, hRec2, hrls2, hokR2⟩ := isDefEqCastB_const_inv hconst hR2Const
  rw [hRec] at hRec2; injection hRec2 with hrciEq; subst hrciEq
  have hsp1 : ps1 ++ [m1, min1] ++ idxs1 ++ [e1'] = (ps1 ++ [m1]) ++ min1 :: (idxs1 ++ [e1']) := by
    simp [List.append_assoc]
  have hsp2 : ps2 ++ [m2, min2] ++ idxs2 ++ [e2'] = (ps2 ++ [m2]) ++ min2 :: (idxs2 ++ [e2']) := by
    simp [List.append_assoc]
  obtain ⟨_, _, hHd1, hMin1⟩ := isDefEqCastB_apps_prefix_inv hcl happ hcur (hsp1 ▸ hproj1)
  obtain ⟨_, _, hHd2, hMin2⟩ := isDefEqCastB_apps_prefix_inv hcl happ hcur (hsp2 ▸ hproj2)
  exact .proj_coherence_eqTy h1c hI hls1 hokI1 hRec hrls1 hokR1 hrls2 hokR2
    hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hmin1 hmin2
    he12 hBu1 hBs heTy1 hTyEq hHd1 hMin1 hHd2 hMin2 hproj1 hproj2

/-- Bounded `λ`-inversion invariant on `env.defeqs` (domain AND body typing). -/
@[expose] def DefEqsLamInvCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc df.uvars v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc df.uvars v [A] b B)

/-- Bounded both-endpoint `λ`-inversion across ALL 19 rules of `IsDefEqCastB` (`0` Church-Rosser,
unconditionally closed on tightened `I.mkRec`-restricted `proj_coherence_prop`!). -/
theorem isDefEqCastB_lam_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsLamInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 T) :
    (∀ A b, e1 = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B) ∧
    (∀ A b, e2 = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B) := by
  induction h with
  | bvar _ | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ | appDF _ _ | forallEDF _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @lamDF _ A1 A2 b1 b2 B u hBu hA hb _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAeq hbeq; subst hAeq; subst hbeq
      exact ⟨u, B, hBu, .trans hA (.symm hA), .trans hb (.symm hb)⟩
    · injection hc with hAeq hbeq; subst hAeq; subst hbeq
      exact ⟨u, B, hBu, .trans (.symm hA) hA, .ctx_conv (pre := []) hBu hA (.trans (.symm hb) hb)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A' b' hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A' b' hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | forallE _ _ => cases hc
    | lam A0 b0 =>
      simp only [VExpr.inst] at hc
      injection hc with hAeq hbeq; subst hAeq; subst hbeq
      obtain ⟨uA, B0, hBuA, hA0, hb0⟩ := ihb.1 A0 b0 rfl
      refine ⟨uA, B0.inst a 1, hBuA, ?_, ?_⟩
      · simpa [HasTypeCastB, VExpr.inst] using hA0.subst0 hcl hcur ha
      · exact hb0.subst hcl hcur (.succ (.zero ha))
  | @eta Γ0 f A B u hBu hf hA ihf _ =>
    refine ⟨fun _ _ hc => ?_, ihf.1⟩
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    have hfW : HasTypeCastB InBound bud env oc U v (A :: Γ0)
        (f.liftN 1 0) (.forallE (A.liftN 1 0) (B.liftN 1 1)) := by
      simpa [HasTypeCastB, VExpr.liftN] using hf.liftN hcl hcur (CtxLift.zero (Δ := [A]) rfl)
    exact ⟨u, _, hBu, hA, .appDF hfW (.bvar .zero)⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem hlen hwfL hok =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df (ls.map (VLevel.eval v)) hdfMem (by simp [hlen]) hok
    refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
    · cases hl : df.lhs with
      | lam A0 b0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hbeq; subst hAeq; subst hbeq
        obtain ⟨uA, B0, hBuA, hA0, hb0⟩ := hinv.1 A0 b0 hl
        have hA1 := (isDefEqCastB_instL hwfL hA0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have hb1 := (isDefEqCastB_instL hwfL hb0).liftN hcl hcur
          (.succ (CtxLift.zero (Δ := Γ0) rfl))
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).1
        have hclb : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL (hl ▸ hclD.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclb] at hA1 hb1
        exact ⟨uA.inst ls, (B0.instL ls).liftN Γ0.length 1, by rwa [vLevel_eval_inst], hA1, hb1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | lam A0 b0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hbeq; subst hAeq; subst hbeq
        obtain ⟨uA, B0, hBuA, hA0, hb0⟩ := hinv.2 A0 b0 hr
        have hA1 := (isDefEqCastB_instL hwfL hA0).liftN hcl hcur (CtxLift.zero (Δ := Γ0) rfl)
        have hb1 := (isDefEqCastB_instL hwfL hb0).liftN hcl hcur
          (.succ (CtxLift.zero (Δ := Γ0) rfl))
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).1
        have hclb : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclb] at hA1 hb1
        exact ⟨uA.inst ls, (B0.instL ls).liftN Γ0.length 1, by rwa [vLevel_eval_inst], hA1, hb1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rw [hr] at hc; cases hc
  | defeq_cast _ _ ih1 _ => exact ih1
  | @ctx_conv pre _ _ _ _ _ _ _ hBu hA _ _ ihe =>
    refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
    · obtain ⟨uA, B, h1, hA', hb'⟩ := ihe.1 A b hc
      exact ⟨uA, B, h1, .ctx_conv hBu hA hA', .ctx_conv (pre := A :: pre) hBu hA hb'⟩
    · obtain ⟨uA, B, h1, hA', hb'⟩ := ihe.2 A b hc
      exact ⟨uA, B, h1, .ctx_conv hBu hA hA', .ctx_conv (pre := A :: pre) hBu hA hb'⟩
  | @lam_congr_dom _ A1 A2 b _ u hBu hA _ _ ihL =>
    refine ⟨ihL.1, fun _ _ hc => ?_⟩
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    obtain ⟨_, B, _, _, hb1⟩ := ihL.1 A1 b rfl
    exact ⟨u, B, hBu, .trans (.symm hA) hA, .ctx_conv (pre := []) hBu hA hb1⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_lam (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_lam (by simp) hc)⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_lam (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_lam (by simp) hc)⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ _ hc => False.elim (apps_ne_lam (by simp) hc),
           fun _ _ hc => False.elim (apps_ne_lam (by simp) hc)⟩

/-- Bounded `λ`-inversion on `HasTypeCastB` across ALL 19 rules of `IsDefEqCastB`. -/
theorem isDefEqCastB_lam_inv {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hdf : DefEqsLamInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A b T : VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (.lam A b) T) :
    ∃ uA B, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B :=
  (isDefEqCastB_lam_inv_both hcl hdf hcur h).1 A b rfl

/-- `Π`-domain equality across two `Π`-types of the same expression `f` under 19-rule
`HasTypeCastB` (matching `SF-D4a`'s `TcInferCastBMeta.pi_dom_eq`, now unblocked by tightening
`IsDefEqCastB.proj_coherence_prop` to `I.mkRec` projections!). -/
@[expose] def PiDomEqCastB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U : Nat} {Γ : List VExpr} {f A1 B1 A2 B2 : VExpr},
    HasTypeCastB InBound bud env oc U v Γ f (.forallE A1 B1) →
    HasTypeCastB InBound bud env oc U v Γ f (.forallE A2 B2) →
    ∃ uA, InBound (uA.eval v) ∧ IsDefEqCastB InBound bud env oc U v Γ A1 A2 (.sort uA)

/-- Single-step β-reduction derived directly from `isDefEqCastB_app_inv` + `isDefEqCastB_lam_inv` +
`PiDomEqCastB` (requiring **0** strong `lam_inv` / **0** `type_uniq`!). -/
theorem isDefEqCastB_beta_one_of_lam_pi_dom {InBound : Nat → Prop} {bud : VBudget} {env : VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hlam : DefEqsLamInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hpiDom : PiDomEqCastB InBound bud env oc v)
    {U : Nat} {Γ : List VExpr} {D body a A : VExpr}
    (hT : HasTypeCastB InBound bud env oc U v Γ (.app (.lam D body) a) A) :
    IsDefEqCastB InBound bud env oc U v Γ (.app (.lam D body) a) (body.inst a 0) A := by
  obtain ⟨B, C, hlamBC, haB⟩ := isDefEqCastB_app_inv hcl happ hcur hT
  obtain ⟨u, BodyT, hBu, hD, hbody⟩ := isDefEqCastB_lam_inv hcl hlam hcur hlamBC
  have hlamDB : HasTypeCastB InBound bud env oc U v Γ (.lam D body) (.forallE D BodyT) :=
    .lamDF hBu hD hbody
  obtain ⟨uDB, hBuDB, hDB⟩ := hpiDom hlamDB hlamBC
  have haD : HasTypeCastB InBound bud env oc U v Γ a D := .defeq hBuDB (.symm hDB) haB
  exact .defeq_cast (.beta hBu hD hbody haD) hT

#assert_std3 addInduct_prefix_defeqs
#assert_std3 isDefEqCastB_mono_env
#assert_std3 isDefEqCastB_instL
#assert_std3 DefEqsPiInvCastB
#assert_std3 DefEqsAppInvCastB
#assert_std3 DefEqsConstInvB
#assert_std3 DefEqsLamInvCastB
#assert_std3 isDefEqCastB_pi_inv_both
#assert_std3 isDefEqCastB_app_inv_both
#assert_std3 isDefEqCastB_const_inv_both
#assert_std3 isDefEqCastB_lam_inv_both
#assert_std3 isDefEqCastB_pi_inv
#assert_std3 isDefEqCastB_pi_inv_cod
#assert_std3 isDefEqCastB_app_inv
#assert_std3 isDefEqCastB_const_inv
#assert_std3 isDefEqCastB_lam_inv
#assert_std3 PiDomEqCastB
#assert_std3 isDefEqCastB_beta_one_of_lam_pi_dom
#assert_std3 isDefEqCastB_apps_head_inv
#assert_std3 isDefEqCastB_apps_prefix_inv
#assert_std3 wfStd3BOneCtor_to_cum
#assert_std3 wfStd3StdHooksOneCtor_defeqs_inv
#assert_std3 isDefEqCast_pi_inv_both
#assert_std3 isDefEqCast_pi_inv
#assert_std3 proj_coherence_sort_of_hasType
#assert_std3 proj_coherence_of_hasType

end

end LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
