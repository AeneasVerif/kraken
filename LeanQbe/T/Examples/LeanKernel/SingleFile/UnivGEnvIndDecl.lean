/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General Inductive Declaration Combinators (`ax` / `thm` / `opaque` / `defn`)
(`SingleFile/UnivGEnvIndDecl`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) general inductive `GEnvIndState`
extension combinators for non-inductive declarations:

1. **Level-Equivalence Congruence & `HasTypeSynB`**: unconditional `gSort_congr_lvl_uncond`,
   `gEval_instL_congr`, `canonLevels`, and syntax-directed `HasTypeSynB` (all 7 CIC typing rules
   with full 13-rule `IsDefEqB` conversion) discharging `const_ty_equiv` at EVERY valuation `v`!
2. **`gEnvIndState_addAx`**: extends `GEnvIndState H bud env` by ANY fresh well-typed axiom
   (`propext`, `Quot.sound`, `Classical.choice`, arbitrary uninterpreted axioms) via Kripke
   reflection `gEffRefl`.
3. **`gEnvIndState_addThm` & `gEnvIndState_addOpaque`**: extends `GEnvIndState H bud env` by ANY
   fresh theorem or opaque constant checked by `HasTypeB` in `(bud, env)`.
4. **`gEnvIndState_addDefn`**: extends `GEnvIndState H bud env` by ANY universe-polymorphic
   `defn` together with its `delta` defeq in BOTH `GEnvModel` AND
   `DefEqsSynInvB`/`DefEqsLamInvCastB`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndDecl leaked arch imports: {arch.toList}"

public section

/-! ## 1. Level-Equivalence Helpers, `gEval_instL_congr`, `canonLevels`, & `HasTypeSynB` -/

theorem vLevel_eval_inst_d (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_d v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_d v ls a, vLevel_eval_inst_d v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

theorem vLevel_listEquiv_length {ls1 ls2 : List VLevel} (hEq : VLevel.ListEquiv ls1 ls2) :
    ls1.length = ls2.length := by
  induction hEq with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem vLevel_equiv_inst_r {ls1 ls2 : List VLevel} (hEq : VLevel.ListEquiv ls1 ls2) :
    ∀ l : VLevel, (l.inst ls1).Equiv (l.inst ls2)
  | .zero => VLevel.equiv_refl _
  | .succ l => fun ρ => by simp [VLevel.inst, VLevel.eval, vLevel_equiv_inst_r hEq l ρ]
  | .max a b | .imax a b => fun ρ => by
    simp [VLevel.inst, VLevel.eval, vLevel_equiv_inst_r hEq a ρ, vLevel_equiv_inst_r hEq b ρ]
  | .param i => by
    have hAux : ∀ {a b : List VLevel}, VLevel.ListEquiv a b →
        ∀ j : Nat, ((VLevel.param j).inst a).Equiv ((VLevel.param j).inst b) := by
      intro a b h; induction h with
      | nil => intro j; exact VLevel.equiv_refl _
      | cons h0 _ ih =>
        intro j; cases j with
        | zero => exact h0
        | succ j' => exact ih j'
    exact hAux hEq i

theorem vLevel_listEquiv_map_inst_r {ls1 ls2 : List VLevel} (hEq : VLevel.ListEquiv ls1 ls2) :
    ∀ cs : List VLevel, VLevel.ListEquiv (cs.map (·.inst ls1)) (cs.map (·.inst ls2))
  | [] => .nil
  | c :: cs => .cons (vLevel_equiv_inst_r hEq c) (vLevel_listEquiv_map_inst_r hEq cs)

theorem vLevel_listEquiv_map_eval {ls1 ls2 : List VLevel} (hEq : VLevel.ListEquiv ls1 ls2)
    (v : Nat → Nat) :
    ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction hEq with
  | nil => rfl
  | cons h _ ih => simp [h v, ih]

theorem gSortCar_congr_lvl_uncond {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (hl : l1.Equiv l2) :
    gSortCar H bud env U v l1 = gSortCar H bud env U v l2 := by
  by_cases hB : InBound (l1.eval v)
  · exact gSortCar_congr_lvl H bud env U v hw1 hw2 hl hB
  · have hnz1 : l1.eval v ≠ 0 := fun hz => hB (hz ▸ H.inBound_zero)
    have hnz2 : l2.eval v ≠ 0 := by rw [← hl v]; exact hnz1
    have hB2 : ¬ InBound (l2.eval v) := by rw [← hl v]; exact hB
    unfold gSortCar
    rw [dite_eq_right hnz1, dite_eq_right hB, dite_eq_right hnz2, dite_eq_right hB2]

theorem gSort_congr_lvl_uncond {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (hl : l1.Equiv l2) :
    gSort H bud env U v l1 = gSort H bud env U v l2 := by
  have hL : encLvlSet H (fun l' => l1.Equiv l') = encLvlSet H (fun l' => l2.Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (VLevel.equiv_symm hl) h1,
       fun h2 => VLevel.equiv_trans hl h2⟩
  have hLs : encLvlSet H (fun l' => (VLevel.succ l1).Equiv l') =
      encLvlSet H (fun l' => (VLevel.succ l2).Equiv l') :=
    encLvlSet_ext H fun l' =>
      ⟨fun h1 => VLevel.equiv_trans (fun ρ => by simp [VLevel.eval, hl ρ]) h1,
       fun h2 => VLevel.equiv_trans (fun ρ => by simp [VLevel.eval, hl ρ]) h2⟩
  have hSyn : encKSet H (gSortSyn InBound bud env U v l1) =
      encKSet H (gSortSyn InBound bud env U v l2) := by
    rw [gSortSyn_congr_lvl InBound bud env U v hl]
  have hCar := gSortCar_congr_lvl_uncond H bud env U v hw1 hw2 hl
  have hNeut : ∀ φ, gNeut H bud env U v l1 φ = gNeut H bud env U v l2 φ := fun φ => by
    unfold gNeut; dsimp only; rw [hl v, hL]
  have hTy : ∀ φ, IsTySyn InBound bud env U v l1 (decKSet H φ) ↔
      IsTySyn InBound bud env U v l2 (decKSet H φ) := fun φ =>
    ⟨isTySyn_congr_lvl InBound bud env U v hl,
     isTySyn_congr_lvl InBound bud env U v (VLevel.equiv_symm hl)⟩
  unfold gSort; dsimp only
  have hRefl : H.rawLam (H.powerset (encBaseW H)) (fun φ =>
      @ite _ (IsTySyn InBound bud env U v l1 (decKSet H φ)) (Classical.propDecidable _)
        (gNeut H bud env U v l1 φ) (gNeut H bud env U v l1 (encKSet H fun _ _ => False))) =
      H.rawLam (H.powerset (encBaseW H)) (fun φ =>
      @ite _ (IsTySyn InBound bud env U v l2 (decKSet H φ)) (Classical.propDecidable _)
        (gNeut H bud env U v l2 φ) (gNeut H bud env U v l2 (encKSet H fun _ _ => False))) :=
    H.rawLam_congr fun φ _ => by
      by_cases h1 : IsTySyn InBound bud env U v l1 (decKSet H φ)
      · rw [ite_eq_left h1, ite_eq_left ((hTy φ).mp h1), hNeut]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((hTy φ).mpr h2)), hNeut]
  rw [hL, hLs, hSyn, hCar, hRefl, hNeut]

theorem gEval_instL_congr {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (M : VName → List VLevel → H.Val)
    (hCon : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M c ls1 = M c ls2)
    {ls1 ls2 : List VLevel} (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U)
    (hEq : VLevel.ListEquiv ls1 ls2) :
    ∀ (e : VExpr) (ρ : List H.Val),
      gEval H bud env U v M ρ (e.instL ls1) = gEval H bud env U v M ρ (e.instL ls2)
  | .bvar _, _ => rfl
  | .sort l, _ =>
    gSort_congr_lvl_uncond H bud env U v (VLevel.inst_wf l hw1) (VLevel.inst_wf l hw2)
      (vLevel_equiv_inst_r hEq l)
  | .const c cs, _ =>
    hCon
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hw1)
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hw2)
      (vLevel_listEquiv_map_inst_r hEq cs)
  | .app f a, ρ => by
    simp only [VExpr.instL, gEval]
    rw [gEval_instL_congr H bud env U v M hCon hw1 hw2 hEq f ρ,
      gEval_instL_congr H bud env U v M hCon hw1 hw2 hEq a ρ]
  | .lam A b, ρ => by
    simp only [VExpr.instL, gEval]
    rw [gEval_instL_congr H bud env U v M hCon hw1 hw2 hEq A ρ]
    exact gLam_congr H bud env U v fun x _ =>
      gEval_instL_congr H bud env U v M hCon hw1 hw2 hEq b (x :: ρ)
  | .forallE A B, ρ => by
    simp only [VExpr.instL, gEval]
    rw [gEval_instL_congr H bud env U v M hCon hw1 hw2 hEq A ρ]
    exact gPi_congr H bud env U v fun x _ =>
      gEval_instL_congr H bud env U v M hCon hw1 hw2 hEq B (x :: ρ)

/-- Canonical `VLevel.ListEquiv`-class representative for `ls` (invariant under `ListEquiv` via
`propext` on `Classical.choose`!). -/
@[expose] noncomputable def canonLevels (U : Nat) (ls : List VLevel) : List VLevel :=
  @dite _ (∃ ls', ls'.length = ls.length ∧ (∀ l ∈ ls', l.WF U) ∧ VLevel.ListEquiv ls ls')
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => ls)

theorem canonLevels_eq_wf {U : Nat} {ls1 ls2 : List VLevel}
    (hw1 : ∀ l ∈ ls1, l.WF U) (hEq : VLevel.ListEquiv ls1 ls2) :
    canonLevels U ls1 = canonLevels U ls2 := by
  have hLen : ls1.length = ls2.length := vLevel_listEquiv_length hEq
  have h1 : ∃ ls', ls'.length = ls1.length ∧ (∀ l ∈ ls', l.WF U) ∧ VLevel.ListEquiv ls1 ls' :=
    ⟨ls1, rfl, hw1, VLevel.listEquiv_refl ls1⟩
  have hPred : (fun ls' => ls'.length = ls1.length ∧ (∀ l ∈ ls', l.WF U) ∧
      VLevel.ListEquiv ls1 ls') =
      (fun ls' => ls'.length = ls2.length ∧ (∀ l ∈ ls', l.WF U) ∧
      VLevel.ListEquiv ls2 ls') := by
    funext ls'; apply propext
    exact ⟨fun ⟨a, b, c⟩ => ⟨a.trans hLen, b, VLevel.listEquiv_trans (VLevel.listEquiv_symm hEq) c⟩,
           fun ⟨a, b, c⟩ => ⟨a.trans hLen.symm, b, VLevel.listEquiv_trans hEq c⟩⟩
  have h2 : ∃ ls', ls'.length = ls2.length ∧ (∀ l ∈ ls', l.WF U) ∧ VLevel.ListEquiv ls2 ls' :=
    hPred ▸ h1
  unfold canonLevels
  rw [dite_eq_left h1, dite_eq_left h2]
  have hCh : ∀ {P Q : List VLevel → Prop} (hPQ : P = Q) (hp : ∃ x, P x) (hq : ∃ x, Q x),
      Classical.choose hp = Classical.choose hq := by
    intro P Q hPQ hp hq; subst hPQ; rfl
  exact hCh hPred h1 h2

theorem canonLevels_spec {U : Nat} {ls : List VLevel} (hw : ∀ l ∈ ls, l.WF U) :
    (canonLevels U ls).length = ls.length ∧
    (∀ l ∈ canonLevels U ls, l.WF U) ∧
    VLevel.ListEquiv ls (canonLevels U ls) := by
  have h1 : ∃ ls', ls'.length = ls.length ∧ (∀ l ∈ ls', l.WF U) ∧ VLevel.ListEquiv ls ls' :=
    ⟨ls, rfl, hw, VLevel.listEquiv_refl ls⟩
  unfold canonLevels; rw [dite_eq_left h1]
  exact Classical.choose_spec h1

/-- Syntax-directed 7-rule CIC typing with full 13-rule `IsDefEqB` conversion (`defeq`):
automatically yields `e.instL ls1 ≡ e.instL ls2 : T.instL ls1` at EVERY valuation `v` (including
`v i = 0`!), discharging `DefEqsSynInvB.const_ty_equiv` unconditionally! -/
inductive HasTypeSynB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → VExpr → VExpr → Prop where
  | bvar {Γ i A} : VLookup Γ i A → HasTypeSynB InBound bud env U v Γ (.bvar i) A
  | sort {Γ l} : l.WF U → InBound (l.eval v + 1) →
      HasTypeSynB InBound bud env U v Γ (.sort l) (.sort (.succ l))
  | const {Γ c ci ls} : env.constants c = some ci → ls.length = ci.uvars →
      (∀ l ∈ ls, l.WF U) → bud.okConst c (ls.map (VLevel.eval v)) →
      HasTypeSynB InBound bud env U v Γ (.const c ls) (ci.type.instL ls)
  | app {Γ f a A B} :
      HasTypeSynB InBound bud env U v Γ f (.forallE A B) →
      HasTypeSynB InBound bud env U v Γ a A →
      HasTypeSynB InBound bud env U v Γ (.app f a) (B.inst a 0)
  | lam {Γ A b B u} : InBound (u.eval v) →
      HasTypeSynB InBound bud env U v Γ A (.sort u) →
      HasTypeSynB InBound bud env U v (A :: Γ) b B →
      HasTypeSynB InBound bud env U v Γ (.lam A b) (.forallE A B)
  | forallE {Γ A B u w} : InBound (u.eval v) → InBound (w.eval v) →
      HasTypeSynB InBound bud env U v Γ A (.sort u) →
      HasTypeSynB InBound bud env U v (A :: Γ) B (.sort w) →
      HasTypeSynB InBound bud env U v Γ (.forallE A B) (.sort (.imax u w))
  | conv {Γ e A B u} : InBound (u.eval v) →
      IsDefEqB InBound bud env U v Γ A B (.sort u) →
      HasTypeSynB InBound bud env U v Γ e A →
      HasTypeSynB InBound bud env U v Γ e B

theorem HasTypeSynB.to_hasTypeB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e T : VExpr}
    (h : HasTypeSynB InBound bud env U v Γ e T) :
    HasTypeB InBound bud env U v Γ e T := by
  induction h with
  | bvar hl => exact .bvar hl
  | sort hw hB => exact .sortDF hw hw (VLevel.equiv_refl _) hB
  | const hc hl hw hok => exact .constDF hc hl hl hw hw (VLevel.listEquiv_refl _) hok
  | app _ _ ih1 ih2 => exact .appDF ih1 ih2
  | lam hB _ _ ih1 ih2 => exact .lamDF hB ih1 ih2
  | forallE hB1 hB2 _ _ ih1 ih2 => exact .forallEDF hB1 hB2 ih1 ih2
  | conv hB hAB _ ihe => exact .defeq hB hAB ihe

theorem HasTypeSynB.instL_equiv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U0 U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e T : VExpr} {ls1 ls2 : List VLevel}
    (hw1 : ∀ l ∈ ls1, l.WF U) (hw2 : ∀ l ∈ ls2, l.WF U) (hEq : VLevel.ListEquiv ls1 ls2)
    (h : HasTypeSynB InBound bud env U0 (fun i => (ls1.map (VLevel.eval v)).getD i 0) Γ e T) :
    IsDefEqB InBound bud env U v (Γ.map (·.instL ls1))
      (e.instL ls1) (e.instL ls2) (T.instL ls1) := by
  have hMap : ∀ cs : List VLevel,
      (cs.map (·.inst ls1)).map (VLevel.eval v) =
        cs.map (VLevel.eval (fun i => (ls1.map (VLevel.eval v)).getD i 0)) := fun cs => by
    rw [List.map_map]; exact List.map_congr_left fun l _ => vLevel_eval_inst_d v ls1 l
  induction h with
  | bvar hl => exact .bvar (hl.instL ls1)
  | sort _ hB =>
    exact .sortDF (VLevel.inst_wf _ hw1) (VLevel.inst_wf _ hw2) (vLevel_equiv_inst_r hEq _)
      (by rwa [vLevel_eval_inst_d])
  | const hc hl _ hok =>
    rw [VExpr.instL, VExpr.instL, VExpr.instL_instL]
    exact .constDF hc (by simp [hl]) (by simp [hl])
      (fun l hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; exact VLevel.inst_wf _ hw1)
      (fun l hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; exact VLevel.inst_wf _ hw2)
      (vLevel_listEquiv_map_inst_r hEq _) (by rwa [hMap])
  | app _ _ ih1 ih2 => simp only [VExpr.instL, VExpr.instL_inst]; exact .appDF ih1 ih2
  | lam hB _ _ ih1 ih2 =>
    simp only [VExpr.instL]; exact .lamDF (by rwa [vLevel_eval_inst_d]) ih1 ih2
  | forallE hB1 hB2 _ _ ih1 ih2 =>
    simp only [VExpr.instL]
    exact .forallEDF (by rwa [vLevel_eval_inst_d]) (by rwa [vLevel_eval_inst_d]) ih1 ih2
  | conv hB hAB _ ihe =>
    exact .defeq (by rwa [vLevel_eval_inst_d]) (isDefEqB_instL hw1 hAB) ihe

/-! ## 2. Environment Closure & `DefEqsSynInvB` Preservation Helpers -/

theorem envClosed_addConstRaw {env : Spec.VEnv} {name : VName} {uvars : Nat} {ty : VExpr}
    (hcl : env.Closed) (hwf : ty.WF uvars 0) :
    (env.addConstRaw name ⟨uvars, ty⟩).Closed := by
  refine ⟨fun c ci hc => ?_, hcl.2⟩
  simp only [Spec.VEnv.addConstRaw] at hc
  split at hc
  · injection hc with h; subst h; exact hwf
  · exact hcl.1 c ci hc

theorem envUsesOnlyDeclared_addConstRaw {env : Spec.VEnv} {name : VName} {ci : VConstant}
    (hUses : EnvUsesOnlyDeclared env)
    (hTyU : ci.type.hasConst (fun n => (env.constants n).isNone) = false) :
    EnvUsesOnlyDeclared (env.addConstRaw name ci) := by
  have hMono : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => ((env.addConstRaw name ci).constants n).isNone) = false := by
    intro e he; induction e with
    | bvar _ | sort _ => rfl
    | const c _ =>
      simp only [VExpr.hasConst, Spec.VEnv.addConstRaw] at he ⊢
      split
      · rfl
      · exact he
    | app f a ih1 ih2 | lam f a ih1 ih2 | forallE f a ih1 ih2 =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢; exact ⟨ih1 he.1, ih2 he.2⟩
  refine ⟨fun c ci' hc => ?_, fun df hd => ?_⟩
  · simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · injection hc with h; subst h; exact hMono _ hTyU
    · exact hMono _ (hUses.1 c ci' hc)
  · exact ⟨hMono _ (hUses.2 df hd).1, hMono _ (hUses.2 df hd).2.1, hMono _ (hUses.2 df hd).2.2⟩

theorem defEqsSynInvB_addConst_fresh {InBound : Nat → Prop} {bud bud' : VBudget}
    {env : Spec.VEnv} {name : VName} {uvars : Nat} {ty : VExpr}
    (hFresh : env.constants name = none)
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hCl' : (env.addConstRaw name ⟨uvars, ty⟩).Closed)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hNewTyEquiv : ∀ {ls1 ls2 U v},
      ls1.length = uvars → ls2.length = uvars →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      bud'.okConst name (ls1.map (VLevel.eval v)) →
      ∃ u, InBound (u.eval v) ∧
        IsDefEqB InBound bud' (env.addConstRaw name ⟨uvars, ty⟩) U v []
          (ty.instL ls1) (ty.instL ls2) (.sort u)) :
    DefEqsSynInvB InBound bud' (env.addConstRaw name ⟨uvars, ty⟩) := by
  let env' := env.addConstRaw name ⟨uvars, ty⟩
  have hle : env.LE env' := Spec.VEnv.le_addConstRaw hFresh
  have hAmb : AmbientExt bud env bud' env' := ⟨hle, hCl', hBudOldC, hBudOldD⟩
  refine ⟨?_, hSyn.no_sort, hSyn.no_forallE, hSyn.no_app, ?_, ?_, ?_⟩
  · intro df us hd hlen hok
    obtain ⟨h1, h2⟩ := hSyn.pi_inv df us hd hlen ((hBudOldD df us hd).mp hok)
    exact ⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h1 A B h
        ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hB⟩,
      fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h2 A B h
        ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hB⟩⟩
  · intro df us hd hlen hok
    obtain ⟨h1, h2⟩ := hSyn.const_ty df us hd hlen ((hBudOldD df us hd).mp hok)
    exact ⟨fun c ls h => let ⟨ci, hc, a, b, d⟩ := h1 c ls h; ⟨ci, hle.1 _ _ hc, a, b, d⟩,
           fun c ls h => let ⟨ci, hc, a, b, d⟩ := h2 c ls h; ⟨ci, hle.1 _ _ hc, a, b, d⟩⟩
  · intro df us hd hlen hok
    obtain ⟨h1, h2⟩ := hSyn.lam_ty df us hd hlen ((hBudOldD df us hd).mp hok)
    exact ⟨fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h1 A b h
        ⟨u, B, a, bu, eq, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hb⟩,
      fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h2 A b h
        ⟨u, B, a, bu, eq, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hb⟩⟩
  · intro c ci ls1 ls2 U v hc h1 h2 hw1 hw2 heq hok
    simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      exact hNewTyEquiv h1 h2 hw1 hw2 heq hok
    · obtain ⟨u, hBu, hd⟩ := hSyn.const_ty_equiv hc h1 h2 hw1 hw2 heq ((hBudOldC c ci _ hc).mp hok)
      exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hd⟩

theorem defEqsLamInvCastB_addConst_fresh {InBound : Nat → Prop} {bud bud' : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {name : VName} {ci : VConstant}
    (hFresh : env.constants name = none)
    (hBudOldC : ∀ c ci0 us, env.constants c = some ci0 → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hCl' : (env.addConstRaw name ci).Closed)
    (hLam : DefEqsLamInvCastB InBound bud env oc) :
    DefEqsLamInvCastB InBound bud' (env.addConstRaw name ci) oc := by
  have hAmb : AmbientExt bud env bud' (env.addConstRaw name ci) :=
    ⟨Spec.VEnv.le_addConstRaw hFresh, hCl', hBudOldC, hBudOldD⟩
  intro df us hd hlen hok
  obtain ⟨h1, h2⟩ := hLam df us hd hlen ((hBudOldD df us hd).mp hok)
  exact ⟨fun A b h => let ⟨u, B, bu, hA, hb⟩ := h1 A b h
      ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb hA, isDefEqCastB_mono_ambient hAmb hb⟩,
    fun A b h => let ⟨u, B, bu, hA, hb⟩ := h2 A b h
      ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb hA, isDefEqCastB_mono_ambient hAmb hb⟩⟩

/-! ## 3. General `ax` Combinator (`gEnvIndState_addAx`) -/

/-- General axiom extension combinator `gEnvIndState_addAx`:
extends `GEnvIndState H bud env` by ANY fresh well-typed axiom `name.{u_1..u_k} : ty` (including
`propext`, `Quot.sound`, `Classical.choice`, and arbitrary non-inductive-signature axioms!) via
Kripke reflection `gEffRefl`. -/
theorem gEnvIndState_addAx {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {name : VName} {uvars : Nat} {ty : VExpr}
    (hFresh : env.constants name = none) (hNeQuot : name ≠ vNameQuot)
    (hTyWF : ty.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = name → ty ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hTySort : ∀ us, us.length = uvars → bud'.okConst name us →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
    GEnvIndState H bud' (env.addConstRaw name ⟨uvars, ty⟩) := by
  let env' := env.addConstRaw name ⟨uvars, ty⟩
  have hle : env.LE env' := Spec.VEnv.le_addConstRaw hFresh
  have hCl' : env'.Closed := envClosed_addConstRaw S.closed hTyWF
  have hUses' : EnvUsesOnlyDeclared env' := envUsesOnlyDeclared_addConstRaw S.uses_only hTyUses
  have hAmb01 : AmbientExt bud env bud' env' := ⟨hle, hCl', hBudOldC, hBudOldD⟩
  have hSyn' : DefEqsSynInvB InBound bud' env' := by
    refine defEqsSynInvB_addConst_fresh hFresh hBudOldC hBudOldD hCl' S.syn_inv ?_
    intro ls1 ls2 U v h1 _ hw1 hw2 heq hok
    obtain ⟨u, _, hBu, hTy⟩ := hTySort (ls1.map (VLevel.eval v)) (by simp [h1]) hok
    refine ⟨u.inst ls1, by rwa [vLevel_eval_inst_d], ?_⟩
    exact isDefEqB_mono_ambient hAmb01 (by simpa [VExpr.instL] using hTy.instL_equiv hw1 hw2 heq)
  have hLam' : DefEqsLamInvCastB InBound bud' env' (fun _ _ _ _ _ _ => False) :=
    defEqsLamInvCastB_addConst_fresh hFresh hBudOldC hBudOldD hCl' S.lam_inv_cast
  refine ⟨hCl', hUses', hSyn', hLam', ?_⟩
  intro budA envA hAmb1A U v hvPos
  have hAmb0A : AmbientExt bud env budA envA := hAmb1A.trans hle hBudOldC hBudOldD
  obtain ⟨M, hM, hTag⟩ := S.ambient_model budA envA hAmb0A U v hvPos
  let valOf : List VLevel → H.Val := fun ls =>
    let lsC := canonLevels U ls
    let T := gEval H budA envA U v M [] (ty.instL lsC)
    let Q := fun Δ e =>
      IsDefEqB InBound budA envA U v Δ e (.const name lsC) (ty.instL lsC)
    gEffRefl H budA envA U v T (encKSet H Q)
  let M' : VName → List VLevel → H.Val := fun c ls => if c = name then valOf ls else M c ls
  have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls := by
    intro c ci hc ls; have hne : c ≠ name := fun h => by subst h; rw [hFresh] at hc; cases hc
    simp [M', hne]
  have hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M' c ls1 = M' c ls2 := by
    intro c ls1 ls2 hw1 hw2 heq
    by_cases hc : c = name
    · subst hc; simp only [M', ↓reduceIte, valOf]; rw [canonLevels_eq_wf hw1 heq]
    · simp only [M', hc, ↓reduceIte]; exact hTag.const_congr_all hw1 hw2 heq
  have hM0' := hM.update_fresh S.uses_only hAgree
  have hTag0' := hTag.update_fresh H S.uses_only hAgree hConM'
  have hAgreeP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
    intro c ls h; cases hc : env.constants c with
    | none => simp [hc] at h | some ci => exact hAgree c ci hc ls
  refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq, ?_, hM0'.defeq_ok⟩,
    ⟨hConM', ?_, ?_, ?_⟩⟩
  · intro c ci ls hc hlen hwf hokA
    simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      have hcA : envA.constants name = some ⟨uvars, ty⟩ :=
        hAmb1A.env_le.1 _ _ (by simp [Spec.VEnv.addConstRaw])
      have hok1 : bud'.okConst name (ls.map (VLevel.eval v)) :=
        (hAmb1A.const_iff name ⟨uvars, ty⟩ _ (by simp [Spec.VEnv.addConstRaw])).mp hokA
      obtain ⟨u, _, hBu0, hTy0⟩ := hTySort (ls.map (VLevel.eval v)) (by simp [hlen]) hok1
      obtain ⟨hLenC, hWfC, hEqC⟩ := canonLevels_spec hwf
      have hMapC : (canonLevels U ls).map (VLevel.eval v) = ls.map (VLevel.eval v) :=
        (vLevel_listEquiv_map_eval hEqC v).symm
      have hTyL : HasTypeB InBound bud env U v [] (ty.instL ls) (.sort (u.inst ls)) := by
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hwf hTy0.to_hasTypeB
      have hTyLC : HasTypeB InBound bud env U v []
          (ty.instL (canonLevels U ls)) (.sort (u.inst (canonLevels U ls))) := by
        have hTy0' : HasTypeB InBound bud env uvars
            (fun i => ((canonLevels U ls).map (VLevel.eval v)).getD i 0) [] ty (.sort u) := by
          rw [hMapC]; exact hTy0.to_hasTypeB
        simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hWfC hTy0'
      have hwu : (u.inst ls).WF U := VLevel.inst_wf u hwf
      have hwuC : (u.inst (canonLevels U ls)).WF U := VLevel.inst_wf u hWfC
      have hBu : InBound ((u.inst ls).eval v) := by rwa [vLevel_eval_inst_d v ls u]
      have hBuC : InBound ((u.inst (canonLevels U ls)).eval v) := by
        rw [← (vLevel_equiv_inst_r hEqC u) v]; exact hBu
      obtain ⟨_, _, hMemT, hGTT⟩ :=
        gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hTyL .nil
      simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwu hBu] at hMemT
      obtain ⟨_, hRelT, _, hPiT, _⟩ :=
        gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hTyL .nil
      simp only [gSpineRel, gEval, gEffRel_gSort H budA envA U v hwu hBu hMemT] at hRelT
      have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hclTyLC : (ty.instL (canonLevels U ls)).ClosedN 0 := VExpr.closedN_instL hTyWF.2
      have hTyU : (ty.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hTyUses
      have hEvEqM := gEval_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU
      have hEvEqC := gEval_instL_congr H budA envA U v M hTag.const_congr_all hWfC hwf
        (VLevel.listEquiv_symm hEqC) ty []
      have hGT_T : GTypeSem H budA envA U v M' [] (ty.instL ls) :=
        (gTypeSem_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU).mpr
          (hGTT (u.inst ls) hwu hBu hMemT).1
      have hSp_T : ∀ Δ, gSpineSyn H budA envA U v M' [] (ty.instL ls) Δ [] := by
        intro Δ
        apply (gSpineSyn_congr_M H budA envA U v hAgreeP (ty.instL ls) [] Δ [] hTyU).mpr
        have hSp0 : gSpineSyn H budA envA U v M [] (ty.instL ls) [] [] := by
          cases hTyEq : ty.instL ls with
          | forallE A B => rw [← hTyEq]; exact hPiT (u.inst ls) hwu hBu hMemT A B hTyEq
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
            simpa [gSpineSyn, hTyEq] using hRelT
        have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmb1A.envA_closed hvPos
          hclTyL (hGTT (u.inst ls) hwu hBu hMemT).1 (pre := Δ) (.refl (Δ ++ [])) hSp0
        simpa [VExpr.liftN_closed hclTyL] using hW
      let lsC := canonLevels U ls
      let T := gEval H budA envA U v M [] (ty.instL lsC)
      let Q : List VExpr → VExpr → Prop := fun Δ e =>
        IsDefEqB InBound budA envA U v Δ e (.const name lsC) (ty.instL lsC)
      have hMemTC : H.mem T (gSortCar H budA envA U v (u.inst ls)) := by
        dsimp only [T, lsC]; rw [hEvEqC]; exact hMemT
      have hGisT : IsGType H budA envA U v T := isGType_of_mem_gSortCar H budA envA U v hBu hMemTC
      obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTySyn, _, _, _, _, hreflT⟩ :=
        mem_gSortCar_isGTypeAt H budA envA U v hMemTC
      have hSynTC : ∀ Δ, decKSet H synT Δ (ty.instL lsC) := by
        intro Δ
        obtain ⟨_, hRelC, _, _, _⟩ :=
          gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hTyLC (Δ := []) .nil
        have hMemC' : H.mem (gEval H budA envA U v M [] (ty.instL lsC))
            (gSortCar H budA envA U v (u.inst lsC)) := by
          have := (gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hTyLC .nil).2.2.1
          simpa [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwuC hBuC] using this
        have hRelC' : decKSet H (gSyn H T) [] (ty.instL lsC) := by
          simp only [gSpineRel, gEval] at hRelC
          rw [gEffRel_gSort H budA envA U v hwuC hBuC hMemC', instSub_closed hclTyLC] at hRelC
          exact hRelC
        rw [hTeq, gSyn_gType] at hRelC'
        have hW := hTySyn.2.1 [] Δ (ty.instL lsC) hRelC'
        have hcl0 : (ty.instL lsC).ClosedN 0 := hclTyLC
        rw [VExpr.liftN_closed hcl0] at hW
        simpa using hW
      have hQ_tm : IsTmSyn InBound budA envA U v (decKSet H synT) Q :=
        ⟨fun Δ _ he => ⟨ty.instL lsC, hSynTC Δ, IsDefEqB.refl_l he⟩,
         fun _ pre _ he => by
           have hw := IsDefEqB.weakenN (Δ := pre) hAmb1A.envA_closed he
           have hcl0 : (ty.instL lsC).ClosedN 0 := hclTyLC
           have hL0 := VExpr.liftN_closed (n := pre.length) (k := 0) hcl0
           simpa [Q, VExpr.liftN, hL0] using hw,
         fun _ _ _ hcc he => isDefEqB_ctxConvB hAmb1A.envA_closed hcc he,
         fun Δ _ _ he1 he2 A hA =>
           (hTySyn.2.2.2.1 Δ (ty.instL lsC) A (hSynTC Δ) hA).transfer_isDefEqB hBu
             (.trans he1 (.symm he2)),
         fun Δ _ _ he1 ⟨A, hA, h12⟩ =>
           .trans (.symm ((hTySyn.2.2.2.1 Δ A (ty.instL lsC) hA (hSynTC Δ)).transfer_isDefEqB hBu
             h12)) he1⟩
      have hQeq : decKSet H (encKSet H Q) = Q := by
        funext Δ e; exact propext (decKSet_encKSet H Q Δ e)
      have hValMem : H.mem (valOf ls) (gEffCar H budA envA U v T) :=
        gEffRefl_mem H budA envA U v hAmb1A.envA_closed hvPos (encKSet_mem_powerset H Q)
      have hValRel : ∀ Δ, gEffRel H budA envA U v T (valOf ls) Δ (.const name ls) := by
        intro Δ
        change gEffRel H budA envA U v T (gEffRefl H budA envA U v T (encKSet H Q)) Δ _
        rw [gEffRel_of_isGType H budA envA U v hGisT, gEffRefl_of_isGType H budA envA U v hGisT,
          hTeq, gRelMap_gType, gReflMap_gType]
        have hConstEq : Q Δ (.const name ls) := by
          have hokC : budA.okConst name (lsC.map (VLevel.eval v)) := by rw [hMapC]; exact hokA
          exact .symm (.constDF hcA (hLenC.trans hlen) hlen hWfC hwf
            (VLevel.listEquiv_symm hEqC) hokC)
        exact (hreflT (encKSet H Q) (encKSet_mem_powerset H Q)).2 (hQeq.symm ▸ hQ_tm) Δ _
          ((decKSet_encKSet H Q Δ _).mpr hConstEq)
      simp only [M', ↓reduceIte, hEvEqM, ← hEvEqC]
      exact ⟨⟨u.inst ls, hwu, hBu, hMemTC⟩, hGT_T, hValMem, hSp_T, hValRel⟩
    · exact hM0'.const_ok hc hlen hwf hokA
  · intro decl d hd ls argVals w hc hww hBw hmem
    simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heq; injection hc with hci
      exact False.elim (hNotIndTy decl d hd heq (VConstant.mk.inj hci).2)
    · exact hTag0'.ind_head_ne hc hww hBw hmem
  · intro u αv rv hc hwu hBu hα hr
    simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heq; exact False.elim (hNeQuot heq.symm)
    · exact hTag0'.quot_tag hc hwu hBu hα hr
  · intro decl d hd us1 us2 args1 args2 w1 w2 hc hw1 hw2 hww1 hBw1 hww2 hBw2
      hm1s hm2s ha1 ha2 heq
    simp only [Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqN; injection hc with hci
      exact False.elim (hNotIndTy decl d hd heqN (VConstant.mk.inj hci).2)
    · exact hTag0'.ind_inj_sem hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1s hm2s ha1 ha2 heq

/-! ## 4. General `thm` & `opaque` Combinators (`gEnvIndState_addThm`, `gEnvIndState_addOpaque`) -/

/-- General theorem extension combinator `gEnvIndState_addThm`:
extends `GEnvIndState H bud env` by ANY fresh theorem `name.{u_1..u_k} : ty := val` (with NO delta
defeq added). -/
theorem gEnvIndState_addThm {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {name : VName} {uvars : Nat} {ty val : VExpr}
    (hFresh : env.constants name = none) (hNeQuot : name ≠ vNameQuot)
    (hTyWF : ty.WF uvars 0) (_hValWF : val.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (_hValUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = name → ty ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (_hValTy : ∀ us, us.length = uvars → bud'.okConst name us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty)
    (hTySort : ∀ us, us.length = uvars → bud'.okConst name us →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
    GEnvIndState H bud' (env.addConstRaw name ⟨uvars, ty⟩) :=
  gEnvIndState_addAx S hFresh hNeQuot hTyWF hTyUses hNotIndTy hBudOldC hBudOldD hTySort

/-- General opaque extension combinator `gEnvIndState_addOpaque`:
extends `GEnvIndState H bud env` by ANY fresh opaque constant `name.{u_1..u_k} : ty := val`
(no delta defeq added). -/
theorem gEnvIndState_addOpaque {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {name : VName} {uvars : Nat} {ty val : VExpr}
    (hFresh : env.constants name = none) (hNeQuot : name ≠ vNameQuot)
    (hTyWF : ty.WF uvars 0) (hValWF : val.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = name → ty ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
    (hValTy : ∀ us, us.length = uvars → bud'.okConst name us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty)
    (hTySort : ∀ us, us.length = uvars → bud'.okConst name us →
      ∃ u, u.WF uvars ∧ InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound bud env uvars (fun i => us.getD i 0) [] ty (.sort u)) :
    GEnvIndState H bud' (env.addConstRaw name ⟨uvars, ty⟩) :=
  gEnvIndState_addThm S hFresh hNeQuot hTyWF hValWF hTyUses hValUses hNotIndTy hBudOldC hBudOldD
    hValTy hTySort

/-! ## 5. General Universe-Polymorphic `defn` Combinator (`gEnvIndState_addDefn`) -/

/-- Syntactic RHS side-condition for adding a delta defeq `⟨uvars, .const name params, val, ty⟩`
into `DefEqsSynInvB`: forbids `.sort`/`.forallE`/`.app` heads on `val`, checks `.const` head
against `env.constants`, and checks `.lam` head via `HasTypeB`. -/
@[expose] def DefnRhsSynOk (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (uvars : Nat) (okDf : List Nat → Prop) (val ty : VExpr) : Prop :=
  (∀ l, val ≠ .sort l) ∧
  (∀ A B, val ≠ .forallE A B) ∧
  (∀ f a, val ≠ .app f a) ∧
  (∀ us, us.length = uvars → okDf us →
    (∀ c ls, val = .const c ls →
      ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧
        (∀ l ∈ ls, l.WF uvars) ∧ ty = ci.type.instL ls) ∧
    (∀ A b, val = .lam A b →
      let v0 := fun i => us.getD i 0
      ∃ u B, u.WF uvars ∧ InBound (u.eval v0) ∧ ty = .forallE A B ∧
        HasTypeB InBound bud env uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud env uvars v0 [A] b B))

/-- 1-line helper proving `DefnRhsSynOk` for ANY `.lam A b` definition body (e.g. `myId`)! -/
theorem defnRhsSynOk_lam {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {uvars : Nat} {okDf : List Nat → Prop} {A b B : VExpr}
    (hLam : ∀ us, us.length = uvars → okDf us →
      let v0 := fun i => us.getD i 0
      ∃ u, u.WF uvars ∧ InBound (u.eval v0) ∧
        HasTypeB InBound bud env uvars v0 [] A (.sort u) ∧
        HasTypeB InBound bud env uvars v0 [A] b B) :
    DefnRhsSynOk InBound bud env uvars okDf (.lam A b) (.forallE A B) :=
  ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
   fun us hlen hok =>
     ⟨(fun _ _ h => nomatch h),
      fun A' b' h => by
        injection h with hA hb; subst hA; subst hb
        obtain ⟨u, hwu, hBu, hAt, hbt⟩ := hLam us hlen hok
        exact ⟨u, B, hwu, hBu, rfl, hAt, hbt⟩⟩⟩

/-- General universe-polymorphic `defn` extension combinator `gEnvIndState_addDefn`:
extends `GEnvIndState H bud env` by `(env.addConstRaw name ⟨uvars, ty⟩).addDefEq df` where
`df = ⟨uvars, .const name (VLevel.params uvars), val, ty⟩`, discharging ALL `const_ok` and
ALL 10 `defeq_ok` obligations in `GEnvModel` PLUS full `DefEqsSynInvB` and `DefEqsLamInvCastB`! -/
theorem gEnvIndState_addDefn {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {name : VName} {uvars : Nat} {ty val : VExpr}
    (hFresh : env.constants name = none) (hNeQuot : name ≠ vNameQuot)
    (hTyWF : ty.WF uvars 0) (hValWF : val.WF uvars 0)
    (hTyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = name → ty ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hBudOldC : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us))
    (hBudOldD : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us))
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
    GEnvIndState H bud'
      ((env.addConstRaw name ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const name (VLevel.params uvars), val, ty⟩) := by
  let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
  let env1 := env.addConstRaw name ⟨uvars, ty⟩
  let env' := env1.addDefEq dfNew
  have hle : env.LE env' := ⟨(Spec.VEnv.le_addConstRaw hFresh).1, fun _ hd => Or.inl hd⟩
  have hParamsWF : ∀ l ∈ VLevel.params uvars, l.WF uvars := by
    intro l hl
    simp only [VLevel.params, List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl; exact hi
  have hCl1 : env1.Closed := envClosed_addConstRaw S.closed hTyWF
  have hCl' : env'.Closed := by
    refine ⟨hCl1.1, fun df hd => ?_⟩
    rcases hd with hd0 | rfl
    · exact S.closed.2 df hd0
    · exact ⟨⟨hParamsWF, trivial⟩, hValWF, hTyWF⟩
  have hUses1 : EnvUsesOnlyDeclared env1 := envUsesOnlyDeclared_addConstRaw S.uses_only hTyUses
  have hMono1 : ∀ e : VExpr, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (fun n => (env1.constants n).isNone) = false := by
    intro e he; induction e with
    | bvar _ | sort _ => rfl
    | const c _ =>
      simp only [VExpr.hasConst, env1, Spec.VEnv.addConstRaw] at he ⊢
      split
      · rfl
      · exact he
    | app f a ih1 ih2 | lam f a ih1 ih2 | forallE f a ih1 ih2 =>
      simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢; exact ⟨ih1 he.1, ih2 he.2⟩
  have hUses' : EnvUsesOnlyDeclared env' := by
    refine ⟨hUses1.1, fun df hd => ?_⟩
    rcases hd with hd0 | rfl
    · exact hUses1.2 df hd0
    · exact ⟨by simp [dfNew, VExpr.hasConst, env', Spec.VEnv.addDefEq, env1, Spec.VEnv.addConstRaw],
             hMono1 _ hValUses, hMono1 _ hTyUses⟩
  have hAmb01 : AmbientExt bud env bud' env' := ⟨hle, hCl', hBudOldC, hBudOldD⟩
  have hSyn1 : DefEqsSynInvB InBound bud' env1 := by
    refine defEqsSynInvB_addConst_fresh hFresh hBudOldC hBudOldD hCl1 S.syn_inv ?_
    intro ls1 ls2 U v h1 _ hw1 hw2 heq hok
    obtain ⟨u, _, hBu, hTy⟩ := hTySort (ls1.map (VLevel.eval v)) (by simp [h1]) (Or.inl hok)
    have hAmb1 : AmbientExt bud env bud' env1 :=
      ⟨Spec.VEnv.le_addConstRaw hFresh, hCl1, hBudOldC, hBudOldD⟩
    exact ⟨u.inst ls1, by rwa [vLevel_eval_inst_d],
      isDefEqB_mono_ambient hAmb1 (by simpa [VExpr.instL] using hTy.instL_equiv hw1 hw2 heq)⟩
  have hAmb1' : AmbientExt bud' env1 bud' env' :=
    ⟨⟨fun _ _ hc => hc, fun _ hd => Or.inl hd⟩, hCl',
     fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  have hLift1 : ∀ {U v Γ e1 e2 T},
      IsDefEqB InBound bud' env1 U v Γ e1 e2 T → IsDefEqB InBound bud' env' U v Γ e1 e2 T :=
    fun h => isDefEqB_mono_ambient hAmb1' h
  have hSyn' : DefEqsSynInvB InBound bud' env' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro df us hd hlen hok
      rcases hd with hd0 | rfl
      · obtain ⟨h1, h2⟩ := hSyn1.pi_inv df us hd0 hlen hok
        exact ⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h1 A B h;
            ⟨uA, uB, b1, b2, hLift1 hA, hLift1 hB⟩,
          fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h2 A B h;
            ⟨uA, uB, b1, b2, hLift1 hA, hLift1 hB⟩⟩
      · exact ⟨(fun _ _ h => nomatch h), fun A B h => False.elim (hRhsSyn.2.1 A B h)⟩
    · intro df hd
      rcases hd with hd0 | rfl
      · exact hSyn1.no_sort df hd0
      · exact ⟨(fun _ h => nomatch h), hRhsSyn.1⟩
    · intro df hd
      rcases hd with hd0 | rfl
      · exact hSyn1.no_forallE df hd0
      · exact ⟨(fun _ _ h => nomatch h), hRhsSyn.2.1⟩
    · intro df hd
      rcases hd with hd0 | rfl
      · exact hSyn1.no_app df hd0
      · exact ⟨(fun _ _ h => nomatch h), hRhsSyn.2.2.1⟩
    · intro df us hd hlen hok
      rcases hd with hd0 | rfl
      · exact hSyn1.const_ty df us hd0 hlen hok
      · refine ⟨fun c ls h => ?_, fun c ls h => ?_⟩
        · injection h with hc hls; subst hc; subst hls
          refine ⟨⟨uvars, ty⟩, by simp [env', Spec.VEnv.addDefEq, env1, Spec.VEnv.addConstRaw],
            by simp [VLevel.params], hParamsWF, (VExpr.instL_id hTyWF.1).symm⟩
        · obtain ⟨ci, hc, a, b, d⟩ := (hRhsSyn.2.2.2 us hlen hok).1 c ls h
          exact ⟨ci, hle.1 _ _ hc, a, b, d⟩
    · intro df us hd hlen hok
      rcases hd with hd0 | rfl
      · obtain ⟨h1, h2⟩ := hSyn1.lam_ty df us hd0 hlen hok
        exact ⟨fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h1 A b h;
            ⟨u, B, a, bu, eq, hLift1 hA, hLift1 hb⟩,
          fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h2 A b h;
            ⟨u, B, a, bu, eq, hLift1 hA, hLift1 hb⟩⟩
      · refine ⟨(fun _ _ h => nomatch h), fun A b h => ?_⟩
        obtain ⟨u, B, hwu, hBu, hEqT, hA, hb⟩ := (hRhsSyn.2.2.2 us hlen hok).2 A b h
        exact ⟨u, B, hwu, hBu, hEqT, isDefEqB_mono_ambient hAmb01 hA,
          isDefEqB_mono_ambient hAmb01 hb⟩
    · intro c ci ls1 ls2 U v hc h1 h2 hw1 hw2 heq hok
      obtain ⟨u, hBu, hd⟩ := hSyn1.const_ty_equiv hc h1 h2 hw1 hw2 heq hok
      exact ⟨u, hBu, hLift1 hd⟩
  have hLam' : DefEqsLamInvCastB InBound bud' env' (fun _ _ _ _ _ _ => False) := by
    intro df us hd hlen hok
    rcases hd with hd0 | rfl
    · obtain ⟨h1, h2⟩ := S.lam_inv_cast df us hd0 hlen ((hBudOldD df us hd0).mp hok)
      exact ⟨fun A b h => let ⟨u, B, bu, hA, hb⟩ := h1 A b h;
          ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb01 hA, isDefEqCastB_mono_ambient hAmb01 hb⟩,
        fun A b h => let ⟨u, B, bu, hA, hb⟩ := h2 A b h;
          ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb01 hA, isDefEqCastB_mono_ambient hAmb01 hb⟩⟩
    · refine ⟨(fun _ _ h => nomatch h), fun A b h => ?_⟩
      obtain ⟨u, B, _, hBu, _, hA, hb⟩ := (hRhsSyn.2.2.2 us hlen hok).2 A b h
      exact ⟨u, B, hBu, isDefEqB_to_isDefEqCastB (isDefEqB_mono_ambient hAmb01 hA),
        isDefEqB_to_isDefEqCastB (isDefEqB_mono_ambient hAmb01 hb)⟩
  refine ⟨hCl', hUses', hSyn', hLam', ?_⟩
  intro budA envA hAmb1A U v hvPos
  have hAmb0A : AmbientExt bud env budA envA := hAmb1A.trans hle hBudOldC hBudOldD
  obtain ⟨M, hM, hTag⟩ := S.ambient_model budA envA hAmb0A U v hvPos
  let M' : VName → List VLevel → H.Val := fun c ls =>
    if c = name then gEval H budA envA U v M [] (val.instL ls) else M c ls
  have hAgree : ∀ c ci, env.constants c = some ci → ∀ ls, M' c ls = M c ls := by
    intro c ci hc ls; have hne : c ≠ name := fun h => by subst h; rw [hFresh] at hc; cases hc
    simp [M', hne]
  have hConM' : ∀ {c : VName} {ls1 ls2 : List VLevel},
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) → VLevel.ListEquiv ls1 ls2 →
      M' c ls1 = M' c ls2 := by
    intro c ls1 ls2 hw1 hw2 heq
    by_cases hc : c = name
    · subst hc; simp only [M', ↓reduceIte]
      exact gEval_instL_congr H budA envA U v M hTag.const_congr_all hw1 hw2 heq val []
    · simp only [M', hc, ↓reduceIte]; exact hTag.const_congr_all hw1 hw2 heq
  have hM0' := hM.update_fresh S.uses_only hAgree
  have hTag0' := hTag.update_fresh H S.uses_only hAgree hConM'
  have hAgreeP : ∀ c ls, (env.constants c).isNone = false → M' c ls = M c ls := by
    intro c ls h; cases hc : env.constants c with
    | none => simp [hc] at h | some ci => exact hAgree c ci hc ls
  have hParamsInst : ∀ (ls : List VLevel), ls.length = uvars →
      (VLevel.params uvars).map (·.inst ls) = ls := by
    intro ls hlen
    apply List.ext_getElem (by simp [VLevel.params, hlen])
    intro i hi1 hi2
    simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  -- Shared semantic+gluing bundle for `(val.instL ls, ty.instL ls)` under `okConst ∨ okDefEq`:
  have hValSpec : ∀ (ls : List VLevel), ls.length = uvars → (∀ l ∈ ls, l.WF U) →
      (bud'.okConst name (ls.map (VLevel.eval v)) ∨
        bud'.okDefEq dfNew (ls.map (VLevel.eval v))) →
      let tyL := ty.instL ls
      let valL := val.instL ls
      (∃ u, u.WF U ∧ InBound (u.eval v) ∧
        H.mem (gEval H budA envA U v M' [] tyL) (gSortCar H budA envA U v u)) ∧
      GTypeSem H budA envA U v M' [] tyL ∧
      H.mem (gEval H budA envA U v M' [] valL)
        (gEffCar H budA envA U v (gEval H budA envA U v M' [] tyL)) ∧
      (∀ l, l.WF U → InBound (l.eval v) →
        H.mem (gEval H budA envA U v M' [] valL) (gSortCar H budA envA U v l) →
        GTypeSem H budA envA U v M' [] valL) ∧
      (∀ Δ, gSpineSyn H budA envA U v M' [] tyL Δ []) ∧
      (∀ Δ, gEffRel H budA envA U v (gEval H budA envA U v M' [] tyL)
        (gEval H budA envA U v M' [] valL) Δ valL) := by
    intro ls hlen hwf hok
    have hValB : HasTypeB InBound bud env U v [] (val.instL ls) (ty.instL ls) :=
      isDefEqB_instL hwf (hValTy (ls.map (VLevel.eval v)) (by simp [hlen]) hok)
    obtain ⟨u, _, hBu0, hTyS0⟩ := hTySort (ls.map (VLevel.eval v)) (by simp [hlen]) hok
    have hTyB : HasTypeB InBound bud env U v [] (ty.instL ls) (.sort (u.inst ls)) := by
      simpa [HasTypeB, VExpr.instL] using isDefEqB_instL hwf hTyS0.to_hasTypeB
    have hwu : (u.inst ls).WF U := VLevel.inst_wf u hwf
    have hBu : InBound ((u.inst ls).eval v) := by rwa [vLevel_eval_inst_d v ls u]
    have hTyU : (ty.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact hTyUses
    have hValU : (val.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
      rw [vExpr_hasConst_instL]; exact hValUses
    have hEvT := gEval_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU
    have hEvV := gEval_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU
    obtain ⟨_, _, hMemT, hGTT⟩ :=
      gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hTyB .nil
    simp only [gSpineCar, gEval, gEffCar_gSort H budA envA U v hwu hBu] at hMemT
    obtain ⟨_, hGT_T0, hMemV, hGTV⟩ :=
      gEval_sound_sem_on H budA envA bud env U v hAmb0A hvPos hM hValB .nil
    have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
    rw [gSpineCar_of_isGType H budA envA U v M hGisT] at hMemV
    obtain ⟨hSpT0, hRelV0, _, _, _⟩ :=
      gEval_sound_rel_on H budA envA bud env U v hAmb0A hvPos hM hValB .nil
    rw [gSpineRel_of_isGType H budA envA U v M hGisT,
      instSub_closed (VExpr.closedN_instL hValWF.2)] at hRelV0
    have hclTyL : (ty.instL ls).ClosedN 0 := VExpr.closedN_instL hTyWF.2
    have hclValL : (val.instL ls).ClosedN 0 := VExpr.closedN_instL hValWF.2
    refine ⟨⟨u.inst ls, hwu, hBu, by rwa [hEvT]⟩,
      (gTypeSem_congr_M H budA envA U v hAgreeP (ty.instL ls) [] hTyU).mpr hGT_T0,
      by rwa [hEvT, hEvV],
      fun l hwl hBl hml => (gTypeSem_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU).mpr
        (hGTV l hwl hBl (by rwa [← hEvV])).1,
      fun Δ => (gSpineSyn_congr_M H budA envA U v hAgreeP (ty.instL ls) [] Δ [] hTyU).mpr (by
        have hW := gSpineSyn_weaken_ctxConv H budA envA U v M hAmb1A.envA_closed hvPos hclTyL
          hGT_T0 (pre := Δ) (.refl (Δ ++ [])) hSpT0
        simpa [VExpr.liftN_closed hclTyL] using hW),
      fun Δ => ?_⟩
    rw [hEvT, hEvV]
    have hGtT := mem_gSortCar_isGTypeAt H budA envA U v hMemT
    rw [gEffRel_of_isGType H budA envA U v hGisT] at hRelV0 ⊢
    obtain ⟨_, _, _, synT, carT, relT, _, _, hTeq, _, _, _, _, _, _, hrelS, _⟩ := hGtT
    rw [hTeq, gRelMap_gType] at hRelV0 ⊢
    rw [gEffCar_of_isGType H budA envA U v hGisT, hTeq, gCar_gType] at hMemV
    have hW := (hrelS _ hMemV).2.2.1 [] Δ (val.instL ls) hRelV0
    simpa [VExpr.liftN_closed hclValL] using hW
  refine ⟨M', ⟨fun _ _ _ hw1 hw2 heq _ => hConM' hw1 hw2 heq, ?_, ?_⟩,
    ⟨hConM', ?_, ?_, ?_⟩⟩
  · intro c ci ls hc hlen hwf hokA
    simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqC; rcases heqC.symm with rfl; injection hc with hci; subst hci
      have hok1 : bud'.okConst name (ls.map (VLevel.eval v)) :=
        (hAmb1A.const_iff name ⟨uvars, ty⟩ _
          (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw])).mp hokA
      have hokDfA : budA.okDefEq dfNew (ls.map (VLevel.eval v)) :=
        (hAmb1A.defeq_iff dfNew _ (Or.inr rfl)).mpr
          (hConstImpDf (ls.map (VLevel.eval v)) (by simp [hlen]) hok1)
      obtain ⟨hSort, hGT, hMemV, _, hSpT, hRelV⟩ := hValSpec ls hlen hwf (Or.inl hok1)
      have hValU : (val.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hValUses
      have hEvV : gEval H budA envA U v M' [] (val.instL ls) = M' name ls := by
        simp only [M', ↓reduceIte]
        exact gEval_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU
      rw [hEvV] at hMemV hRelV
      refine ⟨hSort, hGT, hMemV, hSpT, fun Δ => ?_⟩
      obtain ⟨u, _, hBu, hMemT⟩ := hSort
      have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
      have hEx : IsDefEqB InBound budA envA U v Δ (.const name ls) (val.instL ls)
          (ty.instL ls) := by
        have h1 := IsDefEqB.extra (InBound := InBound) (bud := budA) (env := envA) (U := U)
          (v := v) (Γ := Δ) (hAmb1A.env_le.2 dfNew (Or.inr rfl)) hlen hwf hokDfA
        simpa [dfNew, VExpr.instL, hParamsInst ls hlen] using h1
      have hRelC := gSpineRel_closed_isDefEqB H budA envA U v M' hAmb1A.envA_closed hvPos
        (VExpr.closedN_instL hTyWF.2) hGT
        (by rw [gSpineCar_of_isGType H budA envA U v M' hGisT]; exact hMemV)
        (hSpT Δ)
        (by rw [gSpineRel_of_isGType H budA envA U v M' hGisT]; exact hRelV Δ)
        (by rw [instSub_closed (VExpr.closedN_instL hTyWF.2)]; exact .symm hEx)
      rwa [gSpineRel_of_isGType H budA envA U v M' hGisT] at hRelC
    · exact hM0'.const_ok hc hlen hwf hokA
  · intro df ls hd hlen hwf hokA
    rcases hd with hd0 | rfl
    · exact hM0'.defeq_ok hd0 hlen hwf hokA
    · have hok1 : bud'.okDefEq dfNew (ls.map (VLevel.eval v)) :=
        (hAmb1A.defeq_iff dfNew _ (Or.inr rfl)).mp hokA
      obtain ⟨hSort, hGT, hMemV, hGTV, hSpT, hRelV⟩ := hValSpec ls hlen hwf (Or.inr hok1)
      have hLhsEq : dfNew.lhs.instL ls = .const name ls := by
        simp [dfNew, VExpr.instL, hParamsInst ls hlen]
      have hValU : (val.instL ls).hasConst (fun n => (env.constants n).isNone) = false := by
        rw [vExpr_hasConst_instL]; exact hValUses
      have hEvEq : gEval H budA envA U v M' [] (dfNew.lhs.instL ls) =
          gEval H budA envA U v M' [] (dfNew.rhs.instL ls) := by
        rw [hLhsEq]; simp only [dfNew, gEval, M', ↓reduceIte]
        exact (gEval_congr_M H budA envA U v hAgreeP (val.instL ls) [] hValU).symm
      refine ⟨hEvEq, hSort, hGT, hEvEq.symm ▸ hMemV, fun l hwl hBl hml => ?_,
        (fun A B hEq => by rw [hLhsEq] at hEq; cases hEq),
        (fun A B hEq => False.elim (by
          cases val with
          | forallE _ _ => exact hRhsSyn.2.1 _ _ rfl
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => simp [VExpr.instL] at hEq)),
        hSpT, fun Δ => ?_, hRelV⟩
      · have hGTv := hGTV l hwl hBl (hEvEq ▸ hml)
        rw [hLhsEq] at hml ⊢
        exact ⟨⟨l, hwl, hBl, hml⟩, hGTv⟩
      · obtain ⟨u, _, hBu, hMemT⟩ := hSort
        have hGisT := isGType_of_mem_gSortCar H budA envA U v hBu hMemT
        have hEx := IsDefEqB.extra (InBound := InBound) (bud := budA) (env := envA) (U := U)
          (v := v) (Γ := Δ) (hAmb1A.env_le.2 dfNew (Or.inr rfl)) hlen hwf hokA
        have hRelC := gSpineRel_closed_isDefEqB H budA envA U v M' hAmb1A.envA_closed hvPos
          (VExpr.closedN_instL hTyWF.2) hGT
          (by rw [gSpineCar_of_isGType H budA envA U v M' hGisT]; exact hMemV)
          (hSpT Δ)
          (by rw [gSpineRel_of_isGType H budA envA U v M' hGisT]; exact hRelV Δ)
          (by rw [instSub_closed (VExpr.closedN_instL hTyWF.2)]; exact .symm hEx)
        rw [hEvEq]
        rwa [gSpineRel_of_isGType H budA envA U v M' hGisT] at hRelC
  · intro decl d hd ls argVals w hc hww hBw hmem
    simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heq; injection hc with hci
      exact False.elim (hNotIndTy decl d hd heq (VConstant.mk.inj hci).2)
    · exact hTag0'.ind_head_ne hc hww hBw hmem
  · intro u αv rv hc hwu hBu hα hr
    simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heq; exact False.elim (hNeQuot heq.symm)
    · exact hTag0'.quot_tag hc hwu hBu hα hr
  · intro decl d hd us1 us2 args1 args2 w1 w2 hc hw1 hw2 hww1 hBw1 hww2 hBw2
      hm1s hm2s ha1 ha2 heq
    simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i heqN; injection hc with hci
      exact False.elim (hNotIndTy decl d hd heqN (VConstant.mk.inj hci).2)
    · exact hTag0'.ind_inj_sem hc hw1 hw2 hww1 hBw1 hww2 hBw2 hm1s hm2s ha1 ha2 heq

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 vLevel_eval_inst_d
#assert_std3 vLevel_listEquiv_length
#assert_std3 vLevel_equiv_inst_r
#assert_std3 vLevel_listEquiv_map_inst_r
#assert_std3 vLevel_listEquiv_map_eval
#assert_std3 gSortCar_congr_lvl_uncond
#assert_std3 gSort_congr_lvl_uncond
#assert_std3 gEval_instL_congr
#assert_std3 canonLevels
#assert_std3 canonLevels_eq_wf
#assert_std3 canonLevels_spec
#assert_std3 HasTypeSynB
#assert_std3 HasTypeSynB.to_hasTypeB
#assert_std3 HasTypeSynB.instL_equiv
#assert_std3 envClosed_addConstRaw
#assert_std3 envUsesOnlyDeclared_addConstRaw
#assert_std3 defEqsSynInvB_addConst_fresh
#assert_std3 defEqsLamInvCastB_addConst_fresh
#assert_std3 gEnvIndState_addAx
#assert_std3 gEnvIndState_addThm
#assert_std3 gEnvIndState_addOpaque
#assert_std3 DefnRhsSynOk
#assert_std3 defnRhsSynOk_lam
#assert_std3 gEnvIndState_addDefn
