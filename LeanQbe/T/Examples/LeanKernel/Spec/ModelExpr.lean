/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelSetoid

/-!
# Expression Semantics & Fundamental Soundness Theorem (`LeanKernel/Spec/ModelExpr`)

Soundness of the 13-rule declarative CIC judgment (`VEnv.IsDefEqB` / `VEnv.IsDefEq`) in the
setoid-over-ZFSet model over any `H : SemHierarchy InBound` (`0` `sorry`, `<= std3`):
- Universe-bounded judgment `VEnv.IsDefEqB InBound bud env U v Γ e1 e2 A`, exact equivalence
  `IsDefEqB (fun _ => True) VBudget.top ↔ VEnv.IsDefEq`,
- Untyped expression evaluator `evalExpr` with lifting, substitution (`inst`, `instList`), level
  instantiation (`instL`), closedness, and constant-independence commutation lemmas,
- Context equivalence `CtxRel` and `VLookup` soundness,
- `EnvModel H bud env M` and the **Fundamental Soundness Theorem** `VEnv.IsDefEqB.sound`,
- Extension preservation for `defn`, `thm`, `opaq`, `quot` (`VEnv.addQuot`), and the three `std3`
  axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. Universe-Bounded Judgment `VEnv.IsDefEqB` & Exact Equivalence at Unbounded `True` -/

/-- Per-constant and per-defeq universe-valuation validity budget for bounded-universe soundness. -/
structure VBudget where
  okConst : VName → List Nat → Prop
  okDefEq : VDefEq → List Nat → Prop

/-- Top (unconstrained) budget used for unbounded-universe soundness. -/
@[expose] def VBudget.top : VBudget :=
  ⟨fun _ _ => True, fun _ _ => True⟩

/-- Budget monotonicity preorder. -/
@[expose] def VBudget.LE (b1 b2 : VBudget) : Prop :=
  (∀ c us, b1.okConst c us → b2.okConst c us) ∧
  (∀ df us, b1.okDefEq df us → b2.okDefEq df us)

/-- Valuation-indexed, universe-bounded version of `VEnv.IsDefEq`.
When `InBound := fun _ => True` and `bud := VBudget.top`, this is logically equivalent to
unmodified `VEnv.IsDefEq` (`IsDefEqB.iff_isDefEq`). -/
inductive IsDefEqB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv) (U : Nat)
    (v : Nat → Nat) : List VExpr → VExpr → VExpr → VExpr → Prop where
  | bvar {Γ : List VExpr} {i : Nat} {A : VExpr} :
      VLookup Γ i A →
      IsDefEqB InBound bud env U v Γ (.bvar i) (.bvar i) A
  | symm {Γ : List VExpr} {e1 e2 A : VExpr} :
      IsDefEqB InBound bud env U v Γ e1 e2 A →
      IsDefEqB InBound bud env U v Γ e2 e1 A
  | trans {Γ : List VExpr} {e1 e2 e3 A : VExpr} :
      IsDefEqB InBound bud env U v Γ e1 e2 A →
      IsDefEqB InBound bud env U v Γ e2 e3 A →
      IsDefEqB InBound bud env U v Γ e1 e3 A
  | sortDF {Γ : List VExpr} {l1 l2 : VLevel} :
      l1.WF U → l2.WF U → l1.Equiv l2 →
      InBound (l1.eval v + 1) →
      IsDefEqB InBound bud env U v Γ (.sort l1) (.sort l2) (.sort (.succ l1))
  | constDF {Γ : List VExpr} {c : VName} {ci : VConstant} {ls1 ls2 : List VLevel} :
      env.constants c = some ci →
      ls1.length = ci.uvars →
      ls2.length = ci.uvars →
      (∀ l ∈ ls1, l.WF U) →
      (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 →
      bud.okConst c (ls1.map (VLevel.eval v)) →
      IsDefEqB InBound bud env U v Γ (.const c ls1) (.const c ls2) (ci.type.instL ls1)
  | appDF {Γ : List VExpr} {f1 f2 a1 a2 A B : VExpr} :
      IsDefEqB InBound bud env U v Γ f1 f2 (.forallE A B) →
      IsDefEqB InBound bud env U v Γ a1 a2 A →
      IsDefEqB InBound bud env U v Γ (.app f1 a1) (.app f2 a2) (B.inst a1 0)
  | lamDF {Γ : List VExpr} {A1 A2 b1 b2 B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqB InBound bud env U v Γ A1 A2 (.sort u) →
      IsDefEqB InBound bud env U v (A1 :: Γ) b1 b2 B →
      IsDefEqB InBound bud env U v Γ (.lam A1 b1) (.lam A2 b2) (.forallE A1 B)
  | forallEDF {Γ : List VExpr} {A1 A2 B1 B2 : VExpr} {u w : VLevel} :
      InBound (u.eval v) →
      InBound (w.eval v) →
      IsDefEqB InBound bud env U v Γ A1 A2 (.sort u) →
      IsDefEqB InBound bud env U v (A1 :: Γ) B1 B2 (.sort w) →
      IsDefEqB InBound bud env U v Γ (.forallE A1 B1) (.forallE A2 B2) (.sort (.imax u w))
  | defeq {Γ : List VExpr} {e1 e2 A B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqB InBound bud env U v Γ A B (.sort u) →
      IsDefEqB InBound bud env U v Γ e1 e2 A →
      IsDefEqB InBound bud env U v Γ e1 e2 B
  | beta {Γ : List VExpr} {A b a B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqB InBound bud env U v Γ A A (.sort u) →
      IsDefEqB InBound bud env U v (A :: Γ) b b B →
      IsDefEqB InBound bud env U v Γ a a A →
      IsDefEqB InBound bud env U v Γ (.app (.lam A b) a) (b.inst a 0) (B.inst a 0)
  | eta {Γ : List VExpr} {f A B : VExpr} {u : VLevel} :
      InBound (u.eval v) →
      IsDefEqB InBound bud env U v Γ f f (.forallE A B) →
      IsDefEqB InBound bud env U v Γ A A (.sort u) →
      IsDefEqB InBound bud env U v Γ (.lam A (.app (f.liftN 1 0) (.bvar 0))) f (.forallE A B)
  | proofIrrel {Γ : List VExpr} {p h1 h2 : VExpr} :
      IsDefEqB InBound bud env U v Γ p p (.sort .zero) →
      IsDefEqB InBound bud env U v Γ h1 h1 p →
      IsDefEqB InBound bud env U v Γ h2 h2 p →
      IsDefEqB InBound bud env U v Γ h1 h2 p
  | extra {Γ : List VExpr} {df : VDefEq} {ls : List VLevel} :
      env.defeqs df →
      ls.length = df.uvars →
      (∀ l ∈ ls, l.WF U) →
      bud.okDefEq df (ls.map (VLevel.eval v)) →
      IsDefEqB InBound bud env U v Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)

/-- Bounded typing judgment `HasTypeB InBound bud env U v Γ e A`. -/
@[expose] def HasTypeB (InBound : Nat → Prop) (bud : VBudget) (env : VEnv) (U : Nat)
    (v : Nat → Nat) (Γ : List VExpr) (e A : VExpr) : Prop :=
  IsDefEqB InBound bud env U v Γ e e A

theorem IsDefEqB.toIsDefEq {InBound : Nat → Prop} {bud : VBudget} {env : VEnv} {U : Nat}
    {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) : env.IsDefEq U Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq _ => exact .sortDF h1 h2 heq
  | constDF hc hl1 hl2 hw1 hw2 heq _ => exact .constDF hc hl1 hl2 hw1 hw2 heq
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeq _ _ _ ihAB ihe => exact .defeq ihAB ihe
  | beta _ _ _ _ ihA ihb iha => exact .beta ihA ihb iha
  | eta _ _ _ ihf ihA => exact .eta ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf _ => exact .extra hdf hlen hwf

theorem isDefEq_to_isDefEqB_unbounded {env : VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : env.IsDefEq U Γ e1 e2 A) :
    IsDefEqB (fun _ => True) VBudget.top env U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq => exact .sortDF h1 h2 heq trivial
  | constDF hc hl1 hl2 hw1 hw2 heq => exact .constDF hc hl1 hl2 hw1 hw2 heq trivial
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF trivial ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF trivial trivial ihA ihB
  | defeq _ _ ihAB ihe => exact .defeq trivial ihAB ihe
  | beta _ _ _ ihA ihb iha => exact .beta trivial ihA ihb iha
  | eta _ _ ihf ihA => exact .eta trivial ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf => exact .extra hdf hlen hwf trivial

theorem IsDefEqB.iff_isDefEq {env : VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr} :
    IsDefEqB (fun _ => True) VBudget.top env U v Γ e1 e2 A ↔ env.IsDefEq U Γ e1 e2 A :=
  ⟨IsDefEqB.toIsDefEq, isDefEq_to_isDefEqB_unbounded⟩

theorem IsDefEqB.mono_env {InBound : Nat → Prop} {b1 b2 : VBudget} {e1 e2 : VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {a b T : VExpr}
    (hb : b1.LE b2) (he : e1.LE e2)
    (h : IsDefEqB InBound b1 e1 U v Γ a b T) :
    IsDefEqB InBound b2 e2 U v Γ a b T := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 hw1 hw2 heq hok =>
    exact .constDF (he.1 _ _ hc) hl1 hl2 hw1 hw2 heq (hb.1 _ _ hok)
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen hwf hok => exact .extra (he.2 _ hdf) hlen hwf (hb.2 _ _ hok)

/-! ## 2. Expression Evaluator `evalExpr` & Commutation Lemmas -/

/-- Semantic interpretation mapping `(constant name, universe valuation list)` to `H.Val`. -/
structure ConstInterp {InBound : Nat → Prop} (H : SemHierarchy InBound) where
  val : VName → List Nat → H.Val

/-- Update `M` at a single constant name `nm`. -/
@[expose] def ConstInterp.update {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) (nm : VName) (f : List Nat → H.Val) : ConstInterp H :=
  ⟨fun c us => if c = nm then f us else M.val c us⟩

/-- Evaluate a universe level `k : Nat` to `H.USetoid k` when `InBound k`, else `H.empty`. -/
@[expose] noncomputable def evalSort {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (k : Nat) : H.Val :=
  @dite _ (InBound k) (Classical.propDecidable _)
    (fun h => H.USetoid k h) (fun _ => H.empty)

theorem evalSort_inBound {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {k : Nat} (hb : InBound k) : evalSort H k = H.USetoid k hb := by
  unfold evalSort
  exact dite_eq_left hb

/-- Untyped setoid-over-ZFSet expression evaluator `evalExpr`. -/
@[expose] noncomputable def evalExpr {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) : VExpr → H.Val
  | .bvar i => ρ.getD i H.empty
  | .sort l => evalSort H (l.eval v)
  | .const c ls => M.val c (ls.map (VLevel.eval v))
  | .app f a => H.rawApp (evalExpr H M v ρ f) (evalExpr H M v ρ a)
  | .lam ty body =>
    H.rawLam (H.car (evalExpr H M v ρ ty)) fun x => evalExpr H M v (x :: ρ) body
  | .forallE ty body =>
    H.sPi (evalExpr H M v ρ ty) fun x => evalExpr H M v (x :: ρ) body

theorem evalExpr_sort_inBound {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (l : VLevel)
    (hb : InBound (l.eval v)) :
    evalExpr H M v ρ (.sort l) = H.USetoid (l.eval v) hb :=
  evalSort_inBound H hb

private theorem getD_append_left {α : Type _} (xs ys : List α) (d : α) (i : Nat)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type _} (xs ys : List α) (d : α) (i : Nat)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp only [List.getD, List.getElem?_append_right hi]

theorem evalExpr_liftN {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (e : VExpr) :
    ∀ (ρ1 ρmid ρ2 : List H.Val),
      evalExpr H M v (ρ1 ++ ρmid ++ ρ2) (e.liftN ρmid.length ρ1.length) =
      evalExpr H M v (ρ1 ++ ρ2) e := by
  induction e with
  | bvar i =>
    intro ρ1 ρmid ρ2
    simp only [VExpr.liftN]
    by_cases h : ρ1.length ≤ i
    · simp only [h, ↓reduceIte, evalExpr]
      have h1 : (ρ1 ++ ρmid).length ≤ i + ρmid.length := by
        simp only [List.length_append]; omega
      rw [getD_append_right (ρ1 ++ ρmid) ρ2 H.empty _ h1,
        getD_append_right ρ1 ρ2 H.empty i h]
      have hsub : i + ρmid.length - (ρ1 ++ ρmid).length = i - ρ1.length := by
        simp only [List.length_append]; omega
      rw [hsub]
    · have hlt : i < ρ1.length := Nat.lt_of_not_le h
      simp only [h, ↓reduceIte, evalExpr]
      rw [List.append_assoc, getD_append_left ρ1 (ρmid ++ ρ2) H.empty i hlt,
        getD_append_left ρ1 ρ2 H.empty i hlt]
  | sort _ => intros; rfl
  | const _ _ => intros; rfl
  | app f a ihf iha =>
    intro ρ1 ρmid ρ2
    simp only [VExpr.liftN, evalExpr, ihf, iha]
  | lam ty body iht ihb =>
    intro ρ1 ρmid ρ2
    simp only [VExpr.liftN, evalExpr, iht]
    congr 1
    funext x
    exact ihb (x :: ρ1) ρmid ρ2
  | forallE ty body iht ihb =>
    intro ρ1 ρmid ρ2
    simp only [VExpr.liftN, evalExpr, iht]
    congr 1
    funext x
    exact ihb (x :: ρ1) ρmid ρ2

theorem evalExpr_liftN1 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (e : VExpr) (x : H.Val) (ρ : List H.Val) :
    evalExpr H M v (x :: ρ) (e.liftN 1 0) = evalExpr H M v ρ e :=
  evalExpr_liftN H M v e [] [x] ρ

theorem evalExpr_inst {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (e e0 : VExpr) :
    ∀ (ρ1 ρ2 : List H.Val),
      evalExpr H M v (ρ1 ++ ρ2) (e.inst e0 ρ1.length) =
      evalExpr H M v (ρ1 ++ evalExpr H M v ρ2 e0 :: ρ2) e := by
  induction e with
  | bvar i =>
    intro ρ1 ρ2
    simp only [VExpr.inst]
    by_cases hlt : i < ρ1.length
    · simp only [hlt, ↓reduceIte, evalExpr]
      rw [getD_append_left ρ1 ρ2 H.empty i hlt,
        getD_append_left ρ1 (evalExpr H M v ρ2 e0 :: ρ2) H.empty i hlt]
    · by_cases heq : i = ρ1.length
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, evalExpr]
        have hlift := evalExpr_liftN H M v e0 [] ρ1 ρ2
        simp only [List.nil_append, List.length_nil] at hlift
        rw [hlift, getD_append_right ρ1 (evalExpr H M v ρ2 e0 :: ρ2) H.empty _ (Nat.le_refl _),
          Nat.sub_self]
        rfl
      · have hgt : ρ1.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        simp only [hlt, heq, ↓reduceIte, evalExpr]
        have hle1 : ρ1.length ≤ i - 1 := by omega
        have hle2 : ρ1.length ≤ i := by omega
        rw [getD_append_right ρ1 ρ2 H.empty (i - 1) hle1,
          getD_append_right ρ1 (evalExpr H M v ρ2 e0 :: ρ2) H.empty i hle2]
        have hsub : i - ρ1.length = (i - 1 - ρ1.length) + 1 := by omega
        rw [hsub]
        rfl
  | sort _ => intros; rfl
  | const _ _ => intros; rfl
  | app f a ihf iha =>
    intro ρ1 ρ2
    simp only [VExpr.inst, evalExpr, ihf, iha]
  | lam ty body iht ihb =>
    intro ρ1 ρ2
    simp only [VExpr.inst, evalExpr, iht]
    congr 1
    funext x
    exact ihb (x :: ρ1) ρ2
  | forallE ty body iht ihb =>
    intro ρ1 ρ2
    simp only [VExpr.inst, evalExpr, iht]
    congr 1
    funext x
    exact ihb (x :: ρ1) ρ2

theorem evalExpr_inst0 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (e e0 : VExpr) (ρ : List H.Val) :
    evalExpr H M v ρ (e.inst e0 0) = evalExpr H M v (evalExpr H M v ρ e0 :: ρ) e :=
  evalExpr_inst H M v e e0 [] ρ

theorem evalExpr_instList {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (es : List VExpr) :
    ∀ (e : VExpr) (ρ : List H.Val),
      evalExpr H M v ρ (e.instList es) =
      evalExpr H M v ((es.map (evalExpr H M v ρ)).reverse ++ ρ) e := by
  induction es with
  | nil => intro e ρ; rfl
  | cons a as ih =>
    intro e ρ
    simp only [VExpr.instList, ih, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    have hlen : ((as.map (evalExpr H M v ρ)).reverse).length = as.length := by simp
    rw [← hlen]
    exact evalExpr_inst H M v e a (as.map (evalExpr H M v ρ)).reverse ρ

theorem evalExpr_instL {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ls : List VLevel) (e : VExpr) :
    ∀ (ρ : List H.Val),
      evalExpr H M v ρ (e.instL ls) =
      evalExpr H M (fun i => (ls.getD i .zero).eval v) ρ e := by
  induction e with
  | bvar _ => intro _; rfl
  | sort u =>
    intro _
    simp only [VExpr.instL, evalExpr, VLevel.eval_inst]
  | const c us =>
    intro _
    simp only [VExpr.instL, evalExpr, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact VLevel.eval_inst v ls u
  | app f a ihf iha =>
    intro ρ; simp only [VExpr.instL, evalExpr, ihf, iha]
  | lam ty body iht ihb =>
    intro ρ
    simp only [VExpr.instL, evalExpr, iht]
    congr 1; funext x; exact ihb (x :: ρ)
  | forallE ty body iht ihb =>
    intro ρ
    simp only [VExpr.instL, evalExpr, iht]
    congr 1; funext x; exact ihb (x :: ρ)

theorem evalExpr_closedN {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) {e : VExpr} :
    ∀ {ρ ρ' : List H.Val}, e.ClosedN ρ.length →
      evalExpr H M v (ρ ++ ρ') e = evalExpr H M v ρ e := by
  induction e with
  | bvar i =>
    intro ρ ρ' hc
    simp only [evalExpr]
    exact getD_append_left ρ ρ' H.empty i hc
  | sort _ => intros; rfl
  | const _ _ => intros; rfl
  | app f a ihf iha =>
    intro ρ ρ' hc
    simp only [evalExpr, ihf hc.1, iha hc.2]
  | lam ty body iht ihb =>
    intro ρ ρ' hc
    simp only [evalExpr, iht hc.1]
    congr 1; funext x
    exact ihb (ρ := x :: ρ) (ρ' := ρ') hc.2
  | forallE ty body iht ihb =>
    intro ρ ρ' hc
    simp only [evalExpr, iht hc.1]
    congr 1; funext x
    exact ihb (ρ := x :: ρ) (ρ' := ρ') hc.2

theorem evalExpr_closed0 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) {e : VExpr} (hc : e.ClosedN 0) (ρ : List H.Val) :
    evalExpr H M v ρ e = evalExpr H M v [] e :=
  evalExpr_closedN H M v (ρ := []) (ρ' := ρ) hc

theorem VLevel.eval_congr_wf {U : Nat} {v1 v2 : Nat → Nat} {l : VLevel}
    (hw : l.WF U) (h : ∀ i, i < U → v1 i = v2 i) : l.eval v1 = l.eval v2 := by
  induction l with
  | zero => rfl
  | succ u ih => simp [VLevel.eval, ih hw]
  | max u w ihu ihw => simp [VLevel.eval, ihu hw.1, ihw hw.2]
  | imax u w ihu ihw => simp [VLevel.eval, ihu hw.1, ihw hw.2]
  | param i => exact h i hw

theorem evalExpr_levelWF {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) {U : Nat} {v1 v2 : Nat → Nat} {e : VExpr}
    (hw : e.LevelWF U) (hv : ∀ i, i < U → v1 i = v2 i) :
    ∀ (ρ : List H.Val), evalExpr H M v1 ρ e = evalExpr H M v2 ρ e := by
  induction e with
  | bvar _ => intro _; rfl
  | sort u =>
    intro _
    have heq := VLevel.eval_congr_wf hw hv
    simp only [evalExpr, heq]
  | const c us =>
    intro _
    simp only [evalExpr]
    congr 1
    apply List.map_congr_left
    intro u hu
    exact VLevel.eval_congr_wf (hw u hu) hv
  | app f a ihf iha =>
    intro ρ; simp only [evalExpr, ihf hw.1, iha hw.2]
  | lam ty body iht ihb =>
    intro ρ
    simp only [evalExpr, iht hw.1]
    congr 1; funext x; exact ihb hw.2 (x :: ρ)
  | forallE ty body iht ihb =>
    intro ρ
    simp only [evalExpr, iht hw.1]
    congr 1; funext x; exact ihb hw.2 (x :: ρ)

theorem evalExpr_hasConst_false {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {M1 M2 : ConstInterp H} {p : VName → Bool} (v : Nat → Nat) {e : VExpr}
    (hno : e.hasConst p = false)
    (hM : ∀ c us, p c = false → M1.val c us = M2.val c us) :
    ∀ (ρ : List H.Val), evalExpr H M1 v ρ e = evalExpr H M2 v ρ e := by
  induction e with
  | bvar _ => intro _; rfl
  | sort _ => intro _; rfl
  | const c us =>
    intro _
    simp only [VExpr.hasConst] at hno
    exact hM c _ hno
  | app f a ihf iha =>
    intro ρ
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [evalExpr, ihf hno.1, iha hno.2]
  | lam ty body iht ihb =>
    intro ρ
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [evalExpr, iht hno.1]
    congr 1; funext x; exact ihb hno.2 (x :: ρ)
  | forallE ty body iht ihb =>
    intro ρ
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hno
    simp only [evalExpr, iht hno.1]
    congr 1; funext x; exact ihb hno.2 (x :: ρ)

theorem evalExpr_apps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) (ρ : List H.Val) (f : VExpr) (args : List VExpr) :
    evalExpr H M v ρ (VExpr.apps f args) =
    args.foldl (fun acc a => H.rawApp acc (evalExpr H M v ρ a)) (evalExpr H M v ρ f) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

/-! ## 3. Context Equivalence `CtxRel` & `VLookup` Soundness -/

/-- Pointwise setoid equivalence of value environments `ρ1 ≈_Γ ρ2`. -/
inductive CtxRel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (v : Nat → Nat) :
    List VExpr → List H.Val → List H.Val → Prop where
  | nil : CtxRel H M v [] [] []
  | cons {Γ : List VExpr} {A : VExpr} {ρ1 ρ2 : List H.Val} {x1 x2 : H.Val} :
      CtxRel H M v Γ ρ1 ρ2 →
      evalExpr H M v ρ1 A = evalExpr H M v ρ2 A →
      H.IsSetoid (evalExpr H M v ρ1 A) →
      H.sEq (evalExpr H M v ρ1 A) x1 x2 →
      CtxRel H M v (A :: Γ) (x1 :: ρ1) (x2 :: ρ2)

theorem CtxRel.symm {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {Γ : List VExpr} {ρ1 ρ2 : List H.Val}
    (h : CtxRel H M v Γ ρ1 ρ2) : CtxRel H M v Γ ρ2 ρ1 := by
  induction h with
  | nil => exact .nil
  | cons _ hA hS hx ih =>
    exact .cons ih hA.symm (hA ▸ hS) (hA ▸ hS.sEq_symm hx)

theorem CtxRel.refl_left {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {Γ : List VExpr} {ρ1 ρ2 : List H.Val}
    (h : CtxRel H M v Γ ρ1 ρ2) : CtxRel H M v Γ ρ1 ρ1 := by
  induction h with
  | nil => exact .nil
  | cons _ _ hS hx ih =>
    exact .cons ih rfl hS (hS.sEq_refl (hS.sEq_mem_left hx))

theorem CtxRel.refl_right {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {Γ : List VExpr} {ρ1 ρ2 : List H.Val}
    (h : CtxRel H M v Γ ρ1 ρ2) : CtxRel H M v Γ ρ2 ρ2 :=
  h.symm.refl_left

theorem vLookup_sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {v : Nat → Nat} {Γ : List VExpr} {i : Nat} {T : VExpr}
    (hl : VLookup Γ i T) {ρ1 ρ2 : List H.Val} (hρ : CtxRel H M v Γ ρ1 ρ2) :
    evalExpr H M v ρ1 T = evalExpr H M v ρ2 T ∧
    H.IsSetoid (evalExpr H M v ρ1 T) ∧
    H.sEq (evalExpr H M v ρ1 T) (ρ1.getD i H.empty) (ρ2.getD i H.empty) := by
  induction hl generalizing ρ1 ρ2 with
  | zero =>
    cases hρ with
    | cons _ hA hS hx =>
      simp only [evalExpr_liftN1]
      exact ⟨hA, hS, hx⟩
  | succ _ ih =>
    cases hρ with
    | cons hrest _ _ _ =>
      simp only [evalExpr_liftN1]
      exact ih hrest

/-! ## 4. `EnvModel` & Fundamental Soundness Theorem (`VEnv.IsDefEqB.sound`) -/

/-- Semantic soundness invariant of a constant interpretation `M` for `(bud, env)`. -/
structure EnvModel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : VEnv) (M : ConstInterp H) : Prop where
  consts_ok : ∀ c ci us,
    env.constants c = some ci →
    us.length = ci.uvars →
    bud.okConst c us →
    let v := fun i => us.getD i 0
    H.IsSetoid (evalExpr H M v [] ci.type) ∧
    H.mem (M.val c us) (H.car (evalExpr H M v [] ci.type))
  defeqs_ok : ∀ df us,
    env.defeqs df →
    us.length = df.uvars →
    bud.okDefEq df us →
    let v := fun i => us.getD i 0
    H.IsSetoid (evalExpr H M v [] df.type) ∧
    H.sEq (evalExpr H M v [] df.type) (evalExpr H M v [] df.lhs) (evalExpr H M v [] df.rhs)

private theorem map_eval_of_listEquiv {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [List.map_cons, heq v, ih]

private theorem getD_map_eval (v : Nat → Nat) (ls : List VLevel) (i : Nat) :
    (ls.map (VLevel.eval v)).getD i 0 = (ls.getD i .zero).eval v := by
  simp only [List.getD, List.getElem?_map]
  cases ls[i]? <;> rfl

/-- **Fundamental Soundness Theorem**: every `IsDefEqB` derivation evaluates to setoid-equal
values in identical semantic types! -/
theorem IsDefEqB.sound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {env : VEnv} {M : ConstInterp H}
    (hcl : env.Closed) (hM : EnvModel H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A)
    {ρ1 ρ2 : List H.Val} (hρ : CtxRel H M v Γ ρ1 ρ2) :
    evalExpr H M v ρ1 A = evalExpr H M v ρ2 A ∧
    H.IsSetoid (evalExpr H M v ρ1 A) ∧
    H.sEq (evalExpr H M v ρ1 A) (evalExpr H M v ρ1 e1) (evalExpr H M v ρ2 e2) := by
  induction h generalizing ρ1 ρ2 with
  | bvar hl =>
    exact vLookup_sound hl hρ
  | symm _ ih =>
    obtain ⟨hA, hS, hEq⟩ := ih hρ.symm
    exact ⟨hA.symm, hA ▸ hS, hA ▸ hS.sEq_symm hEq⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨hA1, hS1, h12⟩ := ih1 hρ
    obtain ⟨_, _, h23⟩ := ih2 hρ.refl_right
    rw [← hA1] at h23
    exact ⟨hA1, hS1, hS1.sEq_trans h12 h23⟩
  | @sortDF _ l1 l2 _ _ heq hBs =>
    have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
    have h12 : l1.eval v = l2.eval v := heq v
    have hB2 : InBound (l2.eval v) := h12 ▸ hB1
    have hS : evalExpr H M v ρ1 (.sort (.succ l1)) = H.USetoid (l1.eval v + 1) hBs :=
      evalExpr_sort_inBound H M v ρ1 (.succ l1) hBs
    have hS2 : evalExpr H M v ρ2 (.sort (.succ l1)) = H.USetoid (l1.eval v + 1) hBs :=
      evalExpr_sort_inBound H M v ρ2 (.succ l1) hBs
    rw [hS, hS2]
    refine ⟨rfl, H.isSetoid_USetoid _ hBs, ?_⟩
    rw [H.sEq_USetoid, evalExpr_sort_inBound H M v ρ1 l1 hB1,
      evalExpr_sort_inBound H M v ρ2 l2 hB2]
    refine ⟨H.USetoid_mem_succ (l1.eval v) hB1 hBs, ?_⟩
    congr 1
  | @constDF _ c ci ls1 ls2 hc hl1 _ _ _ heq hok =>
    have hwf := hcl.1 c ci hc
    have hmap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := map_eval_of_listEquiv heq
    have hlen : (ls1.map (VLevel.eval v)).length = ci.uvars := by simp [hl1]
    obtain ⟨hS, hmem⟩ := hM.consts_ok c ci (ls1.map (VLevel.eval v)) hc hlen hok
    have hty : ∀ ρ, evalExpr H M v ρ (ci.type.instL ls1) =
        evalExpr H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := fun ρ => by
      rw [evalExpr_closed0 H M v (VExpr.closedN_instL hwf.2) ρ, evalExpr_instL]
      exact evalExpr_levelWF H M hwf.1 (fun i _ => (getD_map_eval v ls1 i).symm) []
    rw [hty ρ1, hty ρ2]
    refine ⟨rfl, hS, ?_⟩
    simp only [evalExpr, ← hmap]
    exact hS.sEq_refl hmem
  | @appDF _ f1 f2 a1 a2 A B _ _ ihf iha =>
    obtain ⟨hPiEq, hPiS, hfEq⟩ := ihf hρ
    obtain ⟨hAEq, hAS, haEq⟩ := iha hρ
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B) :=
      H.isSetoid_sPi_iff.mp hPiS
    have hPiS20 : H.IsSetoid (evalExpr H M v ρ2 (.forallE A B)) := hPiEq ▸ hPiS
    have hR2 : H.IsRespFam (evalExpr H M v ρ2 A) (fun x => evalExpr H M v (x :: ρ2) B) :=
      H.isSetoid_sPi_iff.mp hPiS20
    have hf1mem : H.mem (evalExpr H M v ρ1 f1) (H.car (evalExpr H M v ρ1 (.forallE A B))) :=
      hPiS.sEq_mem_left hfEq
    have hBpt : ∀ x, H.mem x (H.car (evalExpr H M v ρ1 A)) →
        evalExpr H M v (x :: ρ1) B = evalExpr H M v (x :: ρ2) B := by
      have hPiS2 : H.IsSetoid
          (H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ2) B)) := by
        simpa [evalExpr, hAEq] using hPiS20
      have hPiEq' : H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ1) B) =
          H.sPi (evalExpr H M v ρ1 A) (fun x => evalExpr H M v (x :: ρ2) B) := by
        simpa [evalExpr, hAEq] using hPiEq
      exact H.sPi_inj_codomain hPiS hPiS2 hPiEq' hf1mem
    have ha1mem : H.mem (evalExpr H M v ρ1 a1) (H.car (evalExpr H M v ρ1 A)) :=
      hAS.sEq_mem_left haEq
    have hBEq : evalExpr H M v (evalExpr H M v ρ1 a1 :: ρ1) B =
        evalExpr H M v (evalExpr H M v ρ2 a1 :: ρ2) B := by
      have ha11 := (iha hρ.refl_right).2.2
      have h1 : evalExpr H M v (evalExpr H M v ρ1 a1 :: ρ1) B =
          evalExpr H M v (evalExpr H M v ρ2 a2 :: ρ1) B := hR1.2.2 _ _ haEq
      have h2 : evalExpr H M v (evalExpr H M v ρ2 a2 :: ρ1) B =
          evalExpr H M v (evalExpr H M v ρ2 a2 :: ρ2) B := hBpt _ (hAS.sEq_mem_right haEq)
      have h3 : evalExpr H M v (evalExpr H M v ρ2 a1 :: ρ2) B =
          evalExpr H M v (evalExpr H M v ρ2 a2 :: ρ2) B := hR2.2.2 _ _ ha11
      exact h1.trans (h2.trans h3.symm)
    simp only [evalExpr_inst0, evalExpr]
    refine ⟨hBEq, hR1.2.1 _ ha1mem, H.sApp_sEq hR1 hfEq haEq⟩
  | @lamDF _ A1 A2 b1 b2 B u hBu _ _ ihA ihb =>
    obtain ⟨_, _, hAEqS⟩ := ihA hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    obtain ⟨hA1U, hA12⟩ := hAEqS
    have hA1S : H.IsSetoid (evalExpr H M v ρ1 A1) := H.isSetoid_of_mem_USetoid hA1U
    have hA1refl : evalExpr H M v ρ1 A1 = evalExpr H M v ρ2 A1 := by
      have h2 := (ihA hρ.refl_right).2.2
      rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at h2
      exact hA12.trans h2.2.symm
    have hR1 : H.IsRespFam (evalExpr H M v ρ1 A1) (fun x => evalExpr H M v (x :: ρ1) B) := by
      refine ⟨hA1S, fun x hx => ?_, fun x y hxy => ?_⟩
      · exact (ihb (.cons hρ.refl_left rfl hA1S (hA1S.sEq_refl hx))).2.1
      · exact (ihb (.cons hρ.refl_left rfl hA1S hxy)).1
    have hBpt : ∀ x, H.mem x (H.car (evalExpr H M v ρ1 A1)) →
        evalExpr H M v (x :: ρ1) B = evalExpr H M v (x :: ρ2) B := fun x hx =>
      (ihb (.cons hρ hA1refl hA1S (hA1S.sEq_refl hx))).1
    have hPiEq : evalExpr H M v ρ1 (.forallE A1 B) = evalExpr H M v ρ2 (.forallE A1 B) :=
      H.sPi_congr hA1refl hBpt
    refine ⟨hPiEq, H.isSetoid_sPi_of_resp hR1, ?_⟩
    simp only [evalExpr, ← hA12]
    exact H.sLam_sEq_sPi hR1 fun x y hxy => (ihb (.cons hρ hA1refl hA1S hxy)).2.2
  | @forallEDF _ A1 A2 B1 B2 u w hBu hBw _ _ ihA ihB =>
    obtain ⟨_, _, hAEqS⟩ := ihA hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    obtain ⟨hA1U, hA12⟩ := hAEqS
    have hA1S : H.IsSetoid (evalExpr H M v ρ1 A1) := H.isSetoid_of_mem_USetoid hA1U
    have hA1refl : evalExpr H M v ρ1 A1 = evalExpr H M v ρ2 A1 := by
      have h2 := (ihA hρ.refl_right).2.2
      rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at h2
      exact hA12.trans h2.2.symm
    have hB12 : ∀ x y, H.sEq (evalExpr H M v ρ1 A1) x y →
        H.mem (evalExpr H M v (x :: ρ1) B1) (H.car (H.USetoid (w.eval v) hBw)) ∧
        evalExpr H M v (x :: ρ1) B1 = evalExpr H M v (y :: ρ2) B2 := fun x y hxy => by
      have h := (ihB (.cons hρ hA1refl hA1S hxy)).2.2
      rw [evalExpr_sort_inBound H M v (x :: ρ1) w hBw, H.sEq_USetoid] at h
      exact h
    have hB1resp : ∀ x y, H.sEq (evalExpr H M v ρ1 A1) x y →
        evalExpr H M v (x :: ρ1) B1 = evalExpr H M v (y :: ρ1) B1 := fun x y hxy => by
      have h1 := (hB12 x y hxy).2
      have h2 := (hB12 y y (hA1S.sEq_refl (hA1S.sEq_mem_right hxy))).2
      exact h1.trans h2.symm
    have hBimax : InBound ((VLevel.imax u w).eval v) := by
      simp only [VLevel.eval]
      split
      · exact H.inBound_zero
      · change InBound (max (u.eval v) (w.eval v))
        by_cases hle : u.eval v ≤ w.eval v
        · rw [Nat.max_eq_right hle]; exact hBw
        · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hBu
    have hS1 := evalExpr_sort_inBound H M v ρ1 (.imax u w) hBimax
    have hS2 := evalExpr_sort_inBound H M v ρ2 (.imax u w) hBimax
    rw [hS1, hS2]
    refine ⟨rfl, H.isSetoid_USetoid _ hBimax, ?_⟩
    rw [H.sEq_USetoid]
    refine ⟨?_, ?_⟩
    · exact H.sPi_mem_USetoid (himax := hBimax) hA1U
        (fun x hx => (hB12 x x (hA1S.sEq_refl hx)).1) hB1resp
    · exact H.sPi_congr hA12 fun x hx => (hB12 x x (hA1S.sEq_refl hx)).2
  | @defeq _ e1 e2 A B u hBu _ _ ihAB ihe =>
    obtain ⟨_, _, hAB1⟩ := ihAB hρ.refl_left
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAB1
    obtain ⟨_, _, hAB2⟩ := ihAB hρ.refl_right
    rw [evalExpr_sort_inBound H M v ρ2 u hBu, H.sEq_USetoid] at hAB2
    obtain ⟨hAeq, hAS, heEq⟩ := ihe hρ
    refine ⟨hAB1.2.symm.trans (hAeq.trans hAB2.2), hAB1.2 ▸ hAS, hAB1.2 ▸ heEq⟩
  | @beta _ A b a B u hBu _ _ _ ihA ihb iha =>
    obtain ⟨_, _, hAEqS⟩ := ihA hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    obtain ⟨hAU, hAeq⟩ := hAEqS
    have hAS : H.IsSetoid (evalExpr H M v ρ1 A) := H.isSetoid_of_mem_USetoid hAU
    obtain ⟨_, _, haEq⟩ := iha hρ
    obtain ⟨hBeq, hBS, hbEq⟩ := ihb (.cons hρ hAeq hAS haEq)
    simp only [evalExpr_inst0, evalExpr]
    rw [H.rawApp_rawLam (hAS.sEq_mem_left haEq)]
    exact ⟨hBeq, hBS, hbEq⟩
  | @eta _ f A B u hBu _ _ ihf ihA =>
    obtain ⟨hPiEq, hPiS, hfEq⟩ := ihf hρ
    obtain ⟨_, _, hAEqS⟩ := ihA hρ
    rw [evalExpr_sort_inBound H M v ρ1 u hBu, H.sEq_USetoid] at hAEqS
    have hR1 := H.isSetoid_sPi_iff.mp hPiS
    have hf1m := (H.mem_car_sPi hR1).mp (hPiS.sEq_mem_left hfEq)
    refine ⟨hPiEq, hPiS, ?_⟩
    simp only [evalExpr, evalExpr_liftN1, List.getD_cons_zero]
    rw [H.rawLam_rawApp hf1m.1]
    exact hfEq
  | @proofIrrel _ p h1 h2 _ _ _ ihp ih1 ih2 =>
    obtain ⟨_, _, hpEqS⟩ := ihp hρ
    rw [evalExpr_sort_inBound H M v ρ1 .zero H.inBound_zero] at hpEqS
    change H.sEq (H.USetoid 0 H.inBound_zero) _ _ at hpEqS
    rw [H.sEq_USetoid, H.mem_USetoid_zero] at hpEqS
    obtain ⟨hpMem, hpEq⟩ := hpEqS
    obtain ⟨_, hpS, hh1⟩ := ih1 hρ
    obtain ⟨_, _, hh2⟩ := ih2 hρ.refl_right
    have h1m := hpS.sEq_mem_left hh1
    have h2m : H.mem (evalExpr H M v ρ2 h2) (H.car (evalExpr H M v ρ1 p)) :=
      hpEq ▸ (hpEq ▸ hpS).sEq_mem_right hh2
    obtain ⟨he1, he2, hpT⟩ := H.prop_proof_irrel hpMem h1m h2m
    refine ⟨hpEq, hpS, ?_⟩
    rw [hpT, he1, he2, SemHierarchy.propTrue, H.sEq_sDisc]
    exact ⟨H.mem_singleton.mpr rfl, rfl⟩
  | @extra _ df ls hdf hlen _ hok =>
    have hwf := hcl.2 df hdf
    have hmlen : (ls.map (VLevel.eval v)).length = df.uvars := by simp [hlen]
    obtain ⟨hS, hEq⟩ := hM.defeqs_ok df (ls.map (VLevel.eval v)) hdf hmlen hok
    have hconv : ∀ (e : VExpr) (he : e.WF df.uvars 0) (ρ : List H.Val),
        evalExpr H M v ρ (e.instL ls) =
        evalExpr H M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] e := fun e he ρ => by
      rw [evalExpr_closed0 H M v (VExpr.closedN_instL he.2) ρ, evalExpr_instL]
      exact evalExpr_levelWF H M he.1 (fun i _ => (getD_map_eval v ls i).symm) []
    rw [hconv df.type hwf.2.2 ρ1, hconv df.type hwf.2.2 ρ2,
      hconv df.lhs hwf.1 ρ1, hconv df.rhs hwf.2.1 ρ2]
    exact ⟨rfl, hS, hEq⟩

/-! ## 5. Extension Preservation: `defn`, `thm`, `opaq`, `quot`, & `std3` Axioms -/

/-- Closedness helper: adding a fresh constant `nm` does not affect evaluation of `env`'s
constants or defeqs, provided `env` doesn't mention `nm` — wait: even simpler, every existing
constant type / defeq in `env` only mentions constants ALREADY in `env`! -/
@[expose] def EnvUsesOnlyDeclared (env : VEnv) : Prop :=
  (∀ c ci, env.constants c = some ci →
    ci.type.hasConst (fun n => (env.constants n).isNone) = false) ∧
  (∀ df, env.defeqs df →
    df.lhs.hasConst (fun n => (env.constants n).isNone) = false ∧
    df.rhs.hasConst (fun n => (env.constants n).isNone) = false ∧
    df.type.hasConst (fun n => (env.constants n).isNone) = false)

theorem evalExpr_update_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} {nm : VName} {f : List Nat → H.Val}
    {e : VExpr} (hfresh : env.constants nm = none)
    (huses : e.hasConst (fun n => (env.constants n).isNone) = false)
    (v : Nat → Nat) (ρ : List H.Val) :
    evalExpr H (M.update nm f) v ρ e = evalExpr H M v ρ e := by
  apply evalExpr_hasConst_false H v huses
  intro c us hc
  simp only [ConstInterp.update]
  split
  · next heq => subst heq; simp [hfresh] at hc
  · rfl

/-- Preserve `EnvModel` when inserting a fresh constant `nm`. -/
theorem envModel_addConstRaw_fresh {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty : VExpr} {f : List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env)
    (hM : EnvModel H bud env M)
    (hfresh : env.constants nm = none)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (htyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hfOk : ∀ us, us.length = uvars → bud'.okConst nm us →
      let v := fun i => us.getD i 0
      H.IsSetoid (evalExpr H M v [] ty) ∧ H.mem (f us) (H.car (evalExpr H M v [] ty))) :
    EnvModel H bud' (env.addConstRaw nm ⟨uvars, ty⟩) (M.update nm f) := by
  refine ⟨?_, ?_⟩
  · intro c ci us hc hlen hok
    simp only [VEnv.addConstRaw] at hc
    by_cases hcn : c = nm
    · subst hcn
      simp only [↓reduceIte, Option.some.injEq] at hc
      subst hc
      dsimp only
      rw [evalExpr_update_fresh hfresh htyUses]
      simp only [ConstInterp.update, ↓reduceIte]
      exact hfOk us hlen hok
    · simp only [hcn, ↓reduceIte] at hc
      dsimp only
      rw [evalExpr_update_fresh hfresh (huses.1 c ci hc)]
      simp only [ConstInterp.update, hcn, ↓reduceIte]
      exact hM.consts_ok c ci us hc hlen (hbudC c us hcn hok)
  · intro df us hdf hlen hok
    have hu := huses.2 df hdf
    dsimp only
    rw [evalExpr_update_fresh hfresh hu.1, evalExpr_update_fresh hfresh hu.2.1,
      evalExpr_update_fresh hfresh hu.2.2]
    exact hM.defeqs_ok df us hdf hlen (hbudD df us hok)

/-- Extension preservation for `defn` (constant + unfolding `VDefEq`). -/
theorem envModel_addDefn {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hfresh : env.constants nm = none)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (htyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalTy : ∀ us, us.length = uvars →
      (bud'.okConst nm us ∨ bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us) →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) :
    let env' := (env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
      ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩
    let M' := M.update nm (fun us => evalExpr H M (fun i => us.getD i 0) [] val)
    EnvModel H bud' env' M' := by
  intro env' M'
  have h1 := envModel_addConstRaw_fresh (bud' := ⟨bud'.okConst, bud.okDefEq⟩)
    (f := fun us => evalExpr H M (fun i => us.getD i 0) [] val)
    huses hM hfresh hbudC (fun _ _ h => h) htyUses (fun us hlen hok => by
      have hsd := (hvalTy us hlen (Or.inl hok)).sound hcl hM .nil
      exact ⟨hsd.2.1, hsd.2.1.sEq_mem_left hsd.2.2⟩)
  refine ⟨h1.consts_ok, ?_⟩
  intro df us hdf hlen hok
  rcases hdf with hdf | rfl
  · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := by
      intro heq; subst heq
      have hno := (huses.2 _ hdf).1
      simp [VExpr.hasConst, hfresh] at hno
    exact h1.defeqs_ok df us hdf hlen (hbudD df us hne hok)
  · have hsd := (hvalTy us hlen (Or.inr hok)).sound hcl hM .nil
    dsimp only
    rw [evalExpr_update_fresh hfresh htyUses, evalExpr_update_fresh hfresh hvalUses]
    have hlhs : evalExpr H M' (fun i => us.getD i 0) [] (.const nm (VLevel.params uvars)) =
        evalExpr H M (fun i => us.getD i 0) [] val := by
      simp only [evalExpr, M', ConstInterp.update, ↓reduceIte]
      have hmap : (VLevel.params uvars).map (VLevel.eval (fun i => us.getD i 0)) = us := by
        apply List.ext_getElem
        · simp [VLevel.params_length, hlen]
        · intro i hi1 hi2
          simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range]
          change us.getD i 0 = us[i]
          simp [List.getD, List.getElem?_eq_getElem hi2]
      rw [hmap]
    rw [hlhs]
    exact ⟨hsd.2.1, hsd.2.2⟩

/-! ## 6. Canonical Semantic Predicates for `Eq`, `Iff`, `Nonempty`, `Quot`, `False` -/

/-- Canonical semantics of `Eq.{u} α a b`: `propTrue` iff `a ≈_α b`, else `propFalse`. -/
@[expose] noncomputable def HasCanonicalEq {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) : Prop :=
  ∀ (u : Nat) (hu : InBound u) (S a b : H.Val),
    H.mem S (H.car (H.USetoid u hu)) →
    H.mem a (H.car S) →
    H.mem b (H.car S) →
    H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [u]) S) a) b =
      @dite _ (H.sEq S a b) (Classical.propDecidable _) (fun _ => H.propTrue) (fun _ => H.propFalse)

/-- Canonical semantics of `Iff a b`: `propTrue` iff `(a = propTrue ↔ b = propTrue)`. -/
@[expose] noncomputable def HasCanonicalIff {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) : Prop :=
  ∀ (a b : H.Val),
    H.mem a H.propSet → H.mem b H.propSet →
    H.rawApp (H.rawApp (M.val vNameIff []) a) b =
      @dite _ (a = H.propTrue ↔ b = H.propTrue) (Classical.propDecidable _)
        (fun _ => H.propTrue) (fun _ => H.propFalse)

/-- Canonical semantics of `Nonempty.{u} α`: `propTrue` iff `∃ x, x ∈ car α`. -/
@[expose] noncomputable def HasCanonicalNonempty {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) : Prop :=
  ∀ (u : Nat) (hu : InBound u) (S : H.Val),
    H.mem S (H.car (H.USetoid u hu)) →
    H.rawApp (M.val vNameNonempty [u]) S =
      @dite _ (∃ x, H.mem x (H.car S)) (Classical.propDecidable _)
        (fun _ => H.propTrue) (fun _ => H.propFalse)

/-- Canonical semantics of `Quot` and `Quot.mk`. -/
@[expose] noncomputable def HasCanonicalQuot {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) : Prop :=
  (∀ (u : Nat) (hu : InBound u) (S r : H.Val),
    H.mem S (H.car (H.USetoid u hu)) →
    H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)) →
    H.rawApp (H.rawApp (M.val vNameQuot [u]) S) r = H.sQuot S r) ∧
  (∀ (u : Nat) (hu : InBound u) (S r a : H.Val),
    H.mem S (H.car (H.USetoid u hu)) →
    H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)) →
    H.mem a (H.car S) →
    H.rawApp (H.rawApp (H.rawApp (M.val vNameQuotMk [u]) S) r) a = a)

/-- Canonical semantics of `False`: `M.val vNameFalse [] = H.propFalse`. -/
@[expose] def HasCanonicalFalse {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (falseName : VName) : Prop :=
  M.val falseName [] = H.propFalse

/-! ## 7. Extension Preservation for `VEnv.addQuot` & `std3` Axioms -/

/-- Semantic interpretation of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`. -/
@[expose] noncomputable def interpQuot {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) : ConstInterp H :=
  let quotFn : List Nat → H.Val := fun us =>
    let u := us.getD 0 0
    @dite _ (InBound u) (Classical.propDecidable _) (fun hu =>
      H.rawLam (H.car (H.USetoid u hu)) fun S =>
        let relTy := H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero
        H.rawLam (H.car relTy) fun r => H.sQuot S r) (fun _ => H.empty)
  let mkFn : List Nat → H.Val := fun us =>
    let u := us.getD 0 0
    @dite _ (InBound u) (Classical.propDecidable _) (fun hu =>
      H.rawLam (H.car (H.USetoid u hu)) fun S =>
        let relTy := H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero
        H.rawLam (H.car relTy) fun _ =>
          H.rawLam (H.car S) fun a => a) (fun _ => H.empty)
  let liftFn : List Nat → H.Val := fun us =>
    let u := us.getD 0 0
    let w := us.getD 1 0
    @dite _ (InBound u ∧ InBound w) (Classical.propDecidable _) (fun h =>
      H.rawLam (H.car (H.USetoid u h.1)) fun S =>
        let relTy := H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero
        H.rawLam (H.car relTy) fun r =>
          H.rawLam (H.car (H.USetoid w h.2)) fun B =>
            H.rawLam (H.car (H.sPi S fun _ => B)) fun f =>
              let sanTy := H.sPi S fun a => H.sPi S fun b =>
                H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
                  H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B)
                    (H.rawApp f a)) (H.rawApp f b)
              H.rawLam (H.car sanTy) fun _ =>
                H.rawLam (H.car (H.sQuot S r)) fun q => H.rawApp f q) (fun _ => H.empty)
  let indFn : List Nat → H.Val := fun us =>
    let u := us.getD 0 0
    @dite _ (InBound u) (Classical.propDecidable _) (fun hu =>
      H.rawLam (H.car (H.USetoid u hu)) fun S =>
        let relTy := H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero
        H.rawLam (H.car relTy) fun r =>
          let betaTy := H.sPi (H.sQuot S r) fun _ => H.USetoid 0 H.inBound_zero
          H.rawLam (H.car betaTy) fun β =>
            let hTy := H.sPi S fun a => H.rawApp β a
            H.rawLam (H.car hTy) fun _ =>
              H.rawLam (H.car (H.sQuot S r)) fun _ => H.empty) (fun _ => H.empty)
  (((M.update vNameQuot quotFn).update vNameQuotMk mkFn).update vNameQuotLift liftFn).update
    vNameQuotInd indFn

/-- Extension preservation for `Classical.choice` when `Nonempty` has canonical semantics! -/
theorem envModel_addClassicalChoice {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hfresh : env.constants vNameClassicalChoice = none)
    (hNonemptyC : env.constants vNameNonempty ≠ none)
    (hCanNe : HasCanonicalNonempty H M)
    (hbudC : ∀ c us, c ≠ vNameClassicalChoice → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hbudChoice : ∀ u, bud'.okConst vNameClassicalChoice [u] → InBound u) :
    let choiceFn : List Nat → H.Val := fun us =>
      let u := us.getD 0 0
      @dite _ (InBound u) (Classical.propDecidable _) (fun hu =>
        H.rawLam (H.car (H.USetoid u hu)) fun S =>
          H.rawLam (H.car (H.rawApp (M.val vNameNonempty [u]) S)) fun _ =>
            @dite _ (∃ x, H.mem x (H.car S)) (Classical.propDecidable _)
              (fun hex => Classical.choose hex) (fun _ => H.empty)) (fun _ => H.empty)
    EnvModel H bud' (env.addConstRaw vNameClassicalChoice ⟨1, vClassicalChoiceType⟩)
      (M.update vNameClassicalChoice choiceFn) := by
  intro choiceFn
  have htyUses : vClassicalChoiceType.hasConst (fun n => (env.constants n).isNone) = false := by
    simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
    cases h : env.constants vNameNonempty with
    | none => exact False.elim (hNonemptyC h)
    | some _ => rfl
  refine envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses ?_
  intro us hlen hok
  match us, hlen with
  | [u], _ =>
    have hu : InBound u := hbudChoice u hok
    have hRinner : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
        H.IsRespFam (H.rawApp (M.val vNameNonempty [u]) S) (fun _ => S) := fun S hS => by
      have hNe := hCanNe u hu S hS
      have hNeS : H.IsSetoid (H.rawApp (M.val vNameNonempty [u]) S) := by
        rw [hNe]; split
        · exact H.isSetoid_propTrue
        · exact H.isSetoid_propFalse
      exact ⟨hNeS, fun _ _ => H.isSetoid_of_mem_USetoid hS, fun _ _ _ => rfl⟩
    have hRouter : H.IsRespFam (H.USetoid u hu) (fun S =>
        H.sPi (H.rawApp (M.val vNameNonempty [u]) S) fun _ => S) := by
      refine ⟨H.isSetoid_USetoid u hu,
        fun S hS => H.isSetoid_sPi_of_resp (hRinner S hS),
        fun S1 S2 h12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp h12; rfl⟩
    have htyEq : evalExpr H M (fun i => [u].getD i 0) [] vClassicalChoiceType =
        H.sPi (H.USetoid u hu) (fun S =>
          H.sPi (H.rawApp (M.val vNameNonempty [u]) S) fun _ => S) := by
      simp only [vClassicalChoiceType, evalExpr, VLevel.eval, List.getD_cons_zero,
        List.getD_cons_succ, List.map_cons, List.map_nil, evalSort_inBound H hu]
    dsimp only
    rw [htyEq]
    refine ⟨H.isSetoid_sPi_of_resp hRouter, ?_⟩
    have hchEq : choiceFn [u] = H.rawLam (H.car (H.USetoid u hu)) (fun S =>
        H.rawLam (H.car (H.rawApp (M.val vNameNonempty [u]) S)) fun _ =>
          @dite _ (∃ x, H.mem x (H.car S)) (Classical.propDecidable _)
            (fun hex => Classical.choose hex) (fun _ => H.empty)) := by
      change @dite _ (InBound u) (Classical.propDecidable _) _ _ = _
      exact dite_eq_left hu
    rw [hchEq]
    apply H.sLam_mem_sPi hRouter
    intro S1 S2 hS12
    obtain ⟨hS1, rfl⟩ := H.sEq_USetoid.mp hS12
    apply H.sLam_sEq_sPi (hRinner S1 hS1)
    intro h1 h2 hh12
    have hh1m := (hRinner S1 hS1).1.sEq_mem_left hh12
    rw [hCanNe u hu S1 hS1] at hh1m
    have hex : ∃ x, H.mem x (H.car S1) := by
      by_cases h : ∃ x, H.mem x (H.car S1)
      · exact h
      · rw [dite_eq_right h, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hh1m
        exact False.elim (H.not_mem_empty _ hh1m)
    rw [dite_eq_left hex]
    exact (H.isSetoid_of_mem_USetoid hS1).sEq_refl (Classical.choose_spec hex)

/-- If `S` is a setoid and `B x = propTrue` for all `x ∈ car S`, then `sPi S B = propTrue`. -/
theorem sPi_eq_propTrue_of_all {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {S : H.Val} {B : H.Val → H.Val} (hS : H.IsSetoid S)
    (hB : ∀ x, H.mem x (H.car S) → B x = H.propTrue) : H.sPi S B = H.propTrue := by
  have hR : H.IsRespFam S B :=
    ⟨hS, fun x hx => by rw [hB x hx]; exact H.isSetoid_propTrue,
     fun x y hxy => by rw [hB x (hS.sEq_mem_left hxy), hB y (hS.sEq_mem_right hxy)]⟩
  exact (H.sPi_prop_collapse hR fun x hx => by
    rw [hB x hx]; exact H.mem_propSet.mpr (Or.inr rfl)).2.mpr hB

private theorem inBound_max_one_expr {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {u : Nat} (hu : InBound u) : InBound (Nat.max 1 u) := by
  cases u with
  | zero => exact H.inBound_one
  | succ n =>
    have h : Nat.max 1 (n + 1) = n + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le n))
    rw [h]
    exact hu

/-- Extension preservation for Lean `4.38.0` `Quot.sound` (`Eq.{max 1 u}`) when `Eq` and `Quot`
have canonical semantics! -/
theorem envModel_addQuotSound {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hfresh : env.constants vNameQuotSound = none)
    (hEqC : env.constants vNameEq ≠ none)
    (hQuotC : env.constants vNameQuot ≠ none)
    (hQuotMkC : env.constants vNameQuotMk ≠ none)
    (hCanEq : HasCanonicalEq H M) (hCanQuot : HasCanonicalQuot H M)
    (hbudC : ∀ c us, c ≠ vNameQuotSound → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hbudSound : ∀ u, bud'.okConst vNameQuotSound [u] → InBound u) :
    EnvModel H bud' (env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType⟩)
      (M.update vNameQuotSound fun _ => H.empty) := by
  have htyUses : vQuotSoundType.hasConst (fun n => (env.constants n).isNone) = false := by
    simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
      List.foldl_nil, Bool.or_false, Bool.false_or]
    cases h1 : env.constants vNameEq with
    | none => exact False.elim (hEqC h1)
    | some _ =>
      cases h2 : env.constants vNameQuot with
      | none => exact False.elim (hQuotC h2)
      | some _ =>
        cases h3 : env.constants vNameQuotMk with
        | none => exact False.elim (hQuotMkC h3)
        | some _ => rfl
  refine envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses ?_
  intro us hlen hok
  match us, hlen with
  | [u], _ =>
    have hu : InBound u := hbudSound u hok
    have hmax : InBound (Nat.max 1 u) := inBound_max_one_expr H hu
    have htyProp : evalExpr H M (fun i => [u].getD i 0) [] vQuotSoundType = H.propTrue := by
      simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
        evalExpr, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
        List.map_nil, Nat.zero_add, evalSort_inBound H hu, evalSort_inBound H H.inBound_zero]
      apply sPi_eq_propTrue_of_all (H.isSetoid_USetoid u hu)
      intro S hS
      have hRelResp : H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) :=
        ⟨H.isSetoid_of_mem_USetoid hS,
         fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
           fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
         fun _ _ _ => rfl⟩
      apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp hRelResp)
      intro r hr
      apply sPi_eq_propTrue_of_all (H.isSetoid_of_mem_USetoid hS)
      intro a ha
      apply sPi_eq_propTrue_of_all (H.isSetoid_of_mem_USetoid hS)
      intro b hb
      have hrm := (H.mem_car_sPi hRelResp).mp hr
      have hra := (H.mem_rawPi.mp hrm.1).2 a ha
      have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
        ⟨H.isSetoid_of_mem_USetoid hS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero,
         fun _ _ _ => rfl⟩
      have hrab := (H.mem_rawPi.mp ((H.mem_car_sPi hRinner).mp hra).1).2 b hb
      have hrabProp : H.mem (H.rawApp (H.rawApp r a) b) H.propSet := H.mem_USetoid_zero.mp hrab
      apply sPi_eq_propTrue_of_all (H.prop_isSetoid hrabProp)
      intro p hp
      have hrabT : H.rawApp (H.rawApp r a) b = H.propTrue :=
        (H.prop_proof_irrel hrabProp hp hp).2.2
      have hQmem : H.mem (H.sQuot S r) (H.car (H.USetoid (Nat.max 1 u) hmax)) :=
        H.mem_USetoid_of_le (Nat.le_max_right 1 u) (hk2 := hmax) (H.sQuot_mem_USetoid hS)
      rw [hCanQuot.1 u hu S r hS hr, hCanQuot.2 u hu S r a hS hr ha,
        hCanQuot.2 u hu S r b hS hr hb,
        hCanEq (Nat.max 1 u) hmax (H.sQuot S r) a b hQmem
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha)
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using hb)]
      have hsEqQ : H.sEq (H.sQuot S r) a b := by
        rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep]
        refine ⟨H.pair_mem_prod.mpr ⟨ha, hb⟩, ?_⟩
        rw [H.fst_pair, H.snd_pair]
        exact .base (Or.inr hrabT)
      exact dite_eq_left hsEqQ
    dsimp only
    rw [htyProp]
    exact ⟨H.isSetoid_propTrue, by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
