/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Tactic
public import SundanceTacticTest.AxiomCheck
public meta import SundanceTactic.Tactic
public meta import SundanceTacticTest.AxiomCheck
public meta import Lean

/-!
# Higher-order quantifiers in `by sundance` (`SundanceTacticTest/HigherOrder.lean`)

Quantifiers over functions, predicates, `Prop` and types are outside the first-order fragment.
They become atoms, so `sundance` fails with a satisfiable verdict that names them. A
higher-order `∀` in the goal is introduced, and the rest is first order.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (g : Int → Int), g 0 = 0
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ g : Int → Int, g 0 = 0) : False := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (p : Prop), p ∨ ¬p
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ p : Prop, p ∨ ¬ p) : False := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (P : Int → Prop), P 0 ∨ ¬P 0
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ P : Int → Prop, P 0 ∨ ¬ P 0) : False := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (α : Type), Nonempty α
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ α : Type, Nonempty α) : False := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 4 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∃ f, f 0 = 1
-/
#guard_msgs in
set_option sundance.showModel false in
example : ∃ f : Int → Int, f 0 = 1 := by sundance

-- A dependent binder (`h` is used in the body) is outside the fragment.
/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (x : Int) (h : 0 < x), ⟨x, h⟩.val = x
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ x : Int, ∀ h : 0 < x, (⟨x, h⟩ : {y : Int // 0 < y}).val = x) : False := by
  sundance

-- A block mixing a first-order and a function binder is atomized as a whole.
/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (x : Int) (g : Int → Int), g x = x
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ x : Int, ∀ g : Int → Int, g x = x) : False := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (α : Type) [Inhabited α], ∃ x, x = x
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ (α : Type) [Inhabited α], ∃ x : α, x = x) : False := by sundance

universe u

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (α : Sort u), Nonempty α → Nonempty α
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ α : Sort u, Nonempty α → Nonempty α) : False := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 1 hypotheses, 3 nodes)
quantified propositions outside the quantifier fragment, treated as atoms:
  ∀ (α : Type u), Nonempty α → Nonempty α
-/
#guard_msgs in
set_option sundance.showModel false in
example (h : ∀ α : Type u, Nonempty α → Nonempty α) : False := by sundance

-- A quantifier under a lambda is not reified: the lambda is an opaque value. Syntactically equal
-- lambdas are the same atom; lambdas equal only up to quantifier reasoning are not identified.
theorem ho_lambda_same (P : (Int → Prop) → Prop) (h : P (fun x => ∀ y : Int, x ≤ y)) :
    P (fun x => ∀ y : Int, x ≤ y) := by sundance
#assert_sundance_axioms ho_lambda_same

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 7 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (P : (Int → Prop) → Prop) (h : P (fun x => ∀ y : Int, x ≤ y))
    (h2 : ¬ P (fun x => ∀ z : Int, x ≤ z + 0)) : False := by sundance

-- A higher-order `∀` in the goal is introduced; the remaining goal is first order.
theorem ho_goal_intro : ∀ f : Int → Int, ∀ x, f x = x → f (f x) = x := by sundance
#assert_sundance_axioms ho_goal_intro
