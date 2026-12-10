/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Tactic
public import SundanceTactic.Derive
public import SundanceTacticTest.AxiomCheck
public meta import SundanceTactic.Tactic
public meta import SundanceTacticTest.AxiomCheck
public meta import Lean

/-!
# First-order quantifiers in `by sundance` (`SundanceTacticTest/Quant.lean`)

Positive goals with `∀`/`∃` over `Int` and uninterpreted sorts, in hypotheses and the goal
(goal `∀` is introduced, `∃` hypotheses are destructured), satisfiable goals that must fail, and
goals on which the solver gives up.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ## Positive -/

theorem quant_exists_hyp (P : Int → Prop) (h : ∃ x, P x) (h2 : ∀ x, ¬ P x) : False := by
  sundance
#assert_sundance_axioms quant_exists_hyp

theorem quant_exists_goal (P : Int → Prop) (a : Int) (h : P a) : ∃ y, P y := by sundance
#assert_sundance_axioms quant_exists_goal

theorem quant_usort (α : Type) [Inhabited α] (f : α → α) (h : ∀ x : α, f x = x) (a : α) :
    f (f a) = a := by sundance
#assert_sundance_axioms quant_usort

theorem quant_usort_nonempty (α : Type) [Nonempty α] (P : α → Prop) (h : ∀ x, P x) (a : α) :
    P a := by sundance
#assert_sundance_axioms quant_usort_nonempty

theorem quant_imp_body (P Q : Int → Prop) (h1 : ∀ x, P x → Q x) (a : Int) (h2 : P a) : Q a := by
  sundance
#assert_sundance_axioms quant_imp_body

theorem quant_iff_body (P Q : Int → Prop) (h : ∀ x, P x ↔ Q x) (a : Int) (h2 : ¬ Q a) : ¬ P a := by
  sundance
#assert_sundance_axioms quant_iff_body

theorem quant_not_exists (P : Int → Prop) (h : ¬ ∃ x, P x) (a : Int) : ¬ P a := by sundance
#assert_sundance_axioms quant_not_exists

theorem quant_not_forall (P : Int → Prop) (h : ¬ ∀ x, P x) : ∃ x, ¬ P x := by sundance
#assert_sundance_axioms quant_not_forall

theorem quant_and_body (P : Int → Prop) (h : ∀ x, P x ∧ x = x) (a : Int) : P a := by sundance
#assert_sundance_axioms quant_and_body

theorem quant_usort_all_eq (α : Type) [Inhabited α] (h : ∀ x y : α, x = y) (a b : α) : a = b := by
  sundance
#assert_sundance_axioms quant_usort_all_eq

/-! A closed quantifier referenced from another quantifier body gets both polarity flags; here
its negative axiom `Q sk → ∀ y, Q y` is needed (in the antecedent, and under `¬`). -/

theorem quant_nested_gnd_antecedent (P Q : Int → Prop) (h : ∀ x : Int, (∀ y : Int, Q y) → P x)
    (hQ : ∀ z : Int, Q z ∧ True) (a : Int) : P a := by sundance
#assert_sundance_axioms quant_nested_gnd_antecedent

theorem quant_nested_gnd_not (P Q : Int → Prop) (h : ∀ x : Int, P x → ¬ ∀ y : Int, Q y)
    (hQ : ∀ z : Int, Q z ∧ True) (a : Int) : ¬ P a := by sundance
#assert_sundance_axioms quant_nested_gnd_not

/-! Lean `Bool` and `Nat` binders range over uninterpreted sorts with carriers `Bool`/`Nat`. A
quantified hypothesis mentioning `Nat` turns off the `Nat` lifting, which would rewrite only the
ground occurrences. -/

theorem quant_bool_binder_fun (f : Bool → Int) (h : ∀ b, f b = 0) : f true = 0 := by sundance
#assert_sundance_axioms quant_bool_binder_fun

theorem quant_bool_binder_pred (P : Bool → Prop) (h : ∀ b, P b) : P true := by sundance
#assert_sundance_axioms quant_bool_binder_pred

theorem quant_nat_binder (P : Nat → Prop) (h : ∀ n : Nat, P n) : P 3 := by sundance
#assert_sundance_axioms quant_nat_binder

/-! Quantifiers over datatype-typed terms are atoms with datatypes enabled; a satisfiable result
then triggers the retry without datatypes, where the sorts are uninterpreted. -/

open LeanQbe.T.Examples.Sundance.Tactic in
inductive QShape where
  | circle (r : Int)
  | rect (w h : Int)
  | empty
  deriving SmtDatatype

theorem quant_dt_binder_option (P : Option Int → Prop) (h : ∀ x : Option Int, P x) : P none := by
  sundance
#assert_sundance_axioms quant_dt_binder_option

theorem quant_dt_binder_user (P : QShape → Prop) (h : ∀ x : QShape, P x) : P .empty := by
  sundance
#assert_sundance_axioms quant_dt_binder_user

theorem quant_dt_ctor_option (f : Int → Option Int) (h : ∀ x : Int, f x = some x) :
    f 2 = some 2 := by sundance
#assert_sundance_axioms quant_dt_ctor_option

theorem quant_dt_ctor_user (P : QShape → Prop) (h : ∀ x : Int, P (.circle x)) :
    P (.circle 3) := by sundance
#assert_sundance_axioms quant_dt_ctor_user

theorem quant_dt_uf_result (f : Int → QShape) (h : ∀ x : Int, f x = .empty) : f 3 = .empty := by
  sundance
#assert_sundance_axioms quant_dt_uf_result

theorem quant_dt_ground_eq (o : Option Int) (ho : o = some 5) (P : Int → Prop)
    (h : ∀ x : Int, o = some x → P x) : P 5 := by sundance
#assert_sundance_axioms quant_dt_ground_eq

/-! ## Satisfiable: must fail -/

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 3 hypotheses, 9 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (P : Bool → Prop) (h : ∀ b : Bool, b = true ∨ b = false) (h1 : P true) : P false := by
  sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 6 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (P : Int → Prop) (h : ∀ x, P x → P x) (a : Int) : P a := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 8 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (f : Int → Int) (h : ∀ x, f x = f x) (a : Int) : f a = 0 := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 5 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (P : Int → Prop) (h : ∀ x, P x) : ∀ x, ¬ P x := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 6 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (P Q : Int → Prop) (h : ∀ x, P x ∨ Q x) (a : Int) : P a := by sundance

/-- satisfiable -/
#guard_msgs (substring := true) in
example (P : Int → Prop) (s : QShape) (h : ∀ x : Int, P x → s = .empty) (a : Int) (ha : P a) :
    s = .circle 0 := by sundance

/-! ## Known incompleteness -/

-- True, but needs that `Bool` has exactly two elements (the carrier of an uninterpreted sort).
/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 3 hypotheses, 9 nodes)
-/
#guard_msgs in
set_option sundance.showModel false in
example (P : Bool → Prop) (h1 : P true) (h2 : P false) : ∀ b, P b := by sundance

-- A positive `∃` below `∨`. Over `Int`, the solver appends assertions that the prefix check
-- rejects; over a usort, it gives up.
/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (P : Int → Prop) (h : (∃ x : Int, P x) ∨ False) (h2 : ∀ x, ¬ P x) : False := by sundance

/--
error: sundance: the solver gave up: solver returned UNKNOWN (flags: none)
-/
#guard_msgs in
example (α : Type) [Inhabited α] (P : α → Prop) (h : (∃ x : α, P x) ∨ False) (h2 : ∀ x, ¬ P x) :
    False := by sundance

/-! ## Needs appended-assertion support

These are true. The solver adds assertions (instances, arithmetic lemmas) to the problem, and the
prefix check rejects a problem that does not extend the encoded goal. -/

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x, f x > x) (a : Int) : f a > a := by sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x, 2 * f x = x) : f 2 = 1 := by sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x, f x = 3 * x - (-x) + 1) : f 2 = 9 := by sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x, f x = -3 * x) : f 2 = -6 := by sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (P : Int → Prop) (h : ∀ x, P x) : ∀ y, P (y + 1) := by sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (R : Int → Int → Prop) (h1 : ∀ x, ∃ y, R x y) (h2 : ∀ x y, ¬ R x y) : False := by
  sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x y, x ≤ y → f x ≤ f y) (a b : Int) (hab : a ≤ b) : f a ≤ f b := by
  sundance

/--
error: sundance: the solver's problem extension is not accepted by the kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)
-/
#guard_msgs in
example (f : Nat → Int) (h : ∀ n : Nat, f n ≥ 0) : f 3 ≥ 0 := by sundance

/-! ## The solver gives up -/

/--
error: sundance: the solver gave up: solver returned UNKNOWN (flags: none)
-/
#guard_msgs in
example (f : Int → Int) (h : ∀ x, f x > x) : False := by sundance

/--
error: sundance: the solver gave up: solver returned UNKNOWN (flags: none)
-/
#guard_msgs in
example (h : ∀ x : Int, x ≤ x) (a b : Int) : a ≤ b := by sundance

/--
error: sundance: the solver gave up: solver returned UNKNOWN (flags: unsupported)
-/
#guard_msgs in
example (f : BitVec 8 → BitVec 8) (h : ∀ x, f x = x) (a : BitVec 8) : f (f a) = a := by sundance
