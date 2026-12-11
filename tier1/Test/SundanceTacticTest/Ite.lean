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
# `if-then-else` in `by sundance` (`SundanceTacticTest/Ite.lean`)

`ite`, non-dependent `dite`, `cond`/`bif` and `max`/`min` per sort (`Prop`, `Int`, `BitVec`,
uninterpreted sorts), nested, under function symbols, with `Nat` preprocessing, satisfiable goals,
and a 200-deep chain.
-/

set_option autoImplicit false

/-! ## Int -/

theorem ite_int_bound (c : Prop) [Decidable c] (x y : Int) (hx : x ≤ 5) (hy : y ≤ 5) :
    (if c then x else y) ≤ 5 := by
  sundance
#assert_sundance_axioms ite_int_bound

theorem ite_int_cmp (x y : Int) : x ≤ (if x < y then y else x) := by sundance
#assert_sundance_axioms ite_int_cmp

/-! ## BitVec -/

theorem ite_bv_cases (c : Prop) [Decidable c] (x y : BitVec 8) :
    (if c then x else y) = x ∨ (if c then x else y) = y := by
  sundance
#assert_sundance_axioms ite_bv_cases

/-! ## Prop -/

theorem ite_prop (c p q : Prop) [Decidable c] (h : if c then p else q) (hp : ¬p) : q := by
  sundance
#assert_sundance_axioms ite_prop

/-! ## Uninterpreted sorts -/

theorem ite_usort (α : Type) (c : Prop) [Decidable c] (x y : α) (f : α → α) (h : x = y) :
    f (if c then x else y) = f x := by
  sundance
#assert_sundance_axioms ite_usort

theorem ite_int_dite (c : Prop) [Decidable c] (x : Int) (hx : 0 ≤ x) :
    0 ≤ (if _h : c then x else x + 1) := by
  sundance
#assert_sundance_axioms ite_int_dite

theorem ite_int_nested (c d : Prop) [Decidable c] [Decidable d] (x y z : Int) (hx : x < 3)
    (hy : y < 3) (hz : z < 3) : (if c then (if d then x else y) else z) < 3 := by
  sundance
#assert_sundance_axioms ite_int_nested

theorem ite_int_uf (f : Int → Int) (x y : Int) (h : x = y) :
    f (if x < y then x else y) = f x := by
  sundance
#assert_sundance_axioms ite_int_uf

theorem ite_int_shared (c : Prop) [Decidable c] (x y : Int) :
    (if c then x else y) - (if c then x else y) = 0 := by
  sundance
#assert_sundance_axioms ite_int_shared

theorem ite_cond_int (b : Bool) (x y : Int) (hx : x ≤ 1) (hy : y ≤ 1) :
    (bif b then x else y) ≤ 1 := by
  sundance
#assert_sundance_axioms ite_cond_int

theorem ite_cond_cond (b : Bool) (x y : Int) (h : b = true) : (cond b x y) = x := by
  sundance
#assert_sundance_axioms ite_cond_cond

theorem max_int (x y : Int) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) := by
  sundance
#assert_sundance_axioms max_int

theorem min_int (x y : Int) : min x y ≤ x ∧ min x y ≤ y := by sundance
#assert_sundance_axioms min_int

theorem max_min_int (x y : Int) : max x y + min x y = x + y := by sundance
#assert_sundance_axioms max_min_int

/-! ## BitVec, more -/

theorem ite_bv_cmp (x y : BitVec 16) : (if x ≤ y then y else x) ≥ x := by sundance
#assert_sundance_axioms ite_bv_cmp

theorem ite_bv_nested (c d : Prop) [Decidable c] [Decidable d] (x y z : BitVec 8)
    (h : x = y) (h' : y = z) : (if c then (if d then x else y) else z) = x := by
  sundance
#assert_sundance_axioms ite_bv_nested

theorem ite_bv_arith (c : Prop) [Decidable c] (x : BitVec 32) :
    (if c then x + 1 else x + 1) = x + 1 := by
  sundance
#assert_sundance_axioms ite_bv_arith

theorem ite_bv_uf (f : BitVec 8 → BitVec 8) (c : Prop) [Decidable c] (x y : BitVec 8)
    (h : x = y) : f (if c then x else y) = f y := by
  sundance
#assert_sundance_axioms ite_bv_uf

theorem ite_bv_dite (c : Prop) [Decidable c] (x : BitVec 8) :
    (if _h : c then x &&& x else x ||| x) = x := by
  sundance
#assert_sundance_axioms ite_bv_dite

theorem max_bv (x y : BitVec 8) : x ≤ max x y ∧ y ≤ max x y := by sundance
#assert_sundance_axioms max_bv

theorem min_bv (x y : BitVec 64) : min x y ≤ x ∧ min x y ≤ y := by sundance
#assert_sundance_axioms min_bv

/-! ## Prop, more -/

theorem ite_prop_arith (x y : Int) (h : if x < y then y < x else x < y) : False := by sundance
#assert_sundance_axioms ite_prop_arith

theorem ite_prop_goal (c : Prop) [Decidable c] (p : Prop) (hp : p) : if c then p else p := by
  sundance
#assert_sundance_axioms ite_prop_goal

theorem ite_prop_dite (c p q : Prop) [Decidable c] (hp : p) (hq : q) :
    if _h : c then p else q := by
  sundance
#assert_sundance_axioms ite_prop_dite

/-! ## Uninterpreted sorts, more -/

theorem ite_usort_cases (α : Type) (c : Prop) [Decidable c] (x y : α) :
    (if c then x else y) = x ∨ (if c then x else y) = y := by
  sundance
#assert_sundance_axioms ite_usort_cases

theorem ite_usort_int (α : Type) (c : Prop) [Decidable c] (x y : α) (g : α → Int)
    (hx : g x ≤ 0) (hy : g y ≤ 0) : g (if c then x else y) ≤ 0 := by
  sundance
#assert_sundance_axioms ite_usort_int

/-! ## Satisfiable -/

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (c : Prop) [Decidable c] (x y : Int) (hx : x ≤ 5) : (if c then x else y) ≤ 5 := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (c : Prop) [Decidable c] (x y : BitVec 8) : (if c then x else y) = x := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (c : Prop) [Decidable c] (x : Int) : (if _h : c then x else x + 1) = x := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (c p q : Prop) [Decidable c] (hp : p) : if c then q else p := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (x y : Int) : max x y = x := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (x y : BitVec 8) : min x y = y := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (b : Bool) (x y : Int) (hx : x ≤ 0) : (bif b then x else y) ≤ 0 := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (α : Type) [DecidableEq α] (x y z : α) : (if x = y then z else x) = z := by
  sundance

/-! ## Instances, dependent `dite`, `bif decide` -/

theorem ite_two_insts (c : Prop) (i₁ i₂ : Decidable c) (x y : Int)
    (h : @ite Int c i₁ x y = 0) : @ite Int c i₂ x y = 0 := by
  sundance
#assert_sundance_axioms ite_two_insts

theorem ite_bv_classical (x y : BitVec 8) (h : (if x = y then x else y) = 3#8) :
    @ite _ (x = y) (Classical.propDecidable _) x y = 3#8 := by
  sundance
#assert_sundance_axioms ite_bv_classical

/-- A `dite` whose branch uses the hypothesis is an atom. -/
theorem dite_dependent (x : Int) (f : 0 < x → Int) (h : (if h : 0 < x then f h else 0) = x) :
    (if h : 0 < x then f h else 0) = x := by
  sundance
#assert_sundance_axioms dite_dependent

theorem bif_decide_int (x y : Int) : (bif decide (x < y) then y else x) ≥ x := by sundance
#assert_sundance_axioms bif_decide_int

theorem bif_decide_bv (x y : BitVec 8) : (bif decide (x ≤ y) then y else x) ≥ x := by sundance
#assert_sundance_axioms bif_decide_bv

/-! ## With `Nat` preprocessing

A `Nat` in the context turns on the `Nat → Int` preprocessing, which lifts the condition and the
branches of `ite`/`dite`/`cond` and the arguments of `max`/`min`. -/

theorem ite_nat_cond (n : Nat) (x y : Int) (hx : x ≤ 0) (hy : y ≤ 0) :
    (if n ≤ 3 then x else y) ≤ 0 := by
  sundance
#assert_sundance_axioms ite_nat_cond

theorem ite_nat_cond_used (n : Nat) (x : Int) (h : n ≤ 3) : (if n ≤ 5 then x else x + 1) = x := by
  sundance
#assert_sundance_axioms ite_nat_cond_used

theorem ite_nat_valued (n m : Nat) (h : n < m) : (if n < m then m - n else 0) + n = m := by
  sundance
#assert_sundance_axioms ite_nat_valued

theorem dite_nat_cond (n : Nat) (x : Int) (h : 2 ≤ n) : (if _h : n = 0 then 0 else x) = x := by
  sundance
#assert_sundance_axioms dite_nat_cond

theorem bif_nat_cond (n : Nat) (x y : Int) (h : n < 4) : (bif decide (n < 7) then x else y) = x := by
  sundance
#assert_sundance_axioms bif_nat_cond

theorem ite_nat_prop (n : Nat) (p : Prop) (hp : p) (h : n ≤ 1) : if n ≤ 2 then p else False := by
  sundance
#assert_sundance_axioms ite_nat_prop

theorem ite_nat_usort (α : Type) (n : Nat) (a b : α) (h : n ≥ 3) :
    (if n < 2 then a else b) = b := by
  sundance
#assert_sundance_axioms ite_nat_usort

theorem bif_nat_valued (n : Nat) (h : n < 4) : (bif decide (n < 7) then n else 0) = n := by
  sundance
#assert_sundance_axioms bif_nat_valued

theorem bif_nat_valued_var (b : Bool) (n : Nat) (h : b = true) :
    (bif b then n + 1 else 0) = n + 1 := by
  sundance
#assert_sundance_axioms bif_nat_valued_var

theorem ite_nat_nested (n : Nat) (h : n ≤ 1) :
    (if (if n ≤ 2 then n else 5) ≤ 3 then 1 else 0 : Nat) = 1 := by
  sundance
#assert_sundance_axioms ite_nat_nested

theorem ite_nat_shared (n : Nat) (x y : Int) (h1 : (if n ≤ 2 then x else y) = 3)
    (h2 : (if n ≤ 2 then x else y) ≥ 4) : False := by
  sundance
#assert_sundance_axioms ite_nat_shared

theorem ite_nat_prop_branches (n m : Nat) (h : n < m) : if n ≤ m then n < m else m < n := by
  sundance
#assert_sundance_axioms ite_nat_prop_branches

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (n : Nat) (x : Int) (h : n ≤ 5) : (if n ≤ 3 then x else x + 1) = x := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (n m : Nat) : (if n < m then m - n else 0) + n = m := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (α : Type) (n : Nat) (a b : α) (h : n ≥ 1) : (if n < 2 then a else b) = b := by
  sundance

/-- error: sundance: the hypotheses and the negated goal are satisfiable -/
#guard_msgs (substring := true) in
example (n : Nat) (h : n < 9) : (bif decide (n < 7) then n else 0) = n := by
  sundance

theorem max_nat_ctx (n : Nat) (x y z w : Int) (hn : n ≤ 2) :
    max x y ≤ max (max x y) z ∧ max z w ≥ w ∧ min x w ≤ max z x := by
  sundance
#assert_sundance_axioms max_nat_ctx

theorem max_nat_arg (n m : Nat) (h : n ≤ m) : max (n : Int) (m : Int) = m := by
  sundance
#assert_sundance_axioms max_nat_arg

/-! ## Deep chains

`ite_chain% n x` is `if x = 0 then 0 else if x = 1 then 1 else … else n` (`n` nested `ite`s) and
`ite_chain_le% n x` the same with conditions `x ≤ i`; they are built directly because
elaborating the nested syntax exceeds the default `maxRecDepth`. `Int` chains are lowered to
guards and their certificates grow quickly; with the interpreted checker a 20-deep one takes
~12 s, so the 200-deep chain is at `BitVec` (native `Node.ite`, kernel check ~1.2 s). -/

open Lean Meta in
/-- The chain `ite (x ~ 0) 0 (ite (x ~ 1) 1 (… n))` with `~` given by `cond`. -/
meta def iteChain (cond : Expr → Expr → MetaM Expr) (n : Nat) (x : Expr) : MetaM Expr := do
  let ty ← inferType x
  let mut e ← mkNumeral ty n
  for j in [:n] do
    let iE ← mkNumeral ty (n - 1 - j)
    e ← mkAppM ``ite #[← cond x iE, iE, e]
  return e

open Lean Elab Term in
elab "ite_chain% " n:num x:term : term => do
  iteChain Meta.mkEq n.getNat (← elabTerm x none)

open Lean Elab Term in
elab "ite_chain_le% " n:num x:term : term => do
  iteChain (fun a b => Meta.mkAppM ``LE.le #[a, b]) n.getNat (← elabTerm x none)

theorem ite_bv_chain200 (x : BitVec 8) : (ite_chain% 200 x) ≤ 200#8 := by sundance
#assert_sundance_axioms ite_bv_chain200

theorem ite_int_chain20 (x : Int) : (ite_chain_le% 20 x) ≤ 20 := by sundance
#assert_sundance_axioms ite_int_chain20
