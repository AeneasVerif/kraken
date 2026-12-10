/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Tactic
public meta import SundanceTactic.Tactic
public meta import Lean

/-!
# End-to-end `Nat → Int` normalization tests for `by sundance` (`SundanceTacticTest/Nat.lean`)

Tests `SundanceTactic.Preprocess` (`sundance.preprocessNat`): non-negativity, `Nat` linear
arithmetic (`Nat.succ`, `+`, literal `*` on either side, `≤`, `<`, `≥`, `>`, `=`, `≠`), truncated
subtraction (`natSub_spec`), mixed `Nat`/`Int` casts, unary `Nat`-domain uninterpreted functions
and predicates, compound/opaque `Nat` atoms, and `#assert_sundance_axioms` hygiene on every
theorem (`<= std3` plus one checker observation axiom).
-/

set_option autoImplicit false

open Lean Elab Command

/-- Fail unless the axioms of `n` are standard plus exactly one `runExec` observation axiom
(`_interp_obs*` or `_native_obs*`; only the given kind if `interp` / `native` is given). -/
elab "#assert_sundance_axioms " n:ident kind:(ppSpace ident)? : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms n
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let obs := axs.filter fun a => !std.contains a
  let kinds := match kind.map (·.getId.toString) with
    | some k => [s!"_{k}_obs"]
    | none => ["_interp_obs", "_native_obs"]
  let isObs (a : Name) : Bool := match privateToUserName a with
    | .str _ s => kinds.any fun k => s.startsWith k
    | _ => false
  unless obs.all isObs do
    throwError "unexpected axioms {obs}"
  unless obs.size == 1 do throwError "expected one observation axiom, got {obs}"

/-! ## Core `Nat` LIA & non-negativity -/

theorem nat_nonneg (n : Nat) : 0 ≤ n := by sundance
#assert_sundance_axioms nat_nonneg

theorem nat_add_comm_lt (a b : Nat) (h : a + 2 * b < 10) (h2 : b ≥ 5) : False := by sundance
#assert_sundance_axioms nat_add_comm_lt

theorem nat_succ_mul_right (a : Nat) (h : Nat.succ a = a * 2) : a = 1 := by sundance
#assert_sundance_axioms nat_succ_mul_right

theorem nat_let_bind (a b : Nat) (h : b ≤ a) : let m := a + 1; b < m := by sundance
#assert_sundance_axioms nat_let_bind

theorem nat_list_len_nonneg (xs : List Int) : 0 ≤ xs.length := by sundance
#assert_sundance_axioms nat_list_len_nonneg

/-! ## Truncated `Nat` subtraction -/

theorem nat_sub_trunc (a b : Nat) (h : a < b) : a - b = 0 := by sundance
#assert_sundance_axioms nat_sub_trunc

theorem nat_sub_exact (a b : Nat) (h : b ≤ a) : (a - b) + b = a := by sundance
#assert_sundance_axioms nat_sub_exact

/-! ## Mixed `Nat` and `Int` -/

theorem nat_mixed_int (n : Nat) (x : Int) (h : (n : Int) + x ≤ 0) (h2 : x > 0) : False := by
  sundance
#assert_sundance_axioms nat_mixed_int

theorem nat_mixed_int_fn (n : Nat) (x : Int) (g : Nat → Int → Int)
    (h₁ : g n x < (n : Int)) (h₂ : (n : Int) ≤ g n x) : False := by
  sundance
#assert_sundance_axioms nat_mixed_int_fn

/-! ## `Nat`-domain uninterpreted functions & predicates -/

theorem nat_uf (a b : Nat) (f : Nat → Nat) (h : a + 1 = b + 1) : f a = f b := by sundance
#assert_sundance_axioms nat_uf

theorem nat_uf_three (a b c : Nat) (f : Nat → Nat) (h₁ : a + 1 = b + 1) (h₂ : f c ≥ 10) :
    f a = f b := by
  sundance
#assert_sundance_axioms nat_uf_three

theorem nat_uf_nonneg (n : Nat) (f : Nat → Nat) (h : f n < 1) : f n = 0 := by sundance
#assert_sundance_axioms nat_uf_nonneg

theorem nat_to_int_uf (a b : Nat) (f : Nat → Int) (h : a + 1 = b + 1) :
    f a - 1 = f b - 1 := by
  sundance
#assert_sundance_axioms nat_to_int_uf

theorem nat_pred_uf (a b : Nat) (P : Nat → Prop) (h : a + 1 = b + 1) (hp : P a) : P b := by
  sundance
#assert_sundance_axioms nat_pred_uf

theorem nat_dvd_imp (a b : Nat) (h₁ : a ∣ b → a ≤ b) (h₂ : b < a) : ¬ (a ∣ b) := by sundance
#assert_sundance_axioms nat_dvd_imp

/-! ## Negative countermodels & option tests -/

/--
satisfiable (in the fragment: 4 hypotheses, 10 nodes)
counterexample:
  a := 0
  b := 0
-/
#guard_msgs (substring := true) in
example (a b : Nat) (h : a ≤ b) : a < b := by sundance

/--
counterexample:
  n := 0
  P := [0 ↦ True, 1 ↦ False]
-/
#guard_msgs (substring := true) in
example (n : Nat) (P : Nat → Prop) (h : P n) : P (n + 1) := by sundance

/-- satisfiable (in the fragment: 1 hypotheses, 6 nodes) -/
#guard_msgs (substring := true) in
set_option sundance.preprocessNat false in
example (n : Nat) : 0 ≤ n := by sundance
