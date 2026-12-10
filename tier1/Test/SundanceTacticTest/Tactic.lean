/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Tactic
public meta import SundanceTactic.Tactic
public meta import Lean

/-!
# End-to-end tests for `by sundance` (`SundanceTacticTest/Tactic.lean`)

Positive goals per theory (Prop, LIA, UF, mixed `QF_UFLIA`), one per checker realization
(`sundance.checker`), and negative ones (satisfiable, outside the solver's theories).
`#assert_sundance_axioms` checks that a theorem depends only on `propext`, `Classical.choice`,
`Quot.sound` and one checker observation axiom minted by `runExec`.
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

/-! ## Prop -/

theorem prop_em (p : Prop) : p ∨ ¬p := by sundance
#assert_sundance_axioms prop_em

theorem prop_mp (p q : Prop) (hp : p) (hpq : p → q) : q := by sundance
#assert_sundance_axioms prop_mp

theorem prop_iff (p q r : Prop) (h₁ : p ↔ q) (h₂ : q ↔ r) : p ↔ r := by sundance

/-! ## LIA -/

theorem lia_lt (x y : Int) (h : x ≤ y) : ¬ y < x := by sundance
#assert_sundance_axioms lia_lt

theorem lia_lin (x y : Int) (h₁ : 2 * x + y ≤ 3) (h₂ : y * 3 ≥ 9) (h₃ : x ≥ 1) : False := by
  sundance

/-! ## UF -/

theorem uf_congr (α : Type) (a b : α) (f : α → α) (h : a = b) : f a = f b := by sundance
#assert_sundance_axioms uf_congr

theorem uf_or (α : Type) (a b c : α) (f : α → α) (h : a = b ∨ a = c) (hb : f a ≠ f b) :
    f a = f c := by
  sundance

/-! ## Mixed `QF_UFLIA` -/

theorem uflia_usort_eq (α : Type) (a b : α) (x : Int) (h₁ : a = b) (h₂ : x ≤ 0) : a = b := by
  sundance
#assert_sundance_axioms uflia_usort_eq

theorem uflia_int_fun (x y : Int) (f : Int → Int) (h₁ : x ≤ y) (h₂ : y ≤ x) :
    f (x + 1) = f (y + 1) := by
  sundance
#assert_sundance_axioms uflia_int_fun

theorem uflia_usort_to_int (α : Type) (a b : α) (f : α → Int) (h₁ : a = b)
    (h₂ : f a + 1 ≤ f b) : False := by
  sundance
#assert_sundance_axioms uflia_usort_to_int

theorem uflia_finite_sort (a b : Bool) (x : Int) (f : Bool → Int) (h₁ : a = b) (h₂ : x ≤ 0) :
    f a = f b := by
  sundance
#assert_sundance_axioms uflia_finite_sort

theorem uflia_pred (x y : Int) (P : Int → Prop) (h₁ : x = y) (h₂ : P (x + 1)) :
    P (y + 1) := by
  sundance
#assert_sundance_axioms uflia_pred

theorem uflia_usort_pred (α : Type) (a b : α) (f : α → Int) (P : α → Prop)
    (h₁ : a = b) (h₂ : P a) (h₃ : f b ≤ 0) : P b ∧ f a ≤ 0 := by
  sundance
#assert_sundance_axioms uflia_usort_pred

/-! ## Checker realization (`sundance.checker`) -/

set_option sundance.checker "interp" in
theorem checker_interp (x y : Int) (h : x ≤ y) : ¬ y < x := by sundance
#assert_sundance_axioms checker_interp interp

-- Follow-on shard PR adds `NativeCheckCoreExt` (`@[native_realization]` for `checkCoreExtUnit`);
-- until then, `sundance.checker "native"` fails closed with no silent fallback.
/--
error: attest: no Realization for `LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.checkCoreExtUnit`
-/
#guard_msgs in
set_option sundance.checker "native" in
example (x y : Int) (h : x ≤ y) : ¬ y < x := by sundance

/-! ## Negative & SAT countermodels (`sundance.showModel`) -/

-- `SATM` (`Prop` counterexample)
/--
satisfiable (in the fragment: 2 hypotheses, 6 nodes)
counterexample:
  p := False
  q := True
-/
#guard_msgs (substring := true) in
example (p q : Prop) (h : p ∨ q) : p := by sundance

-- `LRMD` (`Int` LIA counterexample)
/--
satisfiable (in the fragment: 2 hypotheses, 7 nodes)
counterexample:
  x := 0
  y := 0
-/
#guard_msgs (substring := true) in
example (x y : Int) (h : x ≤ y) : x < y := by sundance

-- `UFMD` (uninterpreted sort & function-table counterexample)
/--
counterexample:
  a := u!2
  b := u!4
  f := [u!2 ↦ u!4]
-/
#guard_msgs (substring := true) in
example (α : Type) (a b : α) (f : α → α) (h : f a = b) : a = b := by sundance

-- `LRMD` + `UFT1` (`mixUflia` lowered `usort` `u!{z}` + `propInd` `True`/`False` predicate)
/--
counterexample:
  a := u!-1
  x := 0
  b := u!0
  P := [u!-1 ↦ True, u!0 ↦ False]
-/
#guard_msgs (substring := true) in
example (α : Type) (a b : α) (x : Int) (P : α → Prop) (h₁ : P a) (h₂ : x ≤ 0) : P b := by
  sundance

-- `sundance.showModel false` suppresses the counterexample block (compact fallback)
/-- satisfiable (in the fragment: 2 hypotheses, 6 nodes) -/
#guard_msgs (substring := true) in
set_option sundance.showModel false in
example (p q : Prop) (h : p ∨ q) : p := by sundance

open Meta in
run_meta do
  -- 1. `sundance.showModel false` omits `counterexample:` (exact compact fallback).
  withLocalDeclD `p (mkSort 0) fun p =>
  withLocalDeclD `h (mkApp (mkConst ``Not) p) fun _ => do
    let g := (← mkFreshExprMVar p).mvarId!
    let opts := SundanceTactic.sundance.showModel.set (← getOptions) false
    let msg ← withOptions (fun _ => opts) do
      try
        SundanceTactic.sundanceCore g
        pure ""
      catch e =>
        e.toMessageData.toString
    let want := "sundance: the hypotheses and the negated goal are satisfiable " ++
      "(in the fragment: 2 hypotheses, 4 nodes)"
    unless msg == want do
      throwError "unexpected `showModel false` error:\n{msg}"
    -- 2. Malformed/empty model bytes cleanly return `none` for compact fallback.
    let g2 ← SundanceTactic.negateGoal (← mkFreshExprMVar p).mvarId!
    let r ← g2.withContext (SundanceTactic.reifyHyps g2)
    if (← SundanceTactic.formatCountermodel r ByteArray.empty).isSome then
      throwError "expected `none` on empty model bytes"
    if (SundanceTactic.parseModel (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8])).isSome then
      throwError "expected `none` on unknown model magic"

-- Ternary UF congruence in LIA (`n_args > 2` in `LiraSmt2` `CPCP` emission) returns `UNKNOWN`.
/--
error: sundance: the solver gave up: solver returned UNKNOWN (flags: none)
-/
#guard_msgs in
example (x y z w : Int) (f : Int → Int → Int → Int) (h : x = w) : f x y z = f w y z := by
  sundance
