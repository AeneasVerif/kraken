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

Positive goals per theory (Prop, LIA, UF), one per checker realization (`sundance.checker`),
and negative ones (satisfiable, outside the solver's theories). `#assert_sundance_axioms` checks
that a theorem depends only on `propext`, `Classical.choice`, `Quot.sound` and one checker
observation axiom minted by `runExec`.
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

/-! ## Negative -/

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 6 nodes)
-/
#guard_msgs in
example (p q : Prop) (h : p ∨ q) : p := by sundance

/--
error: sundance: the hypotheses and the negated goal are satisfiable (in the fragment: 2 hypotheses, 7 nodes)
-/
#guard_msgs in
example (x y : Int) (h : x ≤ y) : x < y := by sundance

-- Mixed uninterpreted-sort UF + LIA: the solver gives up on non-Int sorts in LIA.
/--
error: sundance: the solver gave up: solver returned UNKNOWN (flags: none)
-/
#guard_msgs in
example (α : Type) (a b : α) (x : Int) (h₁ : a = b) (h₂ : x ≤ 0) : a = b := by sundance
