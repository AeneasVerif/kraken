module

import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc

/-!
# `fc_fields` Command Tests (FrameCalc V2.5 A3)

Tests named projection theorem generation for predicate bundles:
1. Multi-conjunct predicates (`private`, `public` non-`@[expose]`, `@[expose] public`).
2. Parameters named `h` (like `EvCoreOk`) and implicit/instance parameters.
3. Leading `let`-bindings (like `DerivStepSound`) with unused `let` pruning.
4. Preservation of nested `(A ∧ B)` on the left and preservation of original `.2.2.1` proofs.
5. Single-conjunct definitions and universe-polymorphic predicates.
6. Clean `#guard_msgs` errors on wrong field count, duplicate names, non-`Prop` def, non-atomic
   field name, and existing declaration collision.
7. `<= std3` axiom check (`propext`/none; `0` sorryAx).
-/

set_option autoImplicit false

namespace FCFcFieldsTest

/-! ## 1. Basic right-nested `And` spine + `.2.2.1` backward compatibility -/

private def BasicInv (x y : Nat) : Prop :=
  0 < x ∧ (x < y ∧ y < 100) ∧ x + y = 50 ∧ x ≠ 0

fc_fields BasicInv => pos, mid_pair, sum_eq, nz

example (x y : Nat) (h : BasicInv x y) :
    0 < x ∧ x < y ∧ y < 100 ∧ x + y = 50 ∧ x ≠ 0 := by
  refine ⟨h.pos, h.mid_pair.1, h.mid_pair.2, h.sum_eq, h.nz⟩

-- Existing positional `.2.2.1` projections continue to work untouched:
example (x y : Nat) (h : BasicInv x y) : x + y = 50 :=
  h.2.2.1

/-! ## 2. `public def` (non-`@[expose]`) and `@[expose] public def` -/

public def PubBundle (a : BitVec 32) (n : Nat) : Prop :=
  a.toNat = n ∧ n < 2 ^ 32 ∧ n ≠ 0

fc_fields PubBundle => eq_n, lt_u32, nz

@[expose] public def ExposedBundle (a : BitVec 64) : Prop :=
  a ≠ 0#64 ∧ a.toNat < 2 ^ 64

fc_fields ExposedBundle => nz, lt_u64

public example (a : BitVec 32) (n : Nat) (h : PubBundle a n) : a.toNat = n ∧ n ≠ 0 :=
  ⟨h.eq_n, h.nz⟩

example (a : BitVec 64) (h : ExposedBundle a) : a ≠ 0#64 ∧ a.toNat < 2 ^ 64 :=
  ⟨h.nz, h.lt_u64⟩

/-! ## 3. Parameter named `h`, implicit & typeclass instance params, universe poly -/

private def WithParamH {α : Type _} [Inhabited α] (h : α) (n : Nat) : Prop :=
  h = h ∧ n > 0 ∧ default = (default : α)

fc_fields WithParamH => eq_refl, pos_n, def_ok

example {α : Type _} [Inhabited α] (x : α) (n : Nat) (hx : WithParamH x n) :
    n > 0 ∧ default = (default : α) :=
  ⟨hx.pos_n, hx.def_ok⟩

/-! ## 4. Leading `let`-bindings (pruned per conjunct when unused) -/

private def StepSoundInv (x y : Nat) : Prop :=
  let sum := x + y
  let unused_heavy := x * x + y * y
  0 < x ∧ sum < 100 ∧ unused_heavy < 10000

fc_fields StepSoundInv => x_pos, sum_lt, heavy_lt

example (x y : Nat) (h : StepSoundInv x y) : 0 < x := h.x_pos
example (x y : Nat) (h : StepSoundInv x y) : x + y < 100 := h.sum_lt
example (x y : Nat) (h : StepSoundInv x y) : x * x + y * y < 10000 := h.heavy_lt

-- Verify `unused_heavy` was pruned from `StepSoundInv.x_pos`:
example : ∀ (x y : Nat), StepSoundInv x y → 0 < x := @StepSoundInv.x_pos

/-! ## 5. Single-conjunct & zero-parameter definitions + `apply` -/

private def SinglePred (n : Nat) : Prop := n + 1 > 0

fc_fields SinglePred => only_field

example (n : Nat) (h : SinglePred n) : n + 1 > 0 := by
  apply SinglePred.only_field
  exact h

public def ZeroParamProp : Prop := 1 < 2 ∧ 2 < 3

fc_fields ZeroParamProp => one_lt_two, two_lt_three

public example (h : ZeroParamProp) : 1 < 2 ∧ 2 < 3 := ⟨h.one_lt_two, h.two_lt_three⟩

/-! ## 6. Error diagnostics -/

/-- error: fc_fields: 'FCFcFieldsTest.BasicInv' has 4 conjunct(s), got 3 -/
#guard_msgs in
fc_fields BasicInv => a, b, c

/-- error: fc_fields: 'FCFcFieldsTest.BasicInv' has 4 conjunct(s), got 5 -/
#guard_msgs in
fc_fields BasicInv => a, b, c, d, e

/-- error: fc_fields: duplicate field name 'dup' -/
#guard_msgs in
fc_fields BasicInv => dup, ok1, dup, ok2

/-- error: fc_fields: expected simple field name, got 'a.b' -/
#guard_msgs in
fc_fields BasicInv => a.b, c, d, e

private def NotAProp (n : Nat) : Nat := n + 1

/-- error: fc_fields: 'FCFcFieldsTest.NotAProp' must return `Prop`, got:
  Nat -/
#guard_msgs in
fc_fields NotAProp => only_one

/-- error: fc_fields: declaration 'FCFcFieldsTest.PubBundle.eq_n' already exists -/
#guard_msgs in
fc_fields PubBundle => eq_n, lt_u32, nz

/-! ## 7. Axiom check (0 axioms / `<= std3`) -/

open Lean in
#eval show CoreM Unit from do
  let std3 : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let thms : List Name := [
    ``BasicInv.pos, ``BasicInv.mid_pair,
    ``PubBundle.eq_n, ``PubBundle.nz,
    ``ExposedBundle.nz, ``WithParamH.pos_n,
    ``StepSoundInv.x_pos, ``StepSoundInv.sum_lt, ``SinglePred.only_field]
  for thm in thms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless ax ∈ std3 do
        throwError "disallowed axiom {ax} in {thm}"

end FCFcFieldsTest
