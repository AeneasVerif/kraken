/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.Base

/-!
# Shared Union-Find & Cardinality Refuter Invariants (`Vibesat.Spec.Cardinality.Base`)

Pure domain definitions for `Vibesat.Src.Cardinality`:
- `CardUfReach` / `CardHasRoot` / `CardSameRoot` / `CardUfForest`: inductive acyclic forest
  predicate for `par[0 ..< cv)` with `0xFFFFFFFF` inactive sentinel.
- `cardArrs`: exact `8`-array footprint read/written by `vibesat_card_refute`.

Zero `: Spec` function contracts, zero `Src.*` imports, zero `Proofs.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Cardinality

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Exact `8`-array footprint accessed by `vibesat_card_refute`:
`4` read-only core arrays (`values`, `watch_vec`, `watch_stk`, `arena`) and
`4` scratch arrays (`work_stk1`, `work_stk2`, `wsort`, `tarjan_reach`). -/
@[expose] def cardArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .watch_stk, .arena, .work_stk1, .work_stk2, .wsort, .tarjan_reach]

theorem cardArrs_nodup : cardArrs.Nodup := by decide
theorem cardArrs_subset_preprocessArrs : cardArrs ⊆ preprocessArrs := by decide

/-- Acyclic parent-pointer path of exact length `d` from `x` to root `r` in `par[0 ..< cv)`. -/
inductive CardUfReach (cv : Nat) (par : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | refl {x : Nat} :
      x < cv → par[x]? = some (BitVec.ofNat 32 x) → CardUfReach cv par x x 0
  | step {x y r d : Nat} :
      x < cv → y < cv → y ≠ x → par[x]? = some (BitVec.ofNat 32 y) →
      CardUfReach cv par y r d → CardUfReach cv par x r (d + 1)

/-- Vertex `x` reaches root `r` in union-find array `par[0 ..< cv)`. -/
@[expose] def CardHasRoot (cv : Nat) (par : List (BitVec 32)) (x r : Nat) : Prop :=
  ∃ d, CardUfReach cv par x r d

/-- Vertices `u` and `v` belong to the same active union-find component in `par[0 ..< cv)`. -/
@[expose] def CardSameRoot (cv : Nat) (par : List (BitVec 32)) (u v : Nat) : Prop :=
  ∃ r, CardHasRoot cv par u r ∧ CardHasRoot cv par v r

/-- Valid union-find forest on `par[0 ..< cv)`: every `u < cv` is either inactive (`0xFFFFFFFF`)
or reaches a root via `CardUfReach`. -/
@[expose] def CardUfForest (cv : Nat) (par : List (BitVec 32)) : Prop :=
  cv ≤ par.length ∧ cv < 2 ^ 31 ∧
  ∀ u < cv, par[u]? = some 0xFFFFFFFF#32 ∨ ∃ r, CardHasRoot cv par u r

end LeanQbe.T.Examples.Vibesat.Spec.Cardinality
