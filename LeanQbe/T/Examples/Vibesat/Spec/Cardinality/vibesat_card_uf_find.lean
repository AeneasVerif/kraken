/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Cardinality.Base

/-!
# Specification of `vibesat_card_uf_find` (`Vibesat.Spec.Cardinality.vibesat_card_uf_find`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.Cardinality

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- FrameCalc specification of `vibesat_card_uf_find(par, x)`:
given a valid union-find forest `par[0 ..< cv)` where `x` reaches root `r`, returns `r`,
compresses `par'[x] = r`, preserves `CardUfForest`, inactive slots, tail `i ≥ cv`, and the
root of every vertex `u < cv`. -/
@[expose] def vibesatCardUfFindSpec : Spec [i64, i32] [i32] :=
  fun (parPtr, x, ()) m Q _ =>
    ∃ (cv r : Nat) (par : List (BitVec 32)) (R : Mem 64 → Prop),
      CardUfForest cv par ∧ par.length < 2 ^ 60 ∧ CardHasRoot cv par x.toNat r ∧
      (array (t := i32) parPtr par ⋆ R) m ∧
      ∀ (par' : List (BitVec 32)) (m' : Mem 64),
        par'.length = par.length →
        (∀ i, cv ≤ i → par'[i]? = par[i]?) →
        CardUfForest cv par' →
        (∀ u < cv, par'[u]? = some 0xFFFFFFFF#32 ↔ par[u]? = some 0xFFFFFFFF#32) →
        (∀ u r', u < cv → (CardHasRoot cv par' u r' ↔ CardHasRoot cv par u r')) →
        (∀ w rw, w < cv → rw < cv →
          par[w]? = some (BitVec.ofNat 32 rw) →
          par[rw]? = some (BitVec.ofNat 32 rw) →
          par'[w]? = some (BitVec.ofNat 32 rw)) →
        par'[x.toNat]? = some (BitVec.ofNat 32 r) →
        (array (t := i32) parPtr par' ⋆ R) m' →
        Q (BitVec.ofNat 32 r, ()) m'

theorem vibesatCardUfFindSpec_xfree : Spec.XFree vibesatCardUfFindSpec := by
  unfold vibesatCardUfFindSpec
  xfree

end LeanQbe.T.Examples.Vibesat.Spec.Cardinality
