/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Sweep.Base

/-!
# Specification of `kissat_sweep_candidate_sift` (`Spec.Sweep.kissat_sweep_candidate_sift`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Sweep

open LeanQbe.T

/-- Standalone `2`-array specification of `kissat_sweep_candidate_sift(cands, deg, start, n)`:
max-heap sift-down over candidate indices `[0 ..< n)` keyed by `deg`. -/
@[expose] def sweepCandSiftSpec : Spec [i64, i64, i32, i32] [] :=
  fun (cands_ptr, deg_ptr, start, n, ()) m Q _ =>
    ∃ (cands deg : List (BitVec 32)) (bound : Nat) (R : Mem 64 → Prop),
      start.toNat < n.toNat ∧ n.toNat ≤ cands.length ∧ n.toNat < 2 ^ 31 ∧
      bound ≤ deg.length ∧ (∀ i < n.toNat, (cands[i]?.getD 0#32).toNat < bound) ∧
      (array (t := i32) cands_ptr cands ⋆ array (t := i32) deg_ptr deg ⋆ R) m ∧
      ∀ (cands' : List (BitVec 32)) (m' : Mem 64),
        cands'.length = cands.length →
        (∀ i < n.toNat, (cands'[i]?.getD 0#32).toNat < bound) →
        (array (t := i32) cands_ptr cands' ⋆ array (t := i32) deg_ptr deg ⋆ R) m' →
        Q () m'

theorem sweepCandSiftSpec_xfree : Spec.XFree sweepCandSiftSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Sweep
