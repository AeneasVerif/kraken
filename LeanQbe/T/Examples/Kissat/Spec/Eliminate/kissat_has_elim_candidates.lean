/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.Base

/-!
# Specification of `kissat_has_elim_candidates`
(`Spec.Eliminate.kissat_has_elim_candidates`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `2`-array read-only specification of `kissat_has_elim_candidates(h)`:
scans `flags` and `values` over `0 ..< h.cur_vars` without mutating memory. -/
@[expose] def hasElimCandidatesSpec : Spec [i64] [.bool] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (fl : List (BitVec 32)) (vals : List (BitVec 8)) (R : Mem 64 → Prop),
      HasElimCandsOk h fl vals ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i8) h.values vals ⋆ R) m ∧
      ∀ ok : Bool, Q (ok, ()) m

theorem hasElimCandidatesSpec_xfree : Spec.XFree hasElimCandidatesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Eliminate
