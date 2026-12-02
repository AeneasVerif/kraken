/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_best_implied` (`Spec.Vivify.kissat_vivify_best_implied`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`3` arrays) read-only specification of
`kissat_vivify_best_implied(h, sz)`: returns the earliest-assigned (`min trail_pos`) satisfied
literal in `tmp_lits[0 ..< sz)`, or `0xFFFFFFFF#32` if none is satisfied. -/
@[expose] def vivBestImpliedSpec : Spec [i64, i32] [i32] :=
  fun (hp, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      ArrLensOk h vivBestImpliedArrs vs ∧
      VivValsDomain h.cur_vars.toNat vs.values ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivBestImpliedArrs vs ⋆ R) m ∧
      ∀ r : BitVec 32,
        (r ≠ 0xFFFFFFFF#32 →
          r.toNat < 2 * h.cur_vars.toNat ∧ vs.values[r.toNat]?.getD 0#8 = 1#8) →
        Q (r, ()) m

theorem vivBestImpliedSpec_xfree : Spec.XFree vivBestImpliedSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
