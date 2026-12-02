/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_sort_by_counts` (`Spec.Vivify.kissat_vivify_sort_by_counts`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`2` arrays) specification of `kissat_vivify_sort_by_counts(h, sz)`:
heapsorts `tmp_lits[0 ..< sz)` in place using literal occurrence counts in `tarjan_reach`. -/
@[expose] def vivSortCountsSpec : Spec [i64, i32] [] :=
  fun (hp, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h vivSiftCountsArrs vs ∧
      sz.toNat ≤ h.max_vars.toNat ∧
      (∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs vs ⋆ R) m ∧
      ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
        tmp'.length = h.max_vars.toNat →
        (tmp'.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) →
        (∀ k, sz.toNat ≤ k → k < h.max_vars.toNat → tmp'[k]? = vs.tmp_lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs { vs with tmp_lits := tmp' } ⋆ R) m' →
        Q () m'

theorem vivSortCountsSpec_xfree : Spec.XFree vivSortCountsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
