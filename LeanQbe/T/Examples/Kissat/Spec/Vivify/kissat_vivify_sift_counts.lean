/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_sift_counts` (`Spec.Vivify.kissat_vivify_sift_counts`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`2` arrays) specification of
`kissat_vivify_sift_counts(h, start, n)`: sifts element `start` within `tmp_lits[0 ..< n)`
in place, preserving `tmp_lits.take sz` as a permutation (`n ≤ sz ≤ max_vars`). -/
@[expose] def vivSiftCountsSpec : Spec [i64, i64, i64] [] :=
  fun (hp, start, n, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (sz : Nat),
      h.max_vars.toNat < 2 * dimacsBound ∧
      ArrLensOk h vivSiftCountsArrs vs ∧
      n.toNat ≤ sz ∧
      sz ≤ h.max_vars.toNat ∧
      start.toNat < n.toNat ∧
      (∀ k < sz, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs vs ⋆ R) m ∧
      ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
        tmp'.length = h.max_vars.toNat →
        (tmp'.take sz).Perm (vs.tmp_lits.take sz) →
        (∀ k, sz ≤ k → k < h.max_vars.toNat → tmp'[k]? = vs.tmp_lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h vivSiftCountsArrs { vs with tmp_lits := tmp' } ⋆ R) m' →
        Q () m'

theorem vivSiftCountsSpec_xfree : Spec.XFree vivSiftCountsSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
