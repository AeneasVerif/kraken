/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base

/-!
# Specification of `kissat_vivify_best_watch_slice`
(`Spec.Vivify.kissat_vivify_best_watch_slice`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-- Small-footprint `ArrSet` (`2` header arrays + explicit `lits` slice) specification of
`kissat_vivify_best_watch_slice(h, lits, start, len)`: swaps the highest-rank watch literal in
`lits[start ..< len)` into `lits[start]`, preserving `lits[0 ..< start)` and
`lits[len ..< lits.length)`. -/
@[expose] def vivBestWatchSliceSpec : Spec [i64, i64, i32, i32] [] :=
  fun (hp, lits_ptr, start, len, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (lits : List (BitVec 32)) (R : Mem 64 → Prop),
      h.max_vars.toNat < 2 * dimacsBound ∧
      h.cur_vars.toNat ≤ h.max_vars.toNat ∧
      start.toNat < len.toNat ∧
      len.toNat ≤ lits.length ∧
      lits.length < 2 * dimacsBound ∧
      ArrLensOk h vivBestWatchSliceArrs vs ∧
      (∀ k, start.toNat ≤ k → k < len.toNat →
        (lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
        array (t := i32) lits_ptr lits ⋆ R) m ∧
      ∀ (lits' : List (BitVec 32)) (m' : Mem 64),
        lits'.length = lits.length →
        (lits'.take len.toNat).Perm (lits.take len.toNat) →
        (∀ k < start.toNat, lits'[k]? = lits[k]?) →
        (∀ k, len.toNat ≤ k → k < lits.length → lits'[k]? = lits[k]?) →
        (Eq (h.At hp) ⋆ ArrSet h vivBestWatchSliceArrs vs ⋆
          array (t := i32) lits_ptr lits' ⋆ R) m' →
        Q () m'

theorem vivBestWatchSliceSpec_xfree : Spec.XFree vivBestWatchSliceSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
