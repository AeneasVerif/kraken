/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Specification of `kissat_sort_reducibles` (`Spec.Reduce.kissat_sort_reducibles`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_sort_reducibles(h, n)`: sorts `red_refs[0 ..< n)`
using `scratch_buf`, leaving `FullHdr` and `arena` unchanged. -/
@[expose] def sortReduciblesSpec : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (ar rr sb : List (BitVec 32)) (R : Mem 64 → Prop),
      SortRedsOk h ar rr sb n ∧
      (SortRedsMem hp h ar rr sb ⋆ R) m ∧
      ∀ rr' sb' m',
        rr'.length = rr.length →
        sb'.length = sb.length →
        RedRefsSubset rr rr' n.toNat →
        (SortRedsMem hp h ar rr' sb' ⋆ R) m' →
        Q () m'

theorem sortReduciblesSpec_xfree : Spec.XFree sortReduciblesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
