/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Limits.Base

/-!
# Specification of `kissat_dec_clause_count` (`Spec.Limits.kissat_dec_clause_count`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint contract for `kissat_dec_clause_count(h, hdr)`: owns only `FullHdr` and
decrements `num_redundant` or `num_irred` when `(hdr &&& PH_GARB) = 0`. -/
@[expose] def decClauseCountSpec : Spec [i64, i32] [] :=
  fun (hp, hdr, ()) m Q _ =>
    ∃ (h : FullHdr) (R : Mem 64 → Prop),
      (Eq (h.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((decClauseCountHdr h hdr).At hp) ⋆ R) m' → Q () m'

end LeanQbe.T.Examples.Kissat.Spec.Limits
