/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl

/-!
# Specification of `kissat_sparse_collect` (`Spec.Collect.kissat_sparse_collect`)

Thin wrapper re-exporting `sparseCollectImplSpec` as `sparseCollectSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T

/-- Canonical `13`-array contract for `kissat_sparse_collect(h)`. -/
abbrev sparseCollectSpec : Spec [i64] [i64] :=
  sparseCollectImplSpec

end LeanQbe.T.Examples.Kissat.Spec.Collect
