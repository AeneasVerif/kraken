/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl

/-!
# Specification of `kissat_sparse_collect_reduce`
(`Spec.Collect.kissat_sparse_collect_reduce`)

Thin wrapper re-exporting `sparseCollectImplSpec` as `sparseCollectReduceSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T

/-- Canonical `20`-array contract for `kissat_sparse_collect_reduce(h, from_first_red)`. -/
abbrev sparseCollectReduceSpec : Spec [i64, .bool] [i64] :=
  sparseCollectImplSpec

end LeanQbe.T.Examples.Kissat.Spec.Collect
