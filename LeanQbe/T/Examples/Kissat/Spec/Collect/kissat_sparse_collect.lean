/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl

/-!
# Specification of `kissat_sparse_collect` (`Spec.Collect.kissat_sparse_collect`)

Thin wrapper instantiating `sparseCollectImplSpec` with `use_first_red := false`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T

/-- Canonical `22`-array contract for `kissat_sparse_collect(h)`. -/
@[expose] def sparseCollectSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q X => sparseCollectImplSpec (hp, false, ()) m Q X

theorem sparseCollectSpec_xfree : Spec.XFree sparseCollectSpec := by
  unfold sparseCollectSpec; xfree

end LeanQbe.T.Examples.Kissat.Spec.Collect
