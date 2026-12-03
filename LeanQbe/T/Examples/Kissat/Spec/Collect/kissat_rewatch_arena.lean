/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_arena_impl

/-!
# Specification of `kissat_rewatch_arena` (`Spec.Collect.kissat_rewatch_arena`)

Thin wrapper re-exporting `rewatchArenaImplSpec` as `rewatchArenaSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T

/-- Canonical `6`-array contract for `kissat_rewatch_arena(h, dst)`. -/
abbrev rewatchArenaSpec : Spec [i64, i64] [.bool] :=
  rewatchArenaImplSpec

end LeanQbe.T.Examples.Kissat.Spec.Collect
