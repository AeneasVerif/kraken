/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_impl

/-!
# Specification of `kissat_flush_binary_watches` (`Spec.Collect.kissat_flush_binary_watches`)

Thin wrapper re-exporting `flushBinaryWatchesImplSpec` as `flushBinaryWatchesSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Collect

open LeanQbe.T

/-- Canonical `5`-array contract for `kissat_flush_binary_watches(h)`. -/
abbrev flushBinaryWatchesSpec : Spec [i64] [] :=
  flushBinaryWatchesImplSpec

end LeanQbe.T.Examples.Kissat.Spec.Collect
