/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder_sift
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder_impl
public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Reorder` (`Spec.Reorder`)

Re-exports all `3` per-function `Reorder` contracts and defines `specs` in exact 1-to-1 row
order matching `Src.Reorder.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reorder

open LeanQbe.T

/-- Canonical `3`-row `SpecEntry` table matching `Src.Reorder.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_reorder_sift", [i64, i64, i64], [],    reorderSiftSpec, true⟩
  , ⟨"kissat_reorder_impl", [i64],           [i64], reorderImplSpec, true⟩
  , ⟨"kissat_reorder",      [i64, i64],      [i64], reorderSpec,     true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Reorder
