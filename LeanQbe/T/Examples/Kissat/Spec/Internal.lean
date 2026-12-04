/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part1
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part2
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_fixed_bytes
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_header
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_extend_cap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_calc_scratch_cap
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_arenas
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state_impl
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_fresh_variable
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_classify
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Internal` (`Spec.Internal`)

Re-exports all `15` per-function `Internal` contracts and defines `deps` and `specs` in exact
1-to-1 row order matching `Src.Internal.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0`
theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T

/-- Upstream canonical capability dependencies for `Src.Internal`:
`Dimacs`, `Float64`, `Heap`, and `Tiers`. -/
@[expose] def deps : List SpecEntry :=
  Spec.Dimacs.specs ++ Spec.Float64.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs

/-- Canonical `15`-row `SpecEntry` table matching `Src.Internal.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceSpec, true⟩
  , ⟨"kissat_deactivate_variable", [i64, i32, i32], [], kissatDeactivateVariableSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], kissatInitFreshVariableSpec, true⟩
  , ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ]

/-- Full-array variant of `Spec.Internal.specs` (replaces `kissat_init_workspace` row with
`kissatInitWorkspaceFullSpec`, keeping `Spec.Internal.specs` unchanged for `Cec`/`Proof/`). -/
@[expose] def fullSpecs : List SpecEntry :=
  [ ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩
  , ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩
  , ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩
  , ⟨"kissat_init_ptrs", [i64, i64, i64], [], kissatInitPtrsSpec, true⟩
  , ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩
  , ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩
  , ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩
  , ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩
  , ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩
  , ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec, true⟩
  , ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩
  , ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceFullSpec, true⟩
  , ⟨"kissat_deactivate_variable", [i64, i32, i32], [], kissatDeactivateVariableSpec, true⟩
  , ⟨"kissat_init_fresh_variable", [i64, i32], [], kissatInitFreshVariableSpec, true⟩
  , ⟨"kissat_classify", [i64], [], kissatClassifySpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Internal
