/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.Base
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_enter_dense
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_fit_cbval
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_effort
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_init_values
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_collect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_connect_occurrences
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_break_value
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_pick_literal
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_save_minimum
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_run
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_warmup
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk
public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_rephase

/-!
# ProbSAT Local Search, Warmup & Rephasing Specification Hub (`Spec.Walk`)

Canonical `14`-function specification table `Spec.Walk.specs` matching `Src.Walk.fns` 1:1.

Zero inline `: Spec` contracts, zero theorems, zero `Proof.*` imports, zero `Src.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Walk

open LeanQbe.T

/-- Canonical `14`-function specification table for `Src.Walk.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_walk_enter_dense",         [i64],                [],      walkEnterDenseSpec,    true⟩
  , ⟨"kissat_walk_fit_cbval",           [i64, i64, i64],      [i64],   walkFitCbvalSpec,      true⟩
  , ⟨"kissat_walk_effort",              [i64, i64],           [i64],   walkEffortSpec,        true⟩
  , ⟨"kissat_walk_init_values",         [i64],                [],      walkInitValuesSpec,    true⟩
  , ⟨"kissat_walk_collect_clauses",     [i64],                [i64],   walkCollectClausesSpec,true⟩
  , ⟨"kissat_walk_connect_occurrences", [i64, i64],           [i64],   walkConnectOccsSpec,   true⟩
  , ⟨"kissat_walk_break_value",         [i64, i32, i64],      [i32],   walkBreakValueSpec,    true⟩
  , ⟨"kissat_walk_pick_literal",        [i64, i32, i64],      [i64],   walkPickLiteralSpec,   true⟩
  , ⟨"kissat_walk_flip_literal",        [i64, i32, i64, i64], [i64],   walkFlipLiteralSpec,   true⟩
  , ⟨"kissat_walk_save_minimum",        [i64, i64, .bool],    [],      walkSaveMinSpec,       true⟩
  , ⟨"kissat_walk_run",                 [i64],                [],      walkRunSpec,           true⟩
  , ⟨"kissat_warmup",                   [i64],                [],      warmupSpec,            true⟩
  , ⟨"kissat_walk",                     [i64],                [],      walkSpec,              true⟩
  , ⟨"kissat_rephase",                  [i64],                [],      rephaseSpec,          true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Walk
