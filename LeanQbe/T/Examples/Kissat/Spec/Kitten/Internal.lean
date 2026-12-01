/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_watch_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_move_to_front
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Internal K1 Specification Table (`Spec.Kitten.Internal`)

Re-exports all `9` pure `FullMem`-free K1 contracts (`kitten_max_vars` plus the `8` internal K1
functions) and provides `k1Specs : List SpecEntry` without modifying the `4`-row CEC public table
`Spec.Kitten.specs` (`0` `Proof.*` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open LeanQbe.T

/-- Internal `9`-row `SpecEntry` table for the K1 Kitten functions. -/
@[expose] def k1Specs : List SpecEntry :=
  [ ⟨"kitten_max_vars",       [i64],                [i64],   kittenMaxVarsSpec,       true⟩
  , ⟨"kitten_add_ticks",      [i64, i64],           [],      kittenAddTicksSpec,      true⟩
  , ⟨"kitten_watch_clause",   [i64, i32, i32, i32], [],      kittenWatchClauseSpec,   true⟩
  , ⟨"kitten_assign",         [i64, i32, i32],      [],      kittenAssignSpec,        true⟩
  , ⟨"kitten_move_to_front",  [i64, i32],           [],      kittenMoveToFrontSpec,   true⟩
  , ⟨"kitten_backtrack",      [i64, i32],           [],      kittenBacktrackSpec,     true⟩
  , ⟨"kitten_propagate",      [i64],                [i32],   kittenPropagateSpec,     true⟩
  , ⟨"kitten_analyze_clause", [i64, i32, i32],      [],      kittenAnalyzeClauseSpec, true⟩
  , ⟨"kitten_flip_literal",   [i64, i32],           [.bool], kittenFlipLiteralSpec,   true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Kitten
