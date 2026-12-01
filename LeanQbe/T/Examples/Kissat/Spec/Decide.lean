/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_decision_variable
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision_level
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_next_random_decision
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide_core
public import LeanQbe.T.Examples.Kissat.Spec.Decide.kissat_decide
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Decide` (`Spec.Decide`)

Re-exports all `5` per-function `Decide` contracts and defines `specs` in exact 1-to-1 row order
matching `Src.Decide.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Decide

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Src.Decide.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_next_decision_variable",       [i64],      [i64], nextDecVarSpec,   true⟩
  , ⟨"kissat_next_random_decision_level", [i64, i64], [i64], randecVarLvlSpec, true⟩
  , ⟨"kissat_next_random_decision",       [i64],      [i64], randecVarSpec,    true⟩
  , ⟨"kissat_decide_core",                [i64],      [i64], decideCoreSpec,   true⟩
  , ⟨"kissat_decide",                     [i64],      [i64], decideSpec,       true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Decide
