/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Restart.Base
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restarting
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_restart
public import LeanQbe.T.Examples.Kissat.Spec.Restart.kissat_switch_search_mode
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Restart` (`Spec.Restart`)

Re-exports all `3` per-function `Restart` contracts and defines `specs` in exact 1-to-1 row order
matching `Src.Restart.fns` (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Restart

open LeanQbe.T

/-- Canonical `3`-row `SpecEntry` table matching `Src.Restart.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_restarting",         [i64], [i64], restartingSpec, true⟩
  , ⟨"kissat_restart",            [i64], [],    restartSpec,    true⟩
  , ⟨"kissat_switch_search_mode", [i64], [],    switchModeSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Restart
