/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Kitten` (`Spec.Kitten`)

Re-exports all `4` pure `FullMem`-free Kitten specs (`kitten_max_vars`, `kitten_init`,
`kitten_add_clause`, `kitten_solve`) and provides `specs : List SpecEntry`
(`0` `Proof.*` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table for the exported Kitten solver subset. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kitten_max_vars",   [i64],           [i64],   kittenMaxVarsSpec,   true⟩
  , ⟨"kitten_init",       [i64, i32],      [],      kittenInitSpec,      true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseSpec, true⟩
  , ⟨"kitten_solve",      [i64, i64],      [i64],   kittenSolveSpec,     true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Kitten
