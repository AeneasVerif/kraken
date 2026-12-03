/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base

/-!
# Specification of `kissat_factor_clause_lines` (`Spec.Factor.kissat_factor_clause_lines`)

Pure contract for `kissat_factor_clause_lines(n)` (`0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Factor

open LeanQbe.T

/-- Canonical pure contract for `kissat_factor_clause_lines(n)`. -/
@[expose] def factorClauseLinesSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    Q (factorClauseLines n, ()) m

end LeanQbe.T.Examples.Kissat.Spec.Factor
