/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl

/-!
# Specification of `kissat_new_binary_clause` (`Spec.Clause.kissat_new_binary_clause`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Clause

open LeanQbe.T

/-- Small-footprint `ArrSet` (`10` arrays) specification of `kissat_new_binary_clause(h, a, b)`,
forwarding `kissat_new_binary_clause_impl`. -/
@[expose] def addBinTopSpec : Spec [i64, i32, i32] [i64] :=
  addBinSpec

end LeanQbe.T.Examples.Kissat.Spec.Clause
