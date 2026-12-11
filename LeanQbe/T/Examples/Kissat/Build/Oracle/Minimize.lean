module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_minimize_literal", ["kissat_minimize_mark"]),
  ("kissat_shrink_lower_literal", ["kissat_minimize_mark"]),
  ("kissat_shrink_block", ["kissat_minimize_mark"]),
  ("kissat_shrink_and_minimize_impl", ["kissat_minimize_mark"])
]

@[expose] def sigs_kissat_shrink_lower_literal : List SigEntry :=
  [("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool])]

@[expose] def sigs_kissat_shrink_block : List SigEntry :=
  [("kissat_shrink_lower_literal", [i64, i32, i32], [.bool])]

@[expose] def sigs_kissat_shrink_and_minimize_impl : List SigEntry :=
  [("kissat_sort_deduced_clause", [i64], []),
   ("kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool]),
   ("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize
