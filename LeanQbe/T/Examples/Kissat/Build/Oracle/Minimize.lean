module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_minimize_literal", ["kissat_minimize_mark"]),
  ("kissat_shrink_lower_literal", ["kissat_minimize_mark"]),
  ("kissat_shrink_block", ["kissat_minimize_mark", "kissat_shrink_lower_literal"]),
  ("kissat_shrink_and_minimize_impl", ["kissat_minimize_mark"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize
