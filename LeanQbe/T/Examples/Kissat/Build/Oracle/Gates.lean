module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Gates

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_find_ite_gate_side_fallback", ["kissat_get_ternary_clause"]),
  ("kissat_find_xor_gate", ["kissat_xor_gate_pattern"]),
  ("kissat_find_ite_gate_side", ["kissat_get_ternary_clause", "kissat_match_ternary_clause"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Gates
