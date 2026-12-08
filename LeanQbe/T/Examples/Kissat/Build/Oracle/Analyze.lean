module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Analyze

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_analyze_failed_literal", ["kissat_update_smooth", "kissat_tick_reluctant"]),
  ("kissat_analyze_reason_side_literals", ["kissat_delaying", "kissat_reduce_delay",
      "kissat_bump_delay", "kissat_decision_rate_allow"]),
  ("kissat_analyze_core", ["kissat_update_tier_limits", "kissat_update_smooth",
      "kissat_tick_reluctant"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Analyze
