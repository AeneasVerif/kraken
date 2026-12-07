module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Restart

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_restarting", ["kissat_ilog10"]),
  ("kissat_switch_search_mode", ["kissat_ilog10", "kissat_get_watermark4", "kissat_ext_set64",
      "kissat_ext_get64", "kissat_set_watermark4", "f64u_to_u64", "kissat_sync_tier_limits",
      "kissat_decision_rate_init", "kissat_bubble_up"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Restart
