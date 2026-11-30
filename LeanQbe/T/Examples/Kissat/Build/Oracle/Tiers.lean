module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_add_ticks", ["kissat_tiers_ensure_init"]),
  ("kissat_sync_tier_limits", ["kissat_tiers_ensure_init"]),
  ("kissat_compute_tier_limits_mode", ["kissat_tiers_ensure_init", "f64u_to_u64",
      "kissat_sync_tier_limits", "f64u_from_u64"]),
  ("kissat_update_tier_limits", ["kissat_compute_and_set_tier_limits",
      "kissat_tiers_ensure_init"]),
  ("kissat_record_glue_used", ["kissat_tiers_ensure_init"]),
  ("kissat_get_tier1_limit", ["kissat_tiers_ensure_init"]),
  ("kissat_get_tier2_limit", ["kissat_tiers_ensure_init"]),
  ("kissat_delaying", ["kissat_tiers_ensure_init"]),
  ("kissat_bump_delay", ["kissat_tiers_ensure_init"]),
  ("kissat_reduce_delay", ["kissat_tiers_ensure_init"]),
  ("kissat_get_watermark", ["kissat_tiers_ensure_init"]),
  ("kissat_set_watermark", ["kissat_tiers_ensure_init"]),
  ("kissat_decision_rate_init", ["kissat_tiers_ensure_init"]),
  ("kissat_decision_rate_update", ["kissat_decision_rate_init", "f64u_add", "f64u_from_u64"]),
  ("kissat_decision_rate_allow", ["kissat_tiers_ensure_init"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers
