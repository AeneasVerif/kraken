module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Limits

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_scale_delta_probe", ["f64u_to_u64", "f64u_add"]),
  ("kissat_update_smooth", ["f64u_add"]),
  ("kissat_scale_delta", ["f64u_to_u64", "f64u_add"]),
  ("kissat_elim_delta_ticks", ["kissat_max_u64"]),
  ("kissat_mark_added_literal", ["kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_mode_state_init", ["kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_swap_averages", ["kissat_ext_set64", "kissat_ext_get64"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Limits
