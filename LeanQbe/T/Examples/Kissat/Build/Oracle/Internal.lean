module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Internal

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_calc_max_vars", ["kissat_fixed_bytes"]),
  ("kissat_init_arenas", ["kissat_init_ptrs"]),
  ("kissat_init_state_impl", ["kissat_calc_extend_cap", "kissat_calc_scratch_cap",
      "kissat_fixed_bytes", "kissat_calc_max_vars", "kissat_zero_tables_part2"]),
  ("kissat_init_workspace", ["kissat_init_state"]),
  ("kissat_deactivate_variable", ["kissat_bubble_up", "kissat_bubble_down"]),
  ("kissat_init_fresh_variable", ["kissat_push_heap"]),
  ("kissat_classify", ["kissat_set_watermark4", "kissat_get_watermark4"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
