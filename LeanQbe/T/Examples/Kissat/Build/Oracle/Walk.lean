module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Walk

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_walk_enter_dense", ["kissat_forward_flush_large", "kissat_flush_binary_watches"]),
  ("kissat_walk_fit_cbval", ["f64u_add"]),
  ("kissat_walk_effort", ["kissat_get_watermark"]),
  ("kissat_walk_collect_clauses", ["kissat_arena_next"]),
  ("kissat_walk_pick_literal", ["kissat_walk_break_value", "f64u_add"]),
  ("kissat_walk_run", ["kissat_walk_save_minimum"]),
  ("kissat_warmup", ["kissat_assign"]),
  ("kissat_rephase", ["kissat_walk", "f64u_to_u64", "kissat_flush_trail"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Walk
