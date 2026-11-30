module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Walk

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_walk_fit_cbval", ["f64u_add", "f64u_from_u64"]),
  ("kissat_walk_collect_clauses", ["kissat_arena_next"]),
  ("kissat_walk_pick_literal", ["kissat_walk_break_value", "f64u_add", "f64u_from_u64"]),
  ("kissat_walk_run", ["kissat_walk_effort", "kissat_walk_save_minimum",
      "kissat_walk_flip_literal"]),
  ("kissat_warmup", ["kissat_assign"]),
  ("kissat_rephase", ["kissat_walk", "f64u_to_u64"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Walk
