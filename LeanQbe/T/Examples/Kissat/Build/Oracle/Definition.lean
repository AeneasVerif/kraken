module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Definition

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_def_kitten_propagate_fallback", ["kissat_def_kitten_assign_fallback"]),
  ("kissat_def_kitten_analyze_fallback", ["kissat_def_kitten_watch_fallback",
      "kissat_def_kitten_assign_fallback", "kissat_def_kitten_backtrack_fallback"]),
  ("kissat_def_kitten_solve_fallback", ["kissat_def_kitten_assign_fallback",
      "kissat_def_kitten_backtrack_fallback"]),
  ("kissat_def_certify_unit", ["kitten_max_vars", "kissat_assign_at_level"]),
  ("kissat_find_definition_fallback", ["kissat_def_kitten_watch_fallback"]),
  ("kissat_find_gates_fallback", ["kissat_find_if_then_else_gate_fallback"]),
  ("kissat_def_kitten_propagate", ["kissat_def_kitten_add_ticks", "kissat_def_kitten_assign"]),
  ("kissat_def_kitten_analyze", ["kissat_def_kitten_assign", "kissat_def_kitten_watch",
      "kissat_def_kitten_mtf", "kissat_def_kitten_backtrack"]),
  ("kissat_def_kitten_solve", ["kissat_def_kitten_assign", "kissat_def_kitten_backtrack"]),
  ("kissat_def_kitten_shrink_and_shuffle", ["kissat_def_pick_random",
      "kissat_def_kitten_watch"]),
  ("kissat_def_kitten_extract_and_solve", ["kissat_def_kitten_max_vars",
      "kissat_def_kitten_watch"]),
  ("kissat_find_definition_dir", ["kissat_def_kitten_max_vars"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Definition
