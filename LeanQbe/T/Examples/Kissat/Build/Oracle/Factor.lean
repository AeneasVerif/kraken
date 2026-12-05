module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Factor

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_factor_connect_clauses", ["kissat_factor_count_literal_degree",
      "kissat_arena_next", "kissat_push_watch"]),
  ("kissat_factor_scan_candidates", ["kissat_factor_clause_lines", "kissat_arena_next"]),
  ("kissat_factor_filter_row", ["kissat_factor_clause_lines", "kissat_factor_match_large"]),
  ("kissat_factor_commit", ["kissat_defrag_vectors", "kissat_factor_steps_cap",
      "kissat_fill_u64", "kissat_allocate_clause", "kissat_push_watch"]),
  ("kissat_factor_try_literal", ["kissat_factor_steps_cap", "kissat_factor_pick_candidate"]),
  ("kissat_factor_update_literal", ["kissat_factor_count_literal_degree",
      "kissat_factor_heap_up", "kissat_factor_heap_down"]),
  ("kissat_factor", ["kissat_factor_steps_cap", "kissat_ext_set64", "kissat_ext_get64",
      "kissat_factor_heap_up", "kissat_factor_heap_down"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Factor
