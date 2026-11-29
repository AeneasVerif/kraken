module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_bve_weaken_clauses", ["kissat_weaken_binary"]),
  ("kissat_bve_commit_resolvents", ["kissat_new_binary_clause", "kissat_allocate_clause",
      "kissat_push_watch"]),
  ("kissat_eliminate_variable", ["kissat_defrag_vectors", "kissat_bve_extend_need",
      "kissat_dense_flush_units", "kissat_bve_collect_occurrences",
      "kissat_remove_binary_watch", "kissat_assign_at_level"]),
  ("kissat_eliminate_variable_score", ["f64u_to_u64", "kissat_count_occurrences"]),
  ("kissat_elim_heap_push", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_elim_heap_pop", ["kissat_elim_heap_down"]),
  ("kissat_eliminate_variables", ["kissat_dense_flush_units", "kissat_elim_heap_pop"]),
  ("kissat_eliminate", ["kissat_resume_sparse_mode", "f64u_to_u64", "kissat_elim_delta_ticks",
      "kissat_has_elim_candidates", "kissat_classify"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate
