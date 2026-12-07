module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_elim_heap_update", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_generate_resolvent_pair_lit", ["kissat_dec_clause_count"]),
  ("kissat_bve_flush_units_while_connected", ["kissat_dense_propagate",
      "kissat_dec_clause_count"]),
  ("kissat_bve_collect_occurrences", ["kissat_remove_binary_watch"]),
  ("kissat_bve_weaken_clauses", ["kissat_dec_clause_count", "kissat_weaken_binary"]),
  ("kissat_bve_commit_resolvents", ["kissat_new_binary_clause", "kissat_allocate_clause"]),
  ("kissat_bve_weaken_unit", ["kissat_dec_clause_count"]),
  ("kissat_eliminate_variable", ["kissat_defrag_vectors", "kissat_bve_extend_need",
      "kissat_dec_clause_count", "kissat_remove_binary_watch", "kissat_assign_at_level"]),
  ("kissat_elim_heap_pop", ["kissat_elim_heap_down"]),
  ("kissat_eliminate_variables", ["kissat_flush_large_connected", "kissat_elim_heap_pop"]),
  ("kissat_eliminate", ["kissat_enter_dense_mode_extended", "kissat_set_watermark",
      "f64u_to_u64", "kissat_has_elim_candidates", "kissat_elim_delta_ticks",
      "kissat_classify"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate
