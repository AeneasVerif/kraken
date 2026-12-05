module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Dense

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_enter_dense_mode_opts", ["kissat_sparse_collect", "kissat_flush_binary_watches",
      "kissat_flush_trail", "kissat_arena_next", "kissat_push_watch"]),
  ("kissat_resume_sparse_nosort", ["kissat_flush_trail"]),
  ("kissat_resume_sparse_mode", ["kissat_flush_trail"]),
  ("kissat_dense_propagate_literal", ["kissat_dec_clause_count", "kissat_assign_at_level"]),
  ("kissat_dense_propagate_unit", ["kissat_dec_clause_count"]),
  ("kissat_dense_flush_units", ["kissat_dense_propagate", "kissat_dec_clause_count"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Dense
