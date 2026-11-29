module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_reducible_sift", ["kissat_reducible_less"]),
  ("kissat_sort_reducibles", ["kissat_reducible_sift"]),
  ("kissat_reduce", ["kissat_sparse_collect", "kissat_search_propagate",
      "kissat_compute_and_set_tier_limits", "kissat_set_watermark", "f64u_to_u64",
      "kissat_compacting", "kissat_isqrt", "kissat_classify", "kissat_arena_next",
      "kissat_mark_reason_clauses", "f64u_from_u64"]),
  ("kissat_reduce_purge", ["kissat_sparse_collect", "kissat_search_propagate",
      "kissat_arena_next", "kissat_mark_reason_clauses"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce
