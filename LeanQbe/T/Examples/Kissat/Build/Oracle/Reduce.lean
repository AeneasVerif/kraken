module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_reducible_sift", ["kissat_reducible_less"]),
  ("kissat_sort_reducibles", ["kissat_reducible_sift"]),
  ("kissat_reduce", ["kissat_sparse_collect_reduce", "kissat_compute_and_set_tier_limits",
      "f64u_to_u64", "kissat_isqrt", "kissat_arena_next", "kissat_classify",
      "kissat_mark_reason_clauses"]),
  ("kissat_reduce_purge", ["kissat_sparse_collect", "kissat_dec_clause_count",
      "kissat_arena_next", "kissat_mark_reason_clauses"])
]

@[expose] def sigs_kissat_reduce : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_compacting", [i64], [.bool]),
   ("kissat_compute_tier_limits_mode", [i64, i64], []),
   ("kissat_sort_reducibles", [i64, i64], []),
   ("f64u_log10_u64", [i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], [])]

@[expose] def sigs_kissat_reduce_purge : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_compacting", [i64], [.bool]),
   ("kissat_compute_tier_limits_mode", [i64, i64], []),
   ("f64u_log10_u64", [i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce
