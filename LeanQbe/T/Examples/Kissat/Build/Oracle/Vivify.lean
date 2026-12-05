module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Vivify

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_vivify_commit", ["kissat_vivify_unreason", "kissat_vivify_best_watch_slice",
      "kissat_push_watch"]),
  ("kissat_vivify_mark_garbage", ["kissat_vivify_unreason"]),
  ("kissat_vivify_deduce", ["kissat_vivify_subsumes_clause", "kissat_vivify_subsumes_binary"]),
  ("kissat_vivify_instantiate", ["kissat_vivify_unreason", "kissat_vivify_best_watch_slice",
      "kissat_assign", "kissat_push_watch"]),
  ("kissat_vivify_sort_by_counts", ["kissat_vivify_sift_counts"]),
  ("kissat_vivify_root_simplify", ["kissat_vivify_has_root_lit"]),
  ("kissat_vivify_clause", ["kissat_vivify_best_implied", "kissat_assign"]),
  ("kissat_vivify_collect", ["kissat_vivify_tier_match", "kissat_arena_next"]),
  ("kissat_vivify_tier", ["kissat_get_watermark"]),
  ("kissat_vivify", ["kissat_get_watermark", "kissat_delaying", "kissat_sync_tier_limits",
      "kissat_reduce_delay", "kissat_bump_delay", "kissat_flush_trail"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Vivify
