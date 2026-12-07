module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_propagate_ignore_hot", ["kissat_propagate_watch_overflow", "kissat_get_watermark4",
      "kissat_add_ticks"]),
  ("kissat_search_propagate", ["kissat_propagate_watch_overflow", "kissat_get_watermark4",
      "kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_propagate_beyond_conflicts", ["kissat_propagate_watch_overflow",
      "kissat_get_watermark4", "kissat_add_ticks"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch
