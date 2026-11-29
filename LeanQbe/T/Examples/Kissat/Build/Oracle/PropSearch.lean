module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_propagate_watch_overflow", ["kissat_push_watch"]),
  ("kissat_flush_delayed_slow", ["kissat_push_watch"]),
  ("kissat_propagate_ignore_hot", ["kissat_get_watermark4"]),
  ("kissat_propagate_ignore", ["kissat_get_watermark4"]),
  ("kissat_flush_trail", ["kissat_search_propagate"]),
  ("kissat_propagate_beyond_conflicts", ["kissat_get_watermark4"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch
