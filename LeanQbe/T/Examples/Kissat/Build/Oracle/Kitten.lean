module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kitten_init", ["kitten_max_vars"]),
  ("kitten_assign", ["kitten_add_ticks"]),
  ("kitten_add_clause", ["kitten_max_vars", "kitten_add_ticks", "kitten_watch_clause"]),
  ("kitten_analyze", ["kitten_add_ticks", "kitten_watch_clause", "kitten_backtrack"]),
  ("kitten_compute_failing_cid", ["kitten_add_ticks"]),
  ("kitten_save_core_to_top", ["kitten_max_vars"]),
  ("kitten_solve", ["kitten_max_vars"]),
  ("kitten_flip_literal", ["kitten_max_vars", "kitten_add_ticks"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten
