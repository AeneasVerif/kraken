module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kitten_init", ["kitten_max_vars"]),
  ("kitten_add_clause", ["kitten_max_vars", "kitten_add_ticks", "kitten_watch_clause",
      "kitten_assign"]),
  ("kitten_analyze", ["kitten_watch_clause", "kitten_assign", "kitten_backtrack",
      "kitten_analyze_clause", "kitten_move_to_front"]),
  ("kitten_solve", ["kitten_max_vars", "kitten_assign", "kitten_backtrack"]),
  ("kitten_flip_literal", ["kitten_max_vars", "kitten_add_ticks"]),
  ("kitten_add_live_clause", ["kitten_max_vars", "kitten_watch_clause", "kitten_assign",
      "kitten_backtrack"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten
