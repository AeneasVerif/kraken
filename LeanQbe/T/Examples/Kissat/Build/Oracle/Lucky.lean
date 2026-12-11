module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_lucky_scan", ["kissat_assign"]),
  ("kissat_lucky_polar", ["kissat_arena_next"]),
  ("kissat_lucky", ["kissat_assign"])
]

@[expose] def sigs_kissat_lucky_scan : List SigEntry :=
  [("kissat_lucky_order", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_analyze", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_lucky : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_lucky_polar", [i64], [i64]),
   ("kissat_lucky_scan", [i64, .bool, .bool], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_analyze", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky
