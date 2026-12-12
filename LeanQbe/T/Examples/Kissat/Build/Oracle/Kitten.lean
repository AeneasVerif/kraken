module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kitten_init", ["kitten_max_vars"]),
  ("kitten_assign", ["kitten_add_ticks"]),
  ("kitten_add_clause", ["kitten_max_vars", "kitten_add_ticks"]),
  ("kitten_analyze", ["kitten_add_ticks"]),
  ("kitten_compute_failing_cid", ["kitten_add_ticks"]),
  ("kitten_save_core_to_top", ["kitten_max_vars"]),
  ("kitten_solve", ["kitten_max_vars"]),
  ("kitten_flip_literal", ["kitten_max_vars", "kitten_add_ticks"])
]

@[expose] def sigs_kitten_add_clause : List SigEntry :=
  [("kitten_watch_clause", [i64, i32, i32, i32], [])]

@[expose] def sigs_kitten_propagate : List SigEntry := [("kitten_assign", [i64, i32, i32], [])]

@[expose] def sigs_kitten_analyze : List SigEntry :=
  [("kitten_analyze_clause", [i64, i32, i32], []),
   ("kitten_move_to_front", [i64, i32], []),
   ("kitten_backtrack", [i64, i32], []),
   ("kitten_watch_clause", [i64, i32, i32, i32], []),
   ("kitten_assign", [i64, i32, i32], [])]

@[expose] def sigs_kitten_solve : List SigEntry :=
  [("kitten_assign", [i64, i32, i32], []),
   ("kitten_record_inconsistent_cid", [i64, i32], [i32]),
   ("kitten_propagate", [i64], [i32]),
   ("kitten_compute_failing_cid", [i64, i32], [i32]),
   ("kitten_analyze", [i64, i32], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten
