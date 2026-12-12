module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Forward

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_forward_reconnect_irredundant", ["kissat_forward_flush_large",
      "kissat_dec_clause_count", "kissat_arena_next"]),
  ("kissat_forward_scan_literal", ["kissat_dec_clause_count"]),
  ("kissat_forward_check_clause", ["kissat_new_binary_clause", "kissat_dec_clause_count"]),
  ("kissat_forward_collect_and_sort", ["kissat_dec_clause_count", "kissat_arena_next"]),
  ("kissat_forward_subsume_during_elimination", ["kissat_forward_flush_large",
      "kissat_arena_next"])
]

@[expose] def sigs_kissat_remove_duplicated_binaries : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_forward_flush_large : List SigEntry :=
  [("kissat_factor_flush_large", [i64], [])]

@[expose] def sigs_kissat_forward_reconnect_irredundant : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) :=
  [(("kissat_forward_mark_removed_clause", [i64, i32], []), 0)]

@[expose] def sigs_kissat_forward_check_clause : List SigEntry :=
  [("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_dense_flush_units", [i64], [.bool])]

@[expose] def sigs_kissat_forward_connect_subsumer : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) :=
  ext_kissat_forward_scan_literal

@[expose] def sigs_kissat_forward_subsume_during_elimination : List SigEntry :=
  [("kissat_remove_duplicated_binaries", [i64], [.bool]),
   ("kissat_dense_flush_units", [i64], [.bool]),
   ("kissat_forward_collect_and_sort", [i64], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_forward_check_clause", [i64, i32], [.bool]),
   ("kissat_forward_connect_subsumer", [i64, i32], []),
   ("kissat_forward_reconnect_irredundant", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_dense_flush_units", [i64], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Forward
