module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Clause

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_new_clause", ["kissat_allocate_clause", "kissat_pop_watch"])
]

@[expose] def sigs_kissat_new_clause : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], [])]

@[expose] def sigs_kissat_new_binary_clause_impl : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_new_binary_clause_raw : List SigEntry := sigs_kissat_new_clause

@[expose] def sigs_kissat_new_binary_clause : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_assign_unit : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_backtrack", [i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Clause
