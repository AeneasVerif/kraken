module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Parse

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_parse_dimacs_body_impl", ["kissat_defrag_vectors", "kissat_skip_clause",
      "kissat_tumble_finish", "kissat_skip_ws_comments"])
]

@[expose] def sigs_kissat_activate_literal : List SigEntry :=
  [("kissat_mark_added_literal", [i64, i32], []),
   ("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs_kissat_parse_clause : List SigEntry :=
  [("kissat_next_lit", [i64, i64], [i64]),
   ("kissat_activate_literal", [i64, i32], []),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_parse_dimacs_body_impl : List SigEntry :=
  [("kissat_next_lit", [i64, i64], [i64]),
   ("kissat_parse_clause", [i64, i64], [i64]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], [])]

@[expose] def sigs_kissat_parse_dimacs_body : List SigEntry :=
  [("kissat_parse_dimacs_body_impl", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_mark_added_literal", [i64, i32], []),
   ("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_next_lit", [i64, i64], [i64]),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Parse
