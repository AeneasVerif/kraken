module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Definition

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_def_certify_unit", ["kitten_max_vars"]),
  ("kissat_def_kitten_assign", ["kissat_def_kitten_add_ticks"]),
  ("kissat_def_kitten_propagate", ["kissat_def_kitten_add_ticks", "kissat_def_kitten_assign"]),
  ("kissat_def_kitten_analyze", ["kissat_def_kitten_add_ticks", "kissat_def_kitten_mtf"]),
  ("kissat_def_kitten_shrink_and_shuffle", ["kissat_def_pick_random"]),
  ("kissat_def_kitten_extract_and_solve", ["kissat_def_kitten_max_vars"]),
  ("kissat_find_definition_dir", ["kissat_def_kitten_max_vars"]),
  ("kissat_find_gates_dir", ["kissat_find_definition_dir"])
]

@[expose] def sigs_kissat_def_certify_unit : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kitten_init", [i64, i32], []),
   ("kitten_add_clause", [i64, i64, i32], [.bool]),
   ("kitten_solve", [i64, i64], [i64])]

@[expose] def sigs_kissat_def_kitten_analyze : List SigEntry :=
  [("kissat_def_kitten_analyze_clause", [i64, i32, i32], []),
   ("kissat_def_kitten_backtrack", [i64, i32], []),
   ("kissat_def_kitten_watch", [i64, i32, i32, i32, i32], [])]

@[expose] def sigs_kissat_def_kitten_solve : List SigEntry :=
  [("kissat_def_kitten_backtrack", [i64, i32], []),
   ("kissat_def_kitten_propagate", [i64], [i32]),
   ("kissat_def_kitten_analyze", [i64, i32], [.bool])]

@[expose] def sigs_kissat_def_kitten_shrink_and_shuffle : List SigEntry :=
  [("kissat_def_kitten_watch", [i64, i32, i32, i32, i32], []),
   ("kissat_def_kitten_solve", [i64, i32], [i64]),
   ("kissat_def_kitten_core", [i64], [])]

@[expose] def sigs_kissat_def_kitten_extract_and_solve : List SigEntry :=
  sigs_kissat_def_kitten_shrink_and_shuffle

@[expose] def sigs_kissat_find_definition_dir : List SigEntry :=
  [("kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32], [i64]),
   ("kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool]),
   ("kissat_def_certify_unit", [i64, i32, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_find_gates_dir : List SigEntry :=
  [("kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool]),
   ("kissat_find_and_gate", [i64, i32, i32, i32], [.bool]),
   ("kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool]),
   ("kissat_find_definition_dir", [i64, i32, i32, i32, .bool], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kitten_init", [i64, i32], []),
   ("kitten_add_clause", [i64, i64, i32], [.bool]),
   ("kitten_solve", [i64, i64], [i64]),
   ("kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool]),
   ("kissat_find_and_gate", [i64, i32, i32, i32], [.bool]),
   ("kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Definition
