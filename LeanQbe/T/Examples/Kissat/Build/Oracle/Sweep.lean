module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_sweep_apply_core", ["kitten_max_vars"]),
  ("kissat_sweep_add_imported_clause", ["kitten_max_vars"]),
  ("kissat_sweep_add_cone", ["kitten_max_vars", "kissat_arena_next"]),
  ("kissat_sweep_refine_signatures", ["kitten_max_vars"]),
  ("kissat_sweep_randomize_phases", ["kitten_max_vars"]),
  ("kissat_sweep_simulate", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_refine_partition_stack", ["kitten_max_vars"]),
  ("kissat_sweep_backbone_units", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_substitute_literal", ["kitten_max_vars"]),
  ("kissat_sweep_equivalence_classes", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_variable", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate"]),
  ("kissat_sweep_collect_candidates", ["kissat_count_occurrences"]),
  ("kissat_sweep_variables", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate", "kissat_sweep_next_scheduled", "kissat_sweep_schedule_outer",
      "kissat_count_occurrences"]),
  ("kissat_sweep", ["kitten_max_vars"])
]

@[expose] def sigs_kissat_sweep_apply_core : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_add_imported_clause : List SigEntry :=
  [("kitten_add_clause", [i64, i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_add_cone : List SigEntry :=
  [("kitten_init", [i64, i32], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_sweep_add_imported_clause", [i64, i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_solve : List SigEntry :=
  [("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64])]

@[expose] def sigs_kissat_sweep_simulate : List SigEntry :=
  [("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kissat_sweep_refine_signatures", [i64, i32, i32], [])]

@[expose] def sigs_kissat_sweep_backbone_units : List SigEntry :=
  [("kitten_flip_literal", [i64, i32], [.bool]),
   ("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_sweep_apply_core", [i64, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32])]

@[expose] def sigs_kissat_sweep_substitute_arena : List SigEntry :=
  [("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_substitute_literal : List SigEntry :=
  [("kissat_sweep_substitute_arena", [i64, i32, i32, i32], [i64]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_equivalence_classes : List SigEntry :=
  [("kitten_flip_literal", [i64, i32], [.bool]),
   ("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_sweep_apply_core", [i64, i32, i32], [.bool]),
   ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_sweep_substitute_literal", [i64, i32, i32], [.bool]),
   ("kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32])]

@[expose] def sigs_kissat_sweep_variable : List SigEntry :=
  [("kissat_sweep_add_cone", [i64, i32], [i64]),
   ("kissat_sweep_simulate", [i64, i32, i64], [i32]),
   ("kissat_sweep_backbone_units", [i64, i32, i32, i64], [i64]),
   ("kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_sweep_apply_core", [i64, i32, i32], [.bool])]

@[expose] def sigs_kissat_sweep_variables : List SigEntry :=
  [("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_sweep_schedule_inner", [i64, i32], []),
   ("kissat_sweep_collect_candidates", [i64], [i32]),
   ("kissat_sweep_variable", [i64, i32, i64], [i64])]

@[expose] def sigs_kissat_sweep : List SigEntry :=
  [("kissat_sweep_variables", [i64, i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kitten_add_clause", [i64, i64, i32], [.bool]),
   ("kitten_init", [i64, i32], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kitten_flip_literal", [i64, i32], [.bool]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep
