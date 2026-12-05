module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_sweep_apply_core", ["kitten_max_vars"]),
  ("kissat_sweep_add_imported_clause", ["kitten_max_vars"]),
  ("kissat_sweep_add_cone", ["kitten_max_vars", "kissat_arena_next",
      "kissat_forward_mark_removed_clause"]),
  ("kissat_sweep_refine_signatures", ["kitten_max_vars"]),
  ("kissat_sweep_randomize_phases", ["kitten_max_vars"]),
  ("kissat_sweep_flip_round", ["kitten_max_vars"]),
  ("kissat_sweep_simulate", ["kissat_sweep_solve", "kitten_max_vars",
      "kissat_sweep_refine_signatures"]),
  ("kissat_sweep_refine_partition_stack", ["kitten_max_vars"]),
  ("kissat_sweep_backbone_units", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_substitute_arena", ["kissat_forward_mark_removed_clause",
      "kissat_push_watch"]),
  ("kissat_sweep_substitute_literal", ["kitten_max_vars", "kissat_push_watch"]),
  ("kissat_sweep_equivalence_classes", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_variable", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate"]),
  ("kissat_sweep_collect_candidates", ["kissat_count_occurrences"]),
  ("kissat_sweep_variables", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate", "kissat_sweep_next_scheduled", "kissat_sweep_schedule_outer",
      "kissat_count_occurrences", "kissat_sweep_schedule_inner"]),
  ("kissat_sweep", ["kitten_max_vars"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep
