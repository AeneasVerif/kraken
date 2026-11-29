module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_sweep_add_cone", ["kitten_max_vars"]),
  ("kissat_sweep_refine_signatures", ["kitten_max_vars"]),
  ("kissat_sweep_randomize_phases", ["kitten_max_vars"]),
  ("kissat_sweep_solve", ["kissat_sweep_randomize_phases"]),
  ("kissat_sweep_flip_round", ["kitten_max_vars", "kitten_flip_literal"]),
  ("kissat_sweep_simulate", ["kitten_max_vars", "kissat_sweep_refine_signatures",
      "kissat_sweep_solve"]),
  ("kissat_sweep_build_partition_table", ["kitten_max_vars"]),
  ("kissat_sweep_extract_partition_table", ["kitten_max_vars"]),
  ("kissat_sweep_refine_partition", ["kitten_max_vars"]),
  ("kissat_sweep_backbone_units", ["kitten_max_vars", "kissat_sweep_refine_signatures",
      "kissat_sweep_solve", "kissat_sweep_rearm", "kitten_flip_literal"]),
  ("kissat_sweep_equivalence_classes", ["kitten_max_vars", "kissat_sweep_refine_signatures",
      "kissat_sweep_solve", "kissat_sweep_rearm", "kitten_flip_literal"]),
  ("kissat_sweep_substitute_arena", ["kissat_new_binary_clause", "kissat_congruence_find",
      "kissat_push_watch"]),
  ("kissat_sweep_substitute_literal", ["kissat_new_binary_clause"]),
  ("kissat_sweep_dense_substitute", ["kissat_new_binary_clause", "kissat_congruence_find",
      "kissat_dense_propagate"]),
  ("kissat_sweep_variable", ["kitten_max_vars", "kissat_congruence_find"]),
  ("kissat_sweep_collect_candidates", ["kissat_count_occurrences",
      "kissat_sweep_candidate_sift"]),
  ("kissat_sweep_variables", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate", "kissat_count_occurrences"]),
  ("kissat_sweep", ["kitten_max_vars"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep
