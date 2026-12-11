module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_elim_heap_update", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_generate_resolvent_pair_lit", ["kissat_dec_clause_count"]),
  ("kissat_bve_flush_units_while_connected", ["kissat_dense_propagate",
      "kissat_dec_clause_count"]),
  ("kissat_bve_collect_occurrences", ["kissat_remove_binary_watch"]),
  ("kissat_bve_weaken_clauses", ["kissat_dec_clause_count", "kissat_weaken_binary"]),
  ("kissat_bve_commit_resolvents", ["kissat_new_binary_clause", "kissat_allocate_clause"]),
  ("kissat_bve_weaken_unit", ["kissat_dec_clause_count"]),
  ("kissat_eliminate_variable", ["kissat_defrag_vectors", "kissat_bve_extend_need",
      "kissat_dec_clause_count", "kissat_remove_binary_watch"]),
  ("kissat_elim_heap_pop", ["kissat_elim_heap_down"]),
  ("kissat_eliminate_variables", ["kissat_flush_large_connected"]),
  ("kissat_eliminate", ["kissat_enter_dense_mode_extended", "f64u_to_u64",
      "kissat_has_elim_candidates", "kissat_elim_delta_ticks", "kissat_classify"])
]

@[expose] def ext_kissat_elim_heap_update : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 112)]

@[expose] def sigs_kissat_generate_resolvent_pair_lit : List SigEntry :=
  [("kissat_elim_heap_push", [i64, i64, i32], [i64])]

@[expose] def sigs_kissat_bve_flush_units_while_connected : List SigEntry :=
  [("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64])]

@[expose] def sigs_kissat_bve_collect_occurrences : List SigEntry :=
  sigs_kissat_generate_resolvent_pair_lit

@[expose] def sigs_kissat_bve_weaken_clauses : List SigEntry :=
  [("kissat_weaken_clause", [i64, i32, i32], [.bool]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_delete_binary", [i64, i32, i32], [])]

@[expose] def sigs_kissat_bve_commit_resolvents : List SigEntry :=
  [("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_elim_heap_update", [i64, i64, i32], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_bve_weaken_unit : List SigEntry :=
  [("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_delete_binary", [i64, i32, i32], [])]

@[expose] def sigs_kissat_eliminate_variable : List SigEntry :=
  [("kissat_bve_collect_occurrences", [i64, i32, i64, i32], [i32]),
   ("kissat_find_gates_dir", [i64, i32, i32, i32, .bool], []),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_generate_resolvent_pair_lit", [i64, i32, i32, i32], [i32]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]),
   ("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_eliminate_variables : List SigEntry :=
  [("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
   ("kissat_bve_flush_units_while_connected", [i64, .bool], [.bool]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_elim_heap_pop", [i64, i64], [i32]),
   ("kissat_eliminate_variable", [i64, i32], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_dense_collect", [i64], [])]

@[expose] def sigs_kissat_eliminate : List SigEntry :=
  [("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
   ("kissat_eliminate_variables", [i64, i64], [i64]),
   ("kissat_resume_sparse_mode", [i64], [i64]),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_scale_delta", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_eliminate_variable_score", [i64, i32], [i64]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_weaken_clause", [i64, i32, i32], [.bool]),
   ("kissat_delete_binary", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_find_gates_dir", [i64, i32, i32, i32, .bool], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_dense_collect", [i64], []),
   ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_resume_sparse_mode", [i64], [i64]),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_scale_delta", [i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate
