module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_congruence_merge", ["kissat_new_binary_clause", "kissat_congruence_find"]),
  ("kissat_congruence_mark_trail", ["kissat_congruence_find"]),
  ("kissat_congruence_unit_fold", ["kissat_dense_propagate", "kissat_congruence_mark_trail"]),
  ("kissat_congruence_equiv_fold", ["kissat_congruence_find", "kissat_congruence_mark_trail"]),
  ("kissat_congruence_eval_equiv", ["kissat_congruence_find", "kissat_congruence_enqueue_var"]),
  ("kissat_congruence_extract_xor_k", ["kissat_congruence_emit_xor4", "kissat_sort_u32"]),
  ("kissat_congruence_try_xor_ite", ["kissat_congruence_emit_xor"]),
  ("kissat_congruence_match_binary", ["kissat_has_binary"]),
  ("kissat_congruence_extract_binaries", ["kissat_new_binary_clause", "kissat_arena_next",
      "kissat_has_binary", "kissat_congruence_match_binary"]),
  ("kissat_congruence_find_units_equivs", ["kissat_sort_u32"]),
  ("kissat_congruence_extract_gates", ["kissat_arena_next"]),
  ("kissat_congruence_match_and", ["kissat_congruence_find"]),
  ("kissat_congruence_match_xor", ["kissat_congruence_find", "kissat_sort_u32"]),
  ("kissat_congruence_eval_gate", ["kissat_new_binary_clause", "kissat_dense_propagate",
      "kissat_sort_u32"]),
  ("kissat_congruence_worklist_merge", ["kissat_congruence_find"]),
  ("kissat_congruence_forward_subsume", ["kissat_congruence_find", "kissat_dense_propagate",
      "kissat_arena_next"]),
  ("kissat_congruence_u64_sort", ["kissat_congruence_u64_sift"]),
  ("kissat_congruence_copy_condbin", ["kissat_congruence_u64_sort"]),
  ("kissat_congruence_extract_condeq", ["kissat_congruence_bsearch_u64",
      "kissat_congruence_u64_sort"]),
  ("kissat_congruence_extract_ites", ["kissat_arena_next"]),
  ("kissat_congruence", ["kissat_flush_binary_watches", "kissat_defrag_vectors",
      "kissat_congruence_find", "kissat_dense_propagate", "kissat_arena_next"])
]

@[expose] def sigs_kissat_congruence_merge : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_unit_fold : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence_equiv_fold : List SigEntry :=
  [("kissat_congruence_merge", [i64, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_congruence_unit_fold", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_eval_equiv : List SigEntry :=
  [("kissat_congruence_equiv_fold", [i64, i32, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_extract_xor_k : List SigEntry :=
  [("kissat_congruence_has_clause_k", [i64, i32, i64, i64], [.bool])]

@[expose] def sigs_kissat_congruence_try_xor_ite : List SigEntry :=
  sigs_kissat_congruence_extract_xor_k

@[expose] def sigs_kissat_congruence_sort_lex_pairs : List SigEntry :=
  [("kissat_congruence_sift_lex_pairs", [i64, i64, i64], [])]

@[expose] def sigs_kissat_congruence_extract_binaries : List SigEntry :=
  [("kissat_congruence_count_binaries", [i64], []),
   ("kissat_sort_binary_watches", [i64], []),
   ("kissat_congruence_sort_lex_pairs", [i64, i64], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_find_units_equivs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_congruence_unit_fold", [i64, i32, i32], [i64]),
   ("kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64])]

@[expose] def sigs_kissat_congruence_extract_gates : List SigEntry :=
  [("kissat_congruence_count_binaries", [i64], []),
   ("kissat_congruence_extract_and_clause", [i64, i32, i64, i64, i64], [i64]),
   ("kissat_congruence_try_xor_ite", [i64, i64, i32, i64, i64, i64], [i64]),
   ("kissat_congruence_extract_xor_k", [i64, i64, i64, i64, i64, i64], [i64])]

@[expose] def sigs_kissat_congruence_eval_gate : List SigEntry :=
  [("kissat_congruence_ht_remove", [i64, i64, i64, i64, i64], []),
   ("kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64]),
   ("kissat_congruence_unit_fold", [i64, i32, i32], [i64]),
   ("kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32]),
   ("kissat_congruence_match_and", [i64, i32, i32, .bool], [.bool]),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence_worklist_extract : List SigEntry :=
  [("kissat_congruence_eval_gate", [i64, i64, i64, i64, i32, i64], [i64])]

@[expose] def sigs_kissat_congruence_worklist_merge : List SigEntry :=
  sigs_kissat_congruence_worklist_extract

@[expose] def sigs_kissat_congruence_sort_pairs : List SigEntry :=
  [("kissat_congruence_sift_pairs", [i64, i64, i64], [])]

@[expose] def sigs_kissat_congruence_forward_subsume : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_congruence_sort_pairs", [i64, i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence_extract_ites : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64]),
   ("kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64]),
   ("kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32])]

@[expose] def sigs_kissat_cong_restore_bins : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence : List SigEntry :=
  [("kissat_congruence_extract_binaries", [i64, i64], [i64]),
   ("kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64]),
   ("kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32]),
   ("kissat_congruence_worklist_extract", [i64, i64, i64, i64], [i64]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_congruence_find_units_equivs", [i64, i64], [i64]),
   ("kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_cong_save_clear_bins", [i64, i64, i64], [i64]),
   ("kissat_congruence_forward_subsume", [i64, i64], [i64]),
   ("kissat_cong_restore_bins", [i64, i64, i64], []),
   ("kissat_flush_binary_watches_impl", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_sort_binary_watches", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence
