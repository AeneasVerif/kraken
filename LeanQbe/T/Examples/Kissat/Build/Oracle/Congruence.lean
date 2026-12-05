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
  ("kissat_congruence_sort_lex_pairs", ["kissat_congruence_sift_lex_pairs"]),
  ("kissat_congruence_extract_binaries", ["kissat_new_binary_clause", "kissat_arena_next",
      "kissat_has_binary", "kissat_congruence_match_binary"]),
  ("kissat_congruence_find_units_equivs", ["kissat_sort_u32"]),
  ("kissat_congruence_extract_gates", ["kissat_arena_next"]),
  ("kissat_congruence_match_and", ["kissat_congruence_find"]),
  ("kissat_congruence_match_xor", ["kissat_congruence_find", "kissat_sort_u32"]),
  ("kissat_congruence_eval_gate", ["kissat_new_binary_clause", "kissat_dense_propagate",
      "kissat_sort_u32"]),
  ("kissat_congruence_worklist_merge", ["kissat_congruence_find"]),
  ("kissat_congruence_sort_pairs", ["kissat_congruence_sift_pairs"]),
  ("kissat_congruence_forward_subsume", ["kissat_congruence_find", "kissat_dense_propagate",
      "kissat_arena_next", "kissat_push_watch"]),
  ("kissat_congruence_u64_sort", ["kissat_congruence_u64_sift"]),
  ("kissat_congruence_copy_condbin", ["kissat_congruence_u64_sort"]),
  ("kissat_congruence_extract_condeq", ["kissat_congruence_bsearch_u64",
      "kissat_congruence_u64_sort"]),
  ("kissat_congruence_extract_ites", ["kissat_arena_next", "kissat_push_watch"]),
  ("kissat_cong_restore_bins", ["kissat_push_watch"]),
  ("kissat_congruence", ["kissat_flush_binary_watches", "kissat_defrag_vectors",
      "kissat_congruence_find", "kissat_dense_propagate", "kissat_arena_next",
      "kissat_push_watch"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence
