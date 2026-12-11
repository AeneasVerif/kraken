module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Compact

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_compacting", ["f64u_to_u64"]),
  ("kissat_compact_arena", ["kissat_arena_next"]),
  ("kissat_compact_queue", ["kissat_compact_queue_sift"]),
  ("kissat_compact", ["kissat_defrag_vectors", "kissat_rewatch_arena",
      "kissat_mark_reason_clauses_impl"])
]

@[expose] def ext_kissat_compacting : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def sigs_kissat_compact_flush_trail : List SigEntry :=
  [("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs_kissat_compact_arena : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_compact_heap : List SigEntry := [("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs_kissat_compact : List SigEntry :=
  [("kissat_compact_flush_trail", [i64], [i64]),
   ("kissat_compact_assign_map", [i64], [i64]),
   ("kissat_compact_record_extend", [i64, i64, i64], [.bool]),
   ("kissat_compact_binaries", [i64, i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_compact_arena", [i64, i64], [i64]),
   ("kissat_compact_variables", [i64, i64, i64], []),
   ("kissat_compact_queue", [i64, i64], []),
   ("kissat_compact_heap", [i64, i64], []),
   ("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

@[expose] def sigs : List SigEntry :=
  [("f64u_div", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Compact
