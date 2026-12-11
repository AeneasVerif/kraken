module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Learn

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_one_literal_on_conflict_level", ["kissat_defrag_vectors",
      "kissat_determine_new_level"]),
  ("kissat_learn_clause", ["kissat_defrag_vectors", "kissat_determine_new_level"])
]

@[expose] def sigs_kissat_one_literal_on_conflict_level : List SigEntry :=
  [("kissat_backtrack_after_conflict", [i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_learn_clause : List SigEntry :=
  [("kissat_backtrack_after_conflict", [i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_reduce_purge", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_eagerly_subsume_last_learned", [i64, i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack_after_conflict", [i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_reduce_purge", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Learn
