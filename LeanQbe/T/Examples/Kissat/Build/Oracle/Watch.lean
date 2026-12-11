module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Watch

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_defrag_vectors_impl", ["kissat_vector_sift"]),
  ("kissat_push_watch", ["kissat_push_watch_impl"]),
  ("kissat_delete_binary", ["kissat_remove_binary_watch"]),
  ("kissat_factor_flush_large", ["kissat_defrag_vectors"])
]

@[expose] def sigs_kissat_defrag_vectors_impl : List SigEntry :=
  [("kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], [])]

@[expose] def sigs_kissat_push_watch_slow : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], [])]

@[expose] def sigs_kissat_push_watch_impl : List SigEntry :=
  [("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_defrag_vectors : List SigEntry := sigs_kissat_push_watch_slow

@[expose] def sigs_kissat_push_watch : List SigEntry := sigs_kissat_push_watch_impl

@[expose] def sigs_kissat_factor_flush_large : List SigEntry := sigs_kissat_push_watch_slow

end LeanQbe.T.Examples.Kissat.Build.Oracle.Watch
