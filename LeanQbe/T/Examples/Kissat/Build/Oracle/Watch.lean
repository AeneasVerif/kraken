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

end LeanQbe.T.Examples.Kissat.Build.Oracle.Watch
