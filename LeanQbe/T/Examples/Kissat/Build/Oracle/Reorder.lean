module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_reorder_impl", ["kissat_rescale_scores", "kissat_arena_next", "kissat_bubble_up",
      "f64u_add", "kissat_reorder_sift"])
]

@[expose] def sigs_kissat_reorder_impl : List SigEntry :=
  [("f64u_add_slow", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_move_to_front", [i64, i32], []),
   ("kissat_rescale_scores_impl", [i64], [])]

@[expose] def sigs_kissat_reorder : List SigEntry := [("kissat_reorder_impl", [i64], [i64])]

@[expose] def sigs : List SigEntry := sigs_kissat_reorder_impl

end LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder
