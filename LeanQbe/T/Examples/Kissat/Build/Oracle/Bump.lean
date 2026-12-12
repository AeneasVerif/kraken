module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Bump

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_bump_variable", ["kissat_rescale_scores", "kissat_bubble_up", "f64u_add"]),
  ("kissat_bump_score_increment", ["kissat_rescale_scores"]),
  ("kissat_move_to_front", ["kissat_reassign_queue_stamps"]),
  ("kissat_sort_bump_queue", ["kissat_bump_queue_sift"]),
  ("kissat_bump_analyzed", ["kissat_bump_score_increment", "kissat_delaying",
      "kissat_reduce_delay", "kissat_bump_delay", "kissat_decision_rate_allow"])
]

@[expose] def ext_kissat_rescale_scores_impl : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_rescale_scores : List (SigEntry × Nat) :=
  [(("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def sigs_kissat_bump_analyzed : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("kissat_bump_variable", [i64, i32], []),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_rescale_scores_impl", [i64], []),
   ("kissat_sort_bump_queue", [i64, i64], []),
   ("kissat_move_to_front", [i64, i32], [])]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Bump
