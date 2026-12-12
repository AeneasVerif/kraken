module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Restart

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_restarting", ["kissat_ilog10"]),
  ("kissat_switch_search_mode", ["kissat_ilog10", "kissat_get_watermark4", "kissat_ext_set64",
      "kissat_ext_get64", "kissat_set_watermark4", "f64u_to_u64", "kissat_sync_tier_limits",
      "kissat_decision_rate_init", "kissat_bubble_up"])
]

@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48)]

@[expose] def sigs_kissat_restart : List SigEntry :=
  [("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_switch_search_mode : List SigEntry :=
  [("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_bubble_down", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_swap_averages", [i64, i64, i64], []),
   ("f64u_log10_u64", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("f64u_mul", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("kissat_bubble_down", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_swap_averages", [i64, i64, i64], []),
   ("f64u_log10_u64", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Restart
