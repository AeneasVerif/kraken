module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Decide

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_next_random_decision_level", ["kissat_lcg_next", "kissat_ext_set64",
      "kissat_ext_get64", "f64u_to_u64"]),
  ("kissat_decide_core", ["kissat_next_random_decision", "kissat_assign"]),
  ("kissat_decide", ["kissat_decision_rate_init", "kissat_decide_core"])
]

@[expose] def sigs_kissat_next_decision_variable : List SigEntry :=
  [("kissat_pop_heap", [i64], [i64])]

@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128)]

@[expose] def sigs_kissat_decide_core : List SigEntry :=
  [("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_decide : List SigEntry :=
  [("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_tiers_init", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_pop_heap", [i64], [i64]),
   ("kissat_mode_state_init", [i64], []),
   ("f64u_log10_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_tiers_init", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Decide
