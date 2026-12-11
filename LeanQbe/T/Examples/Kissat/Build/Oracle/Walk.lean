module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Walk

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_walk_enter_dense", ["kissat_forward_flush_large", "kissat_flush_binary_watches"]),
  ("kissat_walk_fit_cbval", ["f64u_add"]),
  ("kissat_walk_effort", ["kissat_get_watermark"]),
  ("kissat_walk_collect_clauses", ["kissat_arena_next"]),
  ("kissat_walk_pick_literal", ["f64u_add"]),
  ("kissat_walk_run", ["kissat_walk_save_minimum"]),
  ("kissat_warmup", ["kissat_assign"]),
  ("kissat_rephase", ["kissat_walk", "f64u_to_u64"])
]

@[expose] def sigs_kissat_walk_enter_dense : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def ext_kissat_walk_fit_cbval : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_kissat_walk_effort : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_walk_pick_literal : List SigEntry :=
  [("kissat_walk_break_value", [i64, i32, i64], [i32]),
   ("f64u_add_slow", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64])]

@[expose] def sigs_kissat_walk_run : List SigEntry :=
  [("kissat_walk_enter_dense", [i64], []),
   ("kissat_walk_init_values", [i64], []),
   ("kissat_walk_collect_clauses", [i64], [i64]),
   ("kissat_walk_fit_cbval", [i64, i64, i64], [i64]),
   ("kissat_walk_connect_occurrences", [i64, i64], [i64]),
   ("kissat_walk_effort", [i64, i64], [i64]),
   ("kissat_walk_pick_literal", [i64, i32, i64], [i64]),
   ("kissat_walk_flip_literal", [i64, i32, i64, i64], [i64]),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_warmup : List SigEntry :=
  [("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_propagate_beyond_conflicts", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_walk : List SigEntry :=
  [("kissat_warmup", [i64], []),
   ("kissat_walk_run", [i64], [])]

@[expose] def sigs_kissat_rephase : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_warmup", [i64], []),
   ("kissat_walk_run", [i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_add_slow", [i64, i64], [i64]),
   ("kissat_tiers_init", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_propagate_beyond_conflicts", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_nlogpown", [i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Walk
