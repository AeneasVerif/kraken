module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_propagate_ignore_hot", ["kissat_propagate_watch_overflow", "kissat_get_watermark4",
      "kissat_add_ticks"]),
  ("kissat_search_propagate", ["kissat_propagate_watch_overflow", "kissat_get_watermark4",
      "kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_propagate_beyond_conflicts", ["kissat_propagate_watch_overflow",
      "kissat_get_watermark4", "kissat_add_ticks"])
]

@[expose] def sigs_kissat_propagate_watch_overflow : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_flush_delayed_slow : List SigEntry := sigs_kissat_propagate_watch_overflow

@[expose] def sigs_kissat_flush_delayed_watches : List SigEntry :=
  [("kissat_flush_delayed_slow", [i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_propagate_ignore_hot : List SigEntry :=
  [("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_flush_delayed_watches", [i64, i64], [.bool]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_flush_delayed_slow", [i64, i64, i64], [.bool]),
   ("kissat_tiers_init", [i64], [])]

@[expose] def sigs_kissat_propagate_ignore : List SigEntry :=
  [("kissat_propagate_ignore_hot", [i64, i64], [i64])]

@[expose] def sigs_kissat_search_propagate : List SigEntry :=
  [("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_flush_delayed_watches", [i64, i64], [.bool]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_flush_delayed_slow", [i64, i64, i64], [.bool]),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64])]

@[expose] def sigs_kissat_flush_trail : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_propagate_beyond_conflicts : List SigEntry :=
  sigs_kissat_propagate_ignore_hot

@[expose] def sigs : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_backtrack", [i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch
