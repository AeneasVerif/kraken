module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_backbone_propagate", ["kissat_add_ticks"]),
  ("kissat_backbone_round", ["kissat_backbone_backtrack"]),
  ("kissat_binary_clauses_backbone", ["kissat_get_watermark4", "kissat_set_watermark4"])
]

@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_backbone_round : List SigEntry :=
  [("kissat_backbone_propagate", [i64, i64, .bool], [.bool]),
   ("kissat_backbone_analyze", [i64, i32, i32, i64], [i32])]

@[expose] def sigs_kissat_binary_clauses_backbone : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_schedule_backbone_candidates", [i64], [i64]),
   ("kissat_backbone_round", [i64, i64, .bool], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_keep_backbone_candidates", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone
