module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_backbone_propagate", ["kissat_add_ticks"]),
  ("kissat_backbone_round", ["kissat_backbone_backtrack"]),
  ("kissat_binary_clauses_backbone", ["kissat_get_watermark4", "kissat_set_watermark4",
      "kissat_flush_trail"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone
