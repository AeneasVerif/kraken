module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Search

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_preprocess", ["kissat_sparse_collect", "kissat_search_propagate",
      "kissat_compacting"]),
  ("kissat_simplify", ["kissat_compacting"]),
  ("kissat_search", ["kissat_search_propagate", "kissat_reorder", "kissat_analyze",
      "kissat_set_watermark", "kissat_classify", "kissat_restarting"]),
  ("kissat_solve_bytes_seeded", ["kissat_parse_dimacs_body", "kissat_extend"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Search
