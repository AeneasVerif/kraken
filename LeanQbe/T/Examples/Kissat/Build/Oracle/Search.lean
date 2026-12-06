module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Search

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_preprocess", ["kissat_sparse_collect"]),
  ("kissat_simplify", ["kissat_has_elim_candidates"]),
  ("kissat_search", ["kissat_reorder", "kissat_set_watermark", "kissat_has_elim_candidates",
      "kissat_flush_trail", "kissat_classify", "kissat_restarting"]),
  ("kissat_solve_bytes_seeded", ["kissat_parse_dimacs_body", "kissat_extend"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Search
