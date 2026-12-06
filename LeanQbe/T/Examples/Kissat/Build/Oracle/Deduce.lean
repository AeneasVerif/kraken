module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_analyze_reason", ["kissat_record_glue_used", "kissat_analyze_literal"]),
  ("kissat_large_on_the_fly_strengthen", ["kissat_defrag_vectors", "kissat_push_watch"]),
  ("kissat_binary_on_the_fly_strengthen", ["kissat_defrag_vectors", "kissat_dec_clause_count",
      "kissat_arena_next", "kissat_push_watch"]),
  ("kissat_deduce_first_uip_clause", ["kissat_reset_analyzed", "kissat_analyze_literal",
      "kissat_on_the_fly_subsume", "kissat_analyze_reason"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce
