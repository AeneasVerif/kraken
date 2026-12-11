module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_analyze_reason", ["kissat_record_glue_used", "kissat_analyze_literal"]),
  ("kissat_large_on_the_fly_strengthen", ["kissat_defrag_vectors"]),
  ("kissat_binary_on_the_fly_strengthen", ["kissat_defrag_vectors", "kissat_dec_clause_count",
      "kissat_arena_next"]),
  ("kissat_deduce_first_uip_clause", ["kissat_analyze_literal", "kissat_on_the_fly_subsume"])
]

@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_large_on_the_fly_strengthen : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], [])]

@[expose] def sigs_kissat_binary_on_the_fly_strengthen : List SigEntry :=
  sigs_kissat_large_on_the_fly_strengthen

@[expose] def sigs_kissat_deduce_first_uip_clause : List SigEntry :=
  [("kissat_analyze_reason", [i64, i32, i32], [.bool]),
   ("kissat_reset_analyzed", [i64], []),
   ("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]),
   ("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce
