module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Internal

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_calc_max_vars", ["kissat_fixed_bytes"]),
  ("kissat_init_state_impl", ["kissat_calc_extend_cap", "kissat_calc_scratch_cap",
      "kissat_fixed_bytes"]),
  ("kissat_init_workspace", ["kissat_init_state"]),
  ("kissat_classify", ["kissat_get_watermark4", "kissat_set_watermark4"])
]

@[expose] def sigs_kissat_init_arenas : List SigEntry := [("kissat_init_ptrs", [i64, i64, i64], [])]

@[expose] def sigs_kissat_init_state_impl : List SigEntry :=
  [("kissat_parse_header", [i64, i64, i64], [.bool]),
   ("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]),
   ("kissat_init_arenas", [i64, i64, i64, i64], []),
   ("kissat_init_header", [i64, i64, i64, i64], []),
   ("kissat_zero_tables_part1", [i64], []),
   ("kissat_zero_tables_part2", [i64], [])]

@[expose] def sigs_kissat_init_state : List SigEntry :=
  [("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_init_workspace : List SigEntry :=
  [("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]),
   ("kissat_tiers_init", [i64], [])]

@[expose] def sigs_kissat_init_fresh_variable : List SigEntry :=
  [("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_parse_header", [i64, i64, i64], [.bool]),
   ("kissat_tiers_init", [i64], []),
   ("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
