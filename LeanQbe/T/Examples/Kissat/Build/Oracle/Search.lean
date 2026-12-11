module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Search

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_preprocess", ["kissat_sparse_collect"]),
  ("kissat_simplify", ["kissat_has_elim_candidates"]),
  ("kissat_search", ["kissat_reorder", "kissat_has_elim_candidates", "kissat_classify",
      "kissat_restarting"]),
  ("kissat_solve_bytes_seeded", ["kissat_parse_dimacs_body", "kissat_extend"])
]

@[expose] def sigs_kissat_preprocess : List SigEntry :=
  [("kissat_lucky", [i64], [i64]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64]),
   ("kissat_probe", [i64, .bool], [i64])]

@[expose] def sigs_kissat_simplify : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_probe", [i64, .bool], [i64]),
   ("kissat_eliminate", [i64, .bool], [i64])]

@[expose] def sigs_kissat_search : List SigEntry :=
  [("kissat_flush_trail", [i64], [i64]),
   ("kissat_lucky", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_restart", [i64], []),
   ("kissat_reorder_impl", [i64], [i64]),
   ("kissat_rephase", [i64], []),
   ("kissat_simplify", [i64, .bool, .bool], [i64]),
   ("kissat_decide", [i64], [i64]),
   ("kissat_switch_search_mode", [i64], []),
   ("kissat_analyze", [i64], [i64])]

@[expose] def sigs_kissat_solve_bytes_seeded : List SigEntry :=
  [("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]),
   ("kissat_parse_dimacs_body_impl", [i64, i64], [i64]),
   ("kissat_preprocess", [i64], [i64]),
   ("kissat_search", [i64], [i64]),
   ("kissat_extend_stack", [i64], []),
   ("kissat_unpermute_model", [i64], []),
   ("kissat_check_model", [i64, i64, i64, i64, i64], [i64])]

@[expose] def sigs_kissat_solve_bytes : List SigEntry :=
  [("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_lucky", [i64], [i64]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64]),
   ("kissat_probe", [i64, .bool], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_eliminate", [i64, .bool], [i64]),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_restart", [i64], []),
   ("kissat_reorder_impl", [i64], [i64]),
   ("kissat_rephase", [i64], []),
   ("kissat_decide", [i64], [i64]),
   ("kissat_switch_search_mode", [i64], []),
   ("kissat_analyze", [i64], [i64]),
   ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]),
   ("kissat_parse_dimacs_body_impl", [i64, i64], [i64]),
   ("kissat_extend_stack", [i64], []),
   ("kissat_unpermute_model", [i64], []),
   ("kissat_check_model", [i64, i64, i64, i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Search
