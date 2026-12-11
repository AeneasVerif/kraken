module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Probe

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_probe_delta_ticks", ["kissat_get_watermark"]),
  ("kissat_probe", ["kissat_enter_dense_mode", "kissat_enter_dense_mode_cong",
      "kissat_enter_dense_mode_extended", "kissat_ext_get64", "kissat_get_watermark",
      "kissat_delaying", "kissat_reduce_delay", "kissat_bump_delay"])
]

@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_probe : List SigEntry :=
  [("kissat_flush_trail", [i64], [i64]),
   ("kissat_probe_delta_ticks", [i64, .bool], [i64]),
   ("kissat_tiers_init", [i64], []),
   ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_congruence", [i64, i64], [i64]),
   ("kissat_resume_sparse_nosort", [i64], [i64]),
   ("kissat_substitute", [i64], [i64]),
   ("kissat_binary_clauses_backbone", [i64, i64], [i64]),
   ("kissat_vivify", [i64], [i64]),
   ("kissat_sweep", [i64, i64, i64], [i64]),
   ("kissat_transitive_reduction", [i64, i64], [i64]),
   ("kissat_factor", [i64, i64], [i64]),
   ("kissat_classify", [i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_to_u64", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_congruence", [i64, i64], [i64]),
   ("kissat_resume_sparse_nosort", [i64], [i64]),
   ("kissat_substitute", [i64], [i64]),
   ("kissat_binary_clauses_backbone", [i64, i64], [i64]),
   ("kissat_vivify", [i64], [i64]),
   ("kissat_sweep", [i64, i64, i64], [i64]),
   ("kissat_transitive_reduction", [i64, i64], [i64]),
   ("kissat_factor", [i64, i64], [i64]),
   ("kissat_classify", [i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_to_u64", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Probe
