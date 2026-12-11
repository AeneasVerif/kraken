module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Limits

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_scale_delta_probe", ["f64u_to_u64", "f64u_add"]),
  ("kissat_update_smooth", ["f64u_add"]),
  ("kissat_scale_delta", ["f64u_to_u64", "f64u_add"]),
  ("kissat_elim_delta_ticks", ["kissat_max_u64"]),
  ("kissat_mark_added_literal", ["kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_mode_state_init", ["kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_swap_averages", ["kissat_ext_set64", "kissat_ext_get64"])
]

@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) := ext_kissat_scale_delta_probe

@[expose] def ext_kissat_swap_averages : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0)]

@[expose] def ext : List (SigEntry × Nat) := ext_kissat_scale_delta_probe

end LeanQbe.T.Examples.Kissat.Build.Oracle.Limits
