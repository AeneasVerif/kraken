module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_add_ticks", ["kissat_tiers_ensure_init"]),
  ("kissat_sync_tier_limits", ["kissat_tiers_ensure_init"]),
  ("kissat_compute_tier_limits_mode", ["kissat_tiers_ensure_init", "f64u_to_u64",
      "kissat_sync_tier_limits"]),
  ("kissat_update_tier_limits", ["kissat_compute_and_set_tier_limits",
      "kissat_tiers_ensure_init"]),
  ("kissat_record_glue_used", ["kissat_tiers_ensure_init"]),
  ("kissat_get_tier1_limit", ["kissat_tiers_ensure_init"]),
  ("kissat_get_tier2_limit", ["kissat_tiers_ensure_init"]),
  ("kissat_delaying", ["kissat_tiers_ensure_init"]),
  ("kissat_bump_delay", ["kissat_tiers_ensure_init"]),
  ("kissat_reduce_delay", ["kissat_tiers_ensure_init"]),
  ("kissat_get_watermark", ["kissat_tiers_ensure_init"]),
  ("kissat_set_watermark", ["kissat_tiers_ensure_init"]),
  ("kissat_decision_rate_init", ["kissat_tiers_ensure_init"]),
  ("kissat_decision_rate_update", ["kissat_decision_rate_init", "f64u_add"]),
  ("kissat_decision_rate_allow", ["kissat_tiers_ensure_init"])
]

@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_delaying : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_kissat_decision_rate_allow : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers
