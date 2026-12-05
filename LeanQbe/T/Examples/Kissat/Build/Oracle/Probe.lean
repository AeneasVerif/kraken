module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Probe

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_probe_delta_ticks", ["kissat_get_watermark"]),
  ("kissat_probe", ["kissat_enter_dense_mode", "kissat_enter_dense_mode_cong",
      "kissat_enter_dense_mode_extended", "kissat_ext_get64", "kissat_set_watermark",
      "kissat_get_watermark", "kissat_delaying", "kissat_reduce_delay", "kissat_bump_delay",
      "kissat_flush_trail"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Probe
