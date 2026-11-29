module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Probe

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_probe_delta_ticks", ["kissat_get_watermark"]),
  ("kissat_probe", ["kissat_enter_dense_mode", "kissat_set_watermark", "kissat_get_watermark",
      "kissat_delaying", "kissat_reduce_delay", "kissat_bump_delay"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Probe
