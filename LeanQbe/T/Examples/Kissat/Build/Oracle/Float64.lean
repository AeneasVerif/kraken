module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Float64

open LeanQbe.T

@[expose] def plan : InlPlan := [("f64s_add", ["f64u_add"]), ("f64u_log10_u64", ["u64_mul128"])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Float64
