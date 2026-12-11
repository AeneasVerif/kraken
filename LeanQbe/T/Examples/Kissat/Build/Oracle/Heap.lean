module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Heap

open LeanQbe.T

@[expose] def plan : InlPlan := [("kissat_push_heap", ["kissat_bubble_up"])]

@[expose] def sigs_kissat_pop_heap : List SigEntry := [("kissat_bubble_down", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Heap
