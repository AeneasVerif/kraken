module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Extend

open LeanQbe.T

@[expose] def plan : InlPlan := []

@[expose] def sigs_kissat_extend : List SigEntry :=
  [("kissat_extend_stack", [i64], []),
   ("kissat_unpermute_model", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Extend
