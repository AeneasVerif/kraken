module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Plans1
public import LeanQbe.T.Examples.Kissat.Build.Inl.Watch.Exports
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Src.Learn
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Plans1
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Watch.Exports

/-!
# Plan-Inlined Subsystem `Learn`

Declarative subsystem inlining leaf (`inline_seg!`). Imports only `Src` + local `Oracle`
+ dependency `Exports` leaves.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Learn

open LeanQbe.T
open scoped LeanQbe.T

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Learn.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Learn.plan)
  (deps := LeanQbe.T.Examples.Kissat.Build.Inl.Watch.Exports.fns)

end LeanQbe.T.Examples.Kissat.Build.Inl.Learn
