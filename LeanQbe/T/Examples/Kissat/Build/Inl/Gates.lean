module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Plans2
public import LeanQbe.T.Examples.Kissat.Build.Inl.Backbone.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Src.Gates
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Plans2
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Backbone.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports

/-!
# Plan-Inlined Subsystem `Gates`

Declarative subsystem inlining leaf (`inline_seg!`). Imports only `Src` + local `Oracle`
+ dependency `Exports` leaves.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Gates

open LeanQbe.T
open scoped LeanQbe.T

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Gates.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Gates.plan)
  (deps :=
    LeanQbe.T.Examples.Kissat.Build.Inl.Backbone.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports.fns)
  (exports := LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports.fns)

end LeanQbe.T.Examples.Kissat.Build.Inl.Gates
