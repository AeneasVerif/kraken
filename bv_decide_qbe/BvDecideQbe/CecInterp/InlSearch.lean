/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
public import LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Reorder.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Parse.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports
public import BvDecideQbe.CecInterp.InlInternal
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Src.Search
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Reorder.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Parse.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports
meta import BvDecideQbe.CecInterp.InlInternal

/-! # Live Plan-Inlined Subsystem `Search` for `BvDecideQbe.CecInterp` -/

set_option autoImplicit false

public section

namespace BvDecideQbe.CecInterp.InlSearch

open LeanQbe.T
open scoped LeanQbe.T

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Search.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Search.plan)
  (deps :=
    LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Reorder.Exports.fns
    ++ BvDecideQbe.CecInterp.InlInternal.exportsFns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Parse.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports.fns)

end BvDecideQbe.CecInterp.InlSearch
