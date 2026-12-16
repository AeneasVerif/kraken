/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Plans1
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Plans2

/-!
# Whole-Module Pure-Data Kissat Inline Plan (`41` Subsystems)

Concatenates all `41` `Kissat.Build.Oracle.<Sub>.plan` lists with zero `Kissat.Build.Inl.*`
certificate dependencies, decoupled from `Build/Inl/Full.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan

open LeanQbe.T

/-- Concatenated whole-module inline plan across all `41` Kissat subsystems (`0` certs). -/
@[expose] def fullPlan : InlPlan :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Float64.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Dimacs.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Limits.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Arena.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Watch.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Heap.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Backtrack.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Clause.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Bump.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Internal.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Parse.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Collect.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Compact.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Learn.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Analyze.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Decide.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Restart.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Extend.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Vivify.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Dense.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Forward.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Gates.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Definition.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Factor.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Probe.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Walk.plan
  ++ LeanQbe.T.Examples.Kissat.Build.Oracle.Search.plan

end LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
