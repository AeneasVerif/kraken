/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Float64
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Limits
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arena
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Watch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Heap
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Clause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Bump
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
public import LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Parse
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Collect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Compact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Learn
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Restart
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Dense
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Forward
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Gates
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Definition
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Factor
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Probe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Walk
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Search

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
