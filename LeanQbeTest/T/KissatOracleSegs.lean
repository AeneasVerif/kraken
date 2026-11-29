/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Full

/-!
# Shared Kissat Oracle Subsystem List (`LeanQbeTest.T.KissatOracleSegs`)

Shared 41-subsystem descriptor table `(name, srcMod, fns)` consumed by
`scripts/KissatOracle.lean`, `scripts/KissatOracleX64.lean`, and `scripts/KissatOracleArm64.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.KissatOracleSegs

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

private def mkSeg (nm : String) (fns : List Fn) : String × String × List Fn :=
  (nm, s!"LeanQbe.T.Examples.Kissat.Src.{nm}", fns)

/-- All 41 `Kissat.Src` subsystem `(name, srcMod, fns)` tuples for Kissat build oracles. -/
def kissatSegSpecs : List (String × String × List Fn) :=
  [ mkSeg "Float64" Float64.fns, mkSeg "Dimacs" Dimacs.fns, mkSeg "Limits" Limits.fns
  , mkSeg "Arena" Arena.fns, mkSeg "Watch" Watch.fns, mkSeg "Heap" Heap.fns
  , mkSeg "Backtrack" Backtrack.fns, mkSeg "Clause" Clause.fns, mkSeg "Tiers" Tiers.fns
  , mkSeg "Bump" Bump.fns, mkSeg "Internal" Internal.fns, mkSeg "PropSearch" PropSearch.fns
  , mkSeg "Parse" Parse.fns, mkSeg "Collect" Collect.fns, mkSeg "Compact" Compact.fns
  , mkSeg "Reduce" Reduce.fns, mkSeg "Deduce" Deduce.fns, mkSeg "Minimize" Minimize.fns
  , mkSeg "Learn" Learn.fns, mkSeg "Analyze" Analyze.fns, mkSeg "Decide" Decide.fns
  , mkSeg "Restart" Restart.fns, mkSeg "Extend" Extend.fns, mkSeg "Lucky" Lucky.fns
  , mkSeg "Vivify" Vivify.fns, mkSeg "Backbone" Backbone.fns, mkSeg "Transitive" Transitive.fns
  , mkSeg "Substitute" Substitute.fns, mkSeg "Dense" Dense.fns, mkSeg "Congruence" Congruence.fns
  , mkSeg "Kitten" Kitten.fns, mkSeg "Sweep" Sweep.fns, mkSeg "Forward" Forward.fns
  , mkSeg "Gates" Gates.fns, mkSeg "Definition" Definition.fns, mkSeg "Eliminate" Eliminate.fns
  , mkSeg "Factor" Factor.fns, mkSeg "Reorder" Reorder.fns, mkSeg "Probe" Probe.fns
  , mkSeg "Walk" Walk.fns, mkSeg "Search" Search.fns ]

end LeanQbeTest.T.KissatOracleSegs
