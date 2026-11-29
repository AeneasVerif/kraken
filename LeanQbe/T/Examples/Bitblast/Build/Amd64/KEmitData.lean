/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64.KEntry

/-!
# Computable Emission Data for `Kissat + Bitblast` on SysV x64 (`KEmitData`)

Pure computable function list `fns` (`482` fns) and oracle hint list `hints` (`482` entries) with
zero arch cert imports (`0` `Kissat.Build.Amd64.*` or `Bitblast.Build.Amd64.{Core,KEntry}` deps),
used directly by `bv_decide_qbe/c/emit_asm_x64.lean` and linked to `KLinked.kbCert` via
`KLinked.kb_emit_eq`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64
open LeanQbe.T.Examples.Bitblast.Build.Oracle.Amd64

/-- Combined Kissat + Bitblast function list matching `KLinked.kbCert` order (`482` fns). -/
@[expose] def fns : List Fn :=
  (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns ++
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns ++
  [LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn]

/-- Combined Kissat hint list (`418` entries) in exact `Kissat.Build.Amd64.Full.fullCert` order. -/
@[expose] def kissatHints : List x64Isa.Hints :=
  Float64.hints ++ Dimacs.hints ++ Limits.hints ++ Arena.hints ++
  Watch.hints ++ Heap.hints ++ Backtrack.hints ++ Clause.hints ++
  Tiers.hints ++ Bump.hints ++ Internal.hints ++ PropSearch.hints ++
  Parse.hints ++ Collect.hints ++ Compact.hints ++ Reduce.hints ++
  Deduce.hints ++ Minimize.hints ++ Learn.hints ++ Analyze.hints ++
  Decide.hints ++ Restart.hints ++ Extend.hints ++ Lucky.hints ++
  Vivify.hints ++ Backbone.hints ++ Transitive.hints ++ Substitute.hints ++
  Dense.hints ++ Congruence.hints ++ Kitten.hints ++ Sweep.hints ++
  Forward.hints ++ Gates.hints ++ Definition.hints ++ Eliminate.hints ++
  Factor.hints ++ Reorder.hints ++ Probe.hints ++ Walk.hints ++ Search.hints

/-- Combined Bitblast + Kissat hint list matching `KLinked.kbCert.chunks` (`482` entries). -/
@[expose] def hints : List x64Isa.Hints :=
  kissatHints ++ Core.hints ++ KEntry.hints

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
