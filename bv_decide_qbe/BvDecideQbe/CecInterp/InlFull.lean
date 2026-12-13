/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Cec.Src.Module
public import LeanQbe.T.Examples.Native.CecProc

/-!
# Plan-Inlined `cecUnit` Function Partition (`BvDecideQbe.CecInterp.InlFull`)

Reuses `LeanQbe.T.Examples.Kissat.Build.Inl.Full.inlFns_eq` across all `41` upstream
`Kissat.Build.Inl.*` segments and partitions all `520` functions of `cecUnit.mod` into `13`
balanced slices (`<= 51` functions per slice) for sharded `ByteChunk` materialization.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.CecInterp.InlFull

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Native.CecProc

@[expose] noncomputable def slice00 : List Fn :=
  Inl.Float64.inl.seg.fns ++ Inl.Dimacs.inl.seg.fns
    ++ Inl.Limits.inl.seg.fns ++ Inl.Arena.inl.seg.fns

@[expose] noncomputable def slice01 : List Fn :=
  Inl.Watch.inl.seg.fns ++ Inl.Heap.inl.seg.fns ++ Inl.Backtrack.inl.seg.fns
    ++ Inl.Clause.inl.seg.fns ++ Inl.Tiers.inl.seg.fns

@[expose] noncomputable def slice02 : List Fn :=
  Inl.Bump.inl.seg.fns ++ Inl.Internal.inl.seg.fns
    ++ Inl.PropSearch.inl.seg.fns ++ Inl.Parse.inl.seg.fns

@[expose] noncomputable def slice03 : List Fn :=
  Inl.Collect.inl.seg.fns ++ Inl.Compact.inl.seg.fns
    ++ Inl.Reduce.inl.seg.fns ++ Inl.Deduce.inl.seg.fns

@[expose] noncomputable def slice04 : List Fn :=
  Inl.Minimize.inl.seg.fns ++ Inl.Learn.inl.seg.fns ++ Inl.Analyze.inl.seg.fns
    ++ Inl.Decide.inl.seg.fns ++ Inl.Restart.inl.seg.fns
    ++ Inl.Extend.inl.seg.fns ++ Inl.Lucky.inl.seg.fns

@[expose] noncomputable def slice05 : List Fn :=
  Inl.Vivify.inl.seg.fns ++ Inl.Backbone.inl.seg.fns
    ++ Inl.Transitive.inl.seg.fns ++ Inl.Substitute.inl.seg.fns

@[expose] noncomputable def slice06 : List Fn :=
  Inl.Dense.inl.seg.fns ++ Inl.Congruence.inl.seg.fns

@[expose] noncomputable def slice07 : List Fn :=
  Inl.Kitten.inl.seg.fns ++ Inl.Sweep.inl.seg.fns

@[expose] noncomputable def slice08 : List Fn :=
  Inl.Forward.inl.seg.fns ++ Inl.Gates.inl.seg.fns
    ++ Inl.Definition.inl.seg.fns ++ Inl.Eliminate.inl.seg.fns

@[expose] noncomputable def slice09 : List Fn :=
  Inl.Factor.inl.seg.fns ++ Inl.Reorder.inl.seg.fns ++ Inl.Probe.inl.seg.fns
    ++ Inl.Walk.inl.seg.fns ++ Inl.Search.inl.seg.fns

@[expose] def slice10 : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.take 32

@[expose] def slice11 : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.drop 32

@[expose] def slice12 : List Fn :=
  LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns

@[expose] noncomputable def allSlicesList : List (List Fn) :=
  [ slice00, slice01, slice02, slice03, slice04, slice05, slice06
  , slice07, slice08, slice09, slice10, slice11, slice12 ]

private theorem kissatSlices_flatten :
    [ slice00, slice01, slice02, slice03, slice04, slice05, slice06
    , slice07, slice08, slice09 ].flatten = Inl.Full.inlFns := by
  dsimp only [slice00, slice01, slice02, slice03, slice04, slice05, slice06,
    slice07, slice08, slice09, Inl.Full.inlFns, Inl.Full.allSegs, InlSeg.allFns]
  simp only [List.flatten_cons, List.flatten_nil, List.append_assoc, List.append_nil]

theorem slices_flatten : allSlicesList.flatten = cecUnit.mod.fns := by
  have hK : [ slice00, slice01, slice02, slice03, slice04, slice05, slice06
            , slice07, slice08, slice09 ].flatten =
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns :=
    kissatSlices_flatten.trans Inl.Full.inlFns_eq.symm
  have hB : slice10 ++ slice11 = LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns :=
    List.take_append_drop 32 LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns
  change (slice00 ++ (slice01 ++ (slice02 ++ (slice03 ++ (slice04 ++
      (slice05 ++ (slice06 ++ (slice07 ++ (slice08 ++ (slice09 ++
        (slice10 ++ (slice11 ++ (slice12 ++ []))))))))))))) =
    ((LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns ++
      LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns) ++
      LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns
  have hK' : slice00 ++ (slice01 ++ (slice02 ++ (slice03 ++ (slice04 ++
      (slice05 ++ (slice06 ++ (slice07 ++ (slice08 ++ (slice09 ++ []))))))))) =
      (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan fullPlan).fns := hK
  rw [List.append_nil] at hK'
  rw [List.append_nil, ← List.append_assoc slice10 slice11 slice12, hB]
  simp only [← hK', List.append_assoc, slice12]

end BvDecideQbe.CecInterp.InlFull
