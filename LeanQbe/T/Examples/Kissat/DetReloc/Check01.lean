/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 01 (`Float64`, `Dimacs`, `Limits`, `Arena`, `Watch`, `Heap`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard01Fns : List Fn :=
  Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns

def shard01Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl Dimacs.fns

end

private theorem s01_float64_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (slicePart 2 0 Float64.fns) = true := by
  t_kernel_rfl

private theorem s01_float64_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (slicePart 2 1 Float64.fns) = true := by
  t_kernel_rfl

private theorem s01_dimacs :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Dimacs.fns = true := by
  t_kernel_rfl

private theorem s01_limits_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (slicePart 2 0 Limits.fns) = true := by
  t_kernel_rfl

private theorem s01_limits_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (slicePart 2 1 Limits.fns) = true := by
  t_kernel_rfl

private theorem s01_arena :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Arena.fns = true := by
  t_kernel_rfl

private theorem s01_watch_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (slicePart 2 0 Watch.fns) = true := by
  t_kernel_rfl

private theorem s01_watch_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (slicePart 2 1 Watch.fns) = true := by
  t_kernel_rfl

private theorem s01_heap :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Heap.fns = true := by
  t_kernel_rfl

public theorem shard01_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints shard01Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append
            (fnsRelocChecked_parts2 s01_float64_0 s01_float64_1) s01_dimacs)
          (fnsRelocChecked_parts2 s01_limits_0 s01_limits_1))
        s01_arena)
      (fnsRelocChecked_parts2 s01_watch_0 s01_watch_1))
    s01_heap

end LeanQbe.T.Examples.Kissat.DetReloc
