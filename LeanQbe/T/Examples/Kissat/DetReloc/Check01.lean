/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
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

def shard01Hints : Sym → BlockHints
  | "kissat_skip_ws_comments" =>
      (((((Trie.empty
        |>.insert 0 [kInCur])
        |>.insert 1 [kInCur])
        |>.insert 2 [.ptr 0 (.bnd 1 0)])
        |>.insert 3 [.ptr 0 (.bnd 1 0)])
        |>.insert 4 [.ptr 0 (.bnd 1 0)])
  | "kissat_skip_ws1" =>
      ((Trie.empty
        |>.insert 0 [kInPtr])
        |>.insert 1 [.ptr 0 (.bnd 1 0)])
  | "kissat_read_nat" =>
      ((Trie.empty
        |>.insert 0 [kInPtr, kScal])
        |>.insert 1 [.ptr 0 (.bnd 1 0), kScal])
  | _ => .empty

end

private theorem s01_float64_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Float64.fns.take 8) = true := by
  t_kernel_rfl

private theorem s01_float64_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Float64.fns.drop 8) = true := by
  t_kernel_rfl

private theorem s01_dimacs :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Dimacs.fns = true := by
  t_kernel_rfl

private theorem s01_limits_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Limits.fns.take 8) = true := by
  t_kernel_rfl

private theorem s01_limits_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Limits.fns.drop 8) = true := by
  t_kernel_rfl

private theorem s01_arena :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Arena.fns = true := by
  t_kernel_rfl

private theorem s01_watch_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Watch.fns.take 9) = true := by
  t_kernel_rfl

private theorem s01_watch_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Watch.fns.drop 9) = true := by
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
            (fnsRelocChecked_take_drop 8 s01_float64_a s01_float64_b) s01_dimacs)
          (fnsRelocChecked_take_drop 8 s01_limits_a s01_limits_b))
        s01_arena)
      (fnsRelocChecked_take_drop 9 s01_watch_a s01_watch_b))
    s01_heap

end LeanQbe.T.Examples.Kissat.DetReloc
