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

public section

@[expose] def shard01Fns : List Fn :=
  Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns

@[expose] def shard01Hints : Sym → BlockHints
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

private theorem s01_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Float64.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      ((Float64.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (Float64.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Float64.fns = true :=
  fnsRelocChecked_take_drop 7 s01_0_0 <|
  fnsRelocChecked_drop_split 7 7 s01_0_1 s01_0_2

private theorem s01_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Dimacs.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Dimacs.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s01_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Dimacs.fns = true :=
  fnsRelocChecked_take_drop 7 s01_1_0 s01_1_1

private theorem s01_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Limits.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      ((Limits.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Limits.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Limits.fns = true :=
  fnsRelocChecked_take_drop 7 s01_2_0 <|
  fnsRelocChecked_drop_split 7 7 s01_2_1 s01_2_2

private theorem s01_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Arena.fns = true := by
  t_kernel_rfl

private theorem s01_4_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Watch.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_4_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      ((Watch.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_4_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Watch.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Watch.fns = true :=
  fnsRelocChecked_take_drop 7 s01_4_0 <|
  fnsRelocChecked_drop_split 7 7 s01_4_1 s01_4_2

private theorem s01_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Heap.fns = true := by
  t_kernel_rfl

theorem shard01_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints shard01Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s01_0 s01_1)
          s01_2)
        s01_3)
      s01_4)
    s01_5

end

end LeanQbe.T.Examples.Kissat.DetReloc
