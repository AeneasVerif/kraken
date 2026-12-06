/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 08 (`Congruence`, second half)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard08Fns : List Fn := slicePart 2 1 Congruence.fns

def shard08Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl shard08Fns

end

private theorem s08_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 0 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 1 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 2 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 3 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 4 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 5 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_6 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 6 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_7 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 7 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_8 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 8 shard08Fns) = true := by
  t_kernel_rfl

private theorem s08_9 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 9 shard08Fns) = true := by
  t_kernel_rfl

public theorem shard08_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints shard08Fns = true :=
  fnsRelocChecked_of_sliceParts 10 (by decide) fun i hi => by
    match i, hi with
    | 0, _ => exact s08_0
    | 1, _ => exact s08_1
    | 2, _ => exact s08_2
    | 3, _ => exact s08_3
    | 4, _ => exact s08_4
    | 5, _ => exact s08_5
    | 6, _ => exact s08_6
    | 7, _ => exact s08_7
    | 8, _ => exact s08_8
    | 9, _ => exact s08_9

end LeanQbe.T.Examples.Kissat.DetReloc
