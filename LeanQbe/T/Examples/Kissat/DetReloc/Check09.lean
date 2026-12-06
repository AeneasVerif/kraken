/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Sweep
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 09 (`Sweep`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard09Fns : List Fn := Sweep.fns

def shard09Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl Sweep.fns

end

private theorem s09_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      (slicePart 4 0 Sweep.fns) = true := by
  t_kernel_rfl

private theorem s09_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      (slicePart 4 1 Sweep.fns) = true := by
  t_kernel_rfl

private theorem s09_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      (slicePart 4 2 Sweep.fns) = true := by
  t_kernel_rfl

private theorem s09_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      (slicePart 4 3 Sweep.fns) = true := by
  t_kernel_rfl

public theorem shard09_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints shard09Fns = true :=
  fnsRelocChecked_parts4 s09_0 s09_1 s09_2 s09_3

end LeanQbe.T.Examples.Kissat.DetReloc
