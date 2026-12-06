/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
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

def shard09Hints : Sym → BlockHints
  | "kissat_sweep_substitute_literal" =>
      ((((((((Trie.empty
        |>.insert 2 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 8 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 9 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, kScal])
        |>.insert 15 [kDataPtr, kScal, kScal])
        |>.insert 16 [kDataPtr, kScal, kScal])
        |>.insert 17 [kDataPtr, kScal, kScal])
        |>.insert 18 [kDataPtr, kScal, kScal])
  | _ => .empty

end

private theorem s09_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints (Sweep.fns.take 5) = true := by
  t_kernel_rfl

private theorem s09_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      ((Sweep.fns.drop 5).take 5) = true := by
  t_kernel_rfl

private theorem s09_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      ((Sweep.fns.drop 10).take 5) = true := by
  t_kernel_rfl

private theorem s09_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints (Sweep.fns.drop 15) = true := by
  t_kernel_rfl

public theorem shard09_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints shard09Fns = true :=
  fnsRelocChecked_take_drop 5 s09_0 <|
  fnsRelocChecked_drop_split 5 5 s09_1 <|
  fnsRelocChecked_drop_split 10 5 s09_2 s09_3

end LeanQbe.T.Examples.Kissat.DetReloc
