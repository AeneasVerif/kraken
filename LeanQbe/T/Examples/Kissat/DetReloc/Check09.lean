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

public section

@[expose] def shard09Fns : List Fn := Sweep.fns

@[expose] def shard09Hints : Sym → BlockHints
  | "kissat_sweep_substitute_literal" =>
      ((((((((Trie.empty
        |>.insert 2 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 8 [kDataPtr, kScal, .scal (.range 0 4294967295 1), kScal, kScal])
        |>.insert 9 [kDataPtr, kScal, .scal (.range 0 4294967295 1), kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 15 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 16 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 17 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 18 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
  | _ => .empty

private theorem s09_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints (Sweep.fns.take 7) = true := by
  t_kernel_rfl

private theorem s09_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      ((Sweep.fns.drop 7).take 3) = true := by
  t_kernel_rfl

private theorem s09_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      ((Sweep.fns.drop 10).take 6) = true := by
  t_kernel_rfl

private theorem s09_0_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints (Sweep.fns.drop 16) = true := by
  t_kernel_rfl

private theorem s09_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints Sweep.fns = true :=
  fnsRelocChecked_take_drop 7 s09_0_0 <|
  fnsRelocChecked_drop_split 7 3 s09_0_1 <|
  fnsRelocChecked_drop_split 10 6 s09_0_2 s09_0_3

theorem shard09_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints shard09Fns = true :=
  s09_0

end

end LeanQbe.T.Examples.Kissat.DetReloc
