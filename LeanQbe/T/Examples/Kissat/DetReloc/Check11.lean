/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 11 (`Eliminate`, `Factor`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def shard11Fns : List Fn := Eliminate.fns ++ Factor.fns

@[expose] def shard11Hints (_ : Sym) : BlockHints := .empty

private theorem s11_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (Eliminate.fns.take 4) = true := by
  t_kernel_rfl

private theorem s11_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 4).take 4) = true := by
  t_kernel_rfl

private theorem s11_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 8).take 2) = true := by
  t_kernel_rfl

private theorem s11_0_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (Eliminate.fns.drop 10) = true := by
  t_kernel_rfl

private theorem s11_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints Eliminate.fns = true :=
  fnsRelocChecked_take_drop 4 s11_0_0 <|
  fnsRelocChecked_drop_split 4 4 s11_0_1 <|
  fnsRelocChecked_drop_split 8 2 s11_0_2 s11_0_3

private theorem s11_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Factor.fns.take 7) = true := by
  t_kernel_rfl

private theorem s11_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 7).take 3) = true := by
  t_kernel_rfl

private theorem s11_1_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 10).take 1) = true := by
  t_kernel_rfl

private theorem s11_1_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Factor.fns.drop 11) = true := by
  t_kernel_rfl

private theorem s11_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints Factor.fns = true :=
  fnsRelocChecked_take_drop 7 s11_1_0 <|
  fnsRelocChecked_drop_split 7 3 s11_1_1 <|
  fnsRelocChecked_drop_split 10 1 s11_1_2 s11_1_3

theorem shard11_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints shard11Fns = true :=
  fnsRelocChecked_append s11_0 s11_1

end

end LeanQbe.T.Examples.Kissat.DetReloc
