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

@[expose] public section

def shard11Fns : List Fn := Eliminate.fns ++ Factor.fns

def shard11Hints (_ : Sym) : BlockHints := .empty

end

private theorem s11_elim_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Eliminate.fns.take 3) = true := by
  t_kernel_rfl

private theorem s11_elim_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 3).take 3) = true := by
  t_kernel_rfl

private theorem s11_elim_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 6).take 3) = true := by
  t_kernel_rfl

private theorem s11_elim_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 9).take 3) = true := by
  t_kernel_rfl

private theorem s11_elim_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Eliminate.fns.drop 12) = true := by
  t_kernel_rfl

private theorem s11_fact_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Factor.fns.take 3) = true := by
  t_kernel_rfl

private theorem s11_fact_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 3).take 3) = true := by
  t_kernel_rfl

private theorem s11_fact_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 6).take 3) = true := by
  t_kernel_rfl

private theorem s11_fact_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 9).take 3) = true := by
  t_kernel_rfl

private theorem s11_fact_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Factor.fns.drop 12) = true := by
  t_kernel_rfl

public theorem shard11_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints shard11Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_take_drop 3 s11_elim_0 <|
      fnsRelocChecked_drop_split 3 3 s11_elim_1 <|
      fnsRelocChecked_drop_split 6 3 s11_elim_2 <|
      fnsRelocChecked_drop_split 9 3 s11_elim_3 s11_elim_4)
    (fnsRelocChecked_take_drop 3 s11_fact_0 <|
      fnsRelocChecked_drop_split 3 3 s11_fact_1 <|
      fnsRelocChecked_drop_split 6 3 s11_fact_2 <|
      fnsRelocChecked_drop_split 9 3 s11_fact_3 s11_fact_4)

end LeanQbe.T.Examples.Kissat.DetReloc
