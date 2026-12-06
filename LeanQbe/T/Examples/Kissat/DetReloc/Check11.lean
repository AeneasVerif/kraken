/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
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
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 0 Eliminate.fns) = true := by
  t_kernel_rfl

private theorem s11_elim_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 1 Eliminate.fns) = true := by
  t_kernel_rfl

private theorem s11_elim_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 2 Eliminate.fns) = true := by
  t_kernel_rfl

private theorem s11_elim_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 3 Eliminate.fns) = true := by
  t_kernel_rfl

private theorem s11_elim_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 4 Eliminate.fns) = true := by
  t_kernel_rfl

private theorem s11_fact_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 0 Factor.fns) = true := by
  t_kernel_rfl

private theorem s11_fact_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 1 Factor.fns) = true := by
  t_kernel_rfl

private theorem s11_fact_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 2 Factor.fns) = true := by
  t_kernel_rfl

private theorem s11_fact_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 3 Factor.fns) = true := by
  t_kernel_rfl

private theorem s11_fact_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (slicePart 5 4 Factor.fns) = true := by
  t_kernel_rfl

public theorem shard11_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints shard11Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_parts5 s11_elim_0 s11_elim_1 s11_elim_2 s11_elim_3 s11_elim_4)
    (fnsRelocChecked_parts5 s11_fact_0 s11_fact_1 s11_fact_2 s11_fact_3 s11_fact_4)

end LeanQbe.T.Examples.Kissat.DetReloc
