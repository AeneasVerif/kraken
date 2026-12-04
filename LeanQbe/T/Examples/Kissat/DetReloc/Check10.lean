/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Src.Definition
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 10 (`Forward`, `Gates`, `Definition`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard10Fns : List Fn := Forward.fns ++ Gates.fns ++ Definition.fns

def shard10Hints (_ : Sym) : BlockHints := .empty

end

private theorem s10_forward :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Forward.fns = true := by
  t_kernel_rfl

private theorem s10_gates_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Gates.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_gates_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Gates.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s10_def_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Definition.fns.take 4) = true := by
  t_kernel_rfl

private theorem s10_def_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 4).take 4) = true := by
  t_kernel_rfl

private theorem s10_def_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 8).take 4) = true := by
  t_kernel_rfl

private theorem s10_def_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 12).take 4) = true := by
  t_kernel_rfl

private theorem s10_def_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 16).take 4) = true := by
  t_kernel_rfl

private theorem s10_def_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Definition.fns.drop 20) = true := by
  t_kernel_rfl

public theorem shard10_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints shard10Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append s10_forward
      (fnsRelocChecked_take_drop 7 s10_gates_a s10_gates_b))
    (fnsRelocChecked_take_drop 4 s10_def_0 <|
      fnsRelocChecked_drop_split 4 4 s10_def_1 <|
      fnsRelocChecked_drop_split 8 4 s10_def_2 <|
      fnsRelocChecked_drop_split 12 4 s10_def_3 <|
      fnsRelocChecked_drop_split 16 4 s10_def_4 s10_def_5)

end LeanQbe.T.Examples.Kissat.DetReloc
