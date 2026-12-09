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

public section

@[expose] def shard10Fns : List Fn := Forward.fns ++ Gates.fns ++ Definition.fns

@[expose] def shard10Hints (_ : Sym) : BlockHints := .empty

private theorem s10_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Forward.fns.take 6) = true := by
  t_kernel_rfl

private theorem s10_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Forward.fns.drop 6) = true := by
  t_kernel_rfl

private theorem s10_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Forward.fns = true :=
  fnsRelocChecked_take_drop 6 s10_0_0 s10_0_1

private theorem s10_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Gates.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Gates.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s10_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Gates.fns = true :=
  fnsRelocChecked_take_drop 7 s10_1_0 s10_1_1

private theorem s10_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (Definition.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 7).take 4) = true := by
  t_kernel_rfl

private theorem s10_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 11).take 3) = true := by
  t_kernel_rfl

private theorem s10_2_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (Definition.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s10_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Definition.fns = true :=
  fnsRelocChecked_take_drop 7 s10_2_0 <|
  fnsRelocChecked_drop_split 7 4 s10_2_1 <|
  fnsRelocChecked_drop_split 11 3 s10_2_2 s10_2_3

theorem shard10_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints shard10Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append s10_0 s10_1)
    s10_2

end

end LeanQbe.T.Examples.Kissat.DetReloc
