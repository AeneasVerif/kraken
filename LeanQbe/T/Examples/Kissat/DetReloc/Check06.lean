/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Examples.Kissat.Src.Kitten
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 06 (`Dense`, `Kitten`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def shard06Fns : List Fn := Dense.fns ++ Kitten.fns

@[expose] def shard06Hints (_ : Sym) : BlockHints := .empty

private theorem s06_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Dense.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Dense.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s06_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints Dense.fns = true :=
  fnsRelocChecked_take_drop 7 s06_0_0 s06_0_1

private theorem s06_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Kitten.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints
      ((Kitten.fns.drop 7).take 4) = true := by
  t_kernel_rfl

private theorem s06_1_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints
      ((Kitten.fns.drop 11).take 3) = true := by
  t_kernel_rfl

private theorem s06_1_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Kitten.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s06_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints Kitten.fns = true :=
  fnsRelocChecked_take_drop 7 s06_1_0 <|
  fnsRelocChecked_drop_split 7 4 s06_1_1 <|
  fnsRelocChecked_drop_split 11 3 s06_1_2 s06_1_3

theorem shard06_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints shard06Fns = true :=
  fnsRelocChecked_append s06_0 s06_1

end

end LeanQbe.T.Examples.Kissat.DetReloc
