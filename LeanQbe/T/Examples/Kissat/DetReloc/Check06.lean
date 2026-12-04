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

@[expose] public section

def shard06Fns : List Fn := Dense.fns ++ Kitten.fns

def shard06Hints (_ : Sym) : BlockHints := .empty

end

private theorem s06_dense_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Dense.fns.take 5) = true := by
  t_kernel_rfl

private theorem s06_dense_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Dense.fns.drop 5) = true := by
  t_kernel_rfl

private theorem s06_kitten_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Kitten.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_kitten_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Kitten.fns.drop 7) = true := by
  t_kernel_rfl

public theorem shard06_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints shard06Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_take_drop 5 s06_dense_a s06_dense_b)
    (fnsRelocChecked_take_drop 7 s06_kitten_a s06_kitten_b)

end LeanQbe.T.Examples.Kissat.DetReloc
