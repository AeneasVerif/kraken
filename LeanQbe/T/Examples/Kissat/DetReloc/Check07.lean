/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 07 (`Congruence` fns `0..15`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard07Fns : List Fn := Congruence.fns.take 16

def shard07Hints (_ : Sym) : BlockHints := .empty

end

private theorem s07_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints (shard07Fns.take 6) = true := by
  t_kernel_rfl

private theorem s07_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      ((shard07Fns.drop 6).take 5) = true := by
  t_kernel_rfl

private theorem s07_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints (shard07Fns.drop 11) = true := by
  t_kernel_rfl

public theorem shard07_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints shard07Fns = true :=
  fnsRelocChecked_take_drop 6 s07_0 <|
  fnsRelocChecked_drop_split 6 5 s07_1 s07_2

end LeanQbe.T.Examples.Kissat.DetReloc
