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
# Kissat Relocation Check Shard 07 (`Congruence`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def shard07Fns : List Fn := (Congruence.fns.take 16)

@[expose] def shard07Hints (_ : Sym) : BlockHints := .empty

private theorem s07_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      ((Congruence.fns.take 16).take 7) = true := by
  t_kernel_rfl

private theorem s07_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (((Congruence.fns.take 16).drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s07_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      ((Congruence.fns.take 16).drop 14) = true := by
  t_kernel_rfl

private theorem s07_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (Congruence.fns.take 16) = true :=
  fnsRelocChecked_take_drop 7 s07_0_0 <|
  fnsRelocChecked_drop_split 7 7 s07_0_1 s07_0_2

theorem shard07_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints shard07Fns = true :=
  s07_0

end

end LeanQbe.T.Examples.Kissat.DetReloc
