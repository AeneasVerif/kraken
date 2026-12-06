/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 07 (`Congruence`, first half)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard07Fns : List Fn := slicePart 2 0 Congruence.fns

def shard07Hints (_ : Sym) : BlockHints := .empty

end

private theorem s07_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (slicePart 4 0 shard07Fns) = true := by
  t_kernel_rfl

private theorem s07_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (slicePart 4 1 shard07Fns) = true := by
  t_kernel_rfl

private theorem s07_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (slicePart 4 2 shard07Fns) = true := by
  t_kernel_rfl

private theorem s07_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (slicePart 4 3 shard07Fns) = true := by
  t_kernel_rfl

public theorem shard07_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints shard07Fns = true :=
  fnsRelocChecked_parts4 s07_0 s07_1 s07_2 s07_3

end LeanQbe.T.Examples.Kissat.DetReloc
