/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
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

private theorem s10_gates_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 2 0 Gates.fns) = true := by
  t_kernel_rfl

private theorem s10_gates_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 2 1 Gates.fns) = true := by
  t_kernel_rfl

private theorem s10_def_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 0 Definition.fns) = true := by
  t_kernel_rfl

private theorem s10_def_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 1 Definition.fns) = true := by
  t_kernel_rfl

private theorem s10_def_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 2 Definition.fns) = true := by
  t_kernel_rfl

private theorem s10_def_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 3 Definition.fns) = true := by
  t_kernel_rfl

private theorem s10_def_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 4 Definition.fns) = true := by
  t_kernel_rfl

private theorem s10_def_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 5 Definition.fns) = true := by
  t_kernel_rfl

public theorem shard10_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints shard10Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append s10_forward
      (fnsRelocChecked_parts2 s10_gates_0 s10_gates_1))
    (fnsRelocChecked_parts6 s10_def_0 s10_def_1 s10_def_2 s10_def_3 s10_def_4 s10_def_5)

end LeanQbe.T.Examples.Kissat.DetReloc
