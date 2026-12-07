/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Check10Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 10 Slice 0 (`Kissat.DetReloc.Check10S0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public theorem s10_forward :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Forward.fns = true := by
  t_kernel_rfl

public theorem s10_gates_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 2 0 Gates.fns) = true := by
  t_kernel_rfl

public theorem s10_gates_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 2 1 Gates.fns) = true := by
  t_kernel_rfl

public theorem s10_def_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 0 Definition.fns) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
