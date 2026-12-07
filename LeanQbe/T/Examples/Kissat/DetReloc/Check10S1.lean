/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Check10Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 10 Slice 1 (`Kissat.DetReloc.Check10S1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public theorem s10_def_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 1 Definition.fns) = true := by
  t_kernel_rfl

public theorem s10_def_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 2 Definition.fns) = true := by
  t_kernel_rfl

public theorem s10_def_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 3 Definition.fns) = true := by
  t_kernel_rfl

public theorem s10_def_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 4 Definition.fns) = true := by
  t_kernel_rfl

public theorem s10_def_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (slicePart 6 5 Definition.fns) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
