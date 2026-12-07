/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Check05Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 05 Slice 0 (`Kissat.DetReloc.Check05S0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public theorem s05_extend :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Extend.fns = true := by
  t_kernel_rfl

public theorem s05_lucky :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Lucky.fns = true := by
  t_kernel_rfl

public theorem s05_vivify_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 0 Vivify.fns) = true := by
  t_kernel_rfl

public theorem s05_vivify_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 1 Vivify.fns) = true := by
  t_kernel_rfl

public theorem s05_vivify_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 2 Vivify.fns) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
