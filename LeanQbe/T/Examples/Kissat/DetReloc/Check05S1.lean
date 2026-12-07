/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Check05Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 05 Slice 1 (`Kissat.DetReloc.Check05S1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public theorem s05_vivify_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 3 Vivify.fns) = true := by
  t_kernel_rfl

public theorem s05_backbone :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Backbone.fns = true := by
  t_kernel_rfl

public theorem s05_transitive :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Transitive.fns = true := by
  t_kernel_rfl

public theorem s05_substitute :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Substitute.fns = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
