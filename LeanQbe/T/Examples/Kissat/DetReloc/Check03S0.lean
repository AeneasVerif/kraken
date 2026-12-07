/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Check03Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 03 Slice 0 (`Kissat.DetReloc.Check03S0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public theorem s03_prop_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 0 PropSearch.fns) = true := by
  t_kernel_rfl

public theorem s03_prop_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 1 PropSearch.fns) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
