/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Check08Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 08 Slice 0 (`Kissat.DetReloc.Check08S0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

public theorem s08_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 0 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 1 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 2 shard08Fns) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
