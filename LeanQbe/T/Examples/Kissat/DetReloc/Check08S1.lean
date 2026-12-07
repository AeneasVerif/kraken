/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Check08Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 08 Slice 1 (`Kissat.DetReloc.Check08S1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

public theorem s08_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 3 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 4 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 5 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_6 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 6 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_7 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 7 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_8 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 8 shard08Fns) = true := by
  t_kernel_rfl

public theorem s08_9 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (slicePart 10 9 shard08Fns) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
