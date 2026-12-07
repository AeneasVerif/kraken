/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Check03Base
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase Relocation Check Shard 03 Slice 1 (`Kissat.DetReloc.Check03S1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public theorem s03_parse :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Parse.fns = true := by
  t_kernel_rfl

public theorem s03_collect_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 0 Collect.fns) = true := by
  t_kernel_rfl

public theorem s03_collect_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 1 Collect.fns) = true := by
  t_kernel_rfl

public theorem s03_compact_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 0 Compact.fns) = true := by
  t_kernel_rfl

public theorem s03_compact_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (slicePart 2 1 Compact.fns) = true := by
  t_kernel_rfl

public theorem s03_reduce :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Reduce.fns = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
