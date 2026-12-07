/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Src.Heap
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `0` (`Kissat.DetReloc.PhaseCount0`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc0Fns : List Fn :=
  Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns

end

public theorem pc0_count :
    (pc0Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 65 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
