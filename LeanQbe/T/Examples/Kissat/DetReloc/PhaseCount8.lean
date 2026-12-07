/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Src.Walk
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `8` (`Kissat.DetReloc.PhaseCount8`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc8Fns : List Fn :=
  Eliminate.fns ++ Factor.fns ++ Reorder.fns ++ Probe.fns ++ Walk.fns ++ Search.fns

end

public theorem pc8_count :
    (pc8Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 49 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
