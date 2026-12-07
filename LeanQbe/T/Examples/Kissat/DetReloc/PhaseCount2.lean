/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `2` (`Kissat.DetReloc.PhaseCount2`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc2Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

end

public theorem pc2_count :
    (pc2Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 52 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
