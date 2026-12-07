/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Restart
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `3` (`Kissat.DetReloc.PhaseCount3`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc3Fns : List Fn :=
  Deduce.fns ++ Minimize.fns ++ Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns

end

public theorem pc3_count :
    (pc3Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 30 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
