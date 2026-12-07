/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `5` (`Kissat.DetReloc.PhaseCount5`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc5Fns : List Fn :=
  Dense.fns ++ Congruence.fns

end

public theorem pc5_count :
    (pc5Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 51 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
