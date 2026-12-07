/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Src.Definition
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `7` (`Kissat.DetReloc.PhaseCount7`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc7Fns : List Fn :=
  Gates.fns ++ Definition.fns

end

public theorem pc7_count :
    (pc7Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 27 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
