/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Forward
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `6` (`Kissat.DetReloc.PhaseCount6`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc6Fns : List Fn :=
  Kitten.fns ++ Sweep.fns ++ Forward.fns

end

public theorem pc6_count :
    (pc6Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 43 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
