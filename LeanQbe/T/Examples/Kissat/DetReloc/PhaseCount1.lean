/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.FlatLemmas

/-!
# Kissat Phase-Function Count Shard `1` (`Kissat.DetReloc.PhaseCount1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def pc1Fns : List Fn :=
  Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ Internal.fns

end

public theorem pc1_count :
    (pc1Fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome).length = 48 := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
