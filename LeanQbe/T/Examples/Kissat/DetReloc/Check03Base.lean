/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce

/-!
# Kissat Phase Relocation Check Shard 03 Base (`Kissat.DetReloc.Check03Base`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard03Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

def shard03Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl (PropSearch.fns ++ Reduce.fns)

end

end LeanQbe.T.Examples.Kissat.DetReloc
