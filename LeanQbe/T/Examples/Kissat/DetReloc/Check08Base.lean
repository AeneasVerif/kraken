/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Congruence

/-!
# Kissat Phase Relocation Check Shard 08 Base (`Kissat.DetReloc.Check08Base`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard08Fns : List Fn := slicePart 2 1 Congruence.fns

def shard08Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl shard08Fns

end

end LeanQbe.T.Examples.Kissat.DetReloc
