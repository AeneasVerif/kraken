/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Src.Definition

/-!
# Kissat Phase Relocation Check Shard 10 Base (`Kissat.DetReloc.Check10Base`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard10Fns : List Fn := Forward.fns ++ Gates.fns ++ Definition.fns

def shard10Hints (_ : Sym) : BlockHints := .empty

end

end LeanQbe.T.Examples.Kissat.DetReloc
