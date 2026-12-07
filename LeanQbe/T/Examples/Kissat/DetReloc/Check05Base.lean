/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Src.Substitute

/-!
# Kissat Phase Relocation Check Shard 05 Base (`Kissat.DetReloc.Check05Base`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard05Fns : List Fn :=
  Extend.fns ++ Lucky.fns ++ Vivify.fns ++ Backbone.fns ++ Transitive.fns ++ Substitute.fns

def shard05Hints : Sym → BlockHints :=
  inferHintsForFns kissatRelocCfg kissatPhaseTbl (Vivify.fns ++ Substitute.fns)

end

end LeanQbe.T.Examples.Kissat.DetReloc
