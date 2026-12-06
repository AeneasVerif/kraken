/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Det.RelocHintInfer
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 05 (`Extend`, `Lucky`, `Vivify`, `Backbone`, `Transitive`, `Subst`)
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

private theorem s05_extend :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Extend.fns = true := by
  t_kernel_rfl

private theorem s05_lucky :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Lucky.fns = true := by
  t_kernel_rfl

private theorem s05_vivify_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 0 Vivify.fns) = true := by
  t_kernel_rfl

private theorem s05_vivify_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 1 Vivify.fns) = true := by
  t_kernel_rfl

private theorem s05_vivify_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 2 Vivify.fns) = true := by
  t_kernel_rfl

private theorem s05_vivify_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (slicePart 4 3 Vivify.fns) = true := by
  t_kernel_rfl

private theorem s05_backbone :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Backbone.fns = true := by
  t_kernel_rfl

private theorem s05_transitive :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Transitive.fns = true := by
  t_kernel_rfl

private theorem s05_substitute :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Substitute.fns = true := by
  t_kernel_rfl

public theorem shard05_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints shard05Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s05_extend s05_lucky)
          (fnsRelocChecked_parts4 s05_vivify_0 s05_vivify_1 s05_vivify_2 s05_vivify_3))
        s05_backbone)
      s05_transitive)
    s05_substitute

end LeanQbe.T.Examples.Kissat.DetReloc
