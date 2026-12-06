/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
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

def shard05Hints : Sym → BlockHints
  | "kissat_vivify_sort_sift" => Trie.empty.insert 20 [kDataPtr]
  | "kissat_vivify_sort_schedule" => Trie.empty.insert 1 [kDataPtr]
  | "kissat_substitute_binaries" =>
      ((Trie.empty
        |>.insert 1 [kDataPtr, kDataPtr, kScal, kScal])
        |>.insert 16 [kDataPtr, kDataPtr, kScal])
  | _ => .empty

end

private theorem s05_extend :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Extend.fns = true := by
  t_kernel_rfl

private theorem s05_lucky :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Lucky.fns = true := by
  t_kernel_rfl

private theorem s05_vivify_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints (Vivify.fns.take 7) = true := by
  t_kernel_rfl

private theorem s05_vivify_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      ((Vivify.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s05_vivify_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      ((Vivify.fns.drop 14).take 7) = true := by
  t_kernel_rfl

private theorem s05_vivify_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints (Vivify.fns.drop 21) = true := by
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
          (fnsRelocChecked_take_drop 7 s05_vivify_0 <|
            fnsRelocChecked_drop_split 7 7 s05_vivify_1 <|
            fnsRelocChecked_drop_split 14 7 s05_vivify_2 s05_vivify_3))
        s05_backbone)
      s05_transitive)
    s05_substitute

end LeanQbe.T.Examples.Kissat.DetReloc
