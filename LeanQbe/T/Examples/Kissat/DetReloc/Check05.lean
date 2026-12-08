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
# Kissat Relocation Check Shard 05
Subsystems: `Extend`, `Lucky`, `Vivify`, `Backbone`, `Transitive`, `Substitute`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def shard05Fns : List Fn :=
  Extend.fns ++ Lucky.fns ++ Vivify.fns ++ Backbone.fns ++ Transitive.fns ++ Substitute.fns

@[expose] def shard05Hints : Sym → BlockHints
  | "kissat_vivify_sort_sift" =>
      (((((Trie.empty
        |>.insert 44 [kDataPtr])
        |>.insert 46
          [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1),
            .scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1), kScal])
        |>.insert 47 [.scal (.range 0 4294967295 1)])
        |>.insert 48
          [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1),
            .scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1)])
        |>.insert 50 [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1)])
  | "kissat_vivify_sort_schedule" =>
      ((((Trie.empty
        |>.insert 1 [kDataPtr])
        |>.insert 3 [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1), kScal])
        |>.insert 4 [.scal (.range 0 4294967295 1)])
        |>.insert 5 [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1)])
  | "kissat_substitute_binaries" =>
      ((Trie.empty
        |>.insert 1 [kDataPtr, kDataPtr, kScal, kScal])
        |>.insert 26 [kDataPtr, kDataPtr, kScal])
  | _ => .empty

private theorem s05_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Extend.fns = true := by
  t_kernel_rfl

private theorem s05_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Lucky.fns = true := by
  t_kernel_rfl

private theorem s05_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints (Vivify.fns.take 7) = true := by
  t_kernel_rfl

private theorem s05_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      ((Vivify.fns.drop 7).take 5) = true := by
  t_kernel_rfl

private theorem s05_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      ((Vivify.fns.drop 12).take 6) = true := by
  t_kernel_rfl

private theorem s05_2_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      ((Vivify.fns.drop 18).take 3) = true := by
  t_kernel_rfl

private theorem s05_2_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints (Vivify.fns.drop 21) = true := by
  t_kernel_rfl

private theorem s05_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Vivify.fns = true :=
  fnsRelocChecked_take_drop 7 s05_2_0 <|
  fnsRelocChecked_drop_split 7 5 s05_2_1 <|
  fnsRelocChecked_drop_split 12 6 s05_2_2 <|
  fnsRelocChecked_drop_split 18 3 s05_2_3 s05_2_4

private theorem s05_3_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (Backbone.fns.take 7) = true := by
  t_kernel_rfl

private theorem s05_3_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints
      (Backbone.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s05_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Backbone.fns = true :=
  fnsRelocChecked_take_drop 7 s05_3_0 s05_3_1

private theorem s05_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Transitive.fns = true := by
  t_kernel_rfl

private theorem s05_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints Substitute.fns = true := by
  t_kernel_rfl

theorem shard05_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints shard05Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s05_0 s05_1)
          s05_2)
        s05_3)
      s05_4)
    s05_5

end

end LeanQbe.T.Examples.Kissat.DetReloc
