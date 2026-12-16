/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Minimize
public import LeanQbe.T.Examples.Kissat.Src.Learn
public import LeanQbe.T.Examples.Kissat.Src.Analyze
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Restart
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Transitive
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Examples.Kissat.Src.Kitten
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shards 01..06
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

/-! ## Shard 01 -/

@[expose] def shard01Fns : List Fn :=
  Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns

@[expose] def shard01Hints : Sym → BlockHints
  | "kissat_skip_ws_comments" =>
      (((((Trie.empty
        |>.insert 0 [kInCur])
        |>.insert 1 [kInCur])
        |>.insert 2 [.ptr 0 (.bnd 1 0)])
        |>.insert 3 [.ptr 0 (.bnd 1 0)])
        |>.insert 4 [.ptr 0 (.bnd 1 0)])
  | "kissat_skip_ws1" =>
      ((Trie.empty
        |>.insert 0 [kInPtr])
        |>.insert 1 [.ptr 0 (.bnd 1 0)])
  | "kissat_read_nat" =>
      ((Trie.empty
        |>.insert 0 [kInPtr, kScal])
        |>.insert 1 [.ptr 0 (.bnd 1 0), kScal])
  | _ => .empty

private theorem s01_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Float64.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      ((Float64.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      (Float64.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Float64.fns = true :=
  fnsRelocChecked_take_drop 7 s01_0_0 <|
  fnsRelocChecked_drop_split 7 7 s01_0_1 s01_0_2

private theorem s01_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Dimacs.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Dimacs.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s01_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Dimacs.fns = true :=
  fnsRelocChecked_take_drop 7 s01_1_0 s01_1_1

private theorem s01_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Limits.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      ((Limits.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Limits.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Limits.fns = true :=
  fnsRelocChecked_take_drop 7 s01_2_0 <|
  fnsRelocChecked_drop_split 7 7 s01_2_1 s01_2_2

private theorem s01_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Arena.fns = true := by
  t_kernel_rfl

private theorem s01_4_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Watch.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_4_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints
      ((Watch.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_4_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints (Watch.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Watch.fns = true :=
  fnsRelocChecked_take_drop 7 s01_4_0 <|
  fnsRelocChecked_drop_split 7 7 s01_4_1 s01_4_2

private theorem s01_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints Heap.fns = true := by
  t_kernel_rfl

theorem shard01_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard01Hints shard01Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s01_0 s01_1)
          s01_2)
        s01_3)
      s01_4)
    s01_5

/-! ## Shard 02 -/

@[expose] def internalPhaseFns : List Fn :=
  Internal.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome

@[expose] def shard02Fns : List Fn :=
  Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ internalPhaseFns

@[expose] def shard02Hints : Sym → BlockHints
  | "kissat_add_ticks" =>
      Trie.empty.insert 0 [.scal (.range 6 7 1)]
  | "kissat_compute_tier_limits_mode" =>
      ((Trie.empty
        |>.insert 0 [.scal (.range 0 1 1)])
        |>.insert 1 [.scal (.range 32 160 128)])
  | "kissat_record_glue_used" =>
      (((Trie.empty
        |>.insert 0 [.scal (.range 0 1 1)])
        |>.insert 1 [.scal (.range 0 127 1)])
        |>.insert 2 [.scal (.range 32 160 128)])
  | "kissat_get_tier1_limit" =>
      ((Trie.empty
        |>.insert 0 [.scal (.range 0 1 1)])
        |>.insert 1 [.scal (.range 0 1 1)])
  | "kissat_get_tier2_limit" =>
      Trie.empty.insert 0 [.scal (.range 0 1 1)]
  | "kissat_decision_rate_update" =>
      Trie.empty.insert 0 [.scal (.range 0 1 1)]
  | "kissat_decision_rate_allow" =>
      Trie.empty.insert 0 [.scal (.range 0 1 1)]
  | "kissat_sort_bump_queue" =>
      (((Trie.empty
        |>.insert 9 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 12 [kScal, kDataPtr, kDataPtr])
        |>.insert 15 [kScal, kDataPtr, kDataPtr, kScal])
  | _ => .empty

@[expose] def fallbackFn02 : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

abbrev fnInitArenas : Fn :=
  (Internal.fns.find? (·.name == "kissat_init_arenas")).getD fallbackFn02
abbrev fnInitStateImpl : Fn :=
  (Internal.fns.find? (·.name == "kissat_init_state_impl")).getD fallbackFn02
abbrev fnInitState : Fn :=
  (Internal.fns.find? (·.name == "kissat_init_state")).getD fallbackFn02
abbrev fnInitWorkspace : Fn :=
  (Internal.fns.find? (·.name == "kissat_init_workspace")).getD fallbackFn02

private theorem s02_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Backtrack.fns = true := by
  t_kernel_rfl

private theorem s02_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Clause.fns = true := by
  t_kernel_rfl

private theorem s02_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints (Tiers.fns.take 7) = true := by
  t_kernel_rfl

private theorem s02_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints
      ((Tiers.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s02_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints (Tiers.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s02_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Tiers.fns = true :=
  fnsRelocChecked_take_drop 7 s02_2_0 <|
  fnsRelocChecked_drop_split 7 7 s02_2_1 s02_2_2

private theorem s02_3_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints (Bump.fns.take 7) = true := by
  t_kernel_rfl

private theorem s02_3_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints (Bump.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s02_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Bump.fns = true :=
  fnsRelocChecked_take_drop 7 s02_3_0 s02_3_1

private theorem s02_4_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints
      (internalPhaseFns.take 7) = true := by
  t_kernel_rfl

private theorem s02_4_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints
      (internalPhaseFns.drop 7) = true := by
  t_kernel_rfl

private theorem s02_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints internalPhaseFns = true :=
  fnsRelocChecked_take_drop 7 s02_4_0 s02_4_1

theorem shard02_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints shard02Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append s02_0 s02_1)
        s02_2)
      s02_3)
    s02_4

theorem init_arenas_relocCheckEntry :
    fnInitArenas.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kHdr, kHdr, kScal, kScal] []) = true := by
  t_kernel_rfl

theorem init_state_impl_relocCheckEntry :
    fnInitStateImpl.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

theorem init_state_relocCheckEntry :
    fnInitState.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

theorem init_workspace_relocCheckEntry :
    fnInitWorkspace.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]) = true := by
  t_kernel_rfl

/-! ## Shard 03 -/

@[expose] def shard03Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

@[expose] def shard03Hints : Sym → BlockHints
  | "kissat_flush_delayed_slow" =>
      ((((Trie.empty
        |>.insert 0 [kScal, kDataPtr])
        |>.insert 1 [kDataPtr])
        |>.insert 3 [kDataPtr])
        |>.insert 5 [kDataPtr])
  | "kissat_propagate_ignore_hot" =>
      ((((((((((((((Trie.empty
        |>.insert 0 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 2
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 2 1),
            kScal])
        |>.insert 5 [kDataPtr, kScal])
        |>.insert 8 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, kScal, kScal])
        |>.insert 14 [kDataPtr, .scal (.range 0 2 1), kScal, kScal])
        |>.insert 17 [.scal (.range 0 2 1)])
        |>.insert 20
          [kScal, kScal, kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal, kScal,
            kScal, .scal (.range 0 1 1), kScal])
        |>.insert 21
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 1 1), kScal, kScal,
            kScal, kScal, kScal])
        |>.insert 22
          [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal, .scal (.range 0 1 1)])
        |>.insert 25 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
        |>.insert 33 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 34 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 43 [kScal, .scal (.range 0 4294967295 1), kScal])
  | "kissat_search_propagate" =>
      ((((((((((((((Trie.empty
        |>.insert 1 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 2
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 2 1),
            kScal])
        |>.insert 5 [kDataPtr, kScal])
        |>.insert 9 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 13 [kDataPtr, kScal, kScal, kScal])
        |>.insert 15 [kDataPtr, .scal (.range 0 2 1), kScal, kScal])
        |>.insert 18 [.scal (.range 0 2 1)])
        |>.insert 21
          [kScal, kScal, kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal, kScal,
            kScal, .scal (.range 0 1 1), kScal])
        |>.insert 22
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 1 1), kScal, kScal,
            kScal, kScal, kScal])
        |>.insert 23
          [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal, .scal (.range 0 1 1)])
        |>.insert 26 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
        |>.insert 33 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 34 [kScal, .scal (.range 0 4294967295 1), kScal])
        |>.insert 41 [kScal, .scal (.range 0 4294967295 1), kScal])
  | "kissat_propagate_beyond_conflicts" =>
      ((((((((((Trie.empty
        |>.insert 0 [kScal, kScal, kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 2
          [kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, kScal, .scal (.range 0 2 2),
            kScal])
        |>.insert 5 [kDataPtr, kScal])
        |>.insert 8 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, kScal, kScal])
        |>.insert 14 [kDataPtr, .scal (.range 0 2 2), kScal, kScal])
        |>.insert 17 [.scal (.range 0 2 2)])
        |>.insert 20
          [kScal, kScal, kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal, kScal,
            kScal, kScal])
        |>.insert 22 [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal, kScal])
        |>.insert 25 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
  | "kissat_sort_reducibles" =>
      (((Trie.empty
        |>.insert 4 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 9 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 12 [kDataPtr])
  | _ => .empty

private theorem s03_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (PropSearch.fns.take 5) = true := by
  t_kernel_rfl

private theorem s03_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      ((PropSearch.fns.drop 5).take 2) = true := by
  t_kernel_rfl

private theorem s03_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (PropSearch.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints PropSearch.fns = true :=
  fnsRelocChecked_take_drop 5 s03_0_0 <|
  fnsRelocChecked_drop_split 5 2 s03_0_1 s03_0_2

private theorem s03_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Parse.fns = true := by
  t_kernel_rfl

private theorem s03_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Collect.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      ((Collect.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s03_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints
      (Collect.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s03_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Collect.fns = true :=
  fnsRelocChecked_take_drop 7 s03_2_0 <|
  fnsRelocChecked_drop_split 7 7 s03_2_1 s03_2_2

private theorem s03_3_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Compact.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_3_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints (Compact.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Compact.fns = true :=
  fnsRelocChecked_take_drop 7 s03_3_0 s03_3_1

private theorem s03_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints Reduce.fns = true := by
  t_kernel_rfl

theorem shard03_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints shard03Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append s03_0 s03_1)
        s03_2)
      s03_3)
    s03_4

/-! ## Shard 04 -/

@[expose] def shard04Fns : List Fn :=
  Deduce.fns ++ Minimize.fns ++ Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns

@[expose] def shard04Hints : Sym → BlockHints
  | "kissat_switch_search_mode" =>
      Trie.empty.insert 1 [.scal (.range 0 1 1)]
  | _ => .empty

private theorem s04_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Deduce.fns = true := by
  t_kernel_rfl

private theorem s04_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Minimize.fns = true := by
  t_kernel_rfl

private theorem s04_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Learn.fns = true := by
  t_kernel_rfl

private theorem s04_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Analyze.fns = true := by
  t_kernel_rfl

private theorem s04_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Decide.fns = true := by
  t_kernel_rfl

private theorem s04_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints Restart.fns = true := by
  t_kernel_rfl

theorem shard04_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard04Hints shard04Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s04_0 s04_1)
          s04_2)
        s04_3)
      s04_4)
    s04_5

/-! ## Shard 05 -/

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

/-! ## Shard 06 -/

@[expose] def shard06Fns : List Fn := Dense.fns ++ Kitten.fns

@[expose] def shard06Hints (_ : Sym) : BlockHints := .empty

private theorem s06_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Dense.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Dense.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s06_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints Dense.fns = true :=
  fnsRelocChecked_take_drop 7 s06_0_0 s06_0_1

private theorem s06_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Kitten.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints
      ((Kitten.fns.drop 7).take 4) = true := by
  t_kernel_rfl

private theorem s06_1_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints
      ((Kitten.fns.drop 11).take 3) = true := by
  t_kernel_rfl

private theorem s06_1_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints (Kitten.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s06_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints Kitten.fns = true :=
  fnsRelocChecked_take_drop 7 s06_1_0 <|
  fnsRelocChecked_drop_split 7 4 s06_1_1 <|
  fnsRelocChecked_drop_split 11 3 s06_1_2 s06_1_3

theorem shard06_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard06Hints shard06Fns = true :=
  fnsRelocChecked_append s06_0 s06_1

end

end LeanQbe.T.Examples.Kissat.DetReloc
