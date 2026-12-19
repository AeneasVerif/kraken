/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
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
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissatCheck01 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg

public section


/-! ## Shard 01 -/

@[expose] def shard01Fns : List Fn :=
  Float64.fns ++ Dimacs.fns ++ Limits.fns ++ Arena.fns ++ Watch.fns ++ Heap.fns

@[expose] def shard01Hints : Sym → ZSBlockHints
  | "kissat_skip_ws_comments" =>
      (((((Trie.empty
        |>.insert 0 [zsKInCur])
        |>.insert 1 [zsKInCur])
        |>.insert 2 [.ptr 0 (.bnd 1)])
        |>.insert 3 [.ptr 0 (.bnd 1)])
        |>.insert 4 [.ptr 0 (.bnd 1)])
  | "kissat_skip_ws1" =>
      ((Trie.empty
        |>.insert 0 [zsKInPtr])
        |>.insert 1 [.ptr 0 (.bnd 1)])
  | "kissat_read_nat" =>
      ((Trie.empty
        |>.insert 0 [zsKInPtr, zsKScal])
        |>.insert 1 [.ptr 0 (.bnd 1), zsKScal])
  | _ => .empty

private theorem s01_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Float64.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints
      ((Float64.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_0_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints
      (Float64.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints Float64.fns = true :=
  zsFnsRelocChecked_take_drop 7 s01_0_0 <|
  zsFnsRelocChecked_drop_split 7 7 s01_0_1 s01_0_2

private theorem s01_1_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Dimacs.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_1_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Dimacs.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s01_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints Dimacs.fns = true :=
  zsFnsRelocChecked_take_drop 7 s01_1_0 s01_1_1

private theorem s01_2_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Limits.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_2_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints
      ((Limits.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_2_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Limits.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints Limits.fns = true :=
  zsFnsRelocChecked_take_drop 7 s01_2_0 <|
  zsFnsRelocChecked_drop_split 7 7 s01_2_1 s01_2_2

private theorem s01_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints Arena.fns = true := by
  t_kernel_rfl

private theorem s01_4_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Watch.fns.take 7) = true := by
  t_kernel_rfl

private theorem s01_4_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints
      ((Watch.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s01_4_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints (Watch.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s01_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints Watch.fns = true :=
  zsFnsRelocChecked_take_drop 7 s01_4_0 <|
  zsFnsRelocChecked_drop_split 7 7 s01_4_1 s01_4_2

private theorem s01_5 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints Heap.fns = true := by
  t_kernel_rfl

theorem shard01_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard01Hints shard01Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append
      (zsFnsRelocChecked_append
        (zsFnsRelocChecked_append
          (zsFnsRelocChecked_append s01_0 s01_1)
          s01_2)
        s01_3)
      s01_4)
    s01_5

/-! ## Shard 02 -/

@[expose] def internalPhaseFns : List Fn :=
  Internal.fns.filter fun fn => (zsSigTableLookup kissatPhaseZSTbl fn.name).isEmpty == false

@[expose] def shard02Fns : List Fn :=
  Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ internalPhaseFns

@[expose] def shard02Hints : Sym → ZSBlockHints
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
        |>.insert 9 [zsKScal, zsKDataPtr, zsKDataPtr, zsKScal])
        |>.insert 12 [zsKScal, zsKDataPtr, zsKDataPtr])
        |>.insert 15 [zsKScal, zsKDataPtr, zsKDataPtr, zsKScal])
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
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints Backtrack.fns = true := by
  t_kernel_rfl

private theorem s02_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints Clause.fns = true := by
  t_kernel_rfl

private theorem s02_2_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints (Tiers.fns.take 7) = true := by
  t_kernel_rfl

private theorem s02_2_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints
      ((Tiers.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s02_2_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints (Tiers.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s02_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints Tiers.fns = true :=
  zsFnsRelocChecked_take_drop 7 s02_2_0 <|
  zsFnsRelocChecked_drop_split 7 7 s02_2_1 s02_2_2

private theorem s02_3_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints (Bump.fns.take 7) = true := by
  t_kernel_rfl

private theorem s02_3_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints (Bump.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s02_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints Bump.fns = true :=
  zsFnsRelocChecked_take_drop 7 s02_3_0 s02_3_1

private theorem s02_4_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints
      (internalPhaseFns.take 7) = true := by
  t_kernel_rfl

private theorem s02_4_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints
      (internalPhaseFns.drop 7) = true := by
  t_kernel_rfl

private theorem s02_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints internalPhaseFns = true :=
  zsFnsRelocChecked_take_drop 7 s02_4_0 s02_4_1

theorem shard02_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard02Hints shard02Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append
      (zsFnsRelocChecked_append
        (zsFnsRelocChecked_append s02_0 s02_1)
        s02_2)
      s02_3)
    s02_4

theorem init_state_impl_relocCheckEntry :
    zsFnRelocCheckEntry kissatZSCfg (zsSigTableLookup kissatEntryZSTbl) .empty
      (zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr, zsKScal,
        zsKScal] [zsKScal]) fnInitStateImpl = true := by
  t_kernel_rfl

theorem init_state_relocCheckEntry :
    zsFnRelocCheckEntry kissatZSCfg (zsSigTableLookup kissatEntryZSTbl) .empty
      (zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal] [zsKScal]) fnInitState = true := by
  t_kernel_rfl

theorem init_workspace_relocCheckEntry :
    zsFnRelocCheckEntry kissatZSCfg (zsSigTableLookup kissatEntryZSTbl) .empty
      (zsKmkSig [zsKInPtr, zsKInPtr, zsKWork, .scal (.baseCap 1 0),
        zsKScal] [.optHdr 1 2304]) fnInitWorkspace = true := by
  t_kernel_rfl

/-! ## Shard 03 -/

@[expose] def shard03Fns : List Fn :=
  PropSearch.fns ++ Parse.fns ++ Collect.fns ++ Compact.fns ++ Reduce.fns

@[expose] def shard03Hints : Sym → ZSBlockHints
  | "kissat_flush_delayed_slow" =>
      ((((Trie.empty
        |>.insert 0 [zsKScal, zsKDataPtr])
        |>.insert 1 [zsKDataPtr])
        |>.insert 3 [zsKDataPtr])
        |>.insert 5 [zsKDataPtr])
  | "kissat_propagate_ignore_hot" =>
      ((((((((((((((Trie.empty
        |>.insert 0 [zsKScal, zsKScal, zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 2
          [zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal,
            .scal (.range 0 2 1),
            zsKScal])
        |>.insert 5 [zsKDataPtr, zsKScal])
        |>.insert 8 [zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 12 [zsKDataPtr, zsKScal, zsKScal, zsKScal])
        |>.insert 14 [zsKDataPtr, .scal (.range 0 2 1), zsKScal, zsKScal])
        |>.insert 17 [.scal (.range 0 2 1)])
        |>.insert 20
          [zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 4294967295 1), zsKScal, zsKScal,
            zsKScal,
            zsKScal, .scal (.range 0 1 1), zsKScal])
        |>.insert 21
          [zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 1 1),
            zsKScal, zsKScal,
            zsKScal, zsKScal, zsKScal])
        |>.insert 22
          [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 1 1)])
        |>.insert 25 [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal])
        |>.insert 33 [zsKScal, .scal (.range 0 4294967295 1), zsKScal])
        |>.insert 34 [zsKScal, .scal (.range 0 4294967295 1), zsKScal])
        |>.insert 43 [zsKScal, .scal (.range 0 4294967295 1), zsKScal])
  | "kissat_search_propagate" =>
      ((((((((((((((Trie.empty
        |>.insert 1 [zsKScal, zsKScal, zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 2
          [zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal,
            .scal (.range 0 2 1),
            zsKScal])
        |>.insert 5 [zsKDataPtr, zsKScal])
        |>.insert 9 [zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 13 [zsKDataPtr, zsKScal, zsKScal, zsKScal])
        |>.insert 15 [zsKDataPtr, .scal (.range 0 2 1), zsKScal, zsKScal])
        |>.insert 18 [.scal (.range 0 2 1)])
        |>.insert 21
          [zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 4294967295 1), zsKScal, zsKScal,
            zsKScal,
            zsKScal, .scal (.range 0 1 1), zsKScal])
        |>.insert 22
          [zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 1 1),
            zsKScal, zsKScal,
            zsKScal, zsKScal, zsKScal])
        |>.insert 23
          [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 1 1)])
        |>.insert 26 [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal])
        |>.insert 33 [zsKScal, .scal (.range 0 4294967295 1), zsKScal])
        |>.insert 34 [zsKScal, .scal (.range 0 4294967295 1), zsKScal])
        |>.insert 41 [zsKScal, .scal (.range 0 4294967295 1), zsKScal])
  | "kissat_propagate_beyond_conflicts" =>
      ((((((((((Trie.empty
        |>.insert 0 [zsKScal, zsKScal, zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 2
          [zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal, zsKScal,
            .scal (.range 0 2 2),
            zsKScal])
        |>.insert 5 [zsKDataPtr, zsKScal])
        |>.insert 8 [zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 12 [zsKDataPtr, zsKScal, zsKScal, zsKScal])
        |>.insert 14 [zsKDataPtr, .scal (.range 0 2 2), zsKScal, zsKScal])
        |>.insert 17 [.scal (.range 0 2 2)])
        |>.insert 20
          [zsKScal, zsKScal, zsKScal, zsKScal, .scal (.range 0 4294967295 1), zsKScal, zsKScal,
            zsKScal,
            zsKScal, zsKScal])
        |>.insert 22 [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 25 [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal])
  | "kissat_sort_reducibles" =>
      (((Trie.empty
        |>.insert 4 [zsKScal, zsKDataPtr, zsKDataPtr, zsKScal])
        |>.insert 9 [zsKScal, zsKDataPtr, zsKDataPtr, zsKScal])
        |>.insert 12 [zsKDataPtr])
  | _ => .empty

private theorem s03_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints
      (PropSearch.fns.take 5) = true := by
  t_kernel_rfl

private theorem s03_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints
      ((PropSearch.fns.drop 5).take 2) = true := by
  t_kernel_rfl

private theorem s03_0_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints
      (PropSearch.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints PropSearch.fns = true :=
  zsFnsRelocChecked_take_drop 5 s03_0_0 <|
  zsFnsRelocChecked_drop_split 5 2 s03_0_1 s03_0_2

private theorem s03_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints Parse.fns = true := by
  t_kernel_rfl

private theorem s03_2_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints (Collect.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_2_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints
      ((Collect.fns.drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s03_2_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints
      (Collect.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s03_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints Collect.fns = true :=
  zsFnsRelocChecked_take_drop 7 s03_2_0 <|
  zsFnsRelocChecked_drop_split 7 7 s03_2_1 s03_2_2

private theorem s03_3_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints (Compact.fns.take 7) = true := by
  t_kernel_rfl

private theorem s03_3_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints (Compact.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s03_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints Compact.fns = true :=
  zsFnsRelocChecked_take_drop 7 s03_3_0 s03_3_1

private theorem s03_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints Reduce.fns = true := by
  t_kernel_rfl

theorem shard03_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard03Hints shard03Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append
      (zsFnsRelocChecked_append
        (zsFnsRelocChecked_append s03_0 s03_1)
        s03_2)
      s03_3)
    s03_4

/-! ## Shard 04 -/

@[expose] def shard04Fns : List Fn :=
  Deduce.fns ++ Minimize.fns ++ Learn.fns ++ Analyze.fns ++ Decide.fns ++ Restart.fns

@[expose] def shard04Hints : Sym → ZSBlockHints
  | "kissat_switch_search_mode" =>
      Trie.empty.insert 1 [.scal (.range 0 1 1)]
  | _ => .empty

private theorem s04_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints Deduce.fns = true := by
  t_kernel_rfl

private theorem s04_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints Minimize.fns = true := by
  t_kernel_rfl

private theorem s04_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints Learn.fns = true := by
  t_kernel_rfl

private theorem s04_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints Analyze.fns = true := by
  t_kernel_rfl

private theorem s04_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints Decide.fns = true := by
  t_kernel_rfl

private theorem s04_5 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints Restart.fns = true := by
  t_kernel_rfl

theorem shard04_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard04Hints shard04Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append
      (zsFnsRelocChecked_append
        (zsFnsRelocChecked_append
          (zsFnsRelocChecked_append s04_0 s04_1)
          s04_2)
        s04_3)
      s04_4)
    s04_5

/-! ## Shard 05 -/

@[expose] def shard05Fns : List Fn :=
  Extend.fns ++ Lucky.fns ++ Vivify.fns ++ Backbone.fns ++ Transitive.fns ++ Substitute.fns

@[expose] def shard05Hints : Sym → ZSBlockHints
  | "kissat_vivify_sort_sift" =>
      (((((Trie.empty
        |>.insert 44 [zsKDataPtr])
        |>.insert 46
          [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1),
            .scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1), zsKScal])
        |>.insert 47 [.scal (.range 0 4294967295 1)])
        |>.insert 48
          [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1),
            .scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1)])
        |>.insert 50 [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1)])
  | "kissat_vivify_sort_schedule" =>
      ((((Trie.empty
        |>.insert 1 [zsKDataPtr])
        |>.insert 3 [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1), zsKScal])
        |>.insert 4 [.scal (.range 0 4294967295 1)])
        |>.insert 5 [.scal (.range 0 4294967295 1), .scal (.range 0 4294967295 1)])
  | "kissat_substitute_binaries" =>
      ((Trie.empty
        |>.insert 1 [zsKDataPtr, zsKDataPtr, zsKScal, zsKScal])
        |>.insert 26 [zsKDataPtr, zsKDataPtr, zsKScal])
  | _ => .empty

private theorem s05_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints Extend.fns = true := by
  t_kernel_rfl

private theorem s05_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints Lucky.fns = true := by
  t_kernel_rfl

private theorem s05_2_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints (Vivify.fns.take 7) = true := by
  t_kernel_rfl

private theorem s05_2_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints
      ((Vivify.fns.drop 7).take 5) = true := by
  t_kernel_rfl

private theorem s05_2_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints
      ((Vivify.fns.drop 12).take 6) = true := by
  t_kernel_rfl

private theorem s05_2_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints
      ((Vivify.fns.drop 18).take 3) = true := by
  t_kernel_rfl

private theorem s05_2_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints (Vivify.fns.drop 21) = true := by
  t_kernel_rfl

private theorem s05_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints Vivify.fns = true :=
  zsFnsRelocChecked_take_drop 7 s05_2_0 <|
  zsFnsRelocChecked_drop_split 7 5 s05_2_1 <|
  zsFnsRelocChecked_drop_split 12 6 s05_2_2 <|
  zsFnsRelocChecked_drop_split 18 3 s05_2_3 s05_2_4

private theorem s05_3_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints
      (Backbone.fns.take 7) = true := by
  t_kernel_rfl

private theorem s05_3_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints
      (Backbone.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s05_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints Backbone.fns = true :=
  zsFnsRelocChecked_take_drop 7 s05_3_0 s05_3_1

private theorem s05_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints Transitive.fns = true := by
  t_kernel_rfl

private theorem s05_5 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints Substitute.fns = true := by
  t_kernel_rfl

theorem shard05_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard05Hints shard05Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append
      (zsFnsRelocChecked_append
        (zsFnsRelocChecked_append
          (zsFnsRelocChecked_append s05_0 s05_1)
          s05_2)
        s05_3)
      s05_4)
    s05_5

/-! ## Shard 06 -/

@[expose] def shard06Fns : List Fn := Dense.fns ++ Kitten.fns

@[expose] def shard06Hints (_ : Sym) : ZSBlockHints := .empty

private theorem s06_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints (Dense.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints (Dense.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s06_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints Dense.fns = true :=
  zsFnsRelocChecked_take_drop 7 s06_0_0 s06_0_1

private theorem s06_1_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints (Kitten.fns.take 7) = true := by
  t_kernel_rfl

private theorem s06_1_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints
      ((Kitten.fns.drop 7).take 4) = true := by
  t_kernel_rfl

private theorem s06_1_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints
      ((Kitten.fns.drop 11).take 3) = true := by
  t_kernel_rfl

private theorem s06_1_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints (Kitten.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s06_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints Kitten.fns = true :=
  zsFnsRelocChecked_take_drop 7 s06_1_0 <|
  zsFnsRelocChecked_drop_split 7 4 s06_1_1 <|
  zsFnsRelocChecked_drop_split 11 3 s06_1_2 s06_1_3

theorem shard06_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard06Hints shard06Fns = true :=
  zsFnsRelocChecked_append s06_0 s06_1

end



#assert_std3 shard01Fns
#assert_std3 shard01Hints
#assert_std3 shard01_relocChecked
#assert_std3 internalPhaseFns
#assert_std3 shard02Fns
#assert_std3 shard02Hints
#assert_std3 fallbackFn02
#assert_std3 fnInitArenas
#assert_std3 fnInitStateImpl
#assert_std3 fnInitState
#assert_std3 fnInitWorkspace
#assert_std3 shard02_relocChecked
#assert_std3 init_state_impl_relocCheckEntry
#assert_std3 init_state_relocCheckEntry
#assert_std3 init_workspace_relocCheckEntry
#assert_std3 shard03Fns
#assert_std3 shard03Hints
#assert_std3 shard03_relocChecked
#assert_std3 shard04Fns
#assert_std3 shard04Hints
#assert_std3 shard04_relocChecked
#assert_std3 shard05Fns
#assert_std3 shard05Hints
#assert_std3 shard05_relocChecked
#assert_std3 shard06Fns
#assert_std3 shard06Hints
#assert_std3 shard06_relocChecked


end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
