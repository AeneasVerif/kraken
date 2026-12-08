/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 02 (`Backtrack`, `Clause`, `Tiers`, `Bump`, `Internal`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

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

end

end LeanQbe.T.Examples.Kissat.DetReloc
