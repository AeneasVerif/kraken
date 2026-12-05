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

Also certifies all `4` `.hdr`-only init entry wrappers in `Internal`
(`kissat_init_arenas`, `kissat_init_state_impl`, `kissat_init_state`, `kissat_init_workspace`)
via `Fn.relocCheckEntry` (`t_kernel_rfl`, `.empty` hints).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def internalPhaseFns : List Fn :=
  Internal.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome

def shard02Fns : List Fn :=
  Backtrack.fns ++ Clause.fns ++ Tiers.fns ++ Bump.fns ++ internalPhaseFns

def shard02Hints : Sym → BlockHints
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
      ((Trie.empty
        |>.insert 8 [kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 13 [kScal, kDataPtr, kDataPtr, kScal])
  | _ => .empty

abbrev fnInitArenas : Fn := Internal.fns[8]
abbrev fnInitStateImpl : Fn := Internal.fns[9]
abbrev fnInitState : Fn := Internal.fns[10]
abbrev fnInitWorkspace : Fn := Internal.fns[11]

end

private theorem s02_backtrack :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Backtrack.fns = true := by
  t_kernel_rfl

private theorem s02_clause :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Clause.fns = true := by
  t_kernel_rfl

private theorem s02_tiers_a :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints (Tiers.fns.take 9) = true := by
  t_kernel_rfl

private theorem s02_tiers_b :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints (Tiers.fns.drop 9) = true := by
  t_kernel_rfl

private theorem s02_bump :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints Bump.fns = true := by
  t_kernel_rfl

private theorem s02_internal :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints internalPhaseFns = true := by
  t_kernel_rfl

public theorem shard02_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard02Hints shard02Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append s02_backtrack s02_clause)
        (fnsRelocChecked_take_drop 9 s02_tiers_a s02_tiers_b))
      s02_bump)
    s02_internal

public theorem init_arenas_relocCheckEntry :
    fnInitArenas.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kHdr, kHdr, kScal, kScal] []) = true := by
  t_kernel_rfl

public theorem init_state_impl_relocCheckEntry :
    fnInitStateImpl.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

public theorem init_state_relocCheckEntry :
    fnInitState.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true := by
  t_kernel_rfl

public theorem init_workspace_relocCheckEntry :
    fnInitWorkspace.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
