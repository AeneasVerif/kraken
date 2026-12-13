/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Src.Convex.DualShardAvx512
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.ProjectElab

/-!
# `NumOpt.Proofs.DualShardAvx512.Specs`: Hoisted Specs for `bwen_dual_shard_avx512.h` (`48` Fns)

Reuses all canonical `BwenDs*` specs, layouts, and byte witnesses directly from
`Proofs.DualShard.Specs` while exposing the `30` functions of `bwen_dual_shard_avx512.h`
(`iv_dot4_and_norm_f64_v8`, the `26` identical `bwen_ds_*` / `bwen_dual_shard_*` fns, and the `3`
EVEX-512 `bwen_dual_shard_v8_{worker,reduce,check_single}_bytes` entrypoints) on top of
`iv64Specs` (`18` fns).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Specs

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShardAvx512
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs

@[expose] public section

def dualShardAvx512Fns : List Fn :=
  [iv_dot4_and_norm_f64_v8, iv_dot4_and_norm_f64, bwen_ds_prob_bytes_size,
   bwen_ds_parse_prob_bytes, bwen_ds_validate_meta, bwen_ds_validate_col_meta,
   bwen_ds_coord_reg_hi, bwen_ds_setup_dual_ctx, bwen_ds_dual_fit_lo,
   bwen_ds_enclose_col, bwen_ds_enclose_cache, bwen_ds_half_conj_hi,
   bwen_ds_coord_conj_hi, bwen_ds_group_is_pure, bwen_ds_screen_coord_bwen,
   bwen_ds_bwen_col_finish, bwen_ds_bwen_slice_eval, bwen_ds_elitist_group_eval,
   bwen_ds_sgl_pure_eval, bwen_ds_sgl_gen_eval, bwen_ds_group_eval,
   bwen_ds_primal_fit_hi, bwen_ds_screen_cached, bwen_ds_finalize_gap,
   bwen_dual_shard_worker_bytes, bwen_dual_shard_reduce_bytes,
   bwen_dual_shard_check_single_bytes,
   bwen_dual_shard_v8_worker_bytes, bwen_dual_shard_v8_reduce_bytes,
   bwen_dual_shard_v8_check_single_bytes]

def dualShardAvx512Specs : List SpecEntry :=
  [⟨"iv_dot4_and_norm_f64_v8", [i64, i64, i64, i64, i64], [.bool],
      ivDot4AndNormF64Spec, true⟩] ++
  dualShardSpecs ++
  [⟨"bwen_dual_shard_v8_worker_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardWorkerBytesSpec, true⟩,
   ⟨"bwen_dual_shard_v8_reduce_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardReduceBytesSpec, true⟩,
   ⟨"bwen_dual_shard_v8_check_single_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardCheckSingleBytesSpec, true⟩]

def bwenDualShardAvx512Specs : List SpecEntry :=
  iv64Specs ++ dualShardAvx512Specs

def bwenDualShardAvx512Env : Env :=
  Env.ofTable bwenDualShardAvx512Specs

end

public theorem dualShardAvx512Specs_sigs :
    dualShardAvx512Specs.map SpecEntry.sig = dualShardAvx512Fns.map Fn.sig := rfl

public theorem bwenDualShardAvx512Fns_eq :
    Src.DualShardAvx512.bwenDualShardAvx512Mod.fns = iv64Fns ++ dualShardAvx512Fns := by
  c0_kernel_rfl

public theorem bwenDualShardAvx512Specs_sigs :
    bwenDualShardAvx512Specs.map SpecEntry.sig =
      Src.DualShardAvx512.bwenDualShardAvx512Mod.fns.map Fn.sig := by
  rw [bwenDualShardAvx512Fns_eq]
  simp only [bwenDualShardAvx512Specs, List.map_append, iv64Specs_sigs,
    dualShardAvx512Specs_sigs]

public theorem bwenDualShardAvx512Specs_names :
    bwenDualShardAvx512Specs.map SpecEntry.name =
      Src.DualShardAvx512.bwenDualShardAvx512Mod.fns.map Fn.name :=
  names_eq_of_sigs_eq bwenDualShardAvx512Specs_sigs

public theorem bwenDualShardAvx512Mod_checkAcyclicTrie :
    Src.DualShardAvx512.bwenDualShardAvx512Mod.checkAcyclicTrie = true := by
  t_kernel_rfl

public theorem bwenDualShardAvx512Mod_allWf :
    AllFns Fn.Wf Src.DualShardAvx512.bwenDualShardAvx512Mod.fns :=
  allFns_of_mem Src.DualShardAvx512.fns_wf

public theorem bwenDualShardAvx512Specs_nodup :
    (bwenDualShardAvx512Specs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie bwenDualShardAvx512Mod_checkAcyclicTrie
    bwenDualShardAvx512Specs_names

public theorem bwenDualShardAvx512Env_sat :
    bwenDualShardAvx512Env.Sat bwenDualShardAvx512Specs :=
  Env.Sat.ofTable bwenDualShardAvx512Specs_nodup (fun _ h => h)

public theorem bwenDualShardAvx512Env_has_worker_bytes :
    bwenDualShardAvx512Env.Has "bwen_dual_shard_v8_worker_bytes"
      bwenDualShardWorkerBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_dual_shard_v8_worker_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardWorkerBytesSpec, true⟩)
    bwenDualShardAvx512Env_sat
    (by simp [bwenDualShardAvx512Specs, dualShardAvx512Specs]) (by xfree)

public theorem bwenDualShardAvx512Env_has_reduce_bytes :
    bwenDualShardAvx512Env.Has "bwen_dual_shard_v8_reduce_bytes"
      bwenDualShardReduceBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_dual_shard_v8_reduce_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardReduceBytesSpec, true⟩)
    bwenDualShardAvx512Env_sat
    (by simp [bwenDualShardAvx512Specs, dualShardAvx512Specs]) (by xfree)

public theorem bwenDualShardAvx512Env_has_check_single_bytes :
    bwenDualShardAvx512Env.Has "bwen_dual_shard_v8_check_single_bytes"
      bwenDualShardCheckSingleBytesSpec :=
  Env.Sat.has
    (e := ⟨"bwen_dual_shard_v8_check_single_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      bwenDualShardCheckSingleBytesSpec, true⟩)
    bwenDualShardAvx512Env_sat
    (by simp [bwenDualShardAvx512Specs, dualShardAvx512Specs]) (by xfree)

end LeanQbe.T.Examples.NumOpt.Proofs.DualShardAvx512.Specs
