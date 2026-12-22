/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Scc
public import LeanQbe.T.SccLemmas
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 High-Fuel Single-File Kernel (`SingleFile/KernelV3HighFuel`)

100% additive, arch-free (`0` ISA imports, `<= std3`) Stage-3 wrapper over `KernelV3Opaque` +
`SimpleInductV3Nested` (`S3-N`) that removes the artificial `262,144` probe fuel cap in
`budget_packed = (rec_depth << 32) | fuel` while preserving every Stage-3 safety invariant verbatim:

1. **Full 30-Bit Probe Fuel Cap (`LK_SF_V3HF_PROBE_MAX_FUEL = 0x3FFFFFFFULL`):**
   - Keeps default unbudgeted call (`budget_packed == 0ULL`) at `(max_rec_depth = 128, fuel = 256)`.
   - Keeps `max_rec_depth` cleanly bounded (`<= 512ULL`; `MR 149`/`MR 150` proved arbitrary `u64`
     fuel fits inside `8 MiB` x86-64 stack whenever `max_rec_depth <= 128`).
   - Raises ONLY the explicit `*_budget` probe fuel cap from `262,144` (`0x40000`) to
     `1,073,741,823` (`0x3FFFFFFF`) so multi-thousand-decl bitblast closures (e.g. `8,215`-decl
     `Claims.Core.Bitblast.unsat_of_verifyBVExprWith`) are not artificially truncated on `FUEL`.
2. **Zero Duplication & Zero Edits to Earlier Stage-3 Modules:**
   - Reuses `lk_sf_v3o_decode_file`, `lk_sf_v3o_check_std3_decl`, `lk_sf_v3_decl_depth_no_mdata`,
     `lk_sf_v3n_add_inductive_budget`, `lk_sf_v3_alloc_accel_blk`, and all Layer 1..3b functions
     unchanged from `KernelV3Opaque` (`lkSfV3OpaqueFullMod.fns`).
   - Preserves `<= std3` + safe-opaque gate, `List`/`Array`-nested inductives, `max_expr_depth <=
     512` & zero `.mdata`, `M = 0` (`0` `UpstreamEnv`), Mode-V + NativeBin hooks, and `leaked == 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KernelV3HighFuel leaked arch imports: {arch.toList}"

public section

/-! ## 1. High-Fuel Budgeted TC Callbacks & Stage-3 Unified Drivers (`lk_sf_v3hf_*`) -/

lk_cpp0! lkSfV3HighFuelEntrySrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"

#define LK_SF_V3HF_PROBE_MAX_REC_DEPTH 512ULL
#define LK_SF_V3HF_PROBE_MAX_FUEL      1073741823ULL

extern \"C\" {
  u32 lk_sf_v3o_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  u32 lk_sf_v3o_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u32 lk_sf_v3_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  u32 lk_sf_v3n_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u64 lk_sf_v3_alloc_accel_blk(
      LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
}

/* Stage-3 high-fuel TC allocator: default `(128, 256)`, probe caps `(512, 0x3FFFFFFF)`. */
extern \"C\" LkTypeChecker * lk_sf_v3hf_alloc_tc(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) { return (LkTypeChecker *)0ULL; }
  LkTcState *st = ctx->st;
  lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) { return (LkTypeChecker *)0ULL; }
  u64 max_rd = ctx->max_rec_depth;
  if (max_rd == 0ULL) { max_rd = LK_SF_V3_MAX_REC_DEPTH; }
  if (max_rd > LK_SF_V3HF_PROBE_MAX_REC_DEPTH) { max_rd = LK_SF_V3HF_PROBE_MAX_REC_DEPTH; }
  u64 fuel = ctx->fuel;
  if (fuel == 0ULL) { fuel = LK_SF_V3_FUEL; }
  if (fuel > LK_SF_V3HF_PROBE_MAX_FUEL) { fuel = LK_SF_V3HF_PROBE_MAX_FUEL; }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, max_rd, fuel, ctx->hooks);
  if ((u64)lctx != 0ULL) {
    lk_inc(lctx->head);
    tc->lctx.head = lctx->head;
    tc->lctx.num_indices = lctx->num_indices;
    tc->lctx.pool = lctx->pool;
  }
  return tc;
}

extern \"C\" u64 lk_sf_v3hf_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3hf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == 0ULL && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_v3hf_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3hf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == 0ULL && e0 == 0u) ? 7u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_v3hf_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3hf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return LK_TC_ERR; }
  u32 r = lk_tc_is_prop(tc, ty);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == LK_TC_ERR && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_v3hf_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3hf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return LK_TC_ERR; }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == LK_TC_ERR && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

/* Stage-3 high-fuel single-decl checker: safe opaque + `List`/`Array`-nested + 30-bit fuel cap. */
extern \"C\" u32 lk_sf_v3hf_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)st == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) { return 13u; }
  LkEnv *env = st->env;
  if (env->upstream_env != 0ULL) { return 13u; }
  u32 gd = lk_sf_v3_decl_depth_no_mdata(rt, decl, LK_SF_V3_MAX_EXPR_DEPTH);
  if (gd == 2u) { return 15u; }
  if (gd == 0u) { return 13u; }
  u32 s3 = lk_sf_v3o_check_std3_decl(rt, pool, env, decl);
  if (s3 == 2u) { return 15u; }
  if (s3 == 0u) { return 13u; }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL);
  if (ctx_raw == 0ULL) { return 15u; }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) { c0_mheap_free(&rt->mh, ctx_raw); return 15u; }
  u64 max_rd = LK_SF_V3_MAX_REC_DEPTH;
  u64 fuel = LK_SF_V3_FUEL;
  if (budget_packed != 0ULL) {
    u64 req_rd = budget_packed >> 32ULL;
    u64 req_fl = budget_packed & 0xFFFFFFFFULL;
    if (req_rd != 0ULL) {
      max_rd = (req_rd > LK_SF_V3HF_PROBE_MAX_REC_DEPTH) ? LK_SF_V3HF_PROBE_MAX_REC_DEPTH : req_rd;
    }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V3HF_PROBE_MAX_FUEL) ? LK_SF_V3HF_PROBE_MAX_FUEL : req_fl;
    }
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st; ctx->hooks = hooks;
  ctx->max_rec_depth = max_rd; ctx->fuel = fuel;
  ctx->last_err = 0u; ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_v3hf_ad_check;
  ops->ensure_sort_fn = lk_sf_v3hf_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v3hf_ad_is_prop;
  ops->is_def_eq_fn = lk_sf_v3hf_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v3n_add_inductive_budget;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u; ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, 1u, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3hf_check_decls_budget(
    LkRuntime *rt, LkEnv *env, u64 *decls, u64 n_decls, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL) { return 13u; }
  if (n_decls != 0ULL && (u64)decls == 0ULL) { return 13u; }
  if (env->upstream_env != 0ULL) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) { return 15u; }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, (BiPool *)0ULL, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw);
    return 15u;
  }
  u64 i = 0ULL;
  while (i < n_decls) {
    u32 rc = lk_sf_v3hf_check_decl_hooks(
        rt, (BiPool *)0ULL, st, decls[i], budget_packed, hooks);
    if (rc != 0u) {
      lk_tc_state_destroy(st);
      c0_mheap_free(&rt->mh, st_raw);
      return rc;
    }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  c0_mheap_free(&rt->mh, st_raw);
  return 0u;
}

extern \"C\" u32 lk_sf_v3hf_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v3hf_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3hf_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3hf_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u64 lk_sf_v3hf_run_arena_decoded(
    LkRuntime *rt, u8 *file_ptr, u64 file_len, u8 *trusted_mv_ptr,
    u64 *out_hits_ptr, u64 budget_packed) {
  u64 ab_raw = c0_mheap_malloc(&rt->mh, 88ULL);
  if (ab_raw == 0ULL) { return 15ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)ab_raw;
  ab->decls = (u64 *)0ULL; ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL;
  ab->mv.res_ok_head = 0ULL; ab->mv.prod_mk_head = 0ULL;
  ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u; ab->mv._pad = 0u;
  u32 drc = lk_sf_v3o_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) { c0_mheap_free(&rt->mh, ab_raw); return (u64)drc; }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    rc = lk_sf_v3hf_check_file_mode_v_budget(
        rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    lk_sf_free_mode_v_spec(rt, &ab->mv);
  } else {
    rc = lk_sf_v3hf_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v3hf_check_arena_native(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 trusted_mv_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) { return 15ULL; }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 rc = lk_sf_v3hf_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

/* Flagship Stage-3 high-fuel entrypoint (default `(128, 256)`, probe `<= 0x3FFFFFFF`). */
extern \"C\" u64 lk_sf_v3hf_check_single_file_std3_budget(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 out_hits_ptr, u64 budget_packed) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) { return 15ULL; }
  u64 mv_len = lk_sf_v2_builtin_mv_len();
  u64 mv_ptr = (mv_len != 0ULL) ? lk_sf_v2_builtin_mv_ptr() : 0ULL;
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 rc = lk_sf_v3hf_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

extern \"C\" u64 lk_sf_v3hf_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v3hf_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 2. Acyclic Module Packaging (Zero Edits to Earlier Stage-3 Files, Zero Duplicate Symbols!) -/

/-- Newly authored `13` Stage-3 high-fuel functions (`lk_sf_v3hf_*`). -/
@[expose] def lkSfV3HighFuelOwn_fns : List Fn :=
  lkSfV3HighFuelEntrySrc_fns

/-- Exact external callees of `lkSfV3HighFuelOwn_fns` resolved strictly from
`lkSfV3OpaqueFullMod.fns`. -/
@[expose] def lkSfV3HighFuelLayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3HighFuelOwn_fns lkSfV3OpaqueFullMod.fns)

/-- Acyclic `DirectCertGen`-compatible Stage-3 high-fuel top layer (`13` `lk_sf_v3hf_*` fns). -/
@[expose] def lkSfV3HighFuelLayerMod : LeanQbe.T.Module :=
  { fns := lkSfV3HighFuelOwn_fns, externs := lkSfV3HighFuelLayerExterns, exits := [] }

/-- Complete self-contained Stage-3 high-fuel safe-opaque + `List`/`Array`-nested single-file
Lean 4.38.0 kernel module (`0` externs, `0` `UpstreamEnv`, ZERO `Env/Inductive*`, `0` `.exit`). -/
@[expose] def lkSfV3HighFuelFullMod : LeanQbe.T.Module :=
  { lkSfV3OpaqueFullMod with
    fns := lkSfV3OpaqueFullMod.fns ++ lkSfV3HighFuelOwn_fns }

/-- Complete self-contained Stage-3 high-fuel kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV3HighFuelFullSwarMod : LeanQbe.T.Module :=
  { lkSfV3OpaqueFullSwarMod with
    fns := lkSfV3OpaqueFullSwarMod.fns ++ lkSfV3HighFuelOwn_fns }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV3HighFuelFullMod`. -/
@[expose] def lkSfV3HighFuelFullModWithRodata (tableSym : Sym)
    (entries : List NativeBinTableEntry) : LeanQbe.T.Module :=
  { lkSfV3HighFuelFullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Public Stage-3 high-fuel entrypoints exported by `lkSfV3HighFuelFullMod`. -/
@[expose] def lkSfV3HighFuelPublicSyms : List String :=
  [ "lk_sf_v3hf_alloc_tc", "lk_sf_v3hf_ad_check", "lk_sf_v3hf_ad_ensure_sort"
  , "lk_sf_v3hf_ad_is_prop", "lk_sf_v3hf_ad_is_def_eq", "lk_sf_v3hf_check_decl_hooks"
  , "lk_sf_v3hf_check_decls_budget", "lk_sf_v3hf_check_file_from_empty_budget"
  , "lk_sf_v3hf_check_file_mode_v_budget", "lk_sf_v3hf_run_arena_decoded"
  , "lk_sf_v3hf_check_arena_native", "lk_sf_v3hf_check_single_file_std3_budget"
  , "lk_sf_v3hf_check_single_file_std3" ]

end

/-! ## 3. Compile-Time Structural, Zero-Duplicate, & Acyclic DAG Guards -/

#guard lkSfV3HighFuelEntrySrc_fns.length == 13
#guard lkSfV3HighFuelOwn_fns.length == 13
#guard lkSfV3HighFuelFullMod.rodata.all RodataDef.alignOk
#guard (lkSfV3HighFuelFullMod.rodata.map RodataDef.name).eraseDups.length ==
  lkSfV3HighFuelFullMod.rodata.length
#guard lkSfV3HighFuelOwn_fns.all Fn.noStackAlloc
#guard lkSfV3HighFuelOwn_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3HighFuelFullMod.fns.all Fn.noStackAlloc
#guard lkSfV3HighFuelFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV3HighFuelFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV3HighFuelFullMod.exits == []
#guard lkSfV3HighFuelFullSwarMod.exits == []
#guard lkSfV3HighFuelFullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" &&
  !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV3HighFuelFullMod.fns.map Fn.name).eraseDups.length ==
  lkSfV3HighFuelFullMod.fns.length
#guard (lkSfV3HighFuelFullSwarMod.fns.map Fn.name).eraseDups.length ==
  lkSfV3HighFuelFullSwarMod.fns.length
#guard lkSfV3HighFuelLayerMod.checkAcyclicTrie == true
#guard lkSfV3HighFuelLayerExterns.all (fun e =>
  (lkSfV3OpaqueFullMod.fns.map Fn.name).contains e.name)
#guard lkSfV3HighFuelPublicSyms.all (fun s =>
  (lkSfV3HighFuelFullMod.fns.map Fn.name).contains s)

/-! ## 4. Machine-Checked `Fn.Wf`, `checkAcyclicTrie`, & `Nodup` (`<= std3`, `#assert_std3`) -/

public section

/-- Every function in `lkSfV3HighFuelOwn_fns` is well-formed (`Fn.Wf`). -/
theorem lkSfV3HighFuelOwn_fns_wf : ∀ f ∈ lkSfV3HighFuelOwn_fns, f.Wf :=
  lkSfV3HighFuelEntrySrc_fns_wf

/-- Every function in `lkSfV3HighFuelFullMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV3HighFuelFullMod_wf : ∀ f ∈ lkSfV3HighFuelFullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3HighFuelFullMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3OpaqueFullMod_wf f h1
  · exact lkSfV3HighFuelOwn_fns_wf f h2

/-- Every function in `lkSfV3HighFuelFullSwarMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV3HighFuelFullSwarMod_wf : ∀ f ∈ lkSfV3HighFuelFullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3HighFuelFullSwarMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3OpaqueFullSwarMod_wf f h1
  · exact lkSfV3HighFuelOwn_fns_wf f h2

/-- The Stage-3 high-fuel top layer `lkSfV3HighFuelLayerMod` is machine-checked acyclic. -/
theorem lkSfV3HighFuelLayerMod_checkAcyclic : lkSfV3HighFuelLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

/-- All `13` newly authored Stage-3 high-fuel function names are pairwise distinct. -/
theorem lkSfV3HighFuelOwn_names_nodup : (lkSfV3HighFuelOwn_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV3HighFuelOwn_fns.map Fn.name) = true)

end

#assert_std3 lkSfV3HighFuelEntrySrc_fns_wf
#assert_std3 lkSfV3HighFuelOwn_fns_wf
#assert_std3 lkSfV3HighFuelFullMod_wf
#assert_std3 lkSfV3HighFuelFullSwarMod_wf
#assert_std3 lkSfV3HighFuelLayerMod_checkAcyclic
#assert_std3 lkSfV3HighFuelOwn_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
