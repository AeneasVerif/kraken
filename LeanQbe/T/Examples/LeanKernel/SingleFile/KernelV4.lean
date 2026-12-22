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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 Single-File Kernel (`SingleFile/KernelV4`) — Big Single + 2-Type Mutual Inductives

100% additive, architecture-free (`0` ISA imports, `0` edits to `KernelV2`/`KernelV3`/
`KernelV3Opaque`/`KernelV3HighFuel`/`SimpleInductV2`/`V3`/`V3Nested`, `0` stack allocations,
`<= 6` args/fn, acyclic call DAG, `0` Layer-3a `Inductive` dependencies) Stage-4 single-file
Lean `4.38.0` kernel wiring `SimpleInductV4` (`lk_sf_v4_add_inductive_budget`) into
`KernelV3HighFuel`:

- Reuses `lk_sf_v3hf_ad_*` (`rec_depth <= 512`, `fuel <= 0x3FFFFFFF`, default `(128, 256)`),
  `lk_sf_v3o_check_std3_decl` (`<= std3` + safe `LK_DECL_OPAQUE`), `lk_sf_v3_decl_depth_no_mdata`
  (`M = 0`, depth `<= 512`), `lk_sf_v3_alloc_accel_blk` (Mode-V/NativeBin), and `leaked == 0`.
- Adds `lk_sf_v4_decode_file` (same `LKSF` v1/v2 wire format via `lk_sf_v3o_dec_decl_one`, with
  table bounds raised to `4,194,304` names/levels/decls and `67,108,864` exprs for `83k+`-decl
  closures).
- Routes `ops->add_inductive_fn = lk_sf_v4_add_inductive_budget`, unlocking `LeanQbe.T.OpCode`
  (`76` ctors), `FullHdr` (`141` fields), all `18` Kissat invariant structures (`np <= 30`),
  safe `List`/`Array`-nested inductives, and all `5` 2-type mutual inductives (`SigTrie`, `Expr`,
  `TFlat`, `Wf`, `Wf.below`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KernelV4 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Large-Closure `LKSF` v1/v2 Decoder (`lk_sf_v4_decode_file`) -/

lk_cpp0! lkSfV4DecSrc "
#include \"lk_sf_v3.hpp\"

#define LK_SF_MAGIC               0x46534B4Cu
#define LK_SF_V2_MAGIC            0x32534B4Cu
#define LK_SF_HDR_SIZE            20ULL
#define LK_SF_V4_MAX_TABLE_ITEMS  4194304ULL
#define LK_SF_V4_MAX_EXPR_ITEMS   67108864ULL

struct LkSfV4Cursor {
  u8  *buf;
  u64  len;
  u64  pos;
  u32  err;
  u32  _pad;
};

struct LkSfV4DecTables {
  u64 *names;
  u64  num_names;
  u64 *levels;
  u64  num_levels;
  u64 *exprs;
  u64  num_exprs;
};

extern \"C\" {
  u32 lk_sf_cur_u32(LkSfV4Cursor *c);
  void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count);
  u32 lk_sf_dec_names(LkRuntime *rt, LkSfV4Cursor *c, u64 *names, u64 num_names);
  u32 lk_sf_dec_levels(LkRuntime *rt, LkSfV4Cursor *c, LkSfV4DecTables *tbl);
  u32 lk_sf_dec_exprs(LkRuntime *rt, LkSfV4Cursor *c, LkSfV4DecTables *tbl);
  u64 lk_sf_v3o_dec_decl_one(LkRuntime *rt, LkSfV4Cursor *c, LkSfV4DecTables *tbl, u32 is_v2);
}

/* Stage-4 large-closure `LKSF` v1/v2 decoder (`<= 4M` names/levels/decls, `<= 64M` exprs). */
extern \"C\" u32 lk_sf_v4_decode_file(
    LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n) {
  if ((u64)out_decls != 0ULL) { *out_decls = (u64 *)0ULL; }
  if ((u64)out_n != 0ULL) { *out_n = 0ULL; }
  if ((u64)rt == 0ULL || (u64)in_ptr == 0ULL || in_len < LK_SF_HDR_SIZE) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 80ULL);
  if (st_raw == 0ULL) { return 15u; }
  LkSfV4Cursor *c = (LkSfV4Cursor *)st_raw;
  LkSfV4DecTables *tbl = (LkSfV4DecTables *)(st_raw + 32ULL);
  c->buf = in_ptr; c->len = in_len; c->pos = 0ULL; c->err = 0u; c->_pad = 0u;
  tbl->names = (u64 *)0ULL; tbl->num_names = 0ULL;
  tbl->levels = (u64 *)0ULL; tbl->num_levels = 0ULL;
  tbl->exprs = (u64 *)0ULL; tbl->num_exprs = 0ULL;
  u32 magic = lk_sf_cur_u32(c);
  u64 n_names = (u64)lk_sf_cur_u32(c);
  u64 n_levels = (u64)lk_sf_cur_u32(c);
  u64 n_exprs = (u64)lk_sf_cur_u32(c);
  u64 n_decls = (u64)lk_sf_cur_u32(c);
  u32 is_v2 = (magic == LK_SF_V2_MAGIC) ? 1u : 0u;
  if (c->err != 0u || (magic != LK_SF_MAGIC && is_v2 == 0u) ||
      n_names > LK_SF_V4_MAX_TABLE_ITEMS || n_levels > LK_SF_V4_MAX_TABLE_ITEMS ||
      n_exprs > LK_SF_V4_MAX_EXPR_ITEMS || n_decls > LK_SF_V4_MAX_TABLE_ITEMS) {
    c0_mheap_free(&rt->mh, st_raw);
    return 13u;
  }
  tbl->num_names = n_names; tbl->num_levels = n_levels; tbl->num_exprs = n_exprs;
  if (n_names > 0ULL) {
    tbl->names = lk_sf_alloc_zero_u64s(rt, n_names);
    if ((u64)tbl->names == 0ULL) { c0_mheap_free(&rt->mh, st_raw); return 15u; }
  }
  if (n_levels > 0ULL) {
    tbl->levels = lk_sf_alloc_zero_u64s(rt, n_levels);
    if ((u64)tbl->levels == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  if (n_exprs > 0ULL) {
    tbl->exprs = lk_sf_alloc_zero_u64s(rt, n_exprs);
    if ((u64)tbl->exprs == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u64 *decls = (u64 *)0ULL;
  if (n_decls > 0ULL) {
    decls = lk_sf_alloc_zero_u64s(rt, n_decls);
    if ((u64)decls == 0ULL) {
      lk_sf_free_obj_array(rt, tbl->exprs, n_exprs);
      lk_sf_free_obj_array(rt, tbl->levels, n_levels);
      lk_sf_free_obj_array(rt, tbl->names, n_names);
      c0_mheap_free(&rt->mh, st_raw);
      return 15u;
    }
  }
  u32 ok = lk_sf_dec_names(rt, c, tbl->names, n_names);
  if (ok != 0u) { ok = lk_sf_dec_levels(rt, c, tbl); }
  if (ok != 0u) { ok = lk_sf_dec_exprs(rt, c, tbl); }
  u64 di = 0ULL;
  while (ok != 0u && di < n_decls) {
    u64 d = lk_sf_v3o_dec_decl_one(rt, c, tbl, is_v2);
    if (d == 0ULL) { ok = 0u; break; }
    decls[di] = d;
    di = di + 1ULL;
  }
  if (ok != 0u && c->pos != c->len) { c->err = 1u; ok = 0u; }
  u32 err = c->err;
  lk_sf_v3_free_obj_array_rev(rt, tbl->exprs, n_exprs);
  lk_sf_v3_free_obj_array_rev(rt, tbl->levels, n_levels);
  lk_sf_v3_free_obj_array_rev(rt, tbl->names, n_names);
  c0_mheap_free(&rt->mh, st_raw);
  if (ok == 0u) {
    lk_sf_v3_free_obj_array_rev(rt, decls, n_decls);
    return (err == 2u) ? 15u : 13u;
  }
  if ((u64)out_decls != 0ULL) { *out_decls = decls; }
  if ((u64)out_n != 0ULL) { *out_n = n_decls; }
  return 0u;
}
"

/-! ## 2. Stage-4 Unified Drivers Wiring `lk_sf_v4_add_inductive_budget` (`lk_sf_v4_*`) -/

lk_cpp0! lkSfV4EntrySrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"

#define LK_SF_V4_PROBE_MAX_REC_DEPTH 512ULL
#define LK_SF_V4_PROBE_MAX_FUEL      1073741823ULL

extern \"C\" {
  u32 lk_sf_v4_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  u32 lk_sf_v3o_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u32 lk_sf_v3_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  u64 lk_sf_v3hf_ad_check(
      void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_sf_v3hf_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_sf_v3hf_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_sf_v3hf_ad_is_def_eq(
      void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_sf_v4_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u64 lk_sf_v3_alloc_accel_blk(
      LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
}

/* Stage-4 single-decl checker: safe opaque + `List`/`Array`-nested + big single + 2-type mutual
   inductives + 30-bit fuel cap (`<= 0x3FFFFFFF`, `rec_depth <= 512`, default `(128, 256)`). */
extern \"C\" u32 lk_sf_v4_check_decl_hooks(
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
      max_rd = (req_rd > LK_SF_V4_PROBE_MAX_REC_DEPTH) ? LK_SF_V4_PROBE_MAX_REC_DEPTH : req_rd;
    }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V4_PROBE_MAX_FUEL) ? LK_SF_V4_PROBE_MAX_FUEL : req_fl;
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
  ops->add_inductive_fn = lk_sf_v4_add_inductive_budget;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u; ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, 1u, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v4_check_decls_budget(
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
    u32 rc = lk_sf_v4_check_decl_hooks(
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

extern \"C\" u32 lk_sf_v4_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v4_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v4_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v4_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u64 lk_sf_v4_run_arena_decoded(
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
  u32 drc = lk_sf_v4_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) { c0_mheap_free(&rt->mh, ab_raw); return (u64)drc; }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    rc = lk_sf_v4_check_file_mode_v_budget(
        rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    lk_sf_free_mode_v_spec(rt, &ab->mv);
  } else {
    rc = lk_sf_v4_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v4_check_arena_native(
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
  u64 rc = lk_sf_v4_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

/* Flagship Stage-4 entrypoint (default `(128, 256)`, probe `(512, 0x3FFFFFFF)`). */
extern \"C\" u64 lk_sf_v4_check_single_file_std3_budget(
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
  u64 rc = lk_sf_v4_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

extern \"C\" u64 lk_sf_v4_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v4_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 3. Acyclic Module Packaging (Zero Edits to Earlier Files, Zero Duplicate Symbols!) -/

/-- Newly authored `9` Stage-4 driver functions (`1` decoder + `8` `lk_sf_v4_*` drivers). -/
@[expose] def lkSfV4Own_fns : List Fn :=
  lkSfV4DecSrc_fns ++ lkSfV4EntrySrc_fns

/-- Combined `34` new Stage-4 functions (`25` `SimpleInductV4` + `9` `KernelV4`). -/
@[expose] def lkSfV4Delta_fns : List Fn :=
  lkSfSimpleInductV4Src_fns ++ lkSfV4Own_fns

/-- Exact external callees of `lkSfV4Delta_fns` resolved strictly from
`lkSfV3HighFuelFullMod.fns`. -/
@[expose] def lkSfV4LayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV4Delta_fns lkSfV3HighFuelFullMod.fns)

/-- Acyclic `DirectCertGen`-compatible Stage-4 delta layer (`34` fns). -/
@[expose] def lkSfV4LayerMod : LeanQbe.T.Module :=
  { fns := lkSfV4Delta_fns, externs := lkSfV4LayerExterns, exits := [] }

/-- Complete self-contained Stage-4 single-file Lean `4.38.0` kernel module (`0` externs,
`0` `UpstreamEnv`, ZERO `Env/Inductive*`, `0` `.exit`). -/
@[expose] def lkSfV4FullMod : LeanQbe.T.Module :=
  { lkSfV3HighFuelFullMod with
    fns := lkSfV3HighFuelFullMod.fns ++ lkSfV4Delta_fns }

/-- Complete self-contained Stage-4 kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV4FullSwarMod : LeanQbe.T.Module :=
  { lkSfV3HighFuelFullSwarMod with
    fns := lkSfV3HighFuelFullSwarMod.fns ++ lkSfV4Delta_fns }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV4FullMod`. -/
@[expose] def lkSfV4FullModWithRodata (tableSym : Sym)
    (entries : List NativeBinTableEntry) : LeanQbe.T.Module :=
  { lkSfV4FullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Public Stage-4 entrypoints exported by `lkSfV4FullMod`. -/
@[expose] def lkSfV4PublicSyms : List String :=
  [ "lk_sf_v4_decode_file"
  , "lk_sf_v4_add_big_inductive_budget", "lk_sf_v4_add_mut2_inductive_budget"
  , "lk_sf_v4_add_inductive_budget", "lk_sf_v4_check_decl_hooks"
  , "lk_sf_v4_check_decls_budget", "lk_sf_v4_check_file_from_empty_budget"
  , "lk_sf_v4_check_file_mode_v_budget", "lk_sf_v4_run_arena_decoded"
  , "lk_sf_v4_check_arena_native", "lk_sf_v4_check_single_file_std3_budget"
  , "lk_sf_v4_check_single_file_std3" ]

end

/-! ## 4. Compile-Time Structural, Zero-Duplicate, & Acyclic DAG Guards -/

#guard lkSfV4DecSrc_fns.length == 1
#guard lkSfV4EntrySrc_fns.length == 8
#guard lkSfV4Own_fns.length == 9
#guard lkSfV4Delta_fns.length == 34
#guard lkSfV4FullMod.rodata.all RodataDef.alignOk
#guard (lkSfV4FullMod.rodata.map RodataDef.name).eraseDups.length ==
  lkSfV4FullMod.rodata.length
#guard lkSfV4Own_fns.all Fn.noStackAlloc
#guard lkSfV4Own_fns.all (fun f => f.as.length <= 6)
#guard lkSfV4FullMod.fns.all Fn.noStackAlloc
#guard lkSfV4FullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV4FullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV4FullMod.exits == []
#guard lkSfV4FullSwarMod.exits == []
#guard lkSfV4FullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" &&
  !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV4FullMod.fns.map Fn.name).eraseDups.length == lkSfV4FullMod.fns.length
#guard (lkSfV4FullSwarMod.fns.map Fn.name).eraseDups.length == lkSfV4FullSwarMod.fns.length
#guard lkSfV4LayerMod.checkAcyclicTrie == true
#guard lkSfV4LayerExterns.all (fun e =>
  (lkSfV3HighFuelFullMod.fns.map Fn.name).contains e.name)
#guard lkSfV4PublicSyms.all (fun s =>
  (lkSfV4FullMod.fns.map Fn.name).contains s)

/-! ## 5. Machine-Checked `Fn.Wf`, `checkAcyclicTrie`, & `Nodup` (`<= std3`, `#assert_std3`) -/

public section

/-- Every function in `lkSfV4Own_fns` is well-formed (`Fn.Wf`). -/
theorem lkSfV4Own_fns_wf : ∀ f ∈ lkSfV4Own_fns, f.Wf := by
  intro f hf
  simp only [lkSfV4Own_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV4DecSrc_fns_wf f h1
  · exact lkSfV4EntrySrc_fns_wf f h2

/-- Every function in `lkSfV4Delta_fns` is well-formed (`Fn.Wf`). -/
theorem lkSfV4Delta_fns_wf : ∀ f ∈ lkSfV4Delta_fns, f.Wf := by
  intro f hf
  simp only [lkSfV4Delta_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfSimpleInductV4Src_fns_wf f h1
  · exact lkSfV4Own_fns_wf f h2

/-- Every function in `lkSfV4FullMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4FullMod_wf : ∀ f ∈ lkSfV4FullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV4FullMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3HighFuelFullMod_wf f h1
  · exact lkSfV4Delta_fns_wf f h2

/-- Every function in `lkSfV4FullSwarMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4FullSwarMod_wf : ∀ f ∈ lkSfV4FullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV4FullSwarMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3HighFuelFullSwarMod_wf f h1
  · exact lkSfV4Delta_fns_wf f h2

/-- The Stage-4 delta layer `lkSfV4LayerMod` is machine-checked acyclic. -/
theorem lkSfV4LayerMod_checkAcyclic : lkSfV4LayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

/-- All `34` newly authored Stage-4 function names are pairwise distinct. -/
theorem lkSfV4Delta_names_nodup : (lkSfV4Delta_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV4Delta_fns.map Fn.name) = true)

end

#assert_std3 lkSfV4DecSrc_fns_wf
#assert_std3 lkSfV4EntrySrc_fns_wf
#assert_std3 lkSfV4Own_fns_wf
#assert_std3 lkSfV4Delta_fns_wf
#assert_std3 lkSfV4FullMod_wf
#assert_std3 lkSfV4FullSwarMod_wf
#assert_std3 lkSfV4LayerMod_checkAcyclic
#assert_std3 lkSfV4Delta_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
