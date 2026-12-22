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
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Safe-Opaque & `List`/`Array`-Nested Single-File Kernel (`SingleFile/KernelV3Opaque`)

100% standalone, arch-free (`0` ISA imports, `<= std3`) Stage-3 kernel module combining
unchanged `DecodeV3`, `KernelV3`, `SimpleInductV3`, and `SimpleInductV3Nested` into
`lkSfV3OpaqueFullMod`:
1. **Safe `LK_DECL_OPAQUE` Gate (`lk_sf_v3o_check_std3_decl`, matching `MR 144`
   `UnivV3SafeOpaqueWp.LkDeclStd3GateV3Ok` 1:1):**
   - Accepts `LK_DECL_OPAQUE` ONLY when `isUnsafe == 0`, `M = 0` (`no_mdata`) and `depth <= 512`
     (enforced by `lk_sf_v3_decl_depth_no_mdata`), not shadowing canonical `Eq`, `Iff`, `Nonempty`,
     `False`, or `Quot*`, and full TC typecheck (`type : Sort u`, `val : type`) via non-unfolding
     `add_opaque` (`LK_CINFO_OPAQUE`, `0` delta defeqs).
   - Rejects `isUnsafe != 0` opaques, ill-typed opaques, and `Quot*`/canonical-shadowing opaques
     with `rc != 0` and `leaked == 0`.
2. **Safe `List`/`Array`-Nested Inductives (`lk_sf_v3n_add_inductive_budget`):**
   - Routes `ops->add_inductive_fn` through `SimpleInductV3Nested` (`MR 141` `UnivV3NestedIndSem`),
     with default `(128, 256)` budgets and probe caps `(rec_depth <= 512, fuel <= 262144)` on
     normal decls (and `(128, 65536)` on inductives).
3. **Large-Closure `LKSF` v1/v2 Decoding (`lk_sf_v3o_decode_file`):**
   - Preserves `LKSF` v1 + `LKS2` v2 + 1-byte `IndFlags` validation verbatim while raising table
     caps (`<= 262144` names/levels/decls, `<= 2097152` exprs) so `1,514`-decl / `93,474`-expr
     (`1.15 MB`) and larger real repo closures decode with bounded memory and `leaked == 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque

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

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KernelV3Opaque leaked arch imports: {arch.toList}"

public section

/-! ## 1. Large-Closure `LKSF` v1/v2 Decoder (`lk_sf_v3o_decode_file`) -/

c0_header! "lk_sf_v3_opaque_dec.h" "
#ifndef LK_SF_V3_OPAQUE_DEC_H
#define LK_SF_V3_OPAQUE_DEC_H

#include \"lk_sf_decode_v3.h\"

#define LK_SF_V3O_MAX_TABLE_ITEMS 262144ULL
#define LK_SF_V3O_MAX_EXPR_ITEMS  2097152ULL

#endif
"

lk_c0! lkSfV3OpaqueDecSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_decl.h\"
#include \"lk_sf_v3_opaque_dec.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set(u64 o, u32 idx, u64 val);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 val);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_list_nil(void);
extern u32 lk_sf_cur_u8(LkSfCursor *c);
extern u32 lk_sf_cur_u32(LkSfCursor *c);
extern void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len);
extern void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
extern u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count);
extern u32 lk_sf_dec_names(LkRuntime *rt, LkSfCursor *c, u64 *names, u64 num_names);
extern u32 lk_sf_dec_levels(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u32 lk_sf_dec_exprs(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u64 lk_sf_dec_cval(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u64 lk_sf_dec_decl_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);
extern u64 lk_sf_v3_dec_decl_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl);

u64 lk_sf_v3o_dec_decl_one(LkRuntime *rt, LkSfCursor *c, LkSfDecTables *tbl, u32 is_v2) {
  if (c->pos < c->len && (u32)c->buf[c->pos] == LK_DECL_OPAQUE) {
    (void)lk_sf_cur_u8(c);
    u64 cv = lk_sf_dec_cval(rt, c, tbl);
    if (cv == 0ULL) { return 0ULL; }
    u64 vi = (u64)lk_sf_cur_u32(c);
    if (c->err != 0u || vi >= tbl->num_exprs) { (void)lk_dec(rt, cv); c->err = 1u; return 0ULL; }
    u32 iu = lk_sf_cur_u8(c);
    if (c->err != 0u || iu > 1u) { (void)lk_dec(rt, cv); c->err = 1u; return 0ULL; }
    u64 ov = lk_alloc_ctor(rt, 0u, 3u, 1u);
    if (ov == 0ULL) { (void)lk_dec(rt, cv); c->err = 2u; return 0ULL; }
    lk_inc(tbl->exprs[vi]);
    lk_ctor_set(ov, 0u, cv);
    lk_ctor_set(ov, 1u, tbl->exprs[vi]);
    lk_ctor_set(ov, 2u, lk_list_nil());
    lk_ctor_set_uint8(ov, (u32)LK_OPQVAL_IS_UNSAFE_OFF, (iu != 0u) ? 1u : 0u);
    u64 d = lk_alloc_ctor(rt, LK_DECL_OPAQUE, 1u, 0u);
    if (d == 0ULL) { (void)lk_dec(rt, ov); c->err = 2u; return 0ULL; }
    lk_ctor_set(d, 0u, ov);
    return d;
  }
  return (is_v2 != 0u) ? lk_sf_v3_dec_decl_one(rt, c, tbl) : lk_sf_dec_decl_one(rt, c, tbl);
}

u32 lk_sf_v3o_decode_file(
    LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n) {
  if ((u64)out_decls != 0ULL) { *out_decls = (u64 *)0ULL; }
  if ((u64)out_n != 0ULL) { *out_n = 0ULL; }
  if ((u64)rt == 0ULL || (u64)in_ptr == 0ULL || in_len < LK_SF_HDR_SIZE) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 80ULL);
  if (st_raw == 0ULL) { return 15u; }
  LkSfCursor *c = (LkSfCursor *)st_raw;
  LkSfDecTables *tbl = (LkSfDecTables *)(st_raw + 32ULL);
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
      n_names > LK_SF_V3O_MAX_TABLE_ITEMS || n_levels > LK_SF_V3O_MAX_TABLE_ITEMS ||
      n_exprs > LK_SF_V3O_MAX_EXPR_ITEMS || n_decls > LK_SF_V3O_MAX_TABLE_ITEMS) {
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

/-! ## 2. Safe-Opaque Gate, Budgeted TC Callbacks, & Stage-3 Unified Drivers (`lk_sf_v3o_*`) -/

lk_cpp0! lkSfV3OpaqueEntrySrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"

#define LK_SF_V3O_PROBE_MAX_REC_DEPTH 512ULL
#define LK_SF_V3O_PROBE_MAX_FUEL      262144ULL

extern \"C\" {
  u32 lk_sf_v3o_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u32 lk_sf_v3_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  u32 lk_sf_v3n_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u32 lk_sf_v2_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  u32 lk_opaque_val_is_unsafe(u64 v);
  u32 lk_sc_std_quot_tag(u64 nm);
  u32 lk_sc_name_is_str1(u64 nm, u64 sz, u64 w0, u64 w1);
  u64 lk_sf_v3_alloc_accel_blk(
      LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
}

/* Stage-3 budgeted TC allocator: default `(128, 256)`, probe caps `(512, 262144)`. */
extern \"C\" LkTypeChecker * lk_sf_v3o_alloc_tc(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) { return (LkTypeChecker *)0ULL; }
  LkTcState *st = ctx->st;
  lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) { return (LkTypeChecker *)0ULL; }
  u64 max_rd = ctx->max_rec_depth;
  if (max_rd == 0ULL) { max_rd = LK_SF_V3_MAX_REC_DEPTH; }
  if (max_rd > LK_SF_V3O_PROBE_MAX_REC_DEPTH) { max_rd = LK_SF_V3O_PROBE_MAX_REC_DEPTH; }
  u64 fuel = ctx->fuel;
  if (fuel == 0ULL) { fuel = LK_SF_V3_FUEL; }
  if (fuel > LK_SF_V3O_PROBE_MAX_FUEL) { fuel = LK_SF_V3O_PROBE_MAX_FUEL; }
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

extern \"C\" u64 lk_sf_v3o_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3o_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == 0ULL && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_v3o_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3o_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == 0ULL && e0 == 0u) ? 7u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_v3o_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3o_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return LK_TC_ERR; }
  u32 r = lk_tc_is_prop(tc, ty);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == LK_TC_ERR && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_v3o_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3o_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return LK_TC_ERR; }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == LK_TC_ERR && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc);
  return r;
}

/* Stage-3 `<= std3` + safe-opaque gate matching `MR 144` `UnivV3SafeOpaqueWp.LkDeclStd3GateV3Ok`
   1:1 (`isUnsafe == 0`, non-`Quot*`, non-`Eq`/`Iff`/`Nonempty`/`False`; all other decls delegated
   verbatim to `lk_sf_v2_check_std3_decl`). */
extern \"C\" u32 lk_sf_v3o_check_std3_decl(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL) { return 0u; }
  if (lk_is_scalar(decl) == 0u && lk_decl_kind(decl) == LK_DECL_OPAQUE) {
    u64 v = lk_ctor_get(decl, 0u);
    if (v == 0ULL || lk_is_scalar(v) != 0u || lk_opaque_val_is_unsafe(v) != 0u) {
      return 0u;
    }
    u64 cval = lk_ctor_get(v, 0u);
    if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
    u64 nm = lk_ctor_get(cval, 0u);
    if (lk_sc_std_quot_tag(nm) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 3ULL, 0x0000000000007145ULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 4ULL, 0x0000000000666649ULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 9ULL, 0x7974706D656E6F4EULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 6ULL, 0x00000065736C6146ULL, 0ULL) != 0u) { return 0u; }
    return 1u;
  }
  return lk_sf_v2_check_std3_decl(rt, pool, env, decl);
}

/* Stage-3 single-decl checker with safe `LK_DECL_OPAQUE` + `List`/`Array`-nested inductives and
   budgeted TC propagation (default `(128, 256)`, probe caps `(512, 262144)`). */
extern \"C\" u32 lk_sf_v3o_check_decl_hooks(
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
      max_rd = (req_rd > LK_SF_V3O_PROBE_MAX_REC_DEPTH) ? LK_SF_V3O_PROBE_MAX_REC_DEPTH : req_rd;
    }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V3O_PROBE_MAX_FUEL) ? LK_SF_V3O_PROBE_MAX_FUEL : req_fl;
    }
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st; ctx->hooks = hooks;
  ctx->max_rec_depth = max_rd; ctx->fuel = fuel;
  ctx->last_err = 0u; ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_v3o_ad_check;
  ops->ensure_sort_fn = lk_sf_v3o_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v3o_ad_is_prop;
  ops->is_def_eq_fn = lk_sf_v3o_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v3n_add_inductive_budget;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u; ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, 1u, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3o_check_decls_budget(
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
    u32 rc = lk_sf_v3o_check_decl_hooks(rt, (BiPool *)0ULL, st, decls[i], budget_packed, hooks);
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

extern \"C\" u32 lk_sf_v3o_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v3o_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3o_check_file_mode_v_with_jit(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    LkSfJitExecCb jit_exec_fn, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, jit_exec_fn, 0ULL);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3o_check_file_from_empty_budget(rt, decls, n_decls, 0ULL, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u32 lk_sf_v3o_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3o_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u64 lk_sf_v3o_run_arena_decoded(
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
    rc = lk_sf_v3o_check_file_mode_v_budget(
        rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    lk_sf_free_mode_v_spec(rt, &ab->mv);
  } else {
    rc = lk_sf_v3o_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v3o_check_arena_native(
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
  u64 rc = lk_sf_v3o_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

/* Flagship Stage-3 safe-opaque + `List`/`Array`-nested single-file entrypoint. */
extern \"C\" u64 lk_sf_v3o_check_single_file_std3_budget(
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
  u64 rc = lk_sf_v3o_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

extern \"C\" u64 lk_sf_v3o_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v3o_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 3. Acyclic Module Packaging (Zero Edits to V2/V3/Budget, Zero Duplicate Symbols!) -/

/-- Layer-3b with `SimpleInductV2` (`32` fns) replaced in topological order by
`SimpleInductV3Nested` (`53` fns), giving `108 - 32 + 53 = 129` fns. -/
@[expose] def lkSfV3OpaqueAdLayer_fns : List Fn :=
  lkSfV3NestedInd_fns ++ lkSfV2AdLayer_fns.drop lkSfV2SimpleInd_fns.length

/-- Newly authored `17` Stage-3 safe-opaque functions (`2` decoder + `15` TC/gate/drivers). -/
@[expose] def lkSfV3OpaqueOwn_fns : List Fn :=
  lkSfV3OpaqueDecSrc_fns ++ lkSfV3OpaqueEntrySrc_fns

/-- Exact external callees of `lkSfV3OpaqueOwn_fns` resolved strictly from Layers 1..3b + V3. -/
@[expose] def lkSfV3OpaqueLayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3OpaqueOwn_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV3OpaqueAdLayer_fns ++ lkSfV3OwnGlue_fns))

/-- Acyclic `DirectCertGen`-compatible Stage-3 safe-opaque top layer (`17` `lk_sf_v3o_*` fns). -/
@[expose] def lkSfV3OpaqueLayerMod : LeanQbe.T.Module :=
  { fns := lkSfV3OpaqueOwn_fns, externs := lkSfV3OpaqueLayerExterns, exits := [] }

/-- Complete self-contained Stage-3 safe-opaque + `List`/`Array`-nested single-file Lean 4.38.0
kernel module (`0` externs, `0` `UpstreamEnv`, ZERO `Env/Inductive*`, `0` `.exit`/`stackalloc`). -/
@[expose] def lkSfV3OpaqueFullMod : LeanQbe.T.Module :=
  { fns := lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV3OpaqueAdLayer_fns ++ lkSfV3OwnGlue_fns ++
           lkSfV3OpaqueOwn_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Complete self-contained Stage-3 safe-opaque + nested kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV3OpaqueFullSwarMod : LeanQbe.T.Module :=
  { fns := lkSfRtLiveSwar_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV3OpaqueAdLayer_fns ++ lkSfV3OwnGlue_fns ++
           lkSfV3OpaqueOwn_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV3OpaqueFullMod`. -/
@[expose] def lkSfV3OpaqueFullModWithRodata (tableSym : Sym) (entries : List NativeBinTableEntry) :
    LeanQbe.T.Module :=
  { lkSfV3OpaqueFullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Public Stage-3 safe-opaque + nested entrypoints exported by `lkSfV3OpaqueFullMod`. -/
@[expose] def lkSfV3OpaquePublicSyms : List String :=
  [ "lk_sf_v3o_decode_file", "lk_sf_v3o_check_std3_decl"
  , "lk_sf_v3n_add_inductive_budget", "lk_sf_v3o_check_decl_hooks"
  , "lk_sf_v3o_check_decls_budget", "lk_sf_v3o_check_file_from_empty_budget"
  , "lk_sf_v3o_check_file_mode_v_with_jit", "lk_sf_v3o_check_file_mode_v_budget"
  , "lk_sf_v3o_run_arena_decoded", "lk_sf_v3o_check_arena_native"
  , "lk_sf_v3o_check_single_file_std3_budget", "lk_sf_v3o_check_single_file_std3" ]

end

/-! ## 4. Compile-Time Structural, Zero-Duplicate, & Acyclic DAG Guards -/

#guard lkSfV3OpaqueDecSrc_fns.length == 2
#guard lkSfV3OpaqueEntrySrc_fns.length == 15
#guard lkSfV3OpaqueOwn_fns.length == 17
#guard lkSfV3OpaqueAdLayer_fns.length == 129
#guard lkSfV3OpaqueFullMod.rodata.all RodataDef.alignOk
#guard (lkSfV3OpaqueFullMod.rodata.map RodataDef.name).eraseDups.length ==
  lkSfV3OpaqueFullMod.rodata.length
#guard lkSfV3OpaqueOwn_fns.all Fn.noStackAlloc
#guard lkSfV3OpaqueOwn_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3OpaqueFullMod.fns.all Fn.noStackAlloc
#guard lkSfV3OpaqueFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV3OpaqueFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV3OpaqueFullMod.exits == []
#guard lkSfV3OpaqueFullSwarMod.exits == []
#guard lkSfV3OpaqueFullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" &&
  !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV3OpaqueFullMod.fns.map Fn.name).eraseDups.length == lkSfV3OpaqueFullMod.fns.length
#guard (lkSfV3OpaqueFullSwarMod.fns.map Fn.name).eraseDups.length ==
  lkSfV3OpaqueFullSwarMod.fns.length
#guard lkSfV3OpaqueLayerMod.checkAcyclicTrie == true
#guard lkSfV3OpaqueLayerExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfV3DecSrc_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name ||
  (lkSfV2NbHelper_fns.map Fn.name).contains e.name ||
  (lkSfV3OpaqueAdLayer_fns.map Fn.name).contains e.name ||
  (lkSfV3OwnGlue_fns.map Fn.name).contains e.name)
#guard lkSfV3OpaquePublicSyms.all (fun s => (lkSfV3OpaqueFullMod.fns.map Fn.name).contains s)

/-! ## 5. Machine-Checked `Fn.Wf`, `checkAcyclicTrie`, & `Nodup` (`<= std3`, `#assert_std3`) -/

public section

theorem lkSfV3OpaqueDecSrc_fns_wf : ∀ f ∈ lkSfV3OpaqueDecSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3OpaqueDecSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact lk_sf_v3o_dec_decl_one_wf
  · exact lk_sf_v3o_decode_file_wf

theorem lkSfV3OpaqueOwn_fns_wf : ∀ f ∈ lkSfV3OpaqueOwn_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3OpaqueOwn_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3OpaqueDecSrc_fns_wf f h1
  · exact lkSfV3OpaqueEntrySrc_fns_wf f h2

theorem lkSfV3OpaqueAdLayer_fns_wf : ∀ f ∈ lkSfV3OpaqueAdLayer_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3OpaqueAdLayer_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3NestedInd_fns_wf f h1
  · exact lkSfV2AdLayer_fns_wf f (List.mem_of_mem_drop h2)

theorem lkSfV3OpaqueFullMod_wf : ∀ f ∈ lkSfV3OpaqueFullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3OpaqueFullMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact lkSfRtLive_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2
  · exact lkSfAccHook_fns_wf f h3
  · exact lkSfTcEngine_fns_wf f h4
  · exact lkSfV2NbHelper_fns_wf f h5
  · exact lkSfV3OpaqueAdLayer_fns_wf f h6
  · exact lkSfV3OwnGlue_fns_wf f h7
  · exact lkSfV3OpaqueOwn_fns_wf f h8

theorem lkSfV3OpaqueFullSwarMod_wf : ∀ f ∈ lkSfV3OpaqueFullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3OpaqueFullSwarMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact lkSfRtLiveSwar_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2
  · exact lkSfAccHook_fns_wf f h3
  · exact lkSfTcEngine_fns_wf f h4
  · exact lkSfV2NbHelper_fns_wf f h5
  · exact lkSfV3OpaqueAdLayer_fns_wf f h6
  · exact lkSfV3OwnGlue_fns_wf f h7
  · exact lkSfV3OpaqueOwn_fns_wf f h8

theorem lkSfV3OpaqueLayerMod_checkAcyclic : lkSfV3OpaqueLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV3OpaqueOwn_names_nodup : (lkSfV3OpaqueOwn_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV3OpaqueOwn_fns.map Fn.name) = true)

end

#assert_std3 lkSfV3OpaqueDecSrc_fns_wf
#assert_std3 lkSfV3OpaqueEntrySrc_fns_wf
#assert_std3 lkSfV3OpaqueOwn_fns_wf
#assert_std3 lkSfV3OpaqueAdLayer_fns_wf
#assert_std3 lkSfV3OpaqueFullMod_wf
#assert_std3 lkSfV3OpaqueFullSwarMod_wf
#assert_std3 lkSfV3OpaqueLayerMod_checkAcyclic
#assert_std3 lkSfV3OpaqueOwn_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
