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
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Single-File Lean 4.38.0 Kernel Driver (`SingleFile/KernelV3`)

Standalone arch-free (`0` X64 / Arm64 imports, `<= std3`) V3 kernel extension built strictly on top
of unchanged `SingleFile/DecodeV3.lean`, `SingleFile/SimpleInductV2.lean`, and
`SingleFile/KernelV2.lean`:

1. **Backwards-Compatible `LKSF` v1 + v2 (`IndFlags`) Decoding:** routes decoding through
   `lk_sf_v3_decode_file` (`LKSF` v1 `"LKSF"` + v2 `"LKS2"` with 1-byte Lean 4.38 inductive flags
   passed to `lk_indtype_mk_flags` and checked by unchanged `lk_sf_v2_ad_add_inductive`).
2. **Stage-3 Finite Stack-Safe Bounds (`depth <= 512`, `rec_depth <= 128`, default `fuel = 256`):**
   `LK_SF_V3_MAX_EXPR_DEPTH = 512ULL` (`LK_V3_GUARD_STK_CAP = 1536ULL`, `M = 0`),
   `LK_SF_V3_MAX_REC_DEPTH = 128ULL`, default `LK_SF_V3_FUEL = 256ULL`, plus optional `*_budget`
   packed probe cap (`rec_depth <= 128`, `fuel <= LK_SF_V3_PROBE_MAX_FUEL = 65536ULL`) for exact
   `(fuel, rec_depth)` high-water mark measurement.
3. **Every V2 Security Gate Kept Intact:** reuses unchanged `lk_sf_v2_check_std3_decl`,
   `lk_sf_v2_accel_cb` (`evilBA` / `ByteArray.mk` pin + Mode-V + NativeBin), baked-in `.rodata`
   `mv_kissat` accessors, and `leaked == 0` arena teardown verification.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KernelV3 leaked arch imports: {arch.toList}"

public section

c0_header! "lk_sf_v3.hpp" "
#ifndef LK_SF_V3_HPP
#define LK_SF_V3_HPP

#include \"lk_sf_v2_ind.hpp\"

/* Stage-3 bounds: `depth <= 512`, `rec_depth <= 128`, default `fuel = 256`, probe `<= 65536`. */
#define LK_SF_V3_MAX_REC_DEPTH  128ULL
#define LK_SF_V3_FUEL           256ULL
#define LK_SF_V3_PROBE_MAX_FUEL 65536ULL
#define LK_SF_V3_MAX_EXPR_DEPTH 512ULL
#define LK_V3_GUARD_STK_CAP     1536ULL

#endif
"

/-! ## 1. V3 Read-Only Runtime Depth & Zero-MData Guards (`depth <= 512`, `M = 0`) -/

lk_cpp0! lkSfV3GuardSrc "
#include \"lk_sf_v3.hpp\"

extern \"C\" {
  u64 lk_cval_name(u64 cv);
  u64 lk_cval_lparams(u64 cv);
  u64 lk_cval_type(u64 cv);
  u64 lk_decl_val(u64 d);
  u64 lk_defn_val_value(u64 v);
  u64 lk_thm_val_value(u64 v);
  u64 lk_opaque_val_value(u64 v);
  u32 lk_sf_v2_name_depth_ok(u64 nm, u64 max_depth);
}

/* Iterative DFS guard: `depth <= max_depth` (up to `512`), zero `.mdata`, valid `Expr` tags. */
extern \"C\" u32 lk_sf_v3_expr_depth_no_mdata(LkRuntime *rt, u64 e, u64 max_depth) {
  if ((u64)rt == 0ULL || e == 0ULL || lk_is_scalar(e) != 0u) { return 0u; }
  u64 raw = c0_mheap_malloc(&rt->mh, LK_V3_GUARD_STK_CAP << 4ULL);
  if (raw == 0ULL) { return 2u; }
  u64 *stk = (u64 *)raw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 sp = 1ULL;
  u32 ok = 1u;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 cur = stk[sp << 1ULL];
    u64 dep = stk[(sp << 1ULL) + 1ULL];
    if (cur == 0ULL || lk_is_scalar(cur) != 0u || dep > max_depth) { ok = 0u; break; }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_MDATA || tag > LK_EXPR_PROJ) { ok = 0u; break; }
    if (tag == LK_EXPR_CONST || tag == LK_EXPR_FVAR || tag == LK_EXPR_MVAR) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) { ok = 0u; break; }
    } else if (tag == LK_EXPR_APP) {
      if (dep >= max_depth || sp + 2ULL > LK_V3_GUARD_STK_CAP) { ok = 0u; break; }
      u64 nd = dep + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(sp << 1ULL) + 1ULL] = nd;
      stk[(sp + 1ULL) << 1ULL] = lk_ctor_get(cur, 1u);
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = nd;
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) { ok = 0u; break; }
      if (dep >= max_depth || sp + 2ULL > LK_V3_GUARD_STK_CAP) { ok = 0u; break; }
      u64 nd = dep + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = nd;
      stk[(sp + 1ULL) << 1ULL] = lk_ctor_get(cur, 2u);
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = nd;
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LETE) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) { ok = 0u; break; }
      if (dep >= max_depth || sp + 3ULL > LK_V3_GUARD_STK_CAP) { ok = 0u; break; }
      u64 nd = dep + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = nd;
      stk[(sp + 1ULL) << 1ULL] = lk_ctor_get(cur, 2u);
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = nd;
      stk[(sp + 2ULL) << 1ULL] = lk_ctor_get(cur, 3u);
      stk[((sp + 2ULL) << 1ULL) + 1ULL] = nd;
      sp = sp + 3ULL;
    } else if (tag == LK_EXPR_PROJ) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) { ok = 0u; break; }
      if (dep >= max_depth || sp + 1ULL > LK_V3_GUARD_STK_CAP) { ok = 0u; break; }
      stk[sp << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(sp << 1ULL) + 1ULL] = dep + 1ULL;
      sp = sp + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, raw);
  return ok;
}

extern \"C\" u32 lk_sf_v3_cval_depth_no_mdata(LkRuntime *rt, u64 cval, u64 max_depth) {
  if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
  if (lk_sf_v2_name_depth_ok(lk_cval_name(cval), max_depth) == 0u) { return 0u; }
  u64 lps = lk_cval_lparams(cval);
  while (lk_is_scalar(lps) == 0u) {
    if (lps == 0ULL) { return 0u; }
    if (lk_sf_v2_name_depth_ok(lk_ctor_get(lps, 0u), max_depth) == 0u) { return 0u; }
    lps = lk_ctor_get(lps, 1u);
  }
  return lk_sf_v3_expr_depth_no_mdata(rt, lk_cval_type(cval), max_depth);
}

extern \"C\" u32 lk_sf_v3_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth) {
  if ((u64)rt == 0ULL || decl == 0ULL || max_depth == 0ULL) { return 0u; }
  if (decl == LK_DECL_QUOT) { return 1u; }
  if (lk_is_scalar(decl) != 0u) { return 0u; }
  u32 k = lk_decl_kind(decl);
  if (k == LK_DECL_AXIOM) {
    u64 v = lk_decl_val(decl);
    if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
    return lk_sf_v3_cval_depth_no_mdata(rt, lk_ctor_get(v, 0u), max_depth);
  }
  if (k == LK_DECL_DEFN || k == LK_DECL_THM || k == LK_DECL_OPAQUE) {
    u64 v = lk_decl_val(decl);
    if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
    u32 r1 = lk_sf_v3_cval_depth_no_mdata(rt, lk_ctor_get(v, 0u), max_depth);
    if (r1 != 1u) { return r1; }
    u64 val_e = (k == LK_DECL_DEFN) ? lk_defn_val_value(v)
      : ((k == LK_DECL_THM) ? lk_thm_val_value(v) : lk_opaque_val_value(v));
    return lk_sf_v3_expr_depth_no_mdata(rt, val_e, max_depth);
  }
  if (k == LK_DECL_MUTUAL_DEFN) {
    u64 vs = lk_decl_val(decl);
    while (lk_is_scalar(vs) == 0u) {
      if (vs == 0ULL) { return 0u; }
      u64 v = lk_ctor_get(vs, 0u);
      if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
      u32 r1 = lk_sf_v3_cval_depth_no_mdata(rt, lk_ctor_get(v, 0u), max_depth);
      if (r1 != 1u) { return r1; }
      u32 r2 = lk_sf_v3_expr_depth_no_mdata(rt, lk_defn_val_value(v), max_depth);
      if (r2 != 1u) { return r2; }
      vs = lk_ctor_get(vs, 1u);
    }
    return 1u;
  }
  if (k == LK_DECL_INDUCT) {
    u64 lps = lk_decl_induct_lparams(decl);
    while (lk_is_scalar(lps) == 0u) {
      if (lps == 0ULL) { return 0u; }
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(lps, 0u), max_depth) == 0u) { return 0u; }
      lps = lk_ctor_get(lps, 1u);
    }
    u64 ts = lk_decl_induct_types(decl);
    while (lk_is_scalar(ts) == 0u) {
      if (ts == 0ULL) { return 0u; }
      u64 it = lk_ctor_get(ts, 0u);
      if (it == 0ULL || lk_is_scalar(it) != 0u) { return 0u; }
      if (lk_sf_v2_name_depth_ok(lk_indtype_name(it), max_depth - 1ULL) == 0u) { return 0u; }
      u32 rt_ok = lk_sf_v3_expr_depth_no_mdata(rt, lk_indtype_type(it), max_depth);
      if (rt_ok != 1u) { return rt_ok; }
      u64 cs = lk_indtype_ctors(it);
      while (lk_is_scalar(cs) == 0u) {
        if (cs == 0ULL) { return 0u; }
        u64 cn = lk_ctor_get(cs, 0u);
        if (cn == 0ULL || lk_is_scalar(cn) != 0u) { return 0u; }
        if (lk_sf_v2_name_depth_ok(lk_ctor_decl_name(cn), max_depth) == 0u) { return 0u; }
        u32 ct_ok = lk_sf_v3_expr_depth_no_mdata(rt, lk_ctor_decl_type(cn), max_depth);
        if (ct_ok != 1u) { return ct_ok; }
        cs = lk_ctor_get(cs, 1u);
      }
      ts = lk_ctor_get(ts, 1u);
    }
    return 1u;
  }
  return 0u;
}
"

/-! ## 2. V3 `(128, 256)` TC Allocator & `LkAddDeclTcOps` Adapters (`lk_sf_v3_ad_*`) -/

lk_cpp0! lkSfV3AdCbSrc "
#include \"lk_sf_v3.hpp\"

extern \"C\" {
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
}

/* Stage-3 TC budgets: `rec_depth in [1, 128]`, default `fuel = 256`, probe cap `<= 65536`. */
extern \"C\" LkTypeChecker * lk_sf_v3_alloc_tc(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) { return (LkTypeChecker *)0ULL; }
  LkTcState *st = ctx->st;
  lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) { return (LkTypeChecker *)0ULL; }
  u64 max_rd = ctx->max_rec_depth;
  if (max_rd == 0ULL || max_rd > LK_SF_V3_MAX_REC_DEPTH) { max_rd = LK_SF_V3_MAX_REC_DEPTH; }
  u64 fuel = ctx->fuel;
  if (fuel == 0ULL) { fuel = LK_SF_V3_FUEL; }
  if (fuel > LK_SF_V3_PROBE_MAX_FUEL) { fuel = LK_SF_V3_PROBE_MAX_FUEL; }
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

extern \"C\" u64 lk_sf_v3_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_v3_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e);
  u32 err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 7u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_v3_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_prop(tc, ty);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return ret;
}

extern \"C\" u32 lk_sf_v3_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v3_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return ret;
}
"

/-! ## 3. V3 Unified Drivers & Flagship 1-Input `lk_sf_v3_check_single_file_std3` -/

lk_cpp0! lkSfV3EntrySrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"

struct LkSfV3AccelCtx {
  LkSfModeVCtx     *mctx;
  LkSfNativeBinCtx *nb_ctx;
};

static_assert(sizeof(LkSfV3AccelCtx) == 16ULL, \"LkSfV3AccelCtx must be 16 bytes\");
static_assert(offsetof(LkSfV3AccelCtx, mctx) == 0ULL, \"LkSfV3AccelCtx.mctx off\");
static_assert(offsetof(LkSfV3AccelCtx, nb_ctx) == 8ULL, \"LkSfV3AccelCtx.nb_ctx off\");

extern \"C\" {
  u32 lk_sf_v3_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u32 lk_sf_v3_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  u64 lk_sf_v3_ad_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_sf_v3_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_sf_v3_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_sf_v3_ad_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_sf_v2_ad_add_inductive(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u32 lk_sf_v2_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  u64 lk_sf_v2_accel_cb(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  LkSfNativeBinEntry *lk_sf_v2_native_bin_table_ptr(void);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
}

/* Stage-3 single-decl checker: depth<=512 & M=0, unchanged `lk_sf_v2_check_std3_decl`,
   default `fuel = 256`, `*_budget` probe cap `<= 65536` (`rec_depth <= 128`), `SimpleInductV2`. */
extern \"C\" u32 lk_sf_v3_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)st == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) { return 13u; }
  LkEnv *env = st->env;
  if (env->upstream_env != 0ULL) { return 13u; }
  u32 gd = lk_sf_v3_decl_depth_no_mdata(rt, decl, LK_SF_V3_MAX_EXPR_DEPTH);
  if (gd == 2u) { return 15u; }
  if (gd == 0u) { return 13u; }
  u32 s3 = lk_sf_v2_check_std3_decl(rt, pool, env, decl);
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
    if (req_rd != 0ULL && req_rd < max_rd) { max_rd = req_rd; }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V3_PROBE_MAX_FUEL) ? LK_SF_V3_PROBE_MAX_FUEL : req_fl;
    }
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st;
  ctx->hooks = hooks;
  ctx->max_rec_depth = max_rd;
  ctx->fuel = fuel;
  ctx->last_err = 0u;
  ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_v3_ad_check;
  ops->ensure_sort_fn = lk_sf_v3_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v3_ad_is_prop;
  ops->is_def_eq_fn = lk_sf_v3_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v2_ad_add_inductive;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u;
  ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, 1u, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3_check_decls_budget(
    LkRuntime *rt, LkEnv *env, u64 *decls, u64 n_decls, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || (n_decls > 0ULL && (u64)decls == 0ULL)) { return 13u; }
  if (env->upstream_env != 0ULL) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) { return 15u; }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, (BiPool *)0ULL, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw);
    return 15u;
  }
  u64 i = 0ULL;
  u32 rc = 0u;
  while (i < n_decls) {
    rc = lk_sf_v3_check_decl_hooks(rt, (BiPool *)0ULL, st, decls[i], budget_packed, hooks);
    if (rc != 0u) { break; }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  c0_mheap_free(&rt->mh, st_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 64ULL);
  if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v3_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

/* Allocate shared V3 Mode-V + NativeBin accelerator block (`hooks` lives at `blk + 400ULL`). */
extern \"C\" u64 lk_sf_v3_alloc_accel_blk(
    LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 0ULL; }
  LkSfNativeBinEntry *nb_tbl = lk_sf_v2_native_bin_table_ptr();
  u64 tbl_count = lk_sf_v2_native_bin_table_count();
  if (tbl_count > LK_NB_MAX_TABLE_ENTRIES) { return 0ULL; }
  u64 blk = c0_mheap_malloc(&rt->mh, 624ULL + tbl_count * 8ULL);
  if (blk == 0ULL) { return 0ULL; }
  LkTcState *tc_st = (LkTcState *)blk;
  if (lk_tc_state_init(tc_st, rt, (BiPool *)0ULL, (LkEnv *)0ULL) == 0u) {
    c0_mheap_free(&rt->mh, blk);
    return 0ULL;
  }
  u64 max_rd = LK_SF_V3_MAX_REC_DEPTH;
  u64 fuel = LK_SF_V3_FUEL;
  if (budget_packed != 0ULL) {
    u64 req_rd = budget_packed >> 32ULL;
    u64 req_fl = budget_packed & 0xFFFFFFFFULL;
    if (req_rd != 0ULL && req_rd < max_rd) { max_rd = req_rd; }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V3_PROBE_MAX_FUEL) ? LK_SF_V3_PROBE_MAX_FUEL : req_fl;
    }
  }
  LkSfHookCfg *cfg = (LkSfHookCfg *)(blk + 216ULL);
  cfg->rsl_wp_name = mv->rsl_wp_name;
  cfg->eval_wp_name = mv->eval_wp_name;
  cfg->pins = mv->pins;
  cfg->num_pins = mv->num_pins;
  LkSfWpTrigger *trig = (LkSfWpTrigger *)(blk + 248ULL);
  trig->kind = 0u; trig->_pad = 0u;
  trig->prog_nat = 0ULL; trig->inbuf_nat = 0ULL;
  trig->scr_len = 0ULL; trig->fuel = 0ULL; trig->proof_expr = 0ULL;
  LkSfModeVCtx *mctx = (LkSfModeVCtx *)(blk + 296ULL);
  mctx->tc_st = tc_st; mctx->hook_cfg = cfg; mctx->trig_buf = trig;
  mctx->res_ok_head = mv->res_ok_head; mctx->prod_mk_head = mv->prod_mk_head;
  mctx->cs_within_head = mv->cs_within_head; mctx->cs_head = mv->cs_head;
  mctx->jit_exec_fn = jit_exec_fn;
  mctx->out_rc_nat = 0ULL; mctx->out_buf_nat = 0ULL;
  mctx->max_rec_depth = max_rd; mctx->fuel = fuel; mctx->_reserved = 0ULL;
  LkSfNativeBinTrig *nb_trig = (LkSfNativeBinTrig *)(blk + 448ULL);
  nb_trig->entry_idx = 0ULL; nb_trig->b0_nat = 0ULL; nb_trig->b1_nat = 0ULL;
  nb_trig->b0_len = 0ULL; nb_trig->b1_len = 0ULL;
  nb_trig->work_cap = 0ULL; nb_trig->proof_expr = 0ULL;
  u64 *sing_heads = (tbl_count > 0ULL) ? (u64 *)(blk + 624ULL) : (u64 *)0ULL;
  u64 si = 0ULL;
  while (si < tbl_count) { sing_heads[si] = mv->cs_head; si = si + 1ULL; }
  LkSfNativeBinCtx *nb_ctx = (LkSfNativeBinCtx *)(blk + 504ULL);
  nb_ctx->tc_st = tc_st; nb_ctx->pins = mv->pins; nb_ctx->num_pins = mv->num_pins;
  nb_ctx->table = nb_tbl; nb_ctx->num_entries = tbl_count;
  nb_ctx->trig_buf = nb_trig; nb_ctx->sing_heads = sing_heads;
  nb_ctx->sized_to_ba_head = mv->res_ok_head; nb_ctx->zero_ba_head = mv->prod_mk_head;
  nb_ctx->uint64_of_nat_head = mv->cs_within_head;
  nb_ctx->max_rec_depth = max_rd; nb_ctx->fuel = fuel; nb_ctx->_reserved = 0ULL;
  LkSfV3AccelCtx *actx = (LkSfV3AccelCtx *)(blk + 608ULL);
  actx->mctx = mctx; actx->nb_ctx = nb_ctx;
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  lk_cpp0_accel_hooks_init(hooks, lk_sf_v2_accel_cb, (void *)actx, 1u);
  return blk;
}

extern \"C\" u32 lk_sf_v3_check_file_mode_v_with_jit(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    LkSfJitExecCb jit_exec_fn, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, jit_exec_fn, 0ULL);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3_check_file_from_empty_budget(rt, decls, n_decls, 0ULL, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u32 lk_sf_v3_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u64 lk_sf_v3_run_arena_decoded(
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
  u32 drc = lk_sf_v3_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) { c0_mheap_free(&rt->mh, ab_raw); return (u64)drc; }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    if (budget_packed == 0ULL) {
      rc = lk_sf_v3_check_file_mode_v_with_jit(
          rt, ab->decls, ab->n_decls, &ab->mv, lk_sf_corevm_exec_cb, out_hits_ptr);
    } else {
      rc = lk_sf_v3_check_file_mode_v_budget(
          rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    }
  } else {
    rc = lk_sf_v3_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_free_mode_v_spec(rt, &ab->mv);
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v3_check_arena_native(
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
  u64 rc = lk_sf_v3_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

/* Budgeted variant of `lk_sf_v3_check_single_file_std3`: `budget_packed = (rd << 32) | fl` with
   `rec_depth <= 128`, default `fuel = 256`, and `*_budget` probe cap `<= 65536`. */
extern \"C\" u64 lk_sf_v3_check_single_file_std3_budget(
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
  u64 rc = lk_sf_v3_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

/* Flagship Stage-3 TRUE 1-input `<= std3` single-file entrypoint: raw untrusted `LKSF` v1/v2,
   baked-in `.rodata` `mv_kissat`, `depth <= 512`, `M = 0`, V2 security gates, `(128, 256)`. */
extern \"C\" u64 lk_sf_v3_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v3_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 4. Acyclic Stage-3 Module Packaging (Zero Edits to V2, Zero Layer-3a `Env/Inductive*`!) -/

/-- All newly authored Stage-3 glue functions (`3 + 5 + 10 = 18` fns). -/
@[expose] def lkSfV3OwnGlue_fns : List Fn :=
  lkSfV3GuardSrc_fns ++ lkSfV3AdCbSrc_fns ++ lkSfV3EntrySrc_fns

/-- Exact external callees of `lkSfV3OwnGlue_fns` resolved strictly from Layer 1 + `DecodeV3` +
Layer 1b + Layer 2 + V2 `NbHelper` + unchanged V2 `AdLayer` (ZERO `Env/Inductive*`!). -/
@[expose] def lkSfV3LayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3OwnGlue_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV2AdLayer_fns))

/-- Acyclic `DirectCertGen`-compatible Stage-3 top layer (`18` new V3 fns). -/
@[expose] def lkSfV3LayerMod : LeanQbe.T.Module :=
  { fns := lkSfV3OwnGlue_fns, externs := lkSfV3LayerExterns, exits := [] }

/-- Complete self-contained Stage-3 single-file Lean 4.38.0 kernel module (`0` externs, `0`
`UpstreamEnv`, ZERO `Env/Inductive*` / `Env/InductiveNested*`, `0` `.exit`, `0` `stackalloc`). -/
@[expose] def lkSfV3FullMod : LeanQbe.T.Module :=
  { fns := lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV2AdLayer_fns ++ lkSfV3OwnGlue_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Complete self-contained Stage-3 single-file kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV3FullSwarMod : LeanQbe.T.Module :=
  { fns := lkSfRtLiveSwar_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV2AdLayer_fns ++ lkSfV3OwnGlue_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV3FullMod`. -/
@[expose] def lkSfV3FullModWithRodata (tableSym : Sym) (entries : List NativeBinTableEntry) :
    LeanQbe.T.Module :=
  { lkSfV3FullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Public Stage-3 single-file entrypoints exported by `lkSfV3FullMod`. -/
@[expose] def lkSfV3PublicSyms : List String :=
  [ "lk_sf_v3_free_obj_array_rev", "lk_sf_v3_dec_indtype", "lk_sf_v3_dec_decl_one"
  , "lk_sf_v3_decode_file"
  , "lk_sf_v3_expr_depth_no_mdata", "lk_sf_v3_cval_depth_no_mdata", "lk_sf_v3_decl_depth_no_mdata"
  , "lk_sf_v3_alloc_tc", "lk_sf_v3_ad_check", "lk_sf_v3_ad_ensure_sort"
  , "lk_sf_v3_ad_is_prop", "lk_sf_v3_ad_is_def_eq"
  , "lk_sf_v3_check_decl_hooks", "lk_sf_v3_check_decls_budget"
  , "lk_sf_v3_check_file_from_empty_budget", "lk_sf_v3_alloc_accel_blk"
  , "lk_sf_v3_check_file_mode_v_with_jit", "lk_sf_v3_check_file_mode_v_budget"
  , "lk_sf_v3_run_arena_decoded", "lk_sf_v3_check_arena_native"
  , "lk_sf_v3_check_single_file_std3_budget", "lk_sf_v3_check_single_file_std3"
  ]

end

/-! ## 5. Compile-Time Structural, Zero-Inductive-Layer, & Acyclic DAG Guards -/

#guard lkSfV3GuardSrc_fns.length == 3
#guard lkSfV3AdCbSrc_fns.length == 5
#guard lkSfV3EntrySrc_fns.length == 10
#guard lkSfV3OwnGlue_fns.length == 18
#guard lkSfV3FullMod.rodata.all RodataDef.alignOk
#guard (lkSfV3FullMod.rodata.map RodataDef.name).eraseDups.length == lkSfV3FullMod.rodata.length
#guard lkSfV3OwnGlue_fns.all Fn.noStackAlloc
#guard lkSfV3OwnGlue_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3FullMod.fns.all Fn.noStackAlloc
#guard lkSfV3FullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV3FullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV3FullMod.exits == []
#guard lkSfV3FullSwarMod.exits == []
#guard lkSfV3FullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" &&
  !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV3OwnGlue_fns.map Fn.name).eraseDups.length == lkSfV3OwnGlue_fns.length
#guard (lkSfV3FullMod.fns.map Fn.name).eraseDups.length == lkSfV3FullMod.fns.length
#guard (lkSfV3FullSwarMod.fns.map Fn.name).eraseDups.length == lkSfV3FullSwarMod.fns.length
#guard lkSfV3LayerMod.checkAcyclicTrie == true
#guard lkSfV3LayerExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfV3DecSrc_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name ||
  (lkSfV2NbHelper_fns.map Fn.name).contains e.name ||
  (lkSfV2AdLayer_fns.map Fn.name).contains e.name)

public section

theorem lkSfV3OwnGlue_fns_wf : ∀ f ∈ lkSfV3OwnGlue_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3OwnGlue_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3
  · exact lkSfV3GuardSrc_fns_wf f h1
  · exact lkSfV3AdCbSrc_fns_wf f h2
  · exact lkSfV3EntrySrc_fns_wf f h3

theorem lkSfV3FullMod_wf : ∀ f ∈ lkSfV3FullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3FullMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact lkSfRtLive_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2
  · exact lkSfAccHook_fns_wf f h3
  · exact lkSfTcEngine_fns_wf f h4
  · exact lkSfV2NbHelper_fns_wf f h5
  · exact lkSfV2AdLayer_fns_wf f h6
  · exact lkSfV3OwnGlue_fns_wf f h7

theorem lkSfV3FullSwarMod_wf : ∀ f ∈ lkSfV3FullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3FullSwarMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact lkSfRtLiveSwar_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2
  · exact lkSfAccHook_fns_wf f h3
  · exact lkSfTcEngine_fns_wf f h4
  · exact lkSfV2NbHelper_fns_wf f h5
  · exact lkSfV2AdLayer_fns_wf f h6
  · exact lkSfV3OwnGlue_fns_wf f h7

theorem lkSfV3LayerMod_checkAcyclic : lkSfV3LayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV3OwnGlue_names_nodup : (lkSfV3OwnGlue_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV3OwnGlue_fns.map Fn.name) = true)

end

#assert_std3 lkSfV3GuardSrc_fns_wf
#assert_std3 lkSfV3AdCbSrc_fns_wf
#assert_std3 lkSfV3EntrySrc_fns_wf
#assert_std3 lkSfV3OwnGlue_fns_wf
#assert_std3 lkSfV3FullMod_wf
#assert_std3 lkSfV3FullSwarMod_wf
#assert_std3 lkSfV3LayerMod_checkAcyclic
#assert_std3 lkSfV3OwnGlue_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
