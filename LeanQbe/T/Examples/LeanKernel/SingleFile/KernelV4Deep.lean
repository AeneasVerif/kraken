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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 Deep-DAG Single-File Kernel (`SingleFile/KernelV4Deep`)

100% additive, arch-free (`0` ISA imports, `0` edits to `KernelV4`/`KernelV3`/`KernelV2`/
`SimpleInductV4`, `0` stackalloc, `<= 6` args/fn, acyclic call DAG, `0` Layer-3a `Inductive`
dependencies) Stage-4 extension unlocking deep-DAG declarations (`depth > 512`):
- **Iterative Heap-Worklist DAG-Memoized Zero-MData Guard (`lk_sf_v4d_decl_no_mdata`):** `O(1)` C
  call-stack depth and `O(|DAG|)` time via bounded power-of-2 heap buffers (`stk <= 16M`,
  `vis <= 32M` at `<= 50%` load, single-exit teardown with `leaked == 0` on every OOM path).
  Enforces `M = 0` at ANY depth, valid `Expr` tags (`<= LK_EXPR_PROJ`), and `Name` depth `<= 512`.
- **Deep-DAG TC Probe Budget (`LK_SF_V4D_PROBE_MAX_REC_DEPTH = 4096ULL`, `fuel <= 0x3FFFFFFF`):**
  Keeps unbudgeted defaults at `(128, 256)` while aligning explicit `*_budget` probe `rec_depth`
  with upstream `LK_TC_DEFAULT_MAX_REC_DEPTH = 4096ULL`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep

open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "SingleFile.KernelV4Deep leaked arch imports: {arch.toList}"

public section

/-! ## 1. Iterative DAG-Memoized Zero-MData Guard & Stage-4 Deep Drivers (`lk_sf_v4d_*`) -/

lk_cpp0! lkSfV4DeepSrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"

#define LK_V4D_MAX_NM_DEPTH      512ULL
#define LK_V4D_INIT_STK_CAP           64ULL
#define LK_V4D_MAX_STK_CAP            16777216ULL
#define LK_V4D_INIT_VIS_CAP           64ULL
#define LK_V4D_MAX_VIS_CAP            33554432ULL
#define LK_SF_V4D_PROBE_MAX_REC_DEPTH 4096ULL
#define LK_SF_V4D_PROBE_MAX_FUEL      1073741823ULL

struct LkSfV4dWalk {
  u64 *stk; u64 sp; u64 stk_cap;
  u64 *vis; u64 vis_len; u64 vis_cap;
};

extern \"C\" {
  u64 * lk_sf_alloc_zero_u64s(LkRuntime *rt, u64 count);
  u64 lk_cval_name(u64 cv); u64 lk_cval_lparams(u64 cv); u64 lk_cval_type(u64 cv);
  u64 lk_decl_val(u64 d); u64 lk_defn_val_value(u64 v);
  u64 lk_thm_val_value(u64 v); u64 lk_opaque_val_value(u64 v);
  u32 lk_sf_v2_name_depth_ok(u64 nm, u64 max_depth);
  u32 lk_sf_v4_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  u32 lk_sf_v3o_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  u32 lk_sf_v4_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u64 lk_sf_v3_alloc_accel_blk(
      LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void); u64 lk_sf_v2_builtin_mv_len(void);
}

extern \"C\" LkSfV4dWalk * lk_sf_v4d_walk_init(LkRuntime *rt) {
  u64 w_raw = c0_mheap_malloc(&rt->mh, 48ULL);
  if (w_raw == 0ULL) { return (LkSfV4dWalk *)0ULL; }
  u64 stk_raw = c0_mheap_malloc(&rt->mh, LK_V4D_INIT_STK_CAP << 3ULL);
  if (stk_raw == 0ULL) { c0_mheap_free(&rt->mh, w_raw); return (LkSfV4dWalk *)0ULL; }
  u64 *vis = lk_sf_alloc_zero_u64s(rt, LK_V4D_INIT_VIS_CAP);
  if ((u64)vis == 0ULL) {
    c0_mheap_free(&rt->mh, stk_raw); c0_mheap_free(&rt->mh, w_raw); return (LkSfV4dWalk *)0ULL;
  }
  LkSfV4dWalk *w = (LkSfV4dWalk *)w_raw;
  w->stk = (u64 *)stk_raw; w->sp = 0ULL; w->stk_cap = LK_V4D_INIT_STK_CAP;
  w->vis = vis; w->vis_len = 0ULL; w->vis_cap = LK_V4D_INIT_VIS_CAP;
  return w;
}
extern \"C\" void lk_sf_v4d_walk_destroy(LkRuntime *rt, LkSfV4dWalk *w) {
  if ((u64)w == 0ULL) { return; }
  if ((u64)w->vis != 0ULL) { c0_mheap_free(&rt->mh, (u64)w->vis); }
  if ((u64)w->stk != 0ULL) { c0_mheap_free(&rt->mh, (u64)w->stk); }
  c0_mheap_free(&rt->mh, (u64)w);
}
/* Open-addressed `u64` visited set (`<= 50%` load): `0u` seen, `1u` inserted, `2u` OOM/cap. */
extern \"C\" u32 lk_sf_v4d_vis_insert(LkRuntime *rt, LkSfV4dWalk *w, u64 ptr) {
  if (ptr == 0ULL) { return 0u; }
  u64 mask = w->vis_cap - 1ULL;
  u64 h = (ptr >> 3ULL) * 0x9E3779B97F4A7C15ULL; h = h ^ (h >> 32ULL);
  u64 slot = h & mask;
  while (1) {
    u64 cur = w->vis[slot];
    if (cur == ptr) { return 0u; }
    if (cur == 0ULL) { break; }
    slot = (slot + 1ULL) & mask;
  }
  if (((w->vis_len + 1ULL) << 1ULL) > w->vis_cap) {
    if (w->vis_cap >= LK_V4D_MAX_VIS_CAP) { return 2u; }
    u64 new_cap = w->vis_cap << 1ULL;
    u64 *nv = lk_sf_alloc_zero_u64s(rt, new_cap);
    if ((u64)nv == 0ULL) { return 2u; }
    u64 nmask = new_cap - 1ULL; u64 i = 0ULL;
    while (i < w->vis_cap) {
      u64 k = w->vis[i];
      if (k != 0ULL) {
        u64 kh = (k >> 3ULL) * 0x9E3779B97F4A7C15ULL; kh = kh ^ (kh >> 32ULL);
        u64 ns = kh & nmask;
        while (nv[ns] != 0ULL) { ns = (ns + 1ULL) & nmask; }
        nv[ns] = k;
      }
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)w->vis);
    w->vis = nv; w->vis_cap = new_cap;
    slot = h & nmask;
    while (nv[slot] != 0ULL) { slot = (slot + 1ULL) & nmask; }
  }
  w->vis[slot] = ptr; w->vis_len = w->vis_len + 1ULL; return 1u;
}

/* Validate non-null/non-scalar `child`, deduplicate via `vis`, push (`0` bad, `1` ok, `2` OOM). */
extern \"C\" u32 lk_sf_v4d_stk_push(LkRuntime *rt, LkSfV4dWalk *w, u64 child) {
  if (child == 0ULL || lk_is_scalar(child) != 0u) { return 0u; }
  u32 ins = lk_sf_v4d_vis_insert(rt, w, child);
  if (ins == 2u) { return 2u; }
  if (ins == 0u) { return 1u; }
  if (w->sp >= w->stk_cap) {
    if (w->stk_cap >= LK_V4D_MAX_STK_CAP) { return 2u; }
    u64 new_cap = w->stk_cap << 1ULL;
    u64 new_raw = c0_mheap_malloc(&rt->mh, new_cap << 3ULL);
    if (new_raw == 0ULL) { return 2u; }
    u64 *ns = (u64 *)new_raw; u64 j = 0ULL;
    while (j < w->sp) { ns[j] = w->stk[j]; j = j + 1ULL; }
    c0_mheap_free(&rt->mh, (u64)w->stk);
    w->stk = ns; w->stk_cap = new_cap;
  }
  w->stk[w->sp] = child; w->sp = w->sp + 1ULL; return 1u;
}

/* Iterative O(|DAG|) zero-`.mdata` & valid-tag check (`1u` ok, `0u` reject, `2u` OOM). */
extern \"C\" u32 lk_sf_v4d_walk_expr(LkRuntime *rt, LkSfV4dWalk *w, u64 e) {
  u32 r0 = lk_sf_v4d_stk_push(rt, w, e); if (r0 != 1u) { return r0; }
  while (w->sp > 0ULL) {
    w->sp = w->sp - 1ULL;
    u64 cur = w->stk[w->sp]; u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_MDATA || tag > LK_EXPR_PROJ) { return 0u; }
    if (tag == LK_EXPR_CONST || tag == LK_EXPR_FVAR || tag == LK_EXPR_MVAR) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), LK_V4D_MAX_NM_DEPTH) == 0u) { return 0u; }
    } else if (tag == LK_EXPR_APP) {
      u32 r1 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 0u)); if (r1 != 1u) { return r1; }
      u32 r2 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 1u)); if (r2 != 1u) { return r2; }
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), LK_V4D_MAX_NM_DEPTH) == 0u) { return 0u; }
      u32 r1 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 1u)); if (r1 != 1u) { return r1; }
      u32 r2 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 2u)); if (r2 != 1u) { return r2; }
    } else if (tag == LK_EXPR_LETE) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), LK_V4D_MAX_NM_DEPTH) == 0u) { return 0u; }
      u32 r1 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 1u)); if (r1 != 1u) { return r1; }
      u32 r2 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 2u)); if (r2 != 1u) { return r2; }
      u32 r3 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 3u)); if (r3 != 1u) { return r3; }
    } else if (tag == LK_EXPR_PROJ) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), LK_V4D_MAX_NM_DEPTH) == 0u) { return 0u; }
      u32 r1 = lk_sf_v4d_stk_push(rt, w, lk_ctor_get(cur, 2u)); if (r1 != 1u) { return r1; }
    }
  }
  return 1u;
}

extern \"C\" u32 lk_sf_v4d_expr_no_mdata(LkRuntime *rt, u64 e) {
  if ((u64)rt == 0ULL || e == 0ULL || lk_is_scalar(e) != 0u) { return 0u; }
  LkSfV4dWalk *w = lk_sf_v4d_walk_init(rt); if ((u64)w == 0ULL) { return 2u; }
  u32 res = lk_sf_v4d_walk_expr(rt, w, e);
  lk_sf_v4d_walk_destroy(rt, w); return res;
}
extern \"C\" u32 lk_sf_v4d_cval_no_mdata(LkRuntime *rt, LkSfV4dWalk *w, u64 cval) {
  if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
  if (lk_sf_v2_name_depth_ok(lk_cval_name(cval), LK_V4D_MAX_NM_DEPTH) == 0u) { return 0u; }
  u64 lps = lk_cval_lparams(cval);
  while (lk_is_scalar(lps) == 0u) {
    if (lps == 0ULL ||
        lk_sf_v2_name_depth_ok(lk_ctor_get(lps, 0u), LK_V4D_MAX_NM_DEPTH) == 0u) { return 0u; }
    lps = lk_ctor_get(lps, 1u);
  }
  return lk_sf_v4d_walk_expr(rt, w, lk_cval_type(cval));
}
/* Full 7-kind `Declaration` iterative DAG-memoized zero-`.mdata` guard (`O(1)` C stack). */
extern \"C\" u32 lk_sf_v4d_decl_no_mdata(LkRuntime *rt, u64 decl) {
  if ((u64)rt == 0ULL || decl == 0ULL) { return 0u; }
  if (decl == LK_DECL_QUOT) { return 1u; }
  if (lk_is_scalar(decl) != 0u) { return 0u; }
  LkSfV4dWalk *w = lk_sf_v4d_walk_init(rt); if ((u64)w == 0ULL) { return 2u; }
  u32 res = 0u; u32 k = lk_decl_kind(decl);
  if (k == LK_DECL_AXIOM) {
    u64 v = lk_decl_val(decl);
    if (v != 0ULL && lk_is_scalar(v) == 0u) {
      res = lk_sf_v4d_cval_no_mdata(rt, w, lk_ctor_get(v, 0u));
    }
  } else if (k == LK_DECL_DEFN || k == LK_DECL_THM || k == LK_DECL_OPAQUE) {
    u64 v = lk_decl_val(decl);
    if (v != 0ULL && lk_is_scalar(v) == 0u) {
      u32 r1 = lk_sf_v4d_cval_no_mdata(rt, w, lk_ctor_get(v, 0u));
      if (r1 == 1u) {
        u64 val_e = (k == LK_DECL_DEFN) ? lk_defn_val_value(v)
          : ((k == LK_DECL_THM) ? lk_thm_val_value(v) : lk_opaque_val_value(v));
        res = lk_sf_v4d_walk_expr(rt, w, val_e);
      } else { res = r1; }
    }
  } else if (k == LK_DECL_MUTUAL_DEFN) {
    u64 vs = lk_decl_val(decl); res = 1u;
    while (lk_is_scalar(vs) == 0u) {
      if (vs == 0ULL) { res = 0u; break; }
      u64 v = lk_ctor_get(vs, 0u);
      if (v == 0ULL || lk_is_scalar(v) != 0u) { res = 0u; break; }
      u32 r1 = lk_sf_v4d_cval_no_mdata(rt, w, lk_ctor_get(v, 0u));
      if (r1 != 1u) { res = r1; break; }
      u32 r2 = lk_sf_v4d_walk_expr(rt, w, lk_defn_val_value(v));
      if (r2 != 1u) { res = r2; break; }
      vs = lk_ctor_get(vs, 1u);
    }
  } else if (k == LK_DECL_INDUCT) {
    u64 lps = lk_decl_induct_lparams(decl); res = 1u;
    while (lk_is_scalar(lps) == 0u) {
      if (lps == 0ULL ||
          lk_sf_v2_name_depth_ok(lk_ctor_get(lps, 0u), LK_V4D_MAX_NM_DEPTH) == 0u) {
        res = 0u; break;
      }
      lps = lk_ctor_get(lps, 1u);
    }
    u64 ts = lk_decl_induct_types(decl);
    while (res == 1u && lk_is_scalar(ts) == 0u) {
      if (ts == 0ULL) { res = 0u; break; }
      u64 it = lk_ctor_get(ts, 0u);
      if (it == 0ULL || lk_is_scalar(it) != 0u ||
          lk_sf_v2_name_depth_ok(lk_indtype_name(it), LK_V4D_MAX_NM_DEPTH - 1ULL) == 0u) {
        res = 0u; break;
      }
      u32 rt_ok = lk_sf_v4d_walk_expr(rt, w, lk_indtype_type(it));
      if (rt_ok != 1u) { res = rt_ok; break; }
      u64 cs = lk_indtype_ctors(it);
      while (lk_is_scalar(cs) == 0u) {
        if (cs == 0ULL) { res = 0u; break; }
        u64 cn = lk_ctor_get(cs, 0u);
        if (cn == 0ULL || lk_is_scalar(cn) != 0u ||
            lk_sf_v2_name_depth_ok(lk_ctor_decl_name(cn), LK_V4D_MAX_NM_DEPTH) == 0u) {
          res = 0u; break;
        }
        u32 ct_ok = lk_sf_v4d_walk_expr(rt, w, lk_ctor_decl_type(cn));
        if (ct_ok != 1u) { res = ct_ok; break; }
        cs = lk_ctor_get(cs, 1u);
      }
      ts = lk_ctor_get(ts, 1u);
    }
  }
  lk_sf_v4d_walk_destroy(rt, w); return res;
}

/* Deep-DAG TC allocator: default `(128, 256)`, probe caps `(4096, 0x3FFFFFFF)`. */
extern \"C\" LkTypeChecker * lk_sf_v4d_alloc_tc(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) { return (LkTypeChecker *)0ULL; }
  LkTcState *st = ctx->st; lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) { return (LkTypeChecker *)0ULL; }
  u64 max_rd = ctx->max_rec_depth; if (max_rd == 0ULL) { max_rd = LK_SF_V3_MAX_REC_DEPTH; }
  if (max_rd > LK_SF_V4D_PROBE_MAX_REC_DEPTH) { max_rd = LK_SF_V4D_PROBE_MAX_REC_DEPTH; }
  u64 fuel = ctx->fuel; if (fuel == 0ULL) { fuel = LK_SF_V3_FUEL; }
  if (fuel > LK_SF_V4D_PROBE_MAX_FUEL) { fuel = LK_SF_V4D_PROBE_MAX_FUEL; }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, max_rd, fuel, ctx->hooks);
  if ((u64)lctx != 0ULL) {
    lk_inc(lctx->head); tc->lctx.head = lctx->head;
    tc->lctx.num_indices = lctx->num_indices; tc->lctx.pool = lctx->pool;
  }
  return tc;
}

extern \"C\" u64 lk_sf_v4d_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v4d_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams); u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == 0ULL && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc); return r;
}
extern \"C\" u64 lk_sf_v4d_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v4d_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e); u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == 0ULL && e0 == 0u) ? 7u : e0; }
  lk_sf_v2_free_tc(tc); return r;
}
extern \"C\" u32 lk_sf_v4d_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v4d_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return LK_TC_ERR; }
  u32 r = lk_tc_is_prop(tc, ty); u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == LK_TC_ERR && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc); return r;
}
extern \"C\" u32 lk_sf_v4d_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v4d_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) { if ((u64)out_err != 0ULL) { *out_err = 15u; } return LK_TC_ERR; }
  u32 r = lk_tc_is_def_eq(tc, t, s); u32 e0 = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = (r == LK_TC_ERR && e0 == 0u) ? 13u : e0; }
  lk_sf_v2_free_tc(tc); return r;
}

extern \"C\" u32 lk_sf_v4d_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)st == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) { return 13u; }
  LkEnv *env = st->env; if (env->upstream_env != 0ULL) { return 13u; }
  u32 gd = lk_sf_v4d_decl_no_mdata(rt, decl);
  if (gd == 2u) { return 15u; } if (gd == 0u) { return 13u; }
  u32 s3 = lk_sf_v3o_check_std3_decl(rt, pool, env, decl);
  if (s3 == 2u) { return 15u; } if (s3 == 0u) { return 13u; }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL); if (ctx_raw == 0ULL) { return 15u; }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) { c0_mheap_free(&rt->mh, ctx_raw); return 15u; }
  u64 max_rd = LK_SF_V3_MAX_REC_DEPTH; u64 fuel = LK_SF_V3_FUEL;
  if (budget_packed != 0ULL) {
    u64 req_rd = budget_packed >> 32ULL; u64 req_fl = budget_packed & 0xFFFFFFFFULL;
    if (req_rd != 0ULL) {
      max_rd = (req_rd > LK_SF_V4D_PROBE_MAX_REC_DEPTH) ? LK_SF_V4D_PROBE_MAX_REC_DEPTH : req_rd;
    }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V4D_PROBE_MAX_FUEL) ? LK_SF_V4D_PROBE_MAX_FUEL : req_fl;
    }
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st; ctx->hooks = hooks; ctx->max_rec_depth = max_rd; ctx->fuel = fuel;
  ctx->last_err = 0u; ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_v4d_ad_check; ops->ensure_sort_fn = lk_sf_v4d_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v4d_ad_is_prop; ops->is_def_eq_fn = lk_sf_v4d_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v4_add_inductive_budget;
  ops->tc_ctx = (void *)ctx; ops->err_buf = 0u; ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, 1u, ops);
  c0_mheap_free(&rt->mh, ops_raw); c0_mheap_free(&rt->mh, ctx_raw); return rc;
}
extern \"C\" u32 lk_sf_v4d_check_decls_budget(
    LkRuntime *rt, LkEnv *env, u64 *decls, u64 n_decls, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || env->upstream_env != 0ULL) { return 13u; }
  if (n_decls != 0ULL && (u64)decls == 0ULL) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL); if (st_raw == 0ULL) { return 15u; }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, (BiPool *)0ULL, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw); return 15u;
  }
  u64 i = 0ULL;
  while (i < n_decls) {
    u32 rc = lk_sf_v4d_check_decl_hooks(rt, (BiPool *)0ULL, st, decls[i], budget_packed, hooks);
    if (rc != 0u) { lk_tc_state_destroy(st); c0_mheap_free(&rt->mh, st_raw); return rc; }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st); c0_mheap_free(&rt->mh, st_raw); return 0u;
}
extern \"C\" u32 lk_sf_v4d_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 56ULL); if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw; lk_env_init(env, 0u);
  u32 rc = lk_sf_v4d_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env); c0_mheap_free(&rt->mh, env_raw); return rc;
}
extern \"C\" u32 lk_sf_v4d_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v4d_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk); c0_mheap_free(&rt->mh, blk); return rc;
}
extern \"C\" u64 lk_sf_v4d_run_arena_decoded(
    LkRuntime *rt, u8 *file_ptr, u64 file_len, u8 *trusted_mv_ptr,
    u64 *out_hits_ptr, u64 budget_packed) {
  u64 ab_raw = c0_mheap_malloc(&rt->mh, 88ULL); if (ab_raw == 0ULL) { return 15ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)ab_raw;
  ab->decls = (u64 *)0ULL; ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL; ab->mv.res_ok_head = 0ULL;
  ab->mv.prod_mk_head = 0ULL; ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL; ab->mv.enabled = 0u; ab->mv._pad = 0u;
  u32 drc = lk_sf_v4_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) { c0_mheap_free(&rt->mh, ab_raw); return (u64)drc; }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw); return (u64)mrc;
    }
    rc = lk_sf_v4d_check_file_mode_v_budget(
        rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    lk_sf_free_mode_v_spec(rt, &ab->mv);
  } else {
    rc = lk_sf_v4d_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw); return (u64)rc;
}
extern \"C\" u64 lk_sf_v4d_check_arena_native(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 trusted_mv_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) { return 15ULL; }
  LkRuntime *rt = (LkRuntime *)slab_ptr; lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt); return 15ULL;
  }
  u64 rc = lk_sf_v4d_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs; lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}
extern \"C\" u64 lk_sf_v4d_check_single_file_std3_budget(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 out_hits_ptr, u64 budget_packed) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) { return 15ULL; }
  u64 mv_len = lk_sf_v2_builtin_mv_len();
  u64 mv_ptr = (mv_len != 0ULL) ? lk_sf_v2_builtin_mv_ptr() : 0ULL;
  LkRuntime *rt = (LkRuntime *)slab_ptr; lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt); return 15ULL;
  }
  u64 rc = lk_sf_v4d_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs; lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}
extern \"C\" u64 lk_sf_v4d_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v4d_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 2. Acyclic Module Packaging (Zero Edits to Earlier Files, Zero Duplicate Symbols!) -/

/-- Exact external callees of `lkSfV4DeepSrc_fns` resolved strictly from `lkSfV4FullMod.fns`. -/
@[expose] def lkSfV4DeepLayerExterns : List Extern :=
  by_elab return mkSfExternListExpr (collectUsedExterns lkSfV4DeepSrc_fns lkSfV4FullMod.fns)

/-- Acyclic `DirectCertGen`-compatible Stage-4 deep-DAG delta layer (`21` fns). -/
@[expose] def lkSfV4DeepLayerMod : LeanQbe.T.Module :=
  { fns := lkSfV4DeepSrc_fns, externs := lkSfV4DeepLayerExterns, exits := [] }

/-- Complete self-contained Stage-4 deep-DAG single-file Lean `4.38.0` kernel module
(`0` externs, `0` `UpstreamEnv`, ZERO `Env/Inductive*`, `0` `.exit`). -/
@[expose] def lkSfV4DeepFullMod : LeanQbe.T.Module :=
  { lkSfV4FullMod with fns := lkSfV4FullMod.fns ++ lkSfV4DeepSrc_fns }

/-- Complete self-contained Stage-4 deep-DAG kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV4DeepFullSwarMod : LeanQbe.T.Module :=
  { lkSfV4FullSwarMod with fns := lkSfV4FullSwarMod.fns ++ lkSfV4DeepSrc_fns }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV4DeepFullMod`. -/
@[expose] def lkSfV4DeepFullModWithRodata (tableSym : Sym)
    (entries : List NativeBinTableEntry) : LeanQbe.T.Module :=
  { lkSfV4DeepFullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Public Stage-4 deep-DAG entrypoints exported by `lkSfV4DeepFullMod`. -/
@[expose] def lkSfV4DeepPublicSyms : List String :=
  [ "lk_sf_v4d_walk_init", "lk_sf_v4d_walk_destroy"
  , "lk_sf_v4d_vis_insert", "lk_sf_v4d_stk_push"
  , "lk_sf_v4d_walk_expr", "lk_sf_v4d_expr_no_mdata"
  , "lk_sf_v4d_cval_no_mdata", "lk_sf_v4d_decl_no_mdata"
  , "lk_sf_v4d_alloc_tc", "lk_sf_v4d_ad_check", "lk_sf_v4d_ad_ensure_sort"
  , "lk_sf_v4d_ad_is_prop", "lk_sf_v4d_ad_is_def_eq"
  , "lk_sf_v4d_check_decl_hooks", "lk_sf_v4d_check_decls_budget"
  , "lk_sf_v4d_check_file_from_empty_budget", "lk_sf_v4d_check_file_mode_v_budget"
  , "lk_sf_v4d_run_arena_decoded", "lk_sf_v4d_check_arena_native"
  , "lk_sf_v4d_check_single_file_std3_budget", "lk_sf_v4d_check_single_file_std3" ]

end

/-! ## 3. Compile-Time Structural, Zero-Duplicate, & Acyclic DAG Guards -/

#guard lkSfV4DeepSrc_fns.length == 21
#guard lkSfV4DeepFullMod.rodata.all RodataDef.alignOk
#guard (lkSfV4DeepFullMod.rodata.map RodataDef.name).eraseDups.length ==
  lkSfV4DeepFullMod.rodata.length
#guard lkSfV4DeepSrc_fns.all Fn.noStackAlloc
#guard lkSfV4DeepSrc_fns.all (fun f => f.as.length <= 6)
#guard lkSfV4DeepFullMod.fns.all Fn.noStackAlloc
#guard lkSfV4DeepFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV4DeepFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV4DeepFullMod.exits == []
#guard lkSfV4DeepFullSwarMod.exits == []
#guard lkSfV4DeepFullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" && f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" && !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV4DeepFullMod.fns.map Fn.name).eraseDups.length == lkSfV4DeepFullMod.fns.length
#guard (lkSfV4DeepFullSwarMod.fns.map Fn.name).eraseDups.length == lkSfV4DeepFullSwarMod.fns.length
#guard lkSfV4DeepLayerMod.checkAcyclicTrie == true
#guard lkSfV4DeepLayerExterns.all (fun e => (lkSfV4FullMod.fns.map Fn.name).contains e.name)
#guard lkSfV4DeepPublicSyms.all (fun s => (lkSfV4DeepFullMod.fns.map Fn.name).contains s)

/-! ## 4. Machine-Checked `Fn.Wf`, `checkAcyclicTrie`, & `Nodup` (`<= std3`, `#assert_std3`) -/

public section

/-- Every function in `lkSfV4DeepFullMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4DeepFullMod_wf : ∀ f ∈ lkSfV4DeepFullMod.fns, f.Wf := by
  intro f hf; simp only [lkSfV4DeepFullMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV4FullMod_wf f h1
  · exact lkSfV4DeepSrc_fns_wf f h2

/-- Every function in `lkSfV4DeepFullSwarMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4DeepFullSwarMod_wf : ∀ f ∈ lkSfV4DeepFullSwarMod.fns, f.Wf := by
  intro f hf; simp only [lkSfV4DeepFullSwarMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV4FullSwarMod_wf f h1
  · exact lkSfV4DeepSrc_fns_wf f h2

/-- The Stage-4 deep-DAG delta layer `lkSfV4DeepLayerMod` is machine-checked acyclic. -/
theorem lkSfV4DeepLayerMod_checkAcyclic : lkSfV4DeepLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

/-- All `21` newly authored Stage-4 deep-DAG function names are pairwise distinct. -/
theorem lkSfV4DeepOwn_names_nodup : (lkSfV4DeepSrc_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV4DeepSrc_fns.map Fn.name) = true)

end

#assert_std3 lkSfV4DeepSrc_fns_wf
#assert_std3 lkSfV4DeepFullMod_wf
#assert_std3 lkSfV4DeepFullSwarMod_wf
#assert_std3 lkSfV4DeepLayerMod_checkAcyclic
#assert_std3 lkSfV4DeepOwn_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
