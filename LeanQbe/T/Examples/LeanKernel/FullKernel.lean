/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.SccLemmas
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.ForEach
public import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Quot
public import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
meta import LeanQbe.T.Examples.LeanKernel.Core.ForEach
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.Env.Quot
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
meta import LeanQbe.T.Examples.LeanKernel.Env.Inductive
meta import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unified Lean 4.38.0 Native Kernel Adapter & Strictly Stratified DAG (`LeanKernel/FullKernel`)

100% architecture-free (`0` ISA imports, `0` `Accel/` imports, `<= std3`, `C191`-clean, `0`
`stackalloc`, `<= 6` args) assembly of all Wave 1–4 kernel layers (`c0++1` 1:1 Lean `4.38.0`)
into a **strictly acyclic 5-stage DAG** (`Layer 1 -> Layer 1b -> Layer 2 -> Layer 3a -> Layer 3b`)
packaged into three verified ELF64 `.o` objects + unified 8-byte-aligned C ABI
(`lk_full_kernel_abi.h`):
1. **Object 1 (`lk_rt_core_env.o` = Layer 1 + Layer 1b)**:
   - **Layer 1 (`lkFkRtLiveMod`, `465` X64 / `466` Arm64 SWAR fns, `0` externs, `0` `callInd`,
     `maxBound ≤ 4096`)**: live reachable `C0MultiHeap` + `9` `bn_*` + `Runtime` + `Core` +
     `Env/{Decl,UpstreamEnv,Environment,C0pp1Prelude,WhnfLit,Quot}` + `TypeChecker/LocalCtx`.
     On AArch64, `c0_slab_{alloc,free}` are obtained via semantics-preserving `replacePopcnt64Fn`
     calling verified `lk_popcnt64_swar` (`lk_popcnt64_swar_wp` + `replacePopcnt64Fn_wp`).
   - **Layer 1b (`lkFkAccHookMod`, `13` fns, `maxBound ≤ 8192`)**: `lk_tc_set_err` +
     `TypeChecker/AccelHook` + live `lk_tc_accel_dispatch`, calling only Layer 1 (`≤ 4096`) +
     host-supplied `accel_cb` under `indBudget := 2048` (runtime `ScopedAccelGuard` prevents
     re-entry; host trampoline stays `<= 2048 B` caller stack & uses an 8 MB worker thread).
2. **Object 2 (`lk_tc_engine.o` = Layer 2)**:
   - **Layer 2 (`lkFkTcEngineSccMod`, `135` fns, `115` externs, `0` `callInd`, `0` `fnAddr`,
     Tarjan SCC, `maxBound ≤ 131072`)**: full cyclic Lean 4.38.0 `TypeChecker` with Mode-V-aware
     `lk_tc_unfold_definition` inside Layer 2 (keeping `whnf_core` strictly δ-free while
     accelerating `is_def_eq` lazy-δ). Every extern comes strictly from Layer 1 (`≤ 4096`) or
     Layer 1b (`lk_tc_set_err` & `lk_tc_accel_dispatch`, `≤ 8192`).
3. **Object 3 (`lk_add_decl_ind.o` = Layer 3a + Layer 3b)**:
   - **Layer 3a (`lkFkIndLayerMod`, `106` fns, `indBudget := 163840`, `maxBound ≤ 262144`)**:
     error/TC helpers + 6 `lk_fk_ind_*` callbacks (propagating OOM `15u` & inner TC errors via
     `LkFkCtx.last_err`) + `Env/{Inductive,InductiveNested}` + `lk_fk_ad_add_inductive`.
   - **Layer 3b (`lkFkAdLayerMod`, `57` fns, `indBudget := 278528`, `maxBound ≤ 524288`)**:
     4 `lk_fk_ad_*` callbacks + `Env/AddDecl` (with internal `namespace lean` callback bridges
     disambiguated via semantics-preserving `renameAdTcFn`) + all top-level `lk_fk_*` C ABI
     entrypoints (`lk_fk_add_decl_lim` / `lk_fk_add_decl`, with `lk_fk_sync_ctx_env`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.FullKernel

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "FullKernel leaked forbidden imports: {bad.toList}"

public section

cpp0_header! "lk_full_kernel.hpp" "
#ifndef LK_FULL_KERNEL_HPP
#define LK_FULL_KERNEL_HPP

#include \"lk_tc_engine.hpp\"

using LkFkCheckCb       = u64 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkFkEnsureSortCb  = u64 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkFkIsPropCb      = u32 (*)(void *, LkEnv *, u32, u64, u32 *);
using LkFkIsDefEqCb     = u32 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkFkAddIndCb      = u32 (*)(void *, LkRuntime *, void *, LkEnv *, u64, u32 *);

struct LkFkAddDeclOps {
  LkFkCheckCb      check_fn;
  LkFkEnsureSortCb ensure_sort_fn;
  LkFkIsPropCb     is_prop_fn;
  LkFkIsDefEqCb    is_def_eq_fn;
  LkFkAddIndCb     add_inductive_fn;
  void            *tc_ctx;
  u32              err_buf;
  u32              _pad;
};

static_assert(sizeof(LkFkAddDeclOps) == 56ULL, \"LkFkAddDeclOps must be 56 bytes\");
static_assert(offsetof(LkFkAddDeclOps, check_fn) == 0ULL, \"check_fn off\");
static_assert(offsetof(LkFkAddDeclOps, ensure_sort_fn) == 8ULL, \"ensure_sort_fn off\");
static_assert(offsetof(LkFkAddDeclOps, is_prop_fn) == 16ULL, \"is_prop_fn off\");
static_assert(offsetof(LkFkAddDeclOps, is_def_eq_fn) == 24ULL, \"is_def_eq_fn off\");
static_assert(offsetof(LkFkAddDeclOps, add_inductive_fn) == 32ULL, \"add_inductive_fn off\");
static_assert(offsetof(LkFkAddDeclOps, tc_ctx) == 40ULL, \"tc_ctx off\");
static_assert(offsetof(LkFkAddDeclOps, err_buf) == 48ULL, \"err_buf off\");

using LkFkIndWhnfCb       = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkFkIndInferCb      = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkFkIndCheckCb      = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64, u64);
using LkFkIndEnsureSortCb = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkFkIndEnsureTypeCb = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkFkIndIsDefEqCb    = u32 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64, u64);

struct LkFkIndTcOps {
  LkFkIndWhnfCb       whnf_fn;
  LkFkIndInferCb      infer_fn;
  LkFkIndCheckCb      check_fn;
  LkFkIndEnsureSortCb ensure_sort_fn;
  LkFkIndEnsureTypeCb ensure_type_fn;
  LkFkIndIsDefEqCb    is_def_eq_fn;
  void               *tc_ctx;
};

static_assert(sizeof(LkFkIndTcOps) == 56ULL, \"LkFkIndTcOps must be 56 bytes\");
static_assert(offsetof(LkFkIndTcOps, whnf_fn) == 0ULL, \"whnf_fn off\");
static_assert(offsetof(LkFkIndTcOps, infer_fn) == 8ULL, \"infer_fn off\");
static_assert(offsetof(LkFkIndTcOps, check_fn) == 16ULL, \"check_fn off\");
static_assert(offsetof(LkFkIndTcOps, ensure_sort_fn) == 24ULL, \"ensure_sort_fn off\");
static_assert(offsetof(LkFkIndTcOps, ensure_type_fn) == 32ULL, \"ensure_type_fn off\");
static_assert(offsetof(LkFkIndTcOps, is_def_eq_fn) == 40ULL, \"is_def_eq_fn off\");
static_assert(offsetof(LkFkIndTcOps, tc_ctx) == 48ULL, \"tc_ctx off\");

/* Heap-allocated callback context (40 bytes, 0 stackalloc; carries `last_err` for P0-3). */
struct LkFkCtx {
  LkTcState        *st;
  lean::AccelHooks *hooks;
  u64               max_rec_depth;
  u64               fuel;
  u32               last_err;
  u32               _pad;
};

static_assert(sizeof(LkFkCtx) == 40ULL, \"LkFkCtx must be 40 bytes\");
static_assert(offsetof(LkFkCtx, last_err) == 32ULL, \"LkFkCtx.last_err off\");

extern \"C\" {
  void lk_rt_init(LkRuntime *rt);
  void lk_rt_destroy(LkRuntime *rt);
  u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
  u64 lk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs);
  u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
  u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
  void lk_env_init(LkEnv *env, u32 trust_level);
  void lk_env_destroy(LkRuntime *rt, LkEnv *env);
  void lk_env_attach_upstream(LkEnv *env, u64 kenv, u64 gen);
  u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
  u64 lk_env_len(LkEnv *env);
  u64 lk_up_import_obj(LkRuntime *rt, u64 foreign_o);
  u32 lk_env_add_decl(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                      LkFkAddDeclOps *ops);
  u32 lk_env_add_inductive(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl,
                           LkFkIndTcOps *ops);
}

#endif
"

/-! ## 1. Mode-V-Aware `lk_tc_unfold_definition` (Lives Inside Layer 2 `lk_tc_engine.o`) -/

lk_cpp0! lkFkUnfoldSrc "
#include \"lk_full_kernel.hpp\"

/* Mode-V-aware delta unfolding replacing State.lean's `lk_tc_unfold_definition` inside Layer 2:
   runs `lk_tc_accel_dispatch` (Layer 1b, bound <= 8192) before unfolding (never called from
   `whnf_core`, so `whnf_core` remains strictly delta-free while `is_def_eq` lazy-delta
   accelerates LQB0 triggers). */
extern \"C\" u64 lk_tc_unfold_definition(LkTypeChecker *tc, u64 e) {
  LkRuntime *rt = tc->st->rt;
  if ((u64)tc->hooks != 0ULL) {
    u64 ar = lk_tc_accel_dispatch(tc, e);
    if (tc->diag.err != LK_ERR_OK) {
      if (ar != 0ULL) { lk_dec(rt, ar); }
      return 0ULL;
    }
    if (ar != 0ULL) {
      return ar;
    }
  }
  if (lk_obj_tag(e) == LK_EXPR_APP) {
    u64 f0 = lk_expr_get_app_fn(e);
    u64 f = lk_tc_unfold_definition_core(tc, f0);
    if (f == 0ULL) {
      return 0ULL;
    }
    lean::scoped_obj_ref own_f(rt, f);
    lean::ScopedU64Vec rev_args(&rt->mh);
    if (rev_args.collect_app_rev_args(e) == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u64 out = lk_apply_rev_args(rt, own_f.steal(), rev_args.data(), rev_args.size());
    if (out == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    return out;
  }
  return lk_tc_unfold_definition_core(tc, e);
}
"

/-! ## 2. Layer 3a: Helpers, `LkIndTcOps` Callbacks (P0-3 Error Prop), & `lk_fk_ad_add_inductive` -/

lk_cpp0! lkFkIndHelperSrc "
#include \"lk_full_kernel.hpp\"

extern \"C\" u32 lk_fk_tc_err_to_ad_err(u32 tc_err) {
  if (tc_err <= 13u) {
    return tc_err;
  }
  if (tc_err == 14u) {
    return 16u;
  }
  if (tc_err == 15u) {
    return 15u;
  }
  if (tc_err == 16u) {
    return 13u;
  }
  if (tc_err == 17u) {
    return 14u;
  }
  return 13u;
}

extern \"C\" u32 lk_fk_ind_err_to_ad_err(u32 ind_err) {
  if (ind_err == 0u) {
    return 0u;
  }
  if (ind_err == 1u) {
    return 15u;
  }
  if (ind_err == 4u) {
    return 2u;
  }
  if (ind_err == 5u) {
    return 4u;
  }
  if (ind_err == 9u) {
    return 7u;
  }
  if (ind_err == 20u) {
    return 5u;
  }
  return 13u;
}

extern \"C\" void lk_fk_sync_ctx_env(LkTcState *st, LkEnv *env) {
  u64 cur_ver = ((u64)env != 0ULL)
    ? (env->version ^ (((u64)env) * 0x9E3779B97F4A7C15ULL)) : 0ULL;
  if (st->env != env || cur_ver != st->env_ver) {
    lk_tc_state_clear_caches(st);
    st->env = env;
    st->env_ver = cur_ver;
  }
}

extern \"C\" LkTypeChecker * lk_fk_alloc_tc(
    LkFkCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  LkTcState *st = ctx->st;
  lk_fk_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, ctx->max_rec_depth, ctx->fuel, ctx->hooks);
  if ((u64)lctx != 0ULL) {
    lk_inc(lctx->head);
    tc->lctx.head = lctx->head;
    tc->lctx.num_indices = lctx->num_indices;
    tc->lctx.pool = lctx->pool;
  }
  tc->diag.pad = ctx->_pad;
  return tc;
}

extern \"C\" void lk_fk_free_tc(LkTypeChecker *tc) {
  if ((u64)tc == 0ULL) {
    return;
  }
  LkRuntime *rt = tc->st->rt;
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, (u64)tc);
}

/* ---- 6 `LkIndTcOps` Callback Trampolines (P0-3: propagate OOM 15u & inner TC errors) ---- */

extern \"C\" u64 lk_fk_ind_whnf(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkFkCtx *ctx = (LkFkCtx *)tc_ctx;
  LkTypeChecker *tc = lk_fk_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_whnf(tc, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_fk_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_infer(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkFkCtx *ctx = (LkFkCtx *)tc_ctx;
  LkTypeChecker *tc = lk_fk_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_infer(tc, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_fk_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_check(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e, u64 lparams) {
  LkFkCtx *ctx = (LkFkCtx *)tc_ctx;
  LkTypeChecker *tc = lk_fk_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_fk_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_ensure_sort(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkFkCtx *ctx = (LkFkCtx *)tc_ctx;
  LkTypeChecker *tc = lk_fk_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_sort(tc, e, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_fk_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_ensure_type(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkFkCtx *ctx = (LkFkCtx *)tc_ctx;
  LkTypeChecker *tc = lk_fk_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_type(tc, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_fk_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_fk_ind_is_def_eq(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 a, u64 b) {
  LkFkCtx *ctx = (LkFkCtx *)tc_ctx;
  LkTypeChecker *tc = lk_fk_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return LK_TC_ERR;
  }
  u32 r = lk_tc_is_def_eq(tc, a, b);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_fk_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_fk_free_tc(tc);
  return r;
}
"

lk_cpp0! lkFkAddIndSrc "
#include \"lk_full_kernel.hpp\"

extern \"C\" {
  u32 lk_fk_ind_err_to_ad_err(u32 ind_err);
  u64 lk_fk_ind_whnf(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u64 lk_fk_ind_infer(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u64 lk_fk_ind_check(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e, u64 lparams);
  u64 lk_fk_ind_ensure_sort(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u64 lk_fk_ind_ensure_type(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u32 lk_fk_ind_is_def_eq(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 a, u64 b);
}

extern \"C\" u32 lk_fk_ad_add_inductive(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  if ((u64)tc_ctx == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 13u;
  }
  LkFkCtx *parent = (LkFkCtx *)tc_ctx;
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL);
  if (ctx_raw == 0ULL) {
    c0_mheap_free(&rt->mh, st_raw);
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ctx_raw);
    c0_mheap_free(&rt->mh, st_raw);
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  LkTcState *ind_st = (LkTcState *)st_raw;
  if (lk_tc_state_init(ind_st, rt, (BiPool *)pool, env) == 0u) {
    c0_mheap_free(&rt->mh, ops_raw);
    c0_mheap_free(&rt->mh, ctx_raw);
    c0_mheap_free(&rt->mh, st_raw);
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  LkFkCtx *ind_ctx = (LkFkCtx *)ctx_raw;
  ind_ctx->st = ind_st;
  ind_ctx->hooks = parent->hooks;
  ind_ctx->max_rec_depth = parent->max_rec_depth;
  ind_ctx->fuel = parent->fuel;
  ind_ctx->last_err = 0u;
  ind_ctx->_pad = parent->_pad;
  LkFkIndTcOps *ind_ops = (LkFkIndTcOps *)ops_raw;
  ind_ops->whnf_fn = lk_fk_ind_whnf;
  ind_ops->infer_fn = lk_fk_ind_infer;
  ind_ops->check_fn = lk_fk_ind_check;
  ind_ops->ensure_sort_fn = lk_fk_ind_ensure_sort;
  ind_ops->ensure_type_fn = lk_fk_ind_ensure_type;
  ind_ops->is_def_eq_fn = lk_fk_ind_is_def_eq;
  ind_ops->tc_ctx = (void *)ind_ctx;
  u32 irc = lk_env_add_inductive(rt, (BiPool *)pool, env, decl, ind_ops);
  u32 inner_err = ind_ctx->last_err;
  lk_tc_state_destroy(ind_st);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  c0_mheap_free(&rt->mh, st_raw);
  u32 mapped = lk_fk_ind_err_to_ad_err(irc);
  if (irc != 0u) {
    if (inner_err == 15u) {
      mapped = 15u;
    } else if ((irc == 14u || irc == 15u) && inner_err != 0u) {
      mapped = inner_err;
    }
  }
  if ((u64)out_err != 0ULL) { *out_err = mapped; }
  return mapped;
}
"

/-! ## 3. Layer 3b: `LkAddDeclTcOps` Callbacks & Top-Level `lk_fk_*` C ABI Entrypoints -/

lk_cpp0! lkFkAdCbSrc "
#include \"lk_full_kernel.hpp\"

extern \"C\" {
  u32 lk_fk_tc_err_to_ad_err(u32 tc_err);
  LkTypeChecker * lk_fk_alloc_tc(LkFkCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety);
  void lk_fk_free_tc(LkTypeChecker *tc);
}

extern \"C\" u64 lk_fk_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) {
    err = 13u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) {
    err = 7u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_fk_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_prop(tc, ty);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_fk_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_fk_free_tc(tc);
  return ret;
}

extern \"C\" u32 lk_fk_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_fk_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_fk_free_tc(tc);
  return ret;
}
"

lk_cpp0! lkFkEntrySrc "
#include \"lk_full_kernel.hpp\"

extern \"C\" {
  u32 lk_fk_tc_err_to_ad_err(u32 tc_err);
  void lk_fk_sync_ctx_env(LkTcState *st, LkEnv *env);
  u64 lk_fk_ad_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_fk_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_fk_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_fk_ad_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_fk_ad_add_inductive(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
}

/* ---- Top-Level Public Full-Kernel C ABI (`lk_full_kernel_abi.h`) ---- */

extern \"C\" void lk_fk_rt_init(LkRuntime *rt) {
  lk_rt_init(rt);
}

extern \"C\" void lk_fk_rt_destroy(LkRuntime *rt) {
  lk_rt_destroy(rt);
}

extern \"C\" u64 lk_fk_rt_add_slab(LkRuntime *rt, u64 base, u64 len) {
  return lk_rt_add_region(rt, base, len);
}

extern \"C\" u64 lk_fk_rt_live_objs(LkRuntime *rt) {
  if ((u64)rt == 0ULL) { return 0ULL; }
  return rt->live_objs;
}

extern \"C\" void lk_fk_inc(u64 o) {
  lk_inc(o);
}

extern \"C\" u32 lk_fk_dec(LkRuntime *rt, u64 o) {
  return lk_dec(rt, o);
}

extern \"C\" u32 lk_fk_expr_equal(LkRuntime *rt, u64 a, u64 b) {
  return lk_expr_equal(rt, (BiPool *)0ULL, a, b);
}

extern \"C\" u32 lk_fk_expr_eqv(LkRuntime *rt, u64 a, u64 b) {
  return lk_expr_eqv(rt, (BiPool *)0ULL, a, b);
}

extern \"C\" u64 lk_fk_nat_from_u64(LkRuntime *rt, u64 n) {
  return lk_nat_from_u64(rt, n);
}

extern \"C\" u64 lk_fk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs) {
  return lk_alloc_mpz_limbs(rt, src, nlimbs);
}

extern \"C\" void lk_fk_env_init(LkEnv *env, u32 trust_level) {
  lk_env_init(env, trust_level);
}

extern \"C\" void lk_fk_env_destroy(LkRuntime *rt, LkEnv *env) {
  lk_env_destroy(rt, env);
}

extern \"C\" void lk_fk_env_attach_upstream(LkEnv *env, u64 kenv, u64 gen) {
  lk_env_attach_upstream(env, kenv, gen);
}

extern \"C\" u64 lk_fk_env_find(LkEnv *env, u64 name) {
  return lk_env_find((BiPool *)0ULL, env, name);
}

extern \"C\" u64 lk_fk_import_obj(LkRuntime *rt, u64 foreign_o) {
  return lk_up_import_obj(rt, foreign_o);
}

extern \"C\" u32 lk_fk_tc_state_init(LkTcState *st, LkRuntime *rt, LkEnv *env) {
  return lk_tc_state_init(st, rt, (BiPool *)0ULL, env);
}

extern \"C\" void lk_fk_tc_state_destroy(LkTcState *st) {
  lk_tc_state_destroy(st);
}

extern \"C\" u64 lk_fk_whnf_core(
    LkTcState *st, u64 e, u32 cheap_rec, u32 cheap_proj,
    lean::AccelHooks *hooks, u32 *out_err) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 0ULL;
  }
  lk_fk_sync_ctx_env(st, st->env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_whnf_core(tc, e, cheap_rec, cheap_proj);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_tc_destroy(tc);
  c0_mheap_free(&st->rt->mh, raw);
  return r;
}

extern \"C\" u64 lk_fk_whnf(
    LkTcState *st, u64 e, lean::AccelHooks *hooks, u32 *out_err) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 0ULL;
  }
  lk_fk_sync_ctx_env(st, st->env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_whnf(tc, e);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_tc_destroy(tc);
  c0_mheap_free(&st->rt->mh, raw);
  return r;
}

extern \"C\" u32 lk_fk_is_def_eq(
    LkTcState *st, u64 t, u64 s, lean::AccelHooks *hooks, u32 *out_err) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return LK_TC_ERR;
  }
  lk_fk_sync_ctx_env(st, st->env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return LK_TC_ERR;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 0ULL, 0ULL, hooks);
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == LK_TC_ERR && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_tc_destroy(tc);
  c0_mheap_free(&st->rt->mh, raw);
  return r;
}

extern \"C\" u64 lk_fk_infer(
    LkTcState *st, u64 e, u32 safety, lean::AccelHooks *hooks, u32 *out_err) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 0ULL;
  }
  lk_fk_sync_ctx_env(st, st->env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_infer(tc, e);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_tc_destroy(tc);
  c0_mheap_free(&st->rt->mh, raw);
  return r;
}

extern \"C\" u64 lk_fk_check(
    LkTcState *st, u64 e, u64 lparams, u32 safety,
    lean::AccelHooks *hooks, u32 *out_err) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 0ULL;
  }
  lk_fk_sync_ctx_env(st, st->env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_check(tc, e, lparams);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_tc_destroy(tc);
  c0_mheap_free(&st->rt->mh, raw);
  return r;
}

extern \"C\" u32 lk_fk_add_decl_lim(
    LkTcState *st, u64 decl, u32 check, u64 max_rec_depth, u64 fuel,
    lean::AccelHooks *hooks) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) {
    return 13u;
  }
  LkRuntime *rt = st->rt;
  u64 ad_st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (ad_st_raw == 0ULL) {
    return 15u;
  }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL);
  if (ctx_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ad_st_raw);
    return 15u;
  }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ctx_raw);
    c0_mheap_free(&rt->mh, ad_st_raw);
    return 15u;
  }
  LkTcState *ad_st = (LkTcState *)ad_st_raw;
  if (lk_tc_state_init(ad_st, rt, st->pool, st->env) == 0u) {
    c0_mheap_free(&rt->mh, ops_raw);
    c0_mheap_free(&rt->mh, ctx_raw);
    c0_mheap_free(&rt->mh, ad_st_raw);
    return 15u;
  }
  /* Upstream 4.38.0 `scope_max_rec_depth` scales non-zero `max_rec_depth` by 16x (`<< 4`)
     with clamp at `>= (1ULL << 60)` -> `UINT64_MAX`; `0` defaults to `16384` (1024 * 16). */
  u64 eff_max_rd = (max_rec_depth == 0ULL) ? 16384ULL
    : ((max_rec_depth >= 0x1000000000000000ULL) ? 0xFFFFFFFFFFFFFFFFULL
       : (max_rec_depth << 4ULL));
  LkFkCtx *ctx = (LkFkCtx *)ctx_raw;
  ctx->st = ad_st;
  ctx->hooks = hooks;
  ctx->max_rec_depth = eff_max_rd;
  ctx->fuel = fuel;
  ctx->last_err = 0u;
  ctx->_pad = check & 0x3FF00000u;
  LkFkAddDeclOps *ops = (LkFkAddDeclOps *)ops_raw;
  ops->check_fn = lk_fk_ad_check;
  ops->ensure_sort_fn = lk_fk_ad_ensure_sort;
  ops->is_prop_fn = lk_fk_ad_is_prop;
  ops->is_def_eq_fn = lk_fk_ad_is_def_eq;
  ops->add_inductive_fn = lk_fk_ad_add_inductive;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u;
  ops->_pad = 0u;
  u32 do_check = ((check & 0xFFFFFu) != 0u) ? 1u : 0u;
  u32 rc = lk_env_add_decl(rt, (void *)st->pool, st->env, decl, do_check, ops);
  lk_tc_state_destroy(ad_st);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  c0_mheap_free(&rt->mh, ad_st_raw);
  return rc;
}

extern \"C\" u32 lk_fk_add_decl(
    LkTcState *st, u64 decl, u32 check, lean::AccelHooks *hooks, u32 *out_err) {
  u32 rc = lk_fk_add_decl_lim(st, decl, check, 0ULL, 0ULL, hooks);
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}
"

/-! ## 4. Portable SWAR `popcnt64` & Semantics-Preserving Slab Rewriter (`<= std3`) -/

/-- Pure 64-bit SWAR popcount body (`0` hardware `POPCNT`, `0` memory accesses, `0` exits)
used by AArch64 (`popcnt := false`) in place of `OpCode.popcnt 64`. -/
@[expose] def lk_popcnt64_swarBody : Func [i64] [i64] := fun _ _ (x, ()) =>
  .let_ ⟨.lshr i64, (.var x, (.imm 1#64, ()))⟩ fun (s1, ()) =>
  .let_ ⟨.and i64, (.var s1, (.imm 0x5555555555555555#64, ()))⟩ fun (m1, ()) =>
  .let_ ⟨.sub i64, (.var x, (.var m1, ()))⟩ fun (x1, ()) =>
  .let_ ⟨.and i64, (.var x1, (.imm 0x3333333333333333#64, ()))⟩ fun (l2, ()) =>
  .let_ ⟨.lshr i64, (.var x1, (.imm 2#64, ()))⟩ fun (s2, ()) =>
  .let_ ⟨.and i64, (.var s2, (.imm 0x3333333333333333#64, ()))⟩ fun (r2, ()) =>
  .let_ ⟨.add i64, (.var l2, (.var r2, ()))⟩ fun (x2, ()) =>
  .let_ ⟨.lshr i64, (.var x2, (.imm 4#64, ()))⟩ fun (s4, ()) =>
  .let_ ⟨.add i64, (.var x2, (.var s4, ()))⟩ fun (a4, ()) =>
  .let_ ⟨.and i64, (.var a4, (.imm 0x0F0F0F0F0F0F0F0F#64, ()))⟩ fun (x3, ()) =>
  .let_ ⟨.mul i64, (.var x3, (.imm 0x0101010101010101#64, ()))⟩ fun (p, ()) =>
  .let_ ⟨.lshr i64, (.var p, (.imm 56#64, ()))⟩ fun (res, ()) =>
  .ret (.var res, ())

/-- Pure 64-bit SWAR popcount `Fn` (`<= std3`). -/
@[expose] def lk_popcnt64_swar : Fn :=
  ⟨"lk_popcnt64_swar", [i64], [i64], lk_popcnt64_swarBody⟩

theorem lk_popcnt64_swar_wf : lk_popcnt64_swar.Wf :=
  Func.wf_of_reify rfl

/-- Rewrite a single `.let_ ⟨code, args⟩ k` step, replacing `OpCode.popcnt 64` with
`call "lk_popcnt64_swar"`. -/
@[expose] def replacePopcnt64Code {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig ts : List Ty} → (code : OpCode sig ts) → Tup (Arg V) sig →
    (Tup V ts → Expr V L rs) → Expr V L rs
  | _, _, .popcnt n, args, k =>
    if h : n = 64 then
      .call "lk_popcnt64_swar" (as := [.bits 64]) (bs := [.bits 64])
        (h ▸ args) (fun r => k (h.symm ▸ r)) .auto
    else .let_ ⟨.popcnt n, args⟩ k
  | _, _, code, args, k => .let_ ⟨code, args⟩ k

mutual
/-- Semantics-preserving PHOAS pass replacing `OpCode.popcnt 64` with `call "lk_popcnt64_swar"`,
giving AArch64 (`popcnt := false`) the exact same `Func.wp` guarantees as x86-64 slab code. -/
@[expose] def replacePopcnt64Expr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ ⟨code, args⟩ k => replacePopcnt64Code code args (fun r => replacePopcnt64Expr (k r))
  | .roAddr s k => .roAddr s (fun v => replacePopcnt64Expr (k v))
  | .fnAddr s k => .fnAddr s (fun v => replacePopcnt64Expr (k v))
  | .load t a k => .load t a (fun v => replacePopcnt64Expr (k v))
  | .store v a k => .store v a (replacePopcnt64Expr k)
  | .call f args k hinl => .call f args (fun r => replacePopcnt64Expr (k r)) hinl
  | .callTable tbl idx args k =>
    .callTable tbl idx args (fun r => replacePopcnt64Expr (k r))
  | .callInd fn args k => .callInd fn args (fun r => replacePopcnt64Expr (k r))
  | .stackalloc sz al body k =>
    .stackalloc sz al (fun p l => replacePopcnt64Expr (body p l))
      (fun r => replacePopcnt64Expr (k r))
  | .jnz c t e => .jnz c (replacePopcnt64Expr t) (replacePopcnt64Expr e)
  | .jump l args => .jump l args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bs k =>
    .group (fun ls => replacePopcnt64Blocks (bs ls)) (fun ls => replacePopcnt64Expr (k ls))

@[expose] def replacePopcnt64Blocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => replacePopcnt64Expr (b xs)) (replacePopcnt64Blocks bs)
end

/-- Lift `replacePopcnt64Expr` to a whole `Fn`. -/
@[expose] def replacePopcnt64Fn (f : Fn) : Fn :=
  { f with body := fun V L xs => replacePopcnt64Expr (f.body V L xs) }

/-- Pure 64-bit SWAR popcount expression matching `lk_popcnt64_swar`. -/
@[expose] def swarPopcnt64 (x : BitVec 64) : BitVec 64 :=
  let x1 := x - ((x >>> 1) &&& 0x5555555555555555#64)
  let x2 := (x1 &&& 0x3333333333333333#64) + ((x1 >>> 2) &&& 0x3333333333333333#64)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0F0F0F0F0F0F0F0F#64
  (x3 * 0x0101010101010101#64) >>> 56

private def swar1_8 (b : BitVec 8) : BitVec 8 := b - ((b >>> 1) &&& 0x55#8)
private def swar2_8 (b : BitVec 8) : BitVec 8 :=
  (swar1_8 b &&& 0x33#8) + ((swar1_8 b >>> 2) &&& 0x33#8)
private def swar3_8 (b : BitVec 8) : BitVec 8 :=
  (swar2_8 b + (swar2_8 b >>> 4)) &&& 0x0F#8

private def swarByteOk (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  let s1 := swar1_8 b
  let s2 := swar2_8 b
  let s3 := swar3_8 b
  ((b >>> 1) &&& 0x55#8).toNat ≤ b.toNat &&
  (s1 &&& 0x33#8).toNat + ((s1 >>> 2) &&& 0x33#8).toNat < 256 &&
  s2.toNat ≤ 68 && s2.toNat % 16 ≤ 4 && s3 == b.cpop && s3.toNat ≤ 8

private theorem swarByteOk_all (b : BitVec 8) : swarByteOk b.toNat = true := by
  have h0 : (List.range 64).all swarByteOk = true := by decide
  have h1 : (List.range 64).all (fun k => swarByteOk (64 + k)) = true := by decide
  have h2 : (List.range 64).all (fun k => swarByteOk (128 + k)) = true := by decide
  have h3 : (List.range 64).all (fun k => swarByteOk (192 + k)) = true := by decide
  have hlt := b.isLt
  by_cases c0 : b.toNat < 64
  · exact List.all_eq_true.mp h0 b.toNat (List.mem_range.mpr c0)
  · by_cases c1 : b.toNat < 128
    · have := List.all_eq_true.mp h1 (b.toNat - 64) (List.mem_range.mpr (by omega))
      simpa [show 64 + (b.toNat - 64) = b.toNat by omega] using this
    · by_cases c2 : b.toNat < 192
      · have := List.all_eq_true.mp h2 (b.toNat - 128) (List.mem_range.mpr (by omega))
        simpa [show 128 + (b.toNat - 128) = b.toNat by omega] using this
      · have := List.all_eq_true.mp h3 (b.toNat - 192) (List.mem_range.mpr (by omega))
        simpa [show 192 + (b.toNat - 192) = b.toNat by omega] using this

private theorem toNat_append_add {m : Nat} (a : BitVec m) (b : BitVec 8) :
    (a ++ b).toNat = a.toNat * 256 + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem sub_append {m : Nat} (a c : BitVec m) (b d : BitVec 8)
    (hdb : d.toNat ≤ b.toNat) (hca : c.toNat ≤ a.toNat) :
    (a ++ b) - (c ++ d) = (a - c) ++ (b - d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le, toNat_append_add, toNat_append_add, toNat_append_add,
    BitVec.toNat_sub_of_le hca, BitVec.toNat_sub_of_le hdb]
  · omega
  · rw [BitVec.le_def, toNat_append_add, toNat_append_add]; omega

private theorem add_append {m : Nat} (a c : BitVec m) (b d : BitVec 8)
    (hbd : b.toNat + d.toNat < 256) (hac : a.toNat + c.toNat < 2 ^ m) :
    (a ++ b) + (c ++ d) = (a + c) ++ (b + d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_append_add, toNat_append_add, toNat_append_add,
    BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbd]
  have htot : a.toNat * 256 + b.toNat + (c.toNat * 256 + d.toNat) < 2 ^ (m + 8) := by
    rw [Nat.pow_add]; omega
  rw [Nat.mod_eq_of_lt htot]; omega

private theorem shr_and_append {m : Nat} (k : Nat) (a mhi : BitVec m) (b mlo : BitVec 8)
    (hmask : ∀ i : Nat, 8 - k ≤ i → mlo.getLsbD i = false) :
    (((a ++ b) >>> k) &&& (mhi ++ mlo)) = ((a >>> k) &&& mhi) ++ ((b >>> k) &&& mlo) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
    by_cases hk : k + i < 8
    · simp [hk]
    · have hm0 : mlo.getLsbD i = false := hmask i (by omega)
      simp [hm0]
  · have hge : ¬(k + i < 8) := by omega
    simp only [h8, hge, ↓reduceIte]
    have : k + i - 8 = k + (i - 8) := by omega
    rw [this]

private theorem add_shr4_and_append {m : Nat} (a mhi : BitVec m) (b : BitVec 8)
    (hb : b.toNat ≤ 68) (ha : a.toNat % 16 ≤ 4) (ha_sum : a.toNat + a.toNat / 16 < 2 ^ m) :
    (((a ++ b) + ((a ++ b) >>> 4)) &&& (mhi ++ 0x0F#8)) =
      (((a + (a >>> 4)) &&& mhi) ++ ((b + (b >>> 4)) &&& 0x0F#8)) := by
  have h1 : (a ++ b) + ((a ++ b) >>> 4) =
      (a + (a >>> 4)) ++ (b + (b >>> 4) + BitVec.ofNat 8 (16 * (a.toNat % 16))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_append_add, toNat_append_add,
      BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_eq_div_pow]
    have hlo : b.toNat + b.toNat / 16 + 16 * (a.toNat % 16) < 256 := by omega
    rw [Nat.mod_eq_of_lt ha_sum]
    have h16 : 16 * (a.toNat % 16) % 256 = 16 * (a.toNat % 16) := by omega
    have hm1 : (b.toNat + b.toNat / 16) % 256 = b.toNat + b.toNat / 16 := by omega
    rw [h16, hm1, Nat.mod_eq_of_lt hlo]
    have hdiv : (a.toNat * 256 + b.toNat) / 2 ^ 4 = a.toNat * 16 + b.toNat / 16 := by omega
    rw [hdiv]
    have htot : a.toNat * 256 + b.toNat + (a.toNat * 16 + b.toNat / 16) < 2 ^ (m + 8) := by
      rw [Nat.pow_add]; omega
    rw [Nat.mod_eq_of_lt htot]; omega
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
    by_cases h4 : i < 4
    · have hlow4 : (b + (b >>> 4) + BitVec.ofNat 8 (16 * (a.toNat % 16))).getLsbD i =
          (b + (b >>> 4)).getLsbD i := by
        have hsum : (b + (b >>> 4) + BitVec.ofNat 8 (16 * (a.toNat % 16))).toNat % 16 =
            (b + (b >>> 4)).toNat % 16 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow]
          omega
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have : ∀ u v : Nat, u % 16 = v % 16 → i < 4 → (u / 2 ^ i) % 2 = (v / 2 ^ i) % 2 := by
          intro u v huv hi4
          match i with
          | 0 | 1 | 2 | 3 => omega
          | n + 4 => omega
        rw [this _ _ hsum h4]
      rw [hlow4]
    · have h0 : (0x0F#8).getLsbD i = false := by
        match i with
        | 0 | 1 | 2 | 3 => omega
        | 4 | 5 | 6 | 7 => decide
        | n + 8 => omega
      simp [h0]
  · simp [h8]

private theorem cpop_append_toNat {m : Nat} (a : BitVec m) (b : BitVec 8) :
    (a ++ b).cpop.toNat = a.cpop.toNat + b.cpop.toNat := by
  have hrec : ∀ {w} (v : BitVec w) k acc,
      BitVec.cpopNatRec v k acc = acc + BitVec.cpopNatRec v k 0 := by
    intro w v k; induction k with
    | zero => intro acc; simp [BitVec.cpopNatRec]
    | succ k ih =>
      intro acc
      rw [BitVec.cpopNatRec, BitVec.cpopNatRec, ih, ih (0 + _)]
      omega
  have hsplit : ∀ k, k ≤ m →
      BitVec.cpopNatRec (a ++ b) (k + 8) 0 =
        BitVec.cpopNatRec a k 0 + BitVec.cpopNatRec b 8 0 := by
    intro k; induction k with
    | zero =>
      intro _
      have heq : ∀ j, j ≤ 8 → BitVec.cpopNatRec (a ++ b) j 0 = BitVec.cpopNatRec b j 0 := by
        intro j; induction j with
        | zero => intro _; rfl
        | succ j ihj =>
          intro hj
          rw [BitVec.cpopNatRec, BitVec.cpopNatRec, BitVec.getLsbD_append]
          have hj8 : j < 8 := by omega
          simp only [hj8, ↓reduceIte]
          rw [hrec (a ++ b) j, hrec b j, ihj (by omega)]
      simpa [BitVec.cpopNatRec] using heq 8 (Nat.le_refl 8)
    | succ k ihk =>
      intro hk
      have h1 : (a ++ b).cpopNatRec (k + 1 + 8) 0 =
          (a ++ b).cpopNatRec (k + 8) (0 + ((a ++ b).getLsbD (k + 8)).toNat) := by
        rw [Nat.succ_add]; rfl
      have h2 : a.cpopNatRec (k + 1) 0 = a.cpopNatRec k (0 + (a.getLsbD k).toNat) := rfl
      rw [h1, h2, BitVec.getLsbD_append]
      have hge : ¬(k + 8 < 8) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel]
      rw [hrec (a ++ b) (k + 8), hrec a k, ihk (by omega)]
      omega
  rw [BitVec.toNat_cpop, BitVec.toNat_cpop, BitVec.toNat_cpop]
  exact hsplit m (Nat.le_refl m)

private theorem swar_step_all {m : Nat} (a : BitVec m) (b : BitVec 8)
    (m55 m33 m0f : BitVec m)
    (h1_le : ((a >>> 1) &&& m55).toNat ≤ a.toNat)
    (h2_lt : ((a - ((a >>> 1) &&& m55)) &&& m33).toNat +
             (((a - ((a >>> 1) &&& m55)) >>> 2) &&& m33).toNat < 2 ^ m)
    (ha2_mod16 : (((a - ((a >>> 1) &&& m55)) &&& m33) +
                  (((a - ((a >>> 1) &&& m55)) >>> 2) &&& m33)).toNat % 16 ≤ 4)
    (ha2_sum : (((a - ((a >>> 1) &&& m55)) &&& m33) +
                (((a - ((a >>> 1) &&& m55)) >>> 2) &&& m33)).toNat +
               (((a - ((a >>> 1) &&& m55)) &&& m33) +
                (((a - ((a >>> 1) &&& m55)) >>> 2) &&& m33)).toNat / 16 < 2 ^ m) :
    let x := a ++ b
    let x1 := x - ((x >>> 1) &&& (m55 ++ 0x55#8))
    let x2 := (x1 &&& (m33 ++ 0x33#8)) + ((x1 >>> 2) &&& (m33 ++ 0x33#8))
    let x3 := (x2 + (x2 >>> 4)) &&& (m0f ++ 0x0F#8)
    let a1 := a - ((a >>> 1) &&& m55)
    let a2 := (a1 &&& m33) + ((a1 >>> 2) &&& m33)
    let a3 := (a2 + (a2 >>> 4)) &&& m0f
    x3 = a3 ++ b.cpop ∧
    ((x >>> 1) &&& (m55 ++ 0x55#8)).toNat ≤ x.toNat ∧
    (x1 &&& (m33 ++ 0x33#8)).toNat + ((x1 >>> 2) &&& (m33 ++ 0x33#8)).toNat < 2 ^ (m + 8) ∧
    x2.toNat % 16 ≤ 4 ∧
    x2.toNat + x2.toNat / 16 < 2 ^ (m + 8) := by
  have hok := swarByteOk_all b
  simp only [swarByteOk, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hb1, hb2⟩, hb68⟩, hbm16⟩, hb3⟩, _⟩
  have hm55 : ∀ i, 8 - 1 ≤ i → (0x55#8).getLsbD i = false := by
    intro i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | 7 => decide | n + 8 => simp
  have hm33 : ∀ i, 8 - 2 ≤ i → (0x33#8).getLsbD i = false := by
    intro i hi; match i with | 0 | 1 | 2 | 3 | 4 | 5 => omega | 6 | 7 => decide | n + 8 => simp
  have hand : ∀ {w} (u v : BitVec w) (p q : BitVec 8),
      (u ++ p) &&& (v ++ q) = (u &&& v) ++ (p &&& q) := by
    intro w u v p q; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]; split <;> rfl
  have hsh1 := shr_and_append 1 a m55 b 0x55#8 hm55
  have hsub := sub_append a ((a >>> 1) &&& m55) b ((b >>> 1) &&& 0x55#8) hb1 h1_le
  dsimp only [swar1_8, swar2_8, swar3_8] at hb2 hb68 hbm16 hb3
  have hx2_eq :
      ((a - ((a >>> 1) &&& m55)) ++ (b - ((b >>> 1) &&& 0x55#8)) &&& (m33 ++ 0x33#8)) +
        (((a - ((a >>> 1) &&& m55)) ++ (b - ((b >>> 1) &&& 0x55#8))) >>> 2 &&& (m33 ++ 0x33#8)) =
      (((a - ((a >>> 1) &&& m55)) &&& m33) + (((a - ((a >>> 1) &&& m55)) >>> 2) &&& m33)) ++
        (((b - ((b >>> 1) &&& 0x55#8)) &&& 0x33#8) +
          (((b - ((b >>> 1) &&& 0x55#8)) >>> 2) &&& 0x33#8)) := by
    rw [hand, shr_and_append 2 _ m33 _ 0x33#8 hm33, add_append _ _ _ _ hb2 h2_lt]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsh1, hsub, hx2_eq, add_shr4_and_append _ m0f _ hb68 ha2_mod16 ha2_sum, hb3]
  · rw [hsh1, toNat_append_add, toNat_append_add]; omega
  · rw [hsh1, hsub, hand, shr_and_append 2 _ m33 _ 0x33#8 hm33, toNat_append_add, toNat_append_add]
    rw [Nat.pow_add]; omega
  · rw [hsh1, hsub, hx2_eq, toNat_append_add]; omega
  · rw [hsh1, hsub, hx2_eq, toNat_append_add, Nat.pow_add]; omega

private theorem mul_split_add (p a b c d : Nat) (h : a = b + c + d) :
    p * a = p * b + p * c + p * d := by
  rw [h, Nat.mul_add, Nat.mul_add]

private theorem swar_mul_shr_eq (p0 p1 p2 p3 p4 p5 p6 p7 : Nat)
    (h0 : p0 ≤ 8) (h1 : p1 ≤ 8) (h2 : p2 ≤ 8) (h3 : p3 ≤ 8)
    (h4 : p4 ≤ 8) (h5 : p5 ≤ 8) (h6 : p6 ≤ 8) (h7 : p7 ≤ 8) :
    ((((((((p7 * 256 + p6) * 256 + p5) * 256 + p4) * 256 + p3) * 256 + p2) * 256 + p1) *
      256 + p0) * 0x0101010101010101 % 2 ^ 64) / 2 ^ 56 =
      p7 + p6 + p5 + p4 + p3 + p2 + p1 + p0 := by
  have hexp :
      (((((((p7 * 256 + p6) * 256 + p5) * 256 + p4) * 256 + p3) * 256 + p2) * 256 + p1) *
        256 + p0) * 0x0101010101010101 =
      p7 * (256 ^ 7 * 0x0101010101010101) +
      p6 * (256 ^ 6 * 0x0101010101010101) +
      p5 * (256 ^ 5 * 0x0101010101010101) +
      p4 * (256 ^ 4 * 0x0101010101010101) +
      p3 * (256 ^ 3 * 0x0101010101010101) +
      p2 * (256 ^ 2 * 0x0101010101010101) +
      p1 * (256 ^ 1 * 0x0101010101010101) +
      p0 * 0x0101010101010101 := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  have c7 : 256 ^ 7 * 0x0101010101010101 = 2 ^ 64 * 0x01010101010101 + 2 ^ 56 + 0 := by decide
  have c6 : 256 ^ 6 * 0x0101010101010101 =
      2 ^ 64 * 0x010101010101 + 2 ^ 56 + 0x01000000000000 := by decide
  have c5 : 256 ^ 5 * 0x0101010101010101 =
      2 ^ 64 * 0x0101010101 + 2 ^ 56 + 0x01010000000000 := by decide
  have c4 : 256 ^ 4 * 0x0101010101010101 =
      2 ^ 64 * 0x01010101 + 2 ^ 56 + 0x01010100000000 := by decide
  have c3 : 256 ^ 3 * 0x0101010101010101 =
      2 ^ 64 * 0x010101 + 2 ^ 56 + 0x01010101000000 := by decide
  have c2 : 256 ^ 2 * 0x0101010101010101 =
      2 ^ 64 * 0x0101 + 2 ^ 56 + 0x01010101010000 := by decide
  have c1 : 256 ^ 1 * 0x0101010101010101 =
      2 ^ 64 * 0x01 + 2 ^ 56 + 0x01010101010100 := by decide
  have c0 : 0x0101010101010101 = 2 ^ 64 * 0 + 2 ^ 56 + 0x01010101010101 := by decide
  rw [hexp, mul_split_add p7 _ _ _ _ c7, mul_split_add p6 _ _ _ _ c6,
    mul_split_add p5 _ _ _ _ c5, mul_split_add p4 _ _ _ _ c4,
    mul_split_add p3 _ _ _ _ c3, mul_split_add p2 _ _ _ _ c2,
    mul_split_add p1 _ _ _ _ c1, mul_split_add p0 _ _ _ _ c0]
  let q := p7 * 0x01010101010101 + p6 * 0x010101010101 + p5 * 0x0101010101 +
    p4 * 0x01010101 + p3 * 0x010101 + p2 * 0x0101 + p1 * 0x01 + p0 * 0
  let s := p7 + p6 + p5 + p4 + p3 + p2 + p1 + p0
  let r := p7 * 0 + p6 * 0x01000000000000 + p5 * 0x01010000000000 +
    p4 * 0x01010100000000 + p3 * 0x01010101000000 + p2 * 0x01010101010000 +
    p1 * 0x01010101010100 + p0 * 0x01010101010101
  have hre :
      p7 * (2 ^ 64 * 0x01010101010101) + p7 * 2 ^ 56 + p7 * 0 +
      (p6 * (2 ^ 64 * 0x010101010101) + p6 * 2 ^ 56 + p6 * 0x01000000000000) +
      (p5 * (2 ^ 64 * 0x0101010101) + p5 * 2 ^ 56 + p5 * 0x01010000000000) +
      (p4 * (2 ^ 64 * 0x01010101) + p4 * 2 ^ 56 + p4 * 0x01010100000000) +
      (p3 * (2 ^ 64 * 0x010101) + p3 * 2 ^ 56 + p3 * 0x01010101000000) +
      (p2 * (2 ^ 64 * 0x0101) + p2 * 2 ^ 56 + p2 * 0x01010101010000) +
      (p1 * (2 ^ 64 * 0x01) + p1 * 2 ^ 56 + p1 * 0x01010101010100) +
      (p0 * (2 ^ 64 * 0) + p0 * 2 ^ 56 + p0 * 0x01010101010101) =
      2 ^ 64 * q + (s * 2 ^ 56 + r) := by
    have hgen :
        ∀ a7 b7 c7' a6 b6 c6' a5 b5 c5' a4 b4 c4' a3 b3 c3' a2 b2 c2' a1 b1 c1' a0 b0 c0' : Nat,
        (a7 + b7 + c7') + (a6 + b6 + c6') + (a5 + b5 + c5') + (a4 + b4 + c4') +
        (a3 + b3 + c3') + (a2 + b2 + c2') + (a1 + b1 + c1') + (a0 + b0 + c0') =
        (a7 + a6 + a5 + a4 + a3 + a2 + a1 + a0) +
        ((b7 + b6 + b5 + b4 + b3 + b2 + b1 + b0) +
         (c7' + c6' + c5' + c4' + c3' + c2' + c1' + c0')) := by intros; omega
    rw [hgen]
    dsimp only [q, s, r]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm]
  have hr : r < 2 ^ 56 := by
    have hle : r ≤ 8 * 0 + 8 * 0x01000000000000 + 8 * 0x01010000000000 +
        8 * 0x01010100000000 + 8 * 0x01010101000000 + 8 * 0x01010101010000 +
        8 * 0x01010101010100 + 8 * 0x01010101010101 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h7) (Nat.mul_le_mul_right _ h6))
          (Nat.mul_le_mul_right _ h5)) (Nat.mul_le_mul_right _ h4)) (Nat.mul_le_mul_right _ h3))
        (Nat.mul_le_mul_right _ h2)) (Nat.mul_le_mul_right _ h1)) (Nat.mul_le_mul_right _ h0)
    exact Nat.lt_of_le_of_lt hle (by decide)
  have hsr : s * 2 ^ 56 + r < 2 ^ 64 := by
    have hs : s ≤ 64 := by dsimp only [s]; omega
    have h1 : s * 2 ^ 56 ≤ 64 * 2 ^ 56 := Nat.mul_le_mul_right _ hs
    have h2 : 64 * 2 ^ 56 + 2 ^ 56 ≤ 2 ^ 64 := by decide
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _)
      (Nat.le_trans (Nat.add_le_add_right h1 _) h2)
  rw [hre, Nat.mul_add_mod, Nat.mod_eq_of_lt hsr, Nat.mul_comm s (2 ^ 56),
    Nat.mul_add_div (by decide : 0 < 2 ^ 56), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Exact 64-bit SWAR popcount equality (`swarPopcnt64 x = x.cpop`, `<= std3`, zero `bv_decide`).
-/
theorem swarPopcnt64_eq_cpop (x : BitVec 64) : swarPopcnt64 x = x.cpop := by
  let b0 : BitVec 8 := x.setWidth 8
  let b1 : BitVec 8 := (x >>> 8).setWidth 8
  let b2 : BitVec 8 := (x >>> 16).setWidth 8
  let b3 : BitVec 8 := (x >>> 24).setWidth 8
  let b4 : BitVec 8 := (x >>> 32).setWidth 8
  let b5 : BitVec 8 := (x >>> 40).setWidth 8
  let b6 : BitVec 8 := (x >>> 48).setWidth 8
  let b7 : BitVec 8 := (x >>> 56).setWidth 8
  have hx : x = ((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) ++ b0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [b0, b1, b2, b3, b4, b5, b6, b7, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    by_cases h0 : i < 8
    · simp [h0]
    · by_cases h1 : i - 8 < 8
      · simp [h0, h1, show 8 + (i - 8) = i by omega]
      · by_cases h2 : i - 8 - 8 < 8
        · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega]
        · by_cases h3 : i - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega]
          · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
              · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
                · simp [h0, h1, h2, h3, h4, h5, h6,
                    show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
                · have h7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                  simp [h0, h1, h2, h3, h4, h5, h6, h7,
                    show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  have hok7 := swarByteOk_all b7
  simp only [swarByteOk, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hok7
  rcases hok7 with ⟨⟨⟨⟨⟨h7_1, h7_2⟩, h7_68⟩, h7_m16⟩, h7_3⟩, h7_le⟩
  dsimp only [swar1_8, swar2_8, swar3_8] at h7_2 h7_68 h7_m16 h7_3
  have h7_sum : ((b7 - ((b7 >>> 1) &&& 0x55#8) &&& 0x33#8) +
      ((b7 - ((b7 >>> 1) &&& 0x55#8)) >>> 2 &&& 0x33#8)).toNat +
      ((b7 - ((b7 >>> 1) &&& 0x55#8) &&& 0x33#8) +
      ((b7 - ((b7 >>> 1) &&& 0x55#8)) >>> 2 &&& 0x33#8)).toNat / 16 < 2 ^ 8 := by omega
  let m55_2 := 0x55#8 ++ 0x55#8
  let m55_3 := m55_2 ++ 0x55#8
  let m55_4 := m55_3 ++ 0x55#8
  let m55_5 := m55_4 ++ 0x55#8
  let m55_6 := m55_5 ++ 0x55#8
  let m55_7 := m55_6 ++ 0x55#8
  let m33_2 := 0x33#8 ++ 0x33#8
  let m33_3 := m33_2 ++ 0x33#8
  let m33_4 := m33_3 ++ 0x33#8
  let m33_5 := m33_4 ++ 0x33#8
  let m33_6 := m33_5 ++ 0x33#8
  let m33_7 := m33_6 ++ 0x33#8
  let m0f_2 := 0x0F#8 ++ 0x0F#8
  let m0f_3 := m0f_2 ++ 0x0F#8
  let m0f_4 := m0f_3 ++ 0x0F#8
  let m0f_5 := m0f_4 ++ 0x0F#8
  let m0f_6 := m0f_5 ++ 0x0F#8
  let m0f_7 := m0f_6 ++ 0x0F#8
  have s6 := swar_step_all b7 b6 0x55#8 0x33#8 0x0F#8 h7_1 h7_2 h7_m16 h7_sum
  have s5 := swar_step_all (b7 ++ b6) b5 m55_2 m33_2 m0f_2
    s6.2.1 s6.2.2.1 s6.2.2.2.1 s6.2.2.2.2
  have s4 := swar_step_all ((b7 ++ b6) ++ b5) b4 m55_3 m33_3 m0f_3
    s5.2.1 s5.2.2.1 s5.2.2.2.1 s5.2.2.2.2
  have s3 := swar_step_all (((b7 ++ b6) ++ b5) ++ b4) b3 m55_4 m33_4 m0f_4
    s4.2.1 s4.2.2.1 s4.2.2.2.1 s4.2.2.2.2
  have s2 := swar_step_all ((((b7 ++ b6) ++ b5) ++ b4) ++ b3) b2 m55_5 m33_5 m0f_5
    s3.2.1 s3.2.2.1 s3.2.2.2.1 s3.2.2.2.2
  have s1 := swar_step_all (((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) b1 m55_6 m33_6 m0f_6
    s2.2.1 s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2
  have s0 := swar_step_all ((((((b7 ++ b6) ++ b5) ++ b4) ++ b3) ++ b2) ++ b1) b0 m55_7 m33_7 m0f_7
    s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2
  have hm55 : m55_7 ++ 0x55#8 = 0x5555555555555555#64 := by decide
  have hm33 : m33_7 ++ 0x33#8 = 0x3333333333333333#64 := by decide
  have hm0f : m0f_7 ++ 0x0F#8 = 0x0F0F0F0F0F0F0F0F#64 := by decide
  have hx3 : (((x - ((x >>> 1) &&& 0x5555555555555555#64) &&& 0x3333333333333333#64) +
      ((x - ((x >>> 1) &&& 0x5555555555555555#64)) >>> 2 &&& 0x3333333333333333#64)) +
      (((x - ((x >>> 1) &&& 0x5555555555555555#64) &&& 0x3333333333333333#64) +
      ((x - ((x >>> 1) &&& 0x5555555555555555#64)) >>> 2 &&& 0x3333333333333333#64)) >>> 4) &&&
      0x0F0F0F0F0F0F0F0F#64) =
      ((((((b7.cpop ++ b6.cpop) ++ b5.cpop) ++ b4.cpop) ++ b3.cpop) ++ b2.cpop) ++ b1.cpop) ++
        b0.cpop := by
    rw [hx, ← hm55, ← hm33, ← hm0f]
    have h0' := s0.1
    rw [s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, h7_3] at h0'
    exact h0'
  have hcpop_le : ∀ b : BitVec 8, b.cpop.toNat ≤ 8 := fun b => by
    have h := swarByteOk_all b
    simp only [swarByteOk, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    rw [← h.1.2]; exact h.2
  dsimp only [swarPopcnt64]
  rw [hx3]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [toNat_append_add, toNat_append_add, toNat_append_add, toNat_append_add,
    toNat_append_add, toNat_append_add, toNat_append_add]
  rw [hx, cpop_append_toNat, cpop_append_toNat, cpop_append_toNat, cpop_append_toNat,
    cpop_append_toNat, cpop_append_toNat, cpop_append_toNat]
  have hmul : (0x0101010101010101#64).toNat = 0x0101010101010101 := by decide
  rw [hmul]
  exact swar_mul_shr_eq b0.cpop.toNat b1.cpop.toNat b2.cpop.toNat b3.cpop.toNat
    b4.cpop.toNat b5.cpop.toNat b6.cpop.toNat b7.cpop.toNat
    (hcpop_le b0) (hcpop_le b1) (hcpop_le b2) (hcpop_le b3)
    (hcpop_le b4) (hcpop_le b5) (hcpop_le b6) (hcpop_le b7)

/-- Exact zero-exit functional WP characterization of `lk_popcnt64_swar` (`<= std3`): computes
exact `x.cpop` with untouched memory and zero exits. -/
theorem lk_popcnt64_swar_wp_iff (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (P : Post [i64]) (E : XPost) :
    Func.wp Γ lk_popcnt64_swarBody (x, ()) m P E ↔ P (x.cpop, ()) m := by
  have heq : swarPopcnt64 x = x.cpop := swarPopcnt64_eq_cpop x
  dsimp only [Func.wp, lk_popcnt64_swarBody, wp, Op.wp, OpCode.wp, Arg.val, vals, lift2, i64]
  have hsh : ∀ (v : BitVec 64) (k : BitVec 64), v >>> (k.toNat % 64) = v >>> (k.toNat % 64) :=
    fun _ _ => rfl
  have h1 : (1#64).toNat % 64 = 1 := by decide
  have h2 : (2#64).toNat % 64 = 2 := by decide
  have h4 : (4#64).toNat % 64 = 4 := by decide
  have h56 : (56#64).toNat % 64 = 56 := by decide
  rw [h1, h2, h4, h56]
  exact Iff.of_eq (congrArg (fun v => P (v, ()) m) heq)

/-- Zero-exit functional WP specification of `lk_popcnt64_swar` (`<= std3`). -/
theorem lk_popcnt64_swar_wp (Γ : Env) (x : BitVec 64) (m : Mem 64)
    (P : Post [i64]) (E : XPost) (hP : P (x.cpop, ()) m) :
    Func.wp Γ lk_popcnt64_swarBody (x, ()) m P E :=
  (lk_popcnt64_swar_wp_iff Γ x m P E).mpr hP

private theorem replacePopcnt64Code_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs sig ts : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (code : OpCode sig ts) {args₁ : Tup (Arg V₁) sig} {args₂ : Tup (Arg V₂) sig}
    {k₁ : Tup V₁ ts → Expr V₁ L₁ rs} {k₂ : Tup V₂ ts → Expr V₂ L₂ rs}
    (hargs : TRel (ArgRel G) args₁ args₂)
    (hk : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    Wf G D (replacePopcnt64Code code args₁ k₁) (replacePopcnt64Code code args₂ k₂) := by
  cases code with
  | popcnt n =>
    dsimp only [replacePopcnt64Code]
    by_cases hn : n = 64
    · subst hn
      simp only [↓reduceDIte]
      exact Wf.call "lk_popcnt64_swar" hargs hk
    · simp only [hn, ↓reduceDIte]
      exact Wf.let_ (OpRel.mk _ hargs) hk
  | _ => exact Wf.let_ (OpRel.mk _ hargs) hk

mutual
/-- `replacePopcnt64Expr` preserves PHOAS well-formedness (`Wf`). -/
theorem replacePopcnt64Expr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (h : Wf G D e₁ e₂) : Wf G D (replacePopcnt64Expr e₁) (replacePopcnt64Expr e₂) := by
  cases h with
  | let_ hop hk =>
    cases hop with
    | mk code hargs =>
      exact replacePopcnt64Code_wf code hargs fun xs₁ xs₂ => replacePopcnt64Expr_wf (hk xs₁ xs₂)
  | roAddr s hk => exact Wf.roAddr s fun v₁ v₂ => replacePopcnt64Expr_wf (hk v₁ v₂)
  | fnAddr s hk => exact Wf.fnAddr s fun v₁ v₂ => replacePopcnt64Expr_wf (hk v₁ v₂)
  | load t ha hk => exact Wf.load t ha fun v₁ v₂ => replacePopcnt64Expr_wf (hk v₁ v₂)
  | store hv ha hk => exact Wf.store hv ha (replacePopcnt64Expr_wf hk)
  | call f ha hk => exact Wf.call f ha fun xs₁ xs₂ => replacePopcnt64Expr_wf (hk xs₁ xs₂)
  | callTable tbl hi ha hk =>
    exact Wf.callTable tbl hi ha fun xs₁ xs₂ => replacePopcnt64Expr_wf (hk xs₁ xs₂)
  | callInd hf ha hk => exact Wf.callInd hf ha fun xs₁ xs₂ => replacePopcnt64Expr_wf (hk xs₁ xs₂)
  | stackalloc sz al hbody hk =>
    exact Wf.stackalloc sz al (fun p₁ p₂ l₁ l₂ => replacePopcnt64Expr_wf (hbody p₁ p₂ l₁ l₂))
      (fun xs₁ xs₂ => replacePopcnt64Expr_wf (hk xs₁ xs₂))
  | jnz hc ht he => exact Wf.jnz hc (replacePopcnt64Expr_wf ht) (replacePopcnt64Expr_wf he)
  | jump hl ha => exact Wf.jump hl ha
  | ret hv => exact Wf.ret hv
  | exit f ha => exact Wf.exit f ha
  | hlt => exact Wf.hlt
  | group hbs hk =>
    exact Wf.group (fun ls₁ ls₂ => replacePopcnt64Blocks_wf (hbs ls₁ ls₂))
      (fun ls₁ ls₂ => replacePopcnt64Expr_wf (hk ls₁ ls₂))

theorem replacePopcnt64Blocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {bs₁ : Blocks V₁ L₁ rs sig} {bs₂ : Blocks V₂ L₂ rs sig}
    (h : WfB G D bs₁ bs₂) : WfB G D (replacePopcnt64Blocks bs₁) (replacePopcnt64Blocks bs₂) := by
  cases h with
  | nil => exact WfB.nil
  | cons hb hbs =>
    exact WfB.cons (fun xs₁ xs₂ => replacePopcnt64Expr_wf (hb xs₁ xs₂))
      (replacePopcnt64Blocks_wf hbs)
end

/-- `replacePopcnt64Fn` preserves `Fn.Wf` (`<= std3`). -/
theorem replacePopcnt64Fn_wf {f : Fn} (hwf : f.Wf) : (replacePopcnt64Fn f).Wf :=
  fun V₁ V₂ L₁ L₂ xs₁ xs₂ => replacePopcnt64Expr_wf (hwf V₁ V₂ L₁ L₂ xs₁ xs₂)

private theorem replacePopcnt64Code_wp_iff {Γ : Env} {rs sig ts : List Ty} {Q : Post rs}
    {X : XPost}
    (hpop : ∀ (x : BitVec 64) (m : Mem 64) (P : Post [i64]) (E : XPost),
      Γ "lk_popcnt64_swar" [i64] [i64] (x, ()) m P E ↔ P (x.cpop, ()) m)
    (code : OpCode sig ts) (args : Tup (Arg Val) sig)
    (k₁ k₂ : Tup Val ts → Expr Val Cont rs) (m : Mem 64)
    (hk : ∀ r, wp Γ Q X (k₁ r) m ↔ wp Γ Q X (k₂ r) m) :
    wp Γ Q X (replacePopcnt64Code code args k₁) m ↔ wp Γ Q X (.let_ ⟨code, args⟩ k₂) m := by
  cases code with
  | popcnt n =>
    dsimp only [replacePopcnt64Code]
    by_cases hn : n = 64
    · subst hn
      rcases args with ⟨a, ⟨⟩⟩
      simp only [↓reduceDIte]
      dsimp only [wp, Op.wp, OpCode.wp, vals]
      constructor
      · rintro ⟨P, E, hcall, hcont, _⟩
        have hp : P (a.val.cpop, ()) m := (hpop a.val m P E).mp hcall
        exact (hk (a.val.cpop, ())).mp (hcont (a.val.cpop, ()) m hp)
      · intro hw
        refine ⟨fun r m' => r = (a.val.cpop, ()) ∧ m' = m, fun _ _ _ _ => False,
          (hpop a.val m (fun r m' => r = (a.val.cpop, ()) ∧ m' = m)
            (fun _ _ _ _ => False)).mpr ⟨rfl, rfl⟩,
          ?_, fun _ _ _ _ hf => hf.elim⟩
        rintro r m' ⟨rfl, rfl⟩
        exact (hk (a.val.cpop, ())).mpr hw
    · rcases args with ⟨a, ⟨⟩⟩
      simp only [hn, ↓reduceDIte]
      exact hk (a.val.cpop, ())
  | _ =>
    dsimp only [replacePopcnt64Code, wp]
    exact ⟨Op.wp_mono fun r hr => (hk r).mp hr, Op.wp_mono fun r hr => (hk r).mpr hr⟩

mutual
/-- Bidirectional semantics-preserving WP equivalence for `replacePopcnt64Expr`: any `wp` proved
for an x86-64 function using `OpCode.popcnt 64` (e.g. `c0_slab_alloc_wp`, `c0_slab_free_wp`) is
logically equivalent to its AArch64 SWAR rewrite whenever `Γ` binds `"lk_popcnt64_swar"` to
exact `x.cpop` (`<= std3`). -/
theorem replacePopcnt64Expr_wp_iff {Γ : Env} {rs : List Ty}
    (hpop : ∀ (x : BitVec 64) (m : Mem 64) (P : Post [i64]) (E : XPost),
      Γ "lk_popcnt64_swar" [i64] [i64] (x, ()) m P E ↔ P (x.cpop, ()) m) :
    ∀ (e : Expr Val Cont rs) (Q : Post rs) (X : XPost) (m : Mem 64),
      wp Γ Q X (replacePopcnt64Expr e) m ↔ wp Γ Q X e m
  | .let_ ⟨code, args⟩ k, Q, X, m =>
    replacePopcnt64Code_wp_iff hpop code args (fun r => replacePopcnt64Expr (k r)) k m
      (fun r => replacePopcnt64Expr_wp_iff hpop (k r) Q X m)
  | .roAddr _ _, _, _, _ => Iff.rfl
  | .fnAddr _ _, _, _, _ => Iff.rfl
  | .load _ _ k, Q, X, m =>
    ⟨fun ⟨v, hv, hk⟩ => ⟨v, hv, (replacePopcnt64Expr_wp_iff hpop (k v) Q X m).mp hk⟩,
     fun ⟨v, hv, hk⟩ => ⟨v, hv, (replacePopcnt64Expr_wp_iff hpop (k v) Q X m).mpr hk⟩⟩
  | .store v a k, Q, X, m =>
    ⟨fun ⟨hok, hk⟩ => ⟨hok, (replacePopcnt64Expr_wp_iff hpop k Q X _).mp hk⟩,
     fun ⟨hok, hk⟩ => ⟨hok, (replacePopcnt64Expr_wp_iff hpop k Q X _).mpr hk⟩⟩
  | .call _ _ k _, Q, X, _ =>
    ⟨fun ⟨P, E, hc, hk, hx⟩ =>
       ⟨P, E, hc, fun r m' hp => (replacePopcnt64Expr_wp_iff hpop (k r) Q X m').mp (hk r m' hp),
        hx⟩,
     fun ⟨P, E, hc, hk, hx⟩ =>
       ⟨P, E, hc, fun r m' hp => (replacePopcnt64Expr_wp_iff hpop (k r) Q X m').mpr (hk r m' hp),
        hx⟩⟩
  | .callTable _ _ _ k, Q, X, _ =>
    ⟨fun ⟨f, hf, P, E, hc, hk, hx⟩ =>
       ⟨f, hf, P, E, hc,
        fun r m' hp => (replacePopcnt64Expr_wp_iff hpop (k r) Q X m').mp (hk r m' hp), hx⟩,
     fun ⟨f, hf, P, E, hc, hk, hx⟩ =>
       ⟨f, hf, P, E, hc,
        fun r m' hp => (replacePopcnt64Expr_wp_iff hpop (k r) Q X m').mpr (hk r m' hp), hx⟩⟩
  | .callInd _ _ _, _, _, _ => Iff.rfl
  | .stackalloc _ _ body k, Q, X, _ => by
    dsimp only [replacePopcnt64Expr, wp]
    constructor
    · rintro ⟨hok, hbody⟩
      refine ⟨hok, fun p bs hal hlen m_all hsep done hdone => ?_⟩
      have h1 := hbody p bs hal hlen m_all hsep done fun res m_out ⟨m', hm', hk⟩ =>
        hdone res m_out ⟨m', hm', (replacePopcnt64Expr_wp_iff hpop (k res) Q X m').mp hk⟩
      exact (replacePopcnt64Expr_wp_iff hpop (body p done) _ _ m_all).mp h1
    · rintro ⟨hok, hbody⟩
      refine ⟨hok, fun p bs hal hlen m_all hsep done hdone => ?_⟩
      have h1 := hbody p bs hal hlen m_all hsep done fun res m_out ⟨m', hm', hk⟩ =>
        hdone res m_out ⟨m', hm', (replacePopcnt64Expr_wp_iff hpop (k res) Q X m').mpr hk⟩
      exact (replacePopcnt64Expr_wp_iff hpop (body p done) _ _ m_all).mpr h1
  | .jnz c t e, Q, X, m =>
    ⟨fun ⟨ht, he⟩ =>
       ⟨fun hc => (replacePopcnt64Expr_wp_iff hpop t Q X m).mp (ht hc),
        fun hc => (replacePopcnt64Expr_wp_iff hpop e Q X m).mp (he hc)⟩,
     fun ⟨ht, he⟩ =>
       ⟨fun hc => (replacePopcnt64Expr_wp_iff hpop t Q X m).mpr (ht hc),
        fun hc => (replacePopcnt64Expr_wp_iff hpop e Q X m).mpr (he hc)⟩⟩
  | .jump _ _, _, _, _ => Iff.rfl
  | .ret _, _, _, _ => Iff.rfl
  | .exit _ _, _, _, _ => Iff.rfl
  | .hlt, _, _, _ => Iff.rfl
  | .group bs k, Q, X, m =>
    ⟨fun h Js hcl =>
       (replacePopcnt64Expr_wp_iff hpop (k Js) Q X m).mp
         (h Js ((replacePopcnt64Blocks_closed_iff hpop (bs Js) Q X).mpr hcl)),
     fun h Js hcl =>
       (replacePopcnt64Expr_wp_iff hpop (k Js) Q X m).mpr
         (h Js ((replacePopcnt64Blocks_closed_iff hpop (bs Js) Q X).mp hcl))⟩

theorem replacePopcnt64Blocks_closed_iff {Γ : Env} {rs : List Ty}
    (hpop : ∀ (x : BitVec 64) (m : Mem 64) (P : Post [i64]) (E : XPost),
      Γ "lk_popcnt64_swar" [i64] [i64] (x, ()) m P E ↔ P (x.cpop, ()) m) :
    ∀ {sig : List (List Ty)} (bs : Blocks Val Cont rs sig) (Q : Post rs) (X : XPost)
      {Js : Tup Cont sig},
      Closed Γ Q X (replacePopcnt64Blocks bs) Js ↔ Closed Γ Q X bs Js
  | [], .nil, _, _, () => Iff.rfl
  | _ :: _, .cons b bs, Q, X, _ =>
    ⟨fun ⟨hb, hbs⟩ =>
       ⟨fun xs m hw => hb xs m ((replacePopcnt64Expr_wp_iff hpop (b xs) Q X m).mpr hw),
        (replacePopcnt64Blocks_closed_iff hpop bs Q X).mp hbs⟩,
     fun ⟨hb, hbs⟩ =>
       ⟨fun xs m hw => hb xs m ((replacePopcnt64Expr_wp_iff hpop (b xs) Q X m).mp hw),
        (replacePopcnt64Blocks_closed_iff hpop bs Q X).mpr hbs⟩⟩
end

/-- Whole-function WP transport for `replacePopcnt64Fn` (`<= std3`): directly transfers
`c0_slab_alloc_wp` and `c0_slab_free_wp` to the AArch64 SWAR slab functions. -/
theorem replacePopcnt64Fn_wp {Γ : Env} {f : Fn}
    (hpop : ∀ (x : BitVec 64) (m : Mem 64) (P : Post [i64]) (E : XPost),
      Γ "lk_popcnt64_swar" [i64] [i64] (x, ()) m P E ↔ P (x.cpop, ()) m)
    {xs : Tup Val f.as} {m : Mem 64} {P : Post f.rs} {E : XPost}
    (hw : Func.wp Γ f.body xs m P E) :
    Func.wp Γ (replacePopcnt64Fn f).body xs m P E :=
  (replacePopcnt64Expr_wp_iff hpop (f.body Val Cont xs) P E m).mpr hw

/-! ## 4b. Semantics-Preserving Symbol Renamer for `Env/AddDecl` Internal Bridges (`<= std3`) -/

/-- Disambiguate internal `Env/AddDecl` `namespace lean` callback bridges (`lean__tc_*`) from
Layer 2 `TypeChecker` `namespace lean` functions of the same unqualified C++0 symbol name. -/
@[expose] def renameAdTcSym (s : Sym) : Sym :=
  if s == "lean__tc_check" then "lean__ad_tc_check"
  else if s == "lean__tc_ensure_sort" then "lean__ad_tc_ensure_sort"
  else if s == "lean__tc_is_prop" then "lean__ad_tc_is_prop"
  else if s == "lean__tc_is_def_eq" then "lean__ad_tc_is_def_eq"
  else s

mutual
/-- Semantics-preserving PHOAS pass renaming direct `.call` targets via `ren`. -/
@[expose] def renameSymExpr (ren : Sym → Sym) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} : Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op (fun r => renameSymExpr ren (k r))
  | .roAddr s k => .roAddr s (fun v => renameSymExpr ren (k v))
  | .fnAddr s k => .fnAddr s (fun v => renameSymExpr ren (k v))
  | .load t a k => .load t a (fun v => renameSymExpr ren (k v))
  | .store v a k => .store v a (renameSymExpr ren k)
  | .call f args k hinl => .call (ren f) args (fun r => renameSymExpr ren (k r)) hinl
  | .callTable tbl idx args k => .callTable tbl idx args (fun r => renameSymExpr ren (k r))
  | .callInd fn args k => .callInd fn args (fun r => renameSymExpr ren (k r))
  | .stackalloc sz al body k =>
    .stackalloc sz al (fun p l => renameSymExpr ren (body p l))
      (fun r => renameSymExpr ren (k r))
  | .jnz c t e => .jnz c (renameSymExpr ren t) (renameSymExpr ren e)
  | .jump l args => .jump l args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bs k =>
    .group (fun ls => renameSymBlocks ren (bs ls)) (fun ls => renameSymExpr ren (k ls))

@[expose] def renameSymBlocks (ren : Sym → Sym) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} : {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => renameSymExpr ren (b xs)) (renameSymBlocks ren bs)
end

/-- Lift `renameSymExpr` to a whole `Fn` (renaming both `f.name` and direct `.call` targets). -/
@[expose] def renameSymFn (ren : Sym → Sym) (f : Fn) : Fn :=
  { f with name := ren f.name, body := fun V L xs => renameSymExpr ren (f.body V L xs) }

mutual
/-- `renameSymExpr` preserves PHOAS well-formedness (`Wf`, `<= std3`). -/
theorem renameSymExpr_wf (ren : Sym → Sym) {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs} (h : Wf G D e₁ e₂) :
    Wf G D (renameSymExpr ren e₁) (renameSymExpr ren e₂) := by
  cases h with
  | let_ hop hk => exact Wf.let_ hop fun xs₁ xs₂ => renameSymExpr_wf ren (hk xs₁ xs₂)
  | roAddr s hk => exact Wf.roAddr s fun v₁ v₂ => renameSymExpr_wf ren (hk v₁ v₂)
  | fnAddr s hk => exact Wf.fnAddr s fun v₁ v₂ => renameSymExpr_wf ren (hk v₁ v₂)
  | load t ha hk => exact Wf.load t ha fun v₁ v₂ => renameSymExpr_wf ren (hk v₁ v₂)
  | store hv ha hk => exact Wf.store hv ha (renameSymExpr_wf ren hk)
  | call f ha hk => exact Wf.call (ren f) ha fun xs₁ xs₂ => renameSymExpr_wf ren (hk xs₁ xs₂)
  | callTable tbl hi ha hk =>
    exact Wf.callTable tbl hi ha fun xs₁ xs₂ => renameSymExpr_wf ren (hk xs₁ xs₂)
  | callInd hf ha hk => exact Wf.callInd hf ha fun xs₁ xs₂ => renameSymExpr_wf ren (hk xs₁ xs₂)
  | stackalloc sz al hbody hk =>
    exact Wf.stackalloc sz al (fun p₁ p₂ l₁ l₂ => renameSymExpr_wf ren (hbody p₁ p₂ l₁ l₂))
      (fun xs₁ xs₂ => renameSymExpr_wf ren (hk xs₁ xs₂))
  | jnz hc ht he => exact Wf.jnz hc (renameSymExpr_wf ren ht) (renameSymExpr_wf ren he)
  | jump hl ha => exact Wf.jump hl ha
  | ret hv => exact Wf.ret hv
  | exit f ha => exact Wf.exit f ha
  | hlt => exact Wf.hlt
  | group hbs hk =>
    exact Wf.group (fun ls₁ ls₂ => renameSymBlocks_wf ren (hbs ls₁ ls₂))
      (fun ls₁ ls₂ => renameSymExpr_wf ren (hk ls₁ ls₂))

theorem renameSymBlocks_wf (ren : Sym → Sym) {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs : List Ty} {sig : List (List Ty)} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {bs₁ : Blocks V₁ L₁ rs sig} {bs₂ : Blocks V₂ L₂ rs sig} (h : WfB G D bs₁ bs₂) :
    WfB G D (renameSymBlocks ren bs₁) (renameSymBlocks ren bs₂) := by
  cases h with
  | nil => exact WfB.nil
  | cons hb hbs =>
    exact WfB.cons (fun xs₁ xs₂ => renameSymExpr_wf ren (hb xs₁ xs₂))
      (renameSymBlocks_wf ren hbs)
end

/-- `renameSymFn` preserves `Fn.Wf` (`<= std3`). -/
theorem renameSymFn_wf (ren : Sym → Sym) {f : Fn} (hwf : f.Wf) : (renameSymFn ren f).Wf :=
  fun V₁ V₂ L₁ L₂ xs₁ xs₂ => renameSymExpr_wf ren (hwf V₁ V₂ L₁ L₂ xs₁ xs₂)

/-- `Env/AddDecl` functions with internal `namespace lean` bridges disambiguated from Layer 2. -/
@[expose] def lkFkAddDecl_fns : List Fn :=
  lkAddDecl_fns.map (renameSymFn renameAdTcSym)

/-! ## 5. Strictly Stratified 5-Stage Full-Kernel Module DAG -/

/-- Pure `noStackAlloc` `Buffer` runtime primitives (`lk_buf8_*`, no stack-test harnesses). -/
@[expose] def lkBufferCore_fns : List Fn :=
  [lk_buf8_init, lk_buf8_push, lk_buf8_pop, lk_buf8_get, lk_buf8_destroy]

/-- Layer 1 base pool (x86-64 hardware `POPCNT`): 100% acyclic, `0` externs, `0` `callInd`. -/
@[expose] def lkFkRtCoreEnv_fns : List Fn :=
  lkEnvFullMod.fns ++ lkStd3CleanCache_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++
  lkBufferCore_fns ++ lkExprMap_fns ++ lkLocalCtx_fns ++ lkQuot_fns

/-- Portable SWAR-`popcnt` Layer 1 base pool (`0` `OpCode.popcnt`, semantically verified via
`replacePopcnt64Fn_wp` + `lk_popcnt64_swar_wp`, ready for AArch64 GPR ISA). -/
@[expose] def lkFkRtCoreEnvSwar_fns : List Fn :=
  lk_popcnt64_swar ::
  lkFkRtCoreEnv_fns.map fun f =>
    if f.name == "c0_slab_alloc" || f.name == "c0_slab_free" then replacePopcnt64Fn f
    else f

meta def mkTyExpr : Ty → Lean.Expr
  | .bool => Lean.mkConst ``LeanQbe.T.Ty.bool
  | .bits n => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (Lean.mkNatLit n)
  | .float .h => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.h)
  | .float .s => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.s)
  | .float .d => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.d)
  | .float .q => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.q)
  | .pair a b => Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.pair) (mkTyExpr a) (mkTyExpr b)

meta def mkExternListExpr (exts : List Extern) : Lean.Expr :=
  let mkList (ty : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
    es.foldr (fun e acc => Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) ty e acc)
      (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) ty)
  let tyTy := Lean.mkConst ``LeanQbe.T.Ty
  let extTy := Lean.mkConst ``LeanQbe.T.Extern
  let mkExt (e : Extern) : Lean.Expr :=
    Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Extern.mk)
      (Lean.toExpr e.name)
      (mkList tyTy (e.as.map mkTyExpr))
      (mkList tyTy (e.rs.map mkTyExpr))
  mkList extTy (exts.map mkExt)

/-- **Layer 1b (`lkFkAccHookMod`, `13` fns):** `lk_tc_set_err` + `TypeChecker/AccelHook` + live
`lk_tc_accel_dispatch`, calling ONLY Layer 1 (`≤ 4096`) + host-supplied `accel_cb` under
`indBudget := 2048` (runtime `ScopedAccelGuard` prevents re-entry into `accel_cb`). -/
@[expose] def lkFkAccHook_fns : List Fn :=
  lk_tc_set_err :: (lkTcAccel_fns ++ lkTcAccelLive_fns)

/-- Exact Layer 1 external callees of Layer 1b (materialized literal list). -/
@[expose] def lkFkAccHookExterns : List Extern :=
  by_elab return mkExternListExpr (collectUsedExterns lkFkAccHook_fns lkFkRtCoreEnv_fns)

/-- Layer 1b acyclic `DirectCertGen` module (bundled into `lk_rt_core_env.o`, `maxBound ≤ 8192`). -/
@[expose] def lkFkAccHookMod : LeanQbe.T.Module :=
  { fns := lkFkAccHook_fns, externs := lkFkAccHookExterns, exits := [] }

/-- **Layer 2 (`lk_tc_engine.o`, `135` fns):** full cyclic Lean 4.38.0 `TypeChecker` with
Mode-V-aware `lk_tc_unfold_definition` inside Layer 2 (`0` `callInd`, `0` `fnAddr`;
`lk_tc_set_err` is stratified into Layer 1b so `lk_tc_accel_dispatch` never calls Layer 2). -/
@[expose] def lkFkTcEngine_fns : List Fn :=
  (lkTcEngineOwn_fns.filter (fun f => f.name != "lk_tc_set_err")).map fun f =>
    if f.name == "lk_tc_unfold_definition" then lk_tc_unfold_definition else f

/-- Exact `115` external callees of Layer 2 (`113` from Layer 1 `≤ 4096` + `lk_tc_set_err` &
`lk_tc_accel_dispatch` from Layer 1b `≤ 8192`, zero Layer 3 references!). -/
@[expose] def lkFkTcEngineExterns : List Extern :=
  by_elab
    return mkExternListExpr
      (collectUsedExterns lkFkTcEngine_fns (lkFkRtCoreEnv_fns ++ lkFkAccHook_fns))

/-- Layer 2 Tarjan-SCC module (`lk_tc_engine.o`, `maxBound ≤ 131072`). -/
@[expose] def lkFkTcEngineSccMod : LeanQbe.T.Module :=
  { fns := lkFkTcEngine_fns, externs := lkFkTcEngineExterns, exits := [] }

/-- **Layer 3a (`lkFkIndLayerMod`):** error/TC helpers + 6 `lk_fk_ind_*` callbacks +
`Env/{Inductive,InductiveNested}` + `lk_fk_ad_add_inductive` (`indBudget := 163840`,
`maxBound ≤ 262144`). -/
@[expose] def lkFkIndLayer_fns : List Fn :=
  lkFkIndHelperSrc_fns ++ lkInd_fns ++ lkIndNested_fns ++ lkFkAddIndSrc_fns

/-- Exact external callees of Layer 3a resolved strictly from Layer 1 + 1b + 2. -/
@[expose] def lkFkIndLayerExterns : List Extern :=
  by_elab
    return mkExternListExpr
      (collectUsedExterns lkFkIndLayer_fns
        (lkFkRtCoreEnv_fns ++ lkFkAccHook_fns ++ lkFkTcEngine_fns))

/-- Layer 3a acyclic `DirectCertGen` module (first half of `lk_add_decl_ind.o`). -/
@[expose] def lkFkIndLayerMod : LeanQbe.T.Module :=
  { fns := lkFkIndLayer_fns, externs := lkFkIndLayerExterns, exits := [] }

/-- **Layer 3b (`lkFkAdLayerMod`, `57` fns):** 4 `lk_fk_ad_*` callbacks + `Env/AddDecl` +
all top-level `lk_fk_*` C ABI entrypoints (`indBudget := 278528`, `maxBound ≤ 524288`). -/
@[expose] def lkFkAdLayer_fns : List Fn :=
  lkFkAdCbSrc_fns ++ lkFkAddDecl_fns ++ lkFkEntrySrc_fns

/-- Exact external callees of Layer 3b resolved strictly from Layer 1 + 1b + 2 + 3a. -/
@[expose] def lkFkAdLayerExterns : List Extern :=
  by_elab
    return mkExternListExpr
      (collectUsedExterns lkFkAdLayer_fns
        (lkFkRtCoreEnv_fns ++ lkFkAccHook_fns ++ lkFkTcEngine_fns ++ lkFkIndLayer_fns))

/-- Layer 3b acyclic `DirectCertGen` module (second half of `lk_add_decl_ind.o`). -/
@[expose] def lkFkAdLayerMod : LeanQbe.T.Module :=
  { fns := lkFkAdLayer_fns, externs := lkFkAdLayerExterns, exits := [] }

/-- Helper: backward call-graph reachability filter on an acyclic topological `List Fn`. -/
@[expose] def filterReachableFns (seeds : List String) (fns : List Fn) : List Fn :=
  let reach := fns.reverse.foldl (fun acc f =>
    if acc.contains f.name then
      f.callees.foldl (fun s c => if s.contains c.1 then s else c.1 :: s) acc
    else acc) seeds
  fns.filter fun f => reach.contains f.name

/-- Extra Layer 1 C ABI symbols invoked directly by `lk_full_kernel_shim.cpp`. -/
@[expose] def lkFkShimL1Seeds : List String :=
  [ "lk_ctor_get", "lk_obj_tag", "lk_unbox"
  , "lk_induct_val_nparams", "lk_induct_val_nindices", "lk_induct_val_nnested"
  , "lk_induct_val_is_rec", "lk_induct_val_is_unsafe"
  , "lk_induct_val_is_impredicative", "lk_induct_val_is_k"
  , "lk_induct_val_has_projections", "lk_induct_val_has_eta", "lk_induct_val_has_large_elim"
  , "lk_induct_val_all", "lk_induct_val_ctors"
  , "lk_ctor_val_induct", "lk_ctor_val_cidx", "lk_ctor_val_nparams"
  , "lk_ctor_val_nfields", "lk_ctor_val_is_unsafe"
  , "lk_rec_val_nparams", "lk_rec_val_nindices", "lk_rec_val_nmotives"
  , "lk_rec_val_nminors", "lk_rec_val_k", "lk_rec_val_is_unsafe"
  , "lk_rec_val_all", "lk_rec_val_rules"
  , "lk_rec_rule_ctor", "lk_rec_rule_nfields", "lk_rec_rule_rhs"
  , "lk_quot_val_kind", "lk_defn_val_value", "lk_defn_val_safety"
  , "lk_thm_val_value", "lk_opaque_val_value", "lk_ax_val_is_unsafe"
  , "lk_expr_mk_app", "lk_expr_mk_lit", "lk_lit_mk_nat"
  , "lk_name_eq", "lk_cinfo_kind", "lk_cinfo_val", "lk_cinfo_lparams", "lk_cinfo_type"
  , "lk_env_detach_upstream", "lk_env_add_const", "lk_env_set_const", "lk_env_erase"
  , "lk_env_clean_valid", "lk_env_invalidate_clean", "lk_env_is_entry_clean"
  , "lk_env_find_clean_cinfo", "lk_env_set_entry_clean"
  , "lk_env_pins_cache_hit", "lk_env_pins_cache_set"
  , "lk_env_update_clean_single", "lk_env_update_clean_induct_block"
  , "lk_env_update_clean_quot_block", "lk_env_const_proof_fastpath"
  , "lk_verify_module_clean_hints"
  ]

/-- All seeds entering Layer 1 from Layers 1b, 2, 3a, 3b, and the host shim. -/
@[expose] def lkFkRtLiveSeeds : List String :=
  lkFkAccHookExterns.map Extern.name ++
  lkFkTcEngineExterns.map Extern.name ++
  lkFkIndLayerExterns.map Extern.name ++
  lkFkAdLayerExterns.map Extern.name ++
  lkFkShimL1Seeds

/-- Materialized literal list of the `465` live reachable Layer 1 symbol names (evaluated once at
elaboration time so `lkFkRtLive_fns` filters solely by `Fn.name` with zero PHOAS `callees`
reduction in the kernel). -/
@[expose] def lkFkRtLiveNames : List String :=
  by_elab
    return Lean.toExpr ((filterReachableFns lkFkRtLiveSeeds lkFkRtCoreEnv_fns).map Fn.name)

/-- Exact live reachable Layer 1 closure (`465` fns on x86-64, `0` externs, `0` `callInd`). -/
@[expose] def lkFkRtLive_fns : List Fn :=
  lkFkRtCoreEnv_fns.filter fun f => lkFkRtLiveNames.contains f.name

/-- Exact live reachable Layer 1 closure for AArch64 (`466` fns, verified SWAR `popcnt64`). -/
@[expose] def lkFkRtLiveSwar_fns : List Fn :=
  lk_popcnt64_swar ::
  lkFkRtLive_fns.map fun f =>
    if f.name == "c0_slab_alloc" || f.name == "c0_slab_free" then replacePopcnt64Fn f
    else f

/-- Layer 1 live closed acyclic module (`lk_rt_core_env.o`, x86-64, `maxBound ≤ 4096`). -/
@[expose] def lkFkRtLiveMod : LeanQbe.T.Module :=
  { fns := lkFkRtLive_fns, externs := [], exits := [] }

/-- Layer 1 live closed acyclic module (`lk_rt_core_env.o`, AArch64 SWAR, `maxBound ≤ 4096`). -/
@[expose] def lkFkRtLiveSwarMod : LeanQbe.T.Module :=
  { fns := lkFkRtLiveSwar_fns, externs := [], exits := [] }

/-- Combined Layer 3 function list (`Layer 3a ++ Layer 3b`, `163` fns) for `lk_add_decl_ind.o`. -/
@[expose] def lkFkObj3_fns : List Fn :=
  lkFkIndLayer_fns ++ lkFkAdLayer_fns

/-- Complete live unified full Lean 4.38.0 kernel module (x86-64, `776` live fns, `0` externs). -/
@[expose] def lkFullKernelMod : LeanQbe.T.Module :=
  { fns := lkFkRtLive_fns ++ lkFkAccHook_fns ++ lkFkTcEngine_fns ++ lkFkObj3_fns
    externs := []
    exits := [] }

/-- Build target-legal external stack-bound table `ext₀` with a uniform bound. -/
@[expose] def mkExtBounds (lt : LegalTarget) (exts : List Extern) (bound : Nat) :
    List (SigEntry × Nat) :=
  exts.map fun e => ((e.name, lt.legalSig e.as, lt.legalSig e.rs), bound)

/-- Build target-legal external stack-bound table `ext₀` using a per-symbol bound function
(enabling exact stratified cross-layer bounds without over- or under-approximation). -/
@[expose] def mkExtBoundsBy (lt : LegalTarget) (exts : List Extern) (boundOf : Sym → Nat) :
    List (SigEntry × Nat) :=
  exts.map fun e => ((e.name, lt.legalSig e.as, lt.legalSig e.rs), boundOf e.name)

/-- Exact 8-byte-aligned C/C++ ABI header (`lk_full_kernel_abi.h`) matching LeanQbe-emitted
ELF64 objects (fixes P1-2 alignment UB and exports all `lkFkShimL1Seeds` prototypes).
In `lk_fk_add_decl_lim`/`lk_fk_add_decl`, `check` bits `[19:0]` carry `do_check != 0`, and
bits `[29:20]` carry bit-packed `ScopedNatDepth` `cap_k10` (`0 -> default 24,576` for
`<= 8 MiB` stacks; `1..1023 -> cap_k10 * 1024`). -/
@[expose] def lkFullKernelAbiH : String :=
  "#ifndef LK_FULL_KERNEL_ABI_H\n" ++
  "#define LK_FULL_KERNEL_ABI_H\n" ++
  "#include <stdint.h>\n" ++
  "/* ABI note: in lk_fk_add_decl_lim / lk_fk_add_decl, `check` bits [19:0] carry\n" ++
  " * `do_check != 0`, and bits [29:20] carry bit-packed ScopedNatDepth `cap_k10`\n" ++
  " * (0 -> default 24,576 for <= 8 MiB stacks; 1..1023 -> cap_k10 * 1024). */\n" ++
  "#ifdef __cplusplus\nextern \"C\" {\n#endif\n" ++
  "typedef struct { uint64_t opaque[200]; } LkFkRuntimeBuf;\n" ++
  "typedef struct { uint64_t opaque[8]; }   LkFkEnvBuf;\n" ++
  "typedef struct { uint64_t opaque[27]; }  LkFkTcStateBuf;\n" ++
  "typedef struct { uint64_t opaque[15]; }  LkFkTypeCheckerBuf;\n" ++
  "typedef uint64_t (*LkFkAccelCb)(void *rt, void *wctx, uint64_t e, void *cb_ctx);\n" ++
  "typedef struct {\n" ++
  "  LkFkAccelCb accel_cb;\n" ++
  "  void       *cb_ctx;\n" ++
  "  uint32_t    in_accel_hook;\n" ++
  "  uint32_t    wp_mode_enabled;\n" ++
  "  uint64_t    hits;\n" ++
  "  uint64_t    misses;\n" ++
  "  uint64_t    rejected;\n" ++
  "} LkFkAccelHooks;\n" ++
  "typedef struct {\n" ++
  "  uint64_t name;\n" ++
  "  uint64_t hash;\n" ++
  "  uint64_t cinfo;\n" ++
  "  uint64_t state;\n" ++
  "} LkFkEnvEntry;\n" ++
  "typedef struct {\n" ++
  "  LkFkEnvEntry *entries;\n" ++
  "  uint64_t      cap;\n" ++
  "  uint64_t      len;\n" ++
  "  uint64_t      tombstones;\n" ++
  "  uint32_t      quot_init;\n" ++
  "  uint32_t      trust_level;\n" ++
  "  uint64_t      version;\n" ++
  "  uint64_t      upstream_env;\n" ++
  "  uint64_t      upstream_gen;\n" ++
  "} LkFkEnv;\n" ++
  "#define LK_FK_SLOT_STATE_MASK     3ULL\n" ++
  "#define LK_FK_ENTRY_STD3_CLEAN    0x0000000100000000ULL\n" ++
  "#define LK_FK_ENV_QUOT_INIT       0x00000001u\n" ++
  "#define LK_FK_ENV_CLEAN_VALID     0x00000100u\n" ++
  "#define LK_FK_ENV_PINS_VERIFIED   0x00000200u\n" ++
  "#define LK_FK_HINT_BLK_SINGLE     0u\n" ++
  "#define LK_FK_HINT_BLK_INDUCT     1u\n" ++
  "#define LK_FK_HINT_BLK_QUOT       2u\n" ++
  "typedef struct {\n" ++
  "  uint32_t  kind;\n" ++
  "  uint32_t  hint;\n" ++
  "  uint64_t *names;\n" ++
  "  uint64_t  num_names;\n" ++
  "  uint64_t  body_obj;\n" ++
  "} LkFkHintBlock;\n" ++
  "void     lk_fk_rt_init(void *rt);\n" ++
  "void     lk_fk_rt_destroy(void *rt);\n" ++
  "uint64_t lk_fk_rt_add_slab(void *rt, uint64_t base, uint64_t len);\n" ++
  "uint64_t lk_fk_rt_live_objs(void *rt);\n" ++
  "void     lk_fk_inc(uint64_t o);\n" ++
  "uint32_t lk_fk_dec(void *rt, uint64_t o);\n" ++
  "uint32_t lk_fk_expr_equal(void *rt, uint64_t a, uint64_t b);\n" ++
  "uint32_t lk_fk_expr_eqv(void *rt, uint64_t a, uint64_t b);\n" ++
  "uint64_t lk_fk_nat_from_u64(void *rt, uint64_t n);\n" ++
  "uint64_t lk_fk_alloc_mpz_limbs(void *rt, uint64_t *src, uint64_t nlimbs);\n" ++
  "void     lk_fk_env_init(void *env, uint32_t trust_level);\n" ++
  "void     lk_fk_env_destroy(void *rt, void *env);\n" ++
  "void     lk_fk_env_attach_upstream(void *env, uint64_t kenv, uint64_t gen);\n" ++
  "uint64_t lk_fk_env_find(void *env, uint64_t name);\n" ++
  "uint64_t lk_fk_import_obj(void *rt, uint64_t foreign_o);\n" ++
  "uint32_t lk_fk_tc_state_init(void *st, void *rt, void *env);\n" ++
  "void     lk_fk_tc_state_destroy(void *st);\n" ++
  "uint64_t lk_fk_whnf_core(void *st, uint64_t e, uint32_t cheap_rec, uint32_t cheap_proj,\n" ++
  "                         LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "uint64_t lk_fk_whnf(void *st, uint64_t e, LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "uint32_t lk_fk_is_def_eq(void *st, uint64_t t, uint64_t s,\n" ++
  "                         LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "uint64_t lk_fk_infer(void *st, uint64_t e, uint32_t safety,\n" ++
  "                     LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "uint64_t lk_fk_check(void *st, uint64_t e, uint64_t lparams, uint32_t safety,\n" ++
  "                     LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "uint32_t lk_fk_add_decl_lim(void *st, uint64_t decl, uint32_t check,\n" ++
  "                            uint64_t max_rec_depth, uint64_t fuel,\n" ++
  "                            LkFkAccelHooks *hooks);\n" ++
  "uint32_t lk_fk_add_decl(void *st, uint64_t decl, uint32_t check,\n" ++
  "                        LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "uint32_t lk_fk_tc_err_to_ad_err(uint32_t tc_err);\n" ++
  "void     lk_tc_init(void *tc, void *st, uint32_t def_safety,\n" ++
  "                    uint64_t max_rec_depth, uint64_t fuel, LkFkAccelHooks *hooks);\n" ++
  "void     lk_tc_destroy(void *tc);\n" ++
  "uint64_t lk_tc_whnf(void *tc, uint64_t e);\n" ++
  "uint32_t lk_tc_is_def_eq(void *tc, uint64_t t, uint64_t s);\n" ++
  "uint64_t lk_tc_check(void *tc, uint64_t e, uint64_t lparams);\n" ++
  "uint64_t lk_lctx_mk_cdecl(void *rt, void *lctx, uint64_t fvar_id,\n" ++
  "                          uint64_t user_name, uint64_t type, uint32_t bi);\n" ++
  "uint64_t lk_lctx_mk_ldecl(void *rt, void *lctx, uint64_t fvar_id,\n" ++
  "                          uint64_t user_name, uint64_t type, uint64_t val);\n" ++
  "void     lk_cpp0_accel_hooks_init(LkFkAccelHooks *hooks, LkFkAccelCb cb,\n" ++
  "                                  void *cb_ctx, uint32_t wp_mode);\n" ++
  "uint64_t lk_cpp0_mk_res_ok_pair_expr(void *rt, uint64_t res_ok_head,\n" ++
  "                                     uint64_t prod_mk_head, uint64_t rc_nat,\n" ++
  "                                     uint64_t out_nat);\n" ++
  "uint64_t lk_ctor_get(uint64_t o, uint32_t i);\n" ++
  "uint32_t lk_obj_tag(uint64_t o);\n" ++
  "uint64_t lk_unbox(uint64_t o);\n" ++
  "uint64_t lk_expr_mk_app(void *rt, uint64_t fn, uint64_t arg);\n" ++
  "uint64_t lk_expr_mk_lit(void *rt, uint64_t lit);\n" ++
  "uint64_t lk_lit_mk_nat(void *rt, uint64_t n);\n" ++
  "uint32_t lk_name_eq(void *pool, uint64_t a, uint64_t b);\n" ++
  "uint32_t lk_cinfo_kind(uint64_t ci);\n" ++
  "uint64_t lk_cinfo_val(uint64_t ci);\n" ++
  "uint64_t lk_cinfo_lparams(uint64_t ci);\n" ++
  "uint64_t lk_cinfo_type(uint64_t ci);\n" ++
  "uint64_t lk_induct_val_nparams(uint64_t v);\n" ++
  "uint64_t lk_induct_val_nindices(uint64_t v);\n" ++
  "uint64_t lk_induct_val_nnested(uint64_t v);\n" ++
  "uint32_t lk_induct_val_is_rec(uint64_t v);\n" ++
  "uint32_t lk_induct_val_is_unsafe(uint64_t v);\n" ++
  "uint32_t lk_induct_val_is_impredicative(uint64_t v);\n" ++
  "uint32_t lk_induct_val_is_k(uint64_t v);\n" ++
  "uint32_t lk_induct_val_has_projections(uint64_t v);\n" ++
  "uint32_t lk_induct_val_has_eta(uint64_t v);\n" ++
  "uint32_t lk_induct_val_has_large_elim(uint64_t v);\n" ++
  "uint64_t lk_induct_val_all(uint64_t v);\n" ++
  "uint64_t lk_induct_val_ctors(uint64_t v);\n" ++
  "uint64_t lk_ctor_val_induct(uint64_t v);\n" ++
  "uint64_t lk_ctor_val_cidx(uint64_t v);\n" ++
  "uint64_t lk_ctor_val_nparams(uint64_t v);\n" ++
  "uint64_t lk_ctor_val_nfields(uint64_t v);\n" ++
  "uint32_t lk_ctor_val_is_unsafe(uint64_t v);\n" ++
  "uint64_t lk_rec_val_nparams(uint64_t v);\n" ++
  "uint64_t lk_rec_val_nindices(uint64_t v);\n" ++
  "uint64_t lk_rec_val_nmotives(uint64_t v);\n" ++
  "uint64_t lk_rec_val_nminors(uint64_t v);\n" ++
  "uint32_t lk_rec_val_k(uint64_t v);\n" ++
  "uint32_t lk_rec_val_is_unsafe(uint64_t v);\n" ++
  "uint64_t lk_rec_val_all(uint64_t v);\n" ++
  "uint64_t lk_rec_val_rules(uint64_t v);\n" ++
  "uint64_t lk_rec_rule_ctor(uint64_t r);\n" ++
  "uint64_t lk_rec_rule_nfields(uint64_t r);\n" ++
  "uint64_t lk_rec_rule_rhs(uint64_t r);\n" ++
  "uint32_t lk_quot_val_kind(uint64_t v);\n" ++
  "uint64_t lk_defn_val_value(uint64_t v);\n" ++
  "uint32_t lk_defn_val_safety(uint64_t v);\n" ++
  "uint64_t lk_thm_val_value(uint64_t v);\n" ++
  "uint64_t lk_opaque_val_value(uint64_t v);\n" ++
  "uint32_t lk_ax_val_is_unsafe(uint64_t v);\n" ++
  "void     lk_env_detach_upstream(void *env);\n" ++
  "uint32_t lk_env_add_const(void *rt, void *pool, void *env, uint64_t cinfo);\n" ++
  "uint32_t lk_env_set_const(void *rt, void *pool, void *env, uint64_t cinfo);\n" ++
  "uint32_t lk_env_erase(void *rt, void *pool, void *env, uint64_t name);\n" ++
  "uint32_t lk_env_clean_valid(void *env);\n" ++
  "void     lk_env_invalidate_clean(void *env);\n" ++
  "uint32_t lk_env_is_entry_clean(void *pool, void *env, uint64_t name);\n" ++
  "uint64_t lk_env_find_clean_cinfo(void *pool, void *env, uint64_t name);\n" ++
  "uint32_t lk_env_set_entry_clean(void *pool, void *env, uint64_t name);\n" ++
  "uint32_t lk_env_pins_cache_hit(void *env, uint64_t pins_ptr, uint64_t num_pins);\n" ++
  "void     lk_env_pins_cache_set(void *env, uint64_t pins_ptr, uint64_t num_pins);\n" ++
  "uint32_t lk_env_update_clean_single(void *rt, void *pool, void *env, uint64_t cinfo);\n" ++
  "uint32_t lk_env_update_clean_induct_block(\n" ++
  "    void *rt, void *pool, void *env, uint64_t *names, uint64_t num_names);\n" ++
  "uint32_t lk_env_update_clean_quot_block(void *rt, void *pool, void *env);\n" ++
  "uint32_t lk_env_const_proof_fastpath(\n" ++
  "    void *rt, void *pool, void *env, uint64_t proof_o, uint64_t expected_ty);\n" ++
  "uint32_t lk_verify_module_clean_hints(\n" ++
  "    void *rt, void *pool, void *env, LkFkHintBlock *blocks, uint64_t num_blocks);\n" ++
  "#ifdef __cplusplus\n}\n#endif\n" ++
  "#endif\n"

end

#guard lkFkRtLiveSwar_fns.length == lkFkRtLive_fns.length + 1
#guard lkFkAccHook_fns.length == 13
#guard lkFkTcEngine_fns.length == 135
#guard lkFkIndLayer_fns.length == 106
#guard lkFkAdLayer_fns.length == 57
#guard lkFullKernelMod.fns.length == lkFkRtLive_fns.length + 311
#guard lkFkRtLiveMod.checkAcyclicTrie == true
#guard lkFkRtLiveSwarMod.checkAcyclicTrie == true
#guard lkFkAccHookMod.checkAcyclicTrie == true
#guard checkModuleSccOrder lkFkTcEngineSccMod (sccOrder lkFkTcEngineSccMod.fns) == true
#guard lkFkIndLayerMod.checkAcyclicTrie == true
#guard lkFkAdLayerMod.checkAcyclicTrie == true
#guard lkFullKernelMod.fns.all Fn.noStackAlloc
#guard lkFkRtLiveSwar_fns.all Fn.noStackAlloc
#guard lkFullKernelMod.fns.all (fun f => f.as.length <= 6)
#guard (lkFullKernelMod.fns.map Fn.name).eraseDups.length == lkFullKernelMod.fns.length
#guard lkFkTcEngineExterns ==
  collectUsedExterns lkFkTcEngine_fns (lkFkRtLive_fns ++ lkFkAccHook_fns)
#guard lkFkAccHookExterns.all (fun e => (lkFkRtLive_fns.map Fn.name).contains e.name)
#guard lkFkTcEngineExterns.all (fun e =>
  (lkFkRtLive_fns.map Fn.name).contains e.name || (lkFkAccHook_fns.map Fn.name).contains e.name)
#guard lkFkIndLayerExterns.all (fun e =>
  (lkFkRtLive_fns.map Fn.name).contains e.name ||
  (lkFkAccHook_fns.map Fn.name).contains e.name ||
  (lkFkTcEngine_fns.map Fn.name).contains e.name)
#guard lkFkAdLayerExterns.all (fun e =>
  (lkFkRtLive_fns.map Fn.name).contains e.name ||
  (lkFkAccHook_fns.map Fn.name).contains e.name ||
  (lkFkTcEngine_fns.map Fn.name).contains e.name ||
  (lkFkIndLayer_fns.map Fn.name).contains e.name)

#guard lkFkRtLive_fns.map Fn.name ==
  (filterReachableFns lkFkRtLiveSeeds lkFkRtCoreEnv_fns).map Fn.name
#guard lkFkRtLiveSwar_fns.map Fn.name ==
  (filterReachableFns lkFkRtLiveSeeds lkFkRtCoreEnvSwar_fns).map Fn.name

public section

private theorem lkMpzLimbPrims_wf : ∀ f ∈ Runtime.MpzBridge.lkMpzLimbPrims, f.Wf := by
  intro f hf
  simp only [Runtime.MpzBridge.lkMpzLimbPrims, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LeanLCNF.bn_trim_wf
  · exact LeanLCNF.bn_copy_wf
  · exact LeanLCNF.bn_zero_wf
  · exact LeanLCNF.bn_sub_wf
  · exact LeanLCNF.bn_mul_wf
  · exact LeanLCNF.bn_divmod_wf
  · exact LeanLCNF.bn_bitwise_wf
  · exact LeanLCNF.bn_shl_wf
  · exact LeanLCNF.bn_shr_wf

private theorem lkBufferCore_fns_wf : ∀ f ∈ lkBufferCore_fns, f.Wf := by
  intro f hf
  simp only [lkBufferCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact lkBuffer_fns_wf _ (by simp [lkBuffer_fns, lkBufferSrc_fns])

theorem lkFkRtCoreEnv_fns_wf : ∀ f ∈ lkFkRtCoreEnv_fns, f.Wf := by
  intro f hf
  simp only [lkFkRtCoreEnv_fns, lkEnvFullMod, Core.Abstract.lkCoreFullMod, Core.ExprEq.lkExprEqMod,
    Core.Expr.lkExprMod, Core.Level.lkLevelMod, Core.Name.lkNameMod,
    Runtime.MpzBridge.lkMpzBridgeMod, List.mem_append, or_assoc] at hf
  rcases hf with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Runtime.LeanObj.lkLeanObjMod_wf f (by simp [Runtime.LeanObj.lkLeanObjMod, h])
  · exact lkMpzLimbPrims_wf f h
  · exact Runtime.LeanObj.lkObj_fns_wf f h
  · exact Runtime.MpzBridge.lkMpz_fns_wf f h
  · exact Core.Name.lkName_fns_wf f h
  · exact Core.Level.lkLevel_fns_wf f h
  · exact Core.Expr.lkExpr_fns_wf f h
  · exact Runtime.HashMap.lkHashMap_fns_wf f h
  · exact Core.ExprEq.lkExprEq_fns_wf f h
  · exact Core.Replace.lkReplace_fns_wf f h
  · exact Core.Instantiate.lkInstantiate_fns_wf f h
  · exact Core.Abstract.lkAbstract_fns_wf f h
  · exact Env.Decl.lkDecl_fns_wf f h
  · exact Env.UpstreamEnv.lkUpstreamEnv_fns_wf f h
  · exact Env.Environment.lkEnv_fns_wf f h
  · exact Env.Environment.lkEnvRt_fns_wf f h
  · exact lkWhnfCore_fns_wf f h
  · exact lkStd3CleanCache_fns_wf f h
  · exact lkC0pp1Util_fns_wf f h
  · exact lkRbMap_fns_wf f h
  · exact lkBufferCore_fns_wf f h
  · exact lkExprMap_fns_wf f h
  · exact lkLocalCtx_fns_wf f h
  · exact lkQuot_fns_wf f h

theorem lkFkRtLive_fns_wf : ∀ f ∈ lkFkRtLive_fns, f.Wf :=
  fun f hf => lkFkRtCoreEnv_fns_wf f (List.mem_filter.mp hf).1

theorem lkFkRtLiveSwar_fns_wf : ∀ f ∈ lkFkRtLiveSwar_fns, f.Wf := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hrest
  · exact lk_popcnt64_swar_wf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrest
    split
    · exact replacePopcnt64Fn_wf (lkFkRtLive_fns_wf g hg)
    · exact lkFkRtLive_fns_wf g hg

theorem lkFkAccHook_fns_wf : ∀ f ∈ lkFkAccHook_fns, f.Wf := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hrest
  · exact lkTcStateSrc_fns_wf lk_tc_set_err (by simp [lkTcStateSrc_fns])
  · rcases List.mem_append.mp hrest with h1 | h2
    · exact lkTcAccel_fns_wf f h1
    · exact lkTcAccelLive_fns_wf f h2

theorem lkFkTcEngine_fns_wf : ∀ f ∈ lkFkTcEngine_fns, f.Wf := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hg' : g ∈ lkTcEngineOwn_fns := (List.mem_filter.mp hg).1
  split
  · exact lkFkUnfoldSrc_fns_wf lk_tc_unfold_definition (by simp [lkFkUnfoldSrc_fns])
  · exact lkTcEngineOwn_fns_wf g hg'

theorem lkFkIndLayer_fns_wf : ∀ f ∈ lkFkIndLayer_fns, f.Wf := by
  intro f hf
  simp only [lkFkIndLayer_fns, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact lkFkIndHelperSrc_fns_wf f h1
  · exact lkInd_fns_wf f h2
  · exact lkIndNested_fns_wf f h3
  · exact lkFkAddIndSrc_fns_wf f h4

theorem lkFkAdLayer_fns_wf : ∀ f ∈ lkFkAdLayer_fns, f.Wf := by
  intro f hf
  simp only [lkFkAdLayer_fns, List.mem_append] at hf
  rcases hf with (h1 | h2) | h3
  · exact lkFkAdCbSrc_fns_wf f h1
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h2
    exact renameSymFn_wf renameAdTcSym (lkAddDecl_fns_wf g hg)
  · exact lkFkEntrySrc_fns_wf f h3

end

private theorem lkFullKernel_std3_bundle : True := by
  let _ := @lk_popcnt64_swar_wf
  let _ := @lk_popcnt64_swar_wp_iff
  let _ := @lk_popcnt64_swar_wp
  let _ := @replacePopcnt64Fn_wf
  let _ := @replacePopcnt64Fn_wp
  let _ := @renameSymFn_wf
  let _ := @lkFkRtLive_fns_wf
  let _ := @lkFkRtLiveSwar_fns_wf
  let _ := @lkFkAccHook_fns_wf
  let _ := @lkFkTcEngine_fns_wf
  let _ := @lkFkIndLayer_fns_wf
  let _ := @lkFkAdLayer_fns_wf
  trivial

#assert_std3 lkFullKernel_std3_bundle

end LeanQbe.T.Examples.LeanKernel.FullKernel
