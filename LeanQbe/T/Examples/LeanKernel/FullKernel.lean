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
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.ForEach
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
# Unified Lean 4.37.0 Native Kernel Adapter & Modular Layers (`LeanKernel/FullKernel`)

100% architecture-free (`0` ISA imports, `0` `Accel/` imports, `<= std3`, `C191`-clean, `0`
`stackalloc`, `<= 6` args) assembly of all Wave 1+2 kernel layers into three cleanly linkable,
verified ELF64 layers + unified C ABI (`lk_full_kernel_abi.h`):
1. **Layer 1 (`lkFkRtCoreEnvMod`, `605` fns, `0` externs, `0` `callInd`, 100% acyclic)**:
   `C0MultiHeap` + `9` `bn_*` + `Runtime/{LeanObj,MpzBridge,HashMap,RbMap,Buffer}` +
   `Core/{Name,Level,Expr,ExprEq,Replace,Instantiate,Abstract,ExprMap}` +
   `Env/{Decl,UpstreamEnv,Environment,WhnfLit,WhnfCore,Quot}` + `TypeChecker/LocalCtx`.
2. **Layer 2 (`lkFkTcEngineSccMod`, `97` fns, `114` externs, `0` `callInd`, Tarjan SCC)**:
   Full cyclic Lean 4.37.0 `TypeChecker` (`State`, `Recursor`, `Whnf`, `Infer`, `DefEq`), with
   `lk_tc_accel_dispatch` and `lk_tc_unfold_definition` cleanly resolved from Layer 3 so Mode-V
   native acceleration fires at BOTH `whnf` entry AND `is_def_eq` lazy-δ unfolding while keeping
   `whnf_core` strictly δ-free!
3. **Layer 3 (`lkFkAddDeclIndMod`, `148` fns, `100%` acyclic, real `fnAddr` + `callInd`)**:
   `TypeChecker/AccelHook` + live `lk_tc_accel_dispatch` + `Env/{AddDecl,Inductive,InductiveNested}`
   + `lk_full_kernel_adapter` wiring `LkAddDeclTcOps` & `LkIndTcOps` directly to Layer 2 and
   exporting the complete `lk_fk_*` C ABI (`lk_full_kernel_abi.h`).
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
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "FullKernel leaked forbidden imports: {bad.toList}"

public section

cpp0_header! "lk_full_kernel.hpp" "
#ifndef LK_FULL_KERNEL_HPP
#define LK_FULL_KERNEL_HPP

#include \"lk_tc_engine.hpp\"

/* Layout-exact POD callback tables matching `Env/AddDecl` and `Env/Inductive`. */
using LkFkCheckCb        = u64 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkFkEnsureSortCb   = u64 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkFkIsPropCb       = u32 (*)(void *, LkEnv *, u32, u64, u32 *);
using LkFkIsDefEqCb      = u32 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkFkAddInductiveCb = u32 (*)(void *, LkRuntime *, void *, LkEnv *, u64, u32 *);

struct LkFkAddDeclOps {
  LkFkCheckCb        check_fn;
  LkFkEnsureSortCb   ensure_sort_fn;
  LkFkIsPropCb       is_prop_fn;
  LkFkIsDefEqCb      is_def_eq_fn;
  LkFkAddInductiveCb add_inductive_fn;
  void              *tc_ctx;
  u32                err_buf;
  u32                _pad;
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

/* Heap-allocated callback context (32 bytes, 0 stackalloc). */
struct LkFkCtx {
  LkTcState        *st;
  lean::AccelHooks *hooks;
  u64               max_rec_depth;
  u64               fuel;
};

static_assert(sizeof(LkFkCtx) == 32ULL, \"LkFkCtx must be 32 bytes\");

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
  u64 lk_env_len(LkEnv *env);
  u64 lk_up_import_obj(LkRuntime *rt, u64 foreign_o);
  u32 lk_env_add_decl(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                      LkFkAddDeclOps *ops);
  u32 lk_env_add_inductive(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl,
                           LkFkIndTcOps *ops);
}

#endif
"

lk_cpp0! lkFkAdapterBaseSrc "
#include \"lk_full_kernel.hpp\"

/* Mode-V-aware delta unfolding replacing State.lean's `lk_tc_unfold_definition`:
   runs `lk_tc_accel_dispatch` before unfolding (never called from `whnf_core`, so `whnf_core`
   remains strictly delta-free while `is_def_eq` lazy-delta reduction accelerates LQB0 triggers). */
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
  if (ind_err == 9u) {
    return 7u;
  }
  return 13u;
}

extern \"C\" void lk_fk_sync_ctx_env(LkTcState *st, LkEnv *env) {
  if (st->env != env) {
    lk_tc_state_clear_caches(st);
    st->env = env;
    st->env_ver = ((u64)env != 0ULL) ? env->version : 0ULL;
    return;
  }
  if ((u64)env != 0ULL && st->env_ver != env->version) {
    lk_tc_state_clear_caches(st);
    st->env_ver = env->version;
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

/* ---- 6 `LkIndTcOps` Callback Trampolines ---- */

extern \"C\" u64 lk_fk_ind_whnf(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) { return 0ULL; }
  u64 r = lk_tc_whnf(tc, e);
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_infer(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) { return 0ULL; }
  u64 r = lk_tc_infer(tc, e);
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_check(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e, u64 lparams) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) { return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams);
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_ensure_sort(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) { return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, e, e);
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_fk_ind_ensure_type(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) { return 0ULL; }
  u64 r = lk_tc_ensure_type(tc, e);
  lk_fk_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_fk_ind_is_def_eq(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 a, u64 b) {
  LkTypeChecker *tc = lk_fk_alloc_tc((LkFkCtx *)tc_ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) { return LK_TC_ERR; }
  u32 r = lk_tc_is_def_eq(tc, a, b);
  lk_fk_free_tc(tc);
  return r;
}

/* ---- 5 `LkAddDeclTcOps` Callback Trampolines ---- */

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
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 32ULL);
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
  LkFkIndTcOps *ind_ops = (LkFkIndTcOps *)ops_raw;
  ind_ops->whnf_fn = lk_fk_ind_whnf;
  ind_ops->infer_fn = lk_fk_ind_infer;
  ind_ops->check_fn = lk_fk_ind_check;
  ind_ops->ensure_sort_fn = lk_fk_ind_ensure_sort;
  ind_ops->ensure_type_fn = lk_fk_ind_ensure_type;
  ind_ops->is_def_eq_fn = lk_fk_ind_is_def_eq;
  ind_ops->tc_ctx = (void *)ind_ctx;
  u32 irc = lk_env_add_inductive(rt, (BiPool *)pool, env, decl, ind_ops);
  lk_tc_state_destroy(ind_st);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  c0_mheap_free(&rt->mh, st_raw);
  u32 mapped = lk_fk_ind_err_to_ad_err(irc);
  if ((u64)out_err != 0ULL) { *out_err = mapped; }
  return mapped;
}
"

lk_cpp0! lkFkEntrySrc "
#include \"lk_full_kernel.hpp\"

extern \"C\" {
  u32 lk_fk_tc_err_to_ad_err(u32 tc_err);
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
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_whnf_core(tc, e, cheap_rec, cheap_proj);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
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
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_whnf(tc, e);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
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
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return LK_TC_ERR;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 0ULL, 0ULL, hooks);
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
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
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_infer(tc, e);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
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
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, 0ULL, 0ULL, hooks);
  u64 r = lk_tc_check(tc, e, lparams);
  u32 err = lk_fk_tc_err_to_ad_err(tc->diag.err);
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_tc_destroy(tc);
  c0_mheap_free(&st->rt->mh, raw);
  return r;
}

extern \"C\" u32 lk_fk_add_decl(
    LkTcState *st, u64 decl, u32 check, lean::AccelHooks *hooks, u32 *out_err) {
  if ((u64)st == 0ULL || (u64)st->rt == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 13u;
  }
  LkRuntime *rt = st->rt;
  u64 ad_st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (ad_st_raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 32ULL);
  if (ctx_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ad_st_raw);
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ctx_raw);
    c0_mheap_free(&rt->mh, ad_st_raw);
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  LkTcState *ad_st = (LkTcState *)ad_st_raw;
  if (lk_tc_state_init(ad_st, rt, st->pool, st->env) == 0u) {
    c0_mheap_free(&rt->mh, ops_raw);
    c0_mheap_free(&rt->mh, ctx_raw);
    c0_mheap_free(&rt->mh, ad_st_raw);
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 15u;
  }
  LkFkCtx *ctx = (LkFkCtx *)ctx_raw;
  ctx->st = ad_st;
  ctx->hooks = hooks;
  ctx->max_rec_depth = 0ULL;
  ctx->fuel = 0ULL;
  LkFkAddDeclOps *ops = (LkFkAddDeclOps *)ops_raw;
  ops->check_fn = lk_fk_ad_check;
  ops->ensure_sort_fn = lk_fk_ad_ensure_sort;
  ops->is_prop_fn = lk_fk_ad_is_prop;
  ops->is_def_eq_fn = lk_fk_ad_is_def_eq;
  ops->add_inductive_fn = lk_fk_ad_add_inductive;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u;
  ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)st->pool, st->env, decl, check, ops);
  lk_tc_state_destroy(ad_st);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  c0_mheap_free(&rt->mh, ad_st_raw);
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}
"

lk_c0! lkFkSlabSwarSrc "
#include \"c0_alloc_internal.h\"

extern u64 c0_slab_stride(u32 sc);
extern u32 c0_slab_count(u32 sc);
extern u32 c0_slab_recip(u32 sc);
extern u64 c0_slab_init_word(u32 cnt, u32 base);
extern u32 c0_bm_first_bit(u64 w0, u64 w1, u64 w2, u64 w3);
extern u64 c0_bm_bit_mask(u32 slot, u32 wi);
extern u32 c0_buddy_alloc(C0Heap *h, u32 ord);
extern void c0_buddy_free(C0Heap *h, u32 pidx, u32 ord);
extern void c0_slab_push(C0Heap *h, u32 pidx, u32 sc, u32 fc);
extern void c0_slab_unlink(C0Heap *h, u32 pidx, u32 sc);

/* Portable 64-bit SWAR popcount (0 hardware POPCNT ops, exact match for AArch64 GPR ISA). */
u64 lk_popcnt64_swar(u64 x) {
  x = x - ((x >> 1ULL) & 0x5555555555555555ULL);
  x = (x & 0x3333333333333333ULL) + ((x >> 2ULL) & 0x3333333333333333ULL);
  x = (x + (x >> 4ULL)) & 0x0F0F0F0F0F0F0F0FULL;
  return (x * 0x0101010101010101ULL) >> 56ULL;
}

u64 lk_c0_slab_alloc_swar(C0Heap *h, u32 sc) {
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u64 stride = c0_slab_stride(sc);
  u32 pidx = h->slab_head[sc];
  if (pidx == C0_NIL_PAGE) {
    pidx = c0_buddy_alloc(h, 0u);
    if (pidx == C0_NIL_PAGE) {
      return 0ULL;
    }
    u32 cnt = c0_slab_count(sc);
    u64 m0 = c0_slab_init_word(cnt, 0u) & ~1ULL;
    u64 m1 = c0_slab_init_word(cnt, 64u);
    u64 m2 = c0_slab_init_word(cnt, 128u);
    u64 m3 = c0_slab_init_word(cnt, 192u);
    meta[pidx].bm[0] = m0;
    meta[pidx].bm[1] = m1;
    meta[pidx].bm[2] = m2;
    meta[pidx].bm[3] = m3;
    meta[pidx].run_pages = 0u;
    meta[pidx].free_cnt = (u16)0u;
    meta[pidx].state = (u8)C0_PAGE_SLAB;
    meta[pidx].sc_or_ord = (u8)sc;
    c0_slab_push(h, pidx, sc, cnt - 1u);
    h->live_allocs = h->live_allocs + 1ULL;
    h->live_bytes = h->live_bytes + stride;
    return h->data_base + (((u64)pidx) << C0_PAGE_SHIFT);
  }
  u64 w0 = meta[pidx].bm[0];
  u64 w1 = meta[pidx].bm[1];
  u64 w2 = meta[pidx].bm[2];
  u64 w3 = meta[pidx].bm[3];
  u32 slot = c0_bm_first_bit(w0, w1, w2, w3);
  u64 nw0 = w0 & ~c0_bm_bit_mask(slot, 0u);
  u64 nw1 = w1 & ~c0_bm_bit_mask(slot, 1u);
  u64 nw2 = w2 & ~c0_bm_bit_mask(slot, 2u);
  u64 nw3 = w3 & ~c0_bm_bit_mask(slot, 3u);
  meta[pidx].bm[0] = nw0;
  meta[pidx].bm[1] = nw1;
  meta[pidx].bm[2] = nw2;
  meta[pidx].bm[3] = nw3;
  u64 rem = lk_popcnt64_swar(nw0) + lk_popcnt64_swar(nw1) +
            lk_popcnt64_swar(nw2) + lk_popcnt64_swar(nw3);
  if (rem == 0ULL) {
    c0_slab_unlink(h, pidx, sc);
  } else {
    meta[pidx].free_cnt = (u16)rem;
  }
  h->live_allocs = h->live_allocs + 1ULL;
  h->live_bytes = h->live_bytes + stride;
  return h->data_base + (((u64)pidx) << C0_PAGE_SHIFT) + ((u64)slot) * stride;
}

u32 lk_c0_slab_free_swar(C0Heap *h, u32 pidx, u32 po) {
  if ((po & 15u) != 0u) {
    return C0_FREE_UNALIGNED;
  }
  C0PageMeta *meta = (C0PageMeta *)h->meta_ptr;
  u32 sc = (u32)meta[pidx].sc_or_ord;
  u64 stride = c0_slab_stride(sc);
  u32 cnt = c0_slab_count(sc);
  u32 recip = c0_slab_recip(sc);
  u32 slot = ((po >> 4) * recip) >> 16;
  if (slot >= cnt || (u64)slot * stride != (u64)po) {
    return C0_FREE_UNALIGNED;
  }
  u64 m0 = c0_bm_bit_mask(slot, 0u);
  u64 m1 = c0_bm_bit_mask(slot, 1u);
  u64 m2 = c0_bm_bit_mask(slot, 2u);
  u64 m3 = c0_bm_bit_mask(slot, 3u);
  u64 w0 = meta[pidx].bm[0];
  u64 w1 = meta[pidx].bm[1];
  u64 w2 = meta[pidx].bm[2];
  u64 w3 = meta[pidx].bm[3];
  u64 hit = (w0 & m0) | (w1 & m1) | (w2 & m2) | (w3 & m3);
  if (hit != 0ULL) {
    return C0_FREE_DOUBLE;
  }
  u64 nw0 = w0 | m0;
  u64 nw1 = w1 | m1;
  u64 nw2 = w2 | m2;
  u64 nw3 = w3 | m3;
  u64 rem = lk_popcnt64_swar(nw0) + lk_popcnt64_swar(nw1) +
            lk_popcnt64_swar(nw2) + lk_popcnt64_swar(nw3);
  h->live_allocs = h->live_allocs - 1ULL;
  h->live_bytes = h->live_bytes - stride;
  if (rem == (u64)cnt) {
    c0_slab_unlink(h, pidx, sc);
    meta[pidx].bm[0] = 0ULL;
    meta[pidx].bm[1] = 0ULL;
    meta[pidx].bm[2] = 0ULL;
    meta[pidx].bm[3] = 0ULL;
    meta[pidx].run_pages = 0u;
    meta[pidx].free_cnt = (u16)0u;
    meta[pidx].state = (u8)C0_PAGE_INTERIOR;
    meta[pidx].sc_or_ord = (u8)0u;
    c0_buddy_free(h, pidx, 0u);
    return C0_FREE_OK;
  }
  u16 old_fc = meta[pidx].free_cnt;
  meta[pidx].bm[0] = nw0;
  meta[pidx].bm[1] = nw1;
  meta[pidx].bm[2] = nw2;
  meta[pidx].bm[3] = nw3;
  if (old_fc == (u16)0u) {
    c0_slab_push(h, pidx, sc, (u32)rem);
  } else {
    meta[pidx].free_cnt = (u16)rem;
  }
  return C0_FREE_OK;
}
"

/-- Pure `noStackAlloc` `Buffer` runtime primitives (`lk_buf8_*`, no stack-test harnesses). -/
@[expose] def lkBufferCore_fns : List Fn :=
  [lk_buf8_init, lk_buf8_push, lk_buf8_pop, lk_buf8_get, lk_buf8_destroy]

/-- All unified full-kernel adapter + top-level `lk_fk_*` entrypoint functions (`40` fns). -/
@[expose] def lkFkAdapter_fns : List Fn :=
  lkFkAdapterBaseSrc_fns ++ lkFkEntrySrc_fns

/-- Layer 1 (`lk_rt_core_env.o`, x86-64 hardware `POPCNT`): 100% acyclic, `0`-extern, `0`-`callInd`,
`0`-`stackalloc` foundation (`605` fns). -/
@[expose] def lkFkRtCoreEnv_fns : List Fn :=
  lkEnvFullMod.fns ++ lkRbMap_fns ++ lkBufferCore_fns ++ lkExprMap_fns ++
  lkLocalCtx_fns ++ lkQuot_fns

/-- Portable SWAR-`popcnt` Layer 1 (`606` fns, `0` `OpCode.popcnt`, ready for AArch64 GPR ISA). -/
@[expose] def lkFkRtCoreEnvSwar_fns : List Fn :=
  lk_popcnt64_swar ::
  lkFkRtCoreEnv_fns.map fun f =>
    if f.name == "c0_slab_alloc" then { lk_c0_slab_alloc_swar with name := "c0_slab_alloc" }
    else if f.name == "c0_slab_free" then { lk_c0_slab_free_swar with name := "c0_slab_free" }
    else f

/-- Layer 1 closed acyclic module (`lk_rt_core_env.o`, x86-64). -/
@[expose] def lkFkRtCoreEnvMod : LeanQbe.T.Module :=
  { fns := lkFkRtCoreEnv_fns, externs := [], exits := [] }

/-- Layer 1 portable SWAR-`popcnt` closed acyclic module (`lk_rt_core_env.o`, AArch64). -/
@[expose] def lkFkRtCoreEnvSwarMod : LeanQbe.T.Module :=
  { fns := lkFkRtCoreEnvSwar_fns, externs := [], exits := [] }

/-- Layer 2 (`lk_tc_engine.o`): `97`-fn cyclic `TypeChecker` (`State`/`Recursor`/`Whnf`/
`Infer`/`DefEq`, excluding `lk_tc_unfold_definition`, which lives in Layer 3 with Mode-V dispatch).
-/
@[expose] def lkFkTcEngine_fns : List Fn :=
  lkTcEngineOwn_fns.filter fun f => f.name != "lk_tc_unfold_definition"

/-- Exact `114` external callees of Layer 2 (`112` from Layer 1 + `lk_tc_accel_dispatch` +
`lk_tc_unfold_definition` from Layer 3). -/
@[expose] def lkFkTcEngineExterns : List Extern :=
  lkTcLowerExterns ++
  [ Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64]
  , Extern.mk "lk_tc_unfold_definition" [i64, i64] [i64]
  ]

/-- Layer 2 Tarjan-SCC module (`lk_tc_engine.o`, `0` `callInd`, `0` `fnAddr`, `0` `stackalloc`). -/
@[expose] def lkFkTcEngineSccMod : LeanQbe.T.Module :=
  { fns := lkFkTcEngine_fns, externs := lkFkTcEngineExterns, exits := [] }

/-- Layer 3 (`lk_add_decl_ind.o`): 100% acyclic `AccelHook` + live `lk_tc_accel_dispatch` +
`Env/{AddDecl,Inductive,InductiveNested}` + `lkFkAdapter_fns` (`fnAddr` + `callInd`). -/
@[expose] def lkFkAddDeclInd_fns : List Fn :=
  lkTcAccel_fns ++ lkTcAccelLive_fns ++ lkAddDecl_fns ++ lkInd_fns ++
  lkIndNested_fns ++ lkFkAdapter_fns

meta def mkTyExpr : Ty → Lean.Expr
  | .bool => Lean.mkConst ``LeanQbe.T.Ty.bool
  | .bits n => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (Lean.mkNatLit n)
  | .float .h => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.h)
  | .float .s => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.s)
  | .float .d => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.d)
  | .float .q => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.q)
  | .pair a b => Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.pair) (mkTyExpr a) (mkTyExpr b)

/-- Exact external callees of Layer 3 resolved from Layer 1 and Layer 2 (materialized as a literal
list for instant kernel reduction in `DirectCertGen`). -/
@[expose] def lkFkAddDeclIndExterns : List Extern :=
  by_elab
    let exts := collectUsedExterns lkFkAddDeclInd_fns (lkFkRtCoreEnv_fns ++ lkFkTcEngine_fns)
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
    return mkList extTy (exts.map mkExt)

/-- Layer 3 acyclic `DirectCertGen` module (`lk_add_decl_ind.o`). -/
@[expose] def lkFkAddDeclIndMod : LeanQbe.T.Module :=
  { fns := lkFkAddDeclInd_fns, externs := lkFkAddDeclIndExterns, exits := [] }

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
  , "lk_induct_val_is_rec", "lk_induct_val_is_unsafe", "lk_induct_val_is_reflexive"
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
  ]

/-- Exact live reachable Layer 1 closure (`438` fns on x86-64, zero dead legacy `WhnfCore` code).
-/
@[expose] def lkFkRtLive_fns : List Fn :=
  filterReachableFns
    (lkFkTcEngineExterns.map Extern.name ++
      lkFkAddDeclIndExterns.map Extern.name ++ lkFkShimL1Seeds)
    lkFkRtCoreEnv_fns

/-- Exact live reachable Layer 1 closure for AArch64 (`439` fns, portable SWAR `popcnt64`). -/
@[expose] def lkFkRtLiveSwar_fns : List Fn :=
  filterReachableFns
    (lkFkTcEngineExterns.map Extern.name ++
      lkFkAddDeclIndExterns.map Extern.name ++ lkFkShimL1Seeds)
    lkFkRtCoreEnvSwar_fns

/-- Layer 1 live closed acyclic module (`lk_rt_core_env.o`, x86-64). -/
@[expose] def lkFkRtLiveMod : LeanQbe.T.Module :=
  { fns := lkFkRtLive_fns, externs := [], exits := [] }

/-- Layer 1 live closed acyclic module (`lk_rt_core_env.o`, AArch64 SWAR). -/
@[expose] def lkFkRtLiveSwarMod : LeanQbe.T.Module :=
  { fns := lkFkRtLiveSwar_fns, externs := [], exits := [] }

/-- Complete unified full Lean 4.37.0 kernel module (`Layer 1 + Layer 2 + Layer 3`, `0` externs). -/
@[expose] def lkFullKernelMod : LeanQbe.T.Module :=
  { fns := lkFkRtCoreEnv_fns ++ lkFkTcEngine_fns ++ lkFkAddDeclInd_fns
    externs := []
    exits := [] }

/-- Build target-legal external stack-bound table `ext₀` for any `List Extern`. -/
@[expose] def mkExtBounds (lt : LegalTarget) (exts : List Extern) (bound : Nat) :
    List (SigEntry × Nat) :=
  exts.map fun e => ((e.name, lt.legalSig e.as, lt.legalSig e.rs), bound)

/-- Exact C/C++ ABI header (`lk_full_kernel_abi.h`) matching LeanQbe-emitted ELF64 objects. -/
@[expose] def lkFullKernelAbiH : String :=
  "#ifndef LK_FULL_KERNEL_ABI_H\n" ++
  "#define LK_FULL_KERNEL_ABI_H\n" ++
  "#include <stdint.h>\n" ++
  "#ifdef __cplusplus\nextern \"C\" {\n#endif\n" ++
  "typedef struct { uint8_t opaque[1600]; } LkFkRuntimeBuf;\n" ++
  "typedef struct { uint8_t opaque[64]; }   LkFkEnvBuf;\n" ++
  "typedef struct { uint8_t opaque[216]; }  LkFkTcStateBuf;\n" ++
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
  "uint32_t lk_fk_add_decl(void *st, uint64_t decl, uint32_t check,\n" ++
  "                        LkFkAccelHooks *hooks, uint32_t *out_err);\n" ++
  "void     lk_cpp0_accel_hooks_init(LkFkAccelHooks *hooks, LkFkAccelCb cb,\n" ++
  "                                  void *cb_ctx, uint32_t wp_mode);\n" ++
  "uint64_t lk_cpp0_mk_res_ok_pair_expr(void *rt, uint64_t res_ok_head,\n" ++
  "                                     uint64_t prod_mk_head, uint64_t rc_nat,\n" ++
  "                                     uint64_t out_nat);\n" ++
  "uint64_t lk_expr_mk_app(void *rt, uint64_t fn, uint64_t arg);\n" ++
  "uint64_t lk_expr_mk_lit(void *rt, uint64_t lit);\n" ++
  "uint64_t lk_lit_mk_nat(void *rt, uint64_t n);\n" ++
  "uint32_t lk_name_eq(void *pool, uint64_t a, uint64_t b);\n" ++
  "uint32_t lk_cinfo_kind(uint64_t ci);\n" ++
  "uint64_t lk_cinfo_val(uint64_t ci);\n" ++
  "uint64_t lk_cinfo_lparams(uint64_t ci);\n" ++
  "uint64_t lk_cinfo_type(uint64_t ci);\n" ++
  "#ifdef __cplusplus\n}\n#endif\n" ++
  "#endif\n"

end

#guard lkFkRtCoreEnv_fns.length == 605
#guard lkFkRtCoreEnvSwar_fns.length == 606
#guard lkFkRtLive_fns.length == 438
#guard lkFkRtLiveSwar_fns.length == 439
#guard lkFkRtLiveMod.checkAcyclicTrie == true
#guard lkFkRtLiveSwarMod.checkAcyclicTrie == true
#guard lkFkRtCoreEnvSwar_fns.all Fn.noStackAlloc
#guard lkFkRtCoreEnvSwarMod.checkAcyclicTrie == true
#guard lkFkTcEngine_fns.length == 97
#guard lkFkAddDeclInd_fns.length == 148
#guard lkFullKernelMod.fns.length == 850
#guard lkFkRtCoreEnv_fns.all Fn.noStackAlloc
#guard lkFkTcEngine_fns.all Fn.noStackAlloc
#guard lkFkAddDeclInd_fns.all Fn.noStackAlloc
#guard lkFullKernelMod.fns.all (fun f => f.as.length <= 6)
#guard (lkFullKernelMod.fns.map Fn.name).eraseDups.length == lkFullKernelMod.fns.length
#guard lkFkRtCoreEnvMod.checkAcyclicTrie == true
#guard checkModuleSccOrder lkFkTcEngineSccMod (sccOrder lkFkTcEngineSccMod.fns) == true
#guard lkFkAddDeclIndMod.checkAcyclicTrie == true
#guard lkFkTcEngineExterns ==
  collectUsedExterns lkFkTcEngine_fns (lkFkRtCoreEnv_fns ++ lkFkAddDeclInd_fns)
#guard lkFkAddDeclIndExterns.length > 0

public section

theorem lkFkTcEngineSccMod_checkSccOrder :
    checkModuleSccOrder lkFkTcEngineSccMod (sccOrder lkFkTcEngineSccMod.fns) = true := by
  t_kernel_rfl

theorem lkFkAddDeclIndMod_checkAcyclic : lkFkAddDeclIndMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkFkAdapter_fns_wf : ∀ f ∈ lkFkAdapter_fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h1 | h2
  · exact lkFkAdapterBaseSrc_fns_wf f h1
  · exact lkFkEntrySrc_fns_wf f h2

theorem lkFkTcEngine_fns_wf : ∀ f ∈ lkFkTcEngine_fns, f.Wf := by
  intro f hf
  exact lkTcEngineOwn_fns_wf f (List.mem_filter.mp hf).1

theorem lkFkAddDeclInd_fns_wf : ∀ f ∈ lkFkAddDeclInd_fns, f.Wf := by
  intro f hf
  simp only [lkFkAddDeclInd_fns, List.mem_append] at hf
  rcases hf with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact lkTcAccel_fns_wf f h1
  · exact lkTcAccelLive_fns_wf f h2
  · exact lkAddDecl_fns_wf f h3
  · exact lkInd_fns_wf f h4
  · exact lkIndNested_fns_wf f h5
  · exact lkFkAdapter_fns_wf f h6

end

private theorem lkFullKernel_std3_bundle : True := by
  let _ := @lkFkTcEngineSccMod_checkSccOrder
  let _ := @lkFkAddDeclIndMod_checkAcyclic
  let _ := @lkFkAdapter_fns_wf
  let _ := @lkFkTcEngine_fns_wf
  let _ := @lkFkAddDeclInd_fns_wf
  trivial

#assert_std3 lkFullKernel_std3_bundle

end LeanQbe.T.Examples.LeanKernel.FullKernel
