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
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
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
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
meta import LeanQbe.T.Native.Std3Guard

/-!
# Self-Contained Single-File C0/C++0 Lean 4.38.0 Kernel (`SingleFile/Kernel`)

100% architecture-free (`0` ISA imports, `<= std3`, `0` `stackalloc`, `<= 6` args, `0` `.exit`,
**ZERO `UpstreamEnv` / `.olean` code linked**, **ZERO C++17 `leanchecker` shim**) self-contained
single-file kernel module partitioned into a strictly acyclic 5-stage DAG:

1. **Layer 1 (`lkSfRtLiveMod` / `lkSfRtLiveSwarMod`, `0` externs, `0` `callInd`, `0` `lk_up_*`)**:
   - `C0MultiHeap` + `9` `bn_*` + `Runtime` + `Core` + **local-only `LkEnv`** (`upstream_env ==
     NULL`, ZERO `Env/UpstreamEnv` functions, ZERO `lk_env_{attach,detach}_upstream`!) +
     `Env/{Decl,C0pp1Prelude,WhnfLit,Quot}` + `TypeChecker/LocalCtx` + strictly read-only
     `Accel/Hook/DispatchWp` (`lkWpHookMod`, `71` fns: `CoreVM` + `Codec` + `EnvPinned` +
     `Dispatch` + `ProofGate` + `DispatchWp`).
   - On AArch64 (`popcnt := false`), `lkSfRtLiveSwarMod` applies verified `replacePopcnt64Fn`
     calling `lk_popcnt64_swar`.
2. **Layer 1b (`lkSfAccHookMod`, `13` fns)**:
   - `lk_tc_set_err` + `TypeChecker/AccelHook` + live `lk_tc_accel_dispatch` (calling Layer 1 +
     verified Mode-V callback slot via `callInd`).
3. **Layer 2 (`lkSfTcEngineSccMod`, `135` fns, Tarjan SCC, `0` `callInd`, `0` `fnAddr`)**:
   - Full cyclic Lean `4.38.0` `TypeChecker` with Mode-V-aware `lk_tc_unfold_definition`,
     calling strictly into Layer 1 and Layer 1b.
4. **Layer 3a (`lkSfIndLayerMod`)**:
   - Single-file error/TC helpers (`lk_sf_tc_err_to_ad_err`, `lk_sf_ind_err_to_ad_err`,
     `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`, `lk_sf_free_tc`), 6 `LkIndTcOps` single-file
     callbacks (`lk_sf_ind_*`), `Env/{Inductive,InductiveNested}`, and `lk_sf_ad_add_inductive`.
5. **Layer 3b (`lkSfAdLayerMod`)**:
   - 4 `LkAddDeclTcOps` single-file callbacks (`lk_sf_ad_*`), `Env/AddDecl`, **verified C0/C++0
     Mode-V callback `lk_sf_mode_v_cb`** (inspecting `wctx->env : LkEnv *` directly via
     `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` — ZERO split-view `ro_env_view`! — plus
     empty-`lctx` non-reentrant `lk_tc_check` & `lk_tc_is_def_eq`, null-checked result heads, and
     verified `JitWpBackend`/`CoreVM` callback slot), and top-level single-file entrypoints:
     - `lk_sf_check_decl_hooks` / `lk_sf_check_decl`
     - `lk_sf_check_decls_hooks` / `lk_sf_check_decls`
     - `lk_sf_check_file_from_empty`
     - Position-independent arena Mode-V/plain drivers: `lk_sf_check_file_mode_v`,
       `lk_sf_run_arena_decoded`, and all-`i64` native ABI wrappers: `lk_sf_check_decls_native`,
       `lk_sf_check_file_native`, `lk_sf_check_arena_native`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Quot
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.Kernel leaked arch imports: {arch.toList}"

public section

/-! ## 1. Strictly Local-Only `LkEnv` Helpers (`upstream_env == NULL`, ZERO `UpstreamEnv`!) -/

lk_c0! lkSfEnvLocalSrc "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"

extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_name_hash(u64 n);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_env_rehash(C0MultiHeap *mh, LkEnv *env, u64 new_cap);
extern u32 lk_env_insert_slot(LkEnv *env, u64 name, u64 h, u64 cinfo);

u32 lk_sf_env_is_quot_init(LkEnv *env) {
  if ((u64)env == 0ULL) {
    return 0u;
  }
  return ((env->quot_init & LK_ENV_FLAG_QUOT_INIT) != 0u) ? 1u : 0u;
}

u32 lk_sf_env_trust_level(LkEnv *env) {
  if ((u64)env == 0ULL) {
    return 0u;
  }
  return env->trust_level;
}

u64 lk_sf_env_find_local(BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return 0ULL;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap != 0ULL && (u64)es != 0ULL) {
    u64 h = lk_name_hash(name);
    u64 mask = cap - 1ULL;
    u64 idx = h & mask;
    u64 step = 0ULL;
    while (step < cap) {
      u64 st = es[idx].state & LK_SLOT_STATE_MASK;
      if (st == LK_SLOT_EMPTY) {
        break;
      }
      if (st == LK_SLOT_USED && es[idx].hash == h) {
        u64 kn = es[idx].name;
        if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
          return es[idx].cinfo;
        }
      }
      idx = (idx + 1ULL) & mask;
      step = step + 1ULL;
    }
  }
  return 0ULL;
}

u32 lk_sf_env_contains_local(BiPool *pool, LkEnv *env, u64 name) {
  return (lk_sf_env_find_local(pool, env, name) != 0ULL) ? 1u : 0u;
}

u64 lk_sf_env_find_rt_local(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
  (void)rt;
  return lk_sf_env_find_local(pool, env, name);
}

u32 lk_sf_env_contains_rt_local(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name) {
  (void)rt;
  return lk_sf_env_contains_local(pool, env, name);
}

u32 lk_sf_env_insert_core_local(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo, u32 allow_overwrite) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL ||
      cinfo == 0ULL || (cinfo & LK_SCALAR_MASK) != 0ULL) {
    return LK_ENV_INVALID;
  }
  if (lk_cinfo_kind(cinfo) > LK_CINFO_REC) {
    return LK_ENV_INVALID;
  }
  u64 name = lk_cinfo_name(cinfo);
  if (name == 0ULL) {
    return LK_ENV_INVALID;
  }
  u64 h = lk_name_hash(name);
  u64 cap = env->cap;
  if (cap != 0ULL && (u64)env->entries != 0ULL) {
    u64 mask0 = cap - 1ULL;
    LkEnvEntry *es0 = env->entries;
    u64 idx0 = h & mask0;
    u64 step0 = 0ULL;
    while (step0 < cap) {
      u64 st0 = es0[idx0].state & LK_SLOT_STATE_MASK;
      if (st0 == LK_SLOT_EMPTY) {
        break;
      }
      if (st0 == LK_SLOT_USED && es0[idx0].hash == h) {
        u64 kn0 = es0[idx0].name;
        u32 eq = 1u;
        if (kn0 != name) {
          eq = lk_name_eq(pool, kn0, name);
        }
        if (eq != 0u) {
          if (allow_overwrite == 0u) {
            return LK_ENV_DUP;
          }
          lk_inc(name);
          lk_inc(cinfo);
          u64 old_n = es0[idx0].name;
          u64 old_c = es0[idx0].cinfo;
          es0[idx0].name = name;
          es0[idx0].hash = h;
          es0[idx0].cinfo = cinfo;
          es0[idx0].state = LK_SLOT_USED;
          env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
          env->version = env->version + 1ULL;
          (void)lk_dec(rt, old_n);
          (void)lk_dec(rt, old_c);
          return LK_ENV_OK;
        }
      }
      idx0 = (idx0 + 1ULL) & mask0;
      step0 = step0 + 1ULL;
    }
  }
  if (cap == 0ULL) {
    if (lk_env_rehash(&rt->mh, env, 16ULL) == 0ULL) {
      return LK_ENV_OOM;
    }
  } else if ((env->len + env->tombstones + 1ULL) * 4ULL > cap * 3ULL) {
    u64 target = (env->len * 2ULL >= cap) ? (cap << 1ULL) : cap;
    if (lk_env_rehash(&rt->mh, env, target) == 0ULL) {
      return LK_ENV_OOM;
    }
  }
  if (allow_overwrite != 0u) {
    env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
  }
  return lk_env_insert_slot(env, name, h, cinfo);
}
"

/-! ## 2. Single-File C++0 ABI Header (`lk_single_file.hpp`) -/

cpp0_header! "lk_single_file.hpp" "
#ifndef LK_SINGLE_FILE_HPP
#define LK_SINGLE_FILE_HPP

#include \"lk_tc_engine.hpp\"
#include \"lk_sf_decode.h\"

/* Exact 48-byte mirror of `LkWpTrigger` from `Accel/Hook/ProofGate.lean`. */
#define LK_SF_TRIG_RUN_SAFE_LQB0_WP  2u
#define LK_SF_TRIG_EVAL_WP_LQB0      3u

struct LkSfWpTrigger {
  u32 kind;
  u32 _pad;
  u64 prog_nat;
  u64 inbuf_nat;
  u64 scr_len;
  u64 fuel;
  u64 proof_expr;
};

static_assert(sizeof(LkSfWpTrigger) == 48ULL, \"LkSfWpTrigger must be 48 bytes\");
static_assert(offsetof(LkSfWpTrigger, prog_nat) == 8ULL, \"LkSfWpTrigger.prog_nat\");
static_assert(offsetof(LkSfWpTrigger, inbuf_nat) == 16ULL, \"LkSfWpTrigger.inbuf_nat\");
static_assert(offsetof(LkSfWpTrigger, scr_len) == 24ULL, \"LkSfWpTrigger.scr_len\");
static_assert(offsetof(LkSfWpTrigger, fuel) == 32ULL, \"LkSfWpTrigger.fuel\");
static_assert(offsetof(LkSfWpTrigger, proof_expr) == 40ULL, \"LkSfWpTrigger.proof_expr\");

using LkSfCheckCb       = u64 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkSfEnsureSortCb  = u64 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkSfIsPropCb      = u32 (*)(void *, LkEnv *, u32, u64, u32 *);
using LkSfIsDefEqCb     = u32 (*)(void *, LkEnv *, u32, u64, u64, u32 *);
using LkSfAddIndCb      = u32 (*)(void *, LkRuntime *, void *, LkEnv *, u64, u32 *);

struct LkSfAddDeclOps {
  LkSfCheckCb      check_fn;
  LkSfEnsureSortCb ensure_sort_fn;
  LkSfIsPropCb     is_prop_fn;
  LkSfIsDefEqCb    is_def_eq_fn;
  LkSfAddIndCb     add_inductive_fn;
  void            *tc_ctx;
  u32              err_buf;
  u32              _pad;
};

static_assert(sizeof(LkSfAddDeclOps) == 56ULL, \"LkSfAddDeclOps must be 56 bytes\");
static_assert(offsetof(LkSfAddDeclOps, check_fn) == 0ULL, \"check_fn off\");
static_assert(offsetof(LkSfAddDeclOps, ensure_sort_fn) == 8ULL, \"ensure_sort_fn off\");
static_assert(offsetof(LkSfAddDeclOps, is_prop_fn) == 16ULL, \"is_prop_fn off\");
static_assert(offsetof(LkSfAddDeclOps, is_def_eq_fn) == 24ULL, \"is_def_eq_fn off\");
static_assert(offsetof(LkSfAddDeclOps, add_inductive_fn) == 32ULL, \"add_inductive_fn off\");
static_assert(offsetof(LkSfAddDeclOps, tc_ctx) == 40ULL, \"tc_ctx off\");
static_assert(offsetof(LkSfAddDeclOps, err_buf) == 48ULL, \"err_buf off\");

using LkSfIndWhnfCb       = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkSfIndInferCb      = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkSfIndCheckCb      = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64, u64);
using LkSfIndEnsureSortCb = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkSfIndEnsureTypeCb = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkSfIndIsDefEqCb    = u32 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64, u64);

struct LkSfIndTcOps {
  LkSfIndWhnfCb       whnf_fn;
  LkSfIndInferCb      infer_fn;
  LkSfIndCheckCb      check_fn;
  LkSfIndEnsureSortCb ensure_sort_fn;
  LkSfIndEnsureTypeCb ensure_type_fn;
  LkSfIndIsDefEqCb    is_def_eq_fn;
  void               *tc_ctx;
};

static_assert(sizeof(LkSfIndTcOps) == 56ULL, \"LkSfIndTcOps must be 56 bytes\");
static_assert(offsetof(LkSfIndTcOps, tc_ctx) == 48ULL, \"LkSfIndTcOps.tc_ctx off\");

/* Heap-allocated single-file callback context (`40` B, `0` stackalloc). */
struct LkSfCtx {
  LkTcState        *st;
  lean::AccelHooks *hooks;
  u64               max_rec_depth;
  u64               fuel;
  u32               last_err;
  u32               _pad;
};

static_assert(sizeof(LkSfCtx) == 40ULL, \"LkSfCtx must be 40 bytes\");
static_assert(offsetof(LkSfCtx, last_err) == 32ULL, \"LkSfCtx.last_err off\");

/* Verified Mode-V zero-SFI JIT / CoreVM runner callback (`<= 6` args, `0` stackalloc).
   Returns `1u` on hit (writing owned `Nat` objects into `*out_rc_nat`, `*out_buf_nat`) or `0u`. */
using LkSfJitExecCb = u32 (*)(LkRuntime *, u64, u64, u64, u64 *, u64 *);

/* Heap-allocated verified C0/C++0 Mode-V callback context (`104` B, ZERO `ro_env_view`!). */
struct LkSfModeVCtx {
  LkTcState      *tc_st;
  LkSfHookCfg    *hook_cfg;
  LkSfWpTrigger  *trig_buf;
  u64             res_ok_head;
  u64             prod_mk_head;
  u64             cs_within_head;
  u64             cs_head;
  LkSfJitExecCb   jit_exec_fn;
  u64             out_rc_nat;
  u64             out_buf_nat;
  u64             max_rec_depth;
  u64             fuel;
  u64             _reserved;
};

static_assert(sizeof(LkSfModeVCtx) == 104ULL, \"LkSfModeVCtx must be 104 bytes\");
static_assert(offsetof(LkSfModeVCtx, tc_st) == 0ULL, \"tc_st off\");
static_assert(offsetof(LkSfModeVCtx, hook_cfg) == 8ULL, \"hook_cfg off\");
static_assert(offsetof(LkSfModeVCtx, trig_buf) == 16ULL, \"trig_buf off\");
static_assert(offsetof(LkSfModeVCtx, res_ok_head) == 24ULL, \"res_ok_head off\");
static_assert(offsetof(LkSfModeVCtx, prod_mk_head) == 32ULL, \"prod_mk_head off\");
static_assert(offsetof(LkSfModeVCtx, cs_within_head) == 40ULL, \"cs_within_head off\");
static_assert(offsetof(LkSfModeVCtx, cs_head) == 48ULL, \"cs_head off\");
static_assert(offsetof(LkSfModeVCtx, jit_exec_fn) == 56ULL, \"jit_exec_fn off\");
static_assert(offsetof(LkSfModeVCtx, out_rc_nat) == 64ULL, \"out_rc_nat off\");
static_assert(offsetof(LkSfModeVCtx, out_buf_nat) == 72ULL, \"out_buf_nat off\");
static_assert(offsetof(LkSfModeVCtx, max_rec_depth) == 80ULL, \"max_rec_depth off\");
static_assert(offsetof(LkSfModeVCtx, fuel) == 88ULL, \"fuel off\");

struct LkSfArenaBuf {
  u64          *decls;
  u64           n_decls;
  LkSfModeVSpec mv;
};

static_assert(sizeof(LkSfArenaBuf) == 88ULL, \"LkSfArenaBuf must be 88 bytes\");
static_assert(offsetof(LkSfArenaBuf, decls) == 0ULL, \"LkSfArenaBuf.decls\");
static_assert(offsetof(LkSfArenaBuf, n_decls) == 8ULL, \"LkSfArenaBuf.n_decls\");
static_assert(offsetof(LkSfArenaBuf, mv) == 16ULL, \"LkSfArenaBuf.mv\");

extern \"C\" {
  void lk_rt_init(LkRuntime *rt);
  void lk_rt_destroy(LkRuntime *rt);
  u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
  u64 lk_nat_from_u64(LkRuntime *rt, u64 n);
  void lk_env_init(LkEnv *env, u32 trust_level);
  void lk_env_destroy(LkRuntime *rt, LkEnv *env);
  u32 lk_env_add_decl(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                      LkSfAddDeclOps *ops);
  u32 lk_env_add_inductive(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl,
                           LkSfIndTcOps *ops);
  u32 lk_ro_recognize_wp_trigger(
      u64 expr_o, u64 rsl_wp_name, u64 eval_wp_name, LkSfWpTrigger *out);
  u32 lk_sf_check_expr_std3(LkRuntime *rt, LkEnv *env, u64 proof_o);
  u32 lk_sf_verify_env_pinned(LkRuntime *rt, LkEnv *env, LkSfPinEntry *pins, u64 num_pins);
  u32 lk_env_const_proof_fastpath(
      LkRuntime *rt, BiPool *pool, LkEnv *env, u64 proof_o, u64 expected_ty);
  u32 lk_sf_corevm_exec_cb(
      LkRuntime *rt, u64 prog_nat, u64 inbuf_nat, u64 scr_len,
      u64 *out_rc_nat, u64 *out_buf_nat);
  u32 lk_sf_decode_file(
      LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  u32 lk_sf_decode_mode_v_blob(LkRuntime *rt, u8 *mv_ptr, LkSfModeVSpec *out_mv);
  void lk_sf_free_obj_array(LkRuntime *rt, u64 *arr, u64 len);
  void lk_sf_free_mode_v_spec(LkRuntime *rt, LkSfModeVSpec *mv);
  void lk_cpp0_accel_hooks_init(
      lean::AccelHooks *hooks, lean::AccelReduceCb cb, void *cb_ctx, u32 wp_mode);
  u64 lk_cpp0_mk_nat_lit_expr(LkRuntime *rt, u64 nat_obj);
  u64 lk_cpp0_mk_prod_nat_nat_expr(LkRuntime *rt, u64 prod_mk_head, u64 rc_nat, u64 out_nat);
  u64 lk_cpp0_mk_res_ok_pair_expr(
      LkRuntime *rt, u64 res_ok_head, u64 prod_mk_head, u64 rc_nat, u64 out_nat);
}

#endif
"

/-! ## 3. Mode-V-Aware `lk_tc_unfold_definition` (Lives Inside Layer 2) -/

lk_cpp0! lkSfUnfoldSrc "
#include \"lk_single_file.hpp\"

extern \"C\" u64 lk_sf_tc_unfold_app_spine(LkTypeChecker *tc, u64 e) {
  LkRuntime *rt = tc->st->rt;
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

extern \"C\" u64 lk_sf_tc_unfold_definition(LkTypeChecker *tc, u64 e) {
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
    return lk_sf_tc_unfold_app_spine(tc, e);
  }
  return lk_tc_unfold_definition_core(tc, e);
}
"

/-! ## 3b. Layer 3a: Single-File Error/TC Helpers, `LkIndTcOps` Adapters, & Add-Inductive -/

lk_cpp0! lkSfIndHelperSrc "
#include \"lk_single_file.hpp\"

extern \"C\" u32 lk_sf_tc_err_to_ad_err(u32 tc_err) {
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

extern \"C\" u32 lk_sf_ind_err_to_ad_err(u32 ind_err) {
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

extern \"C\" u32 lk_sf_resolve_ind_err(u32 irc, u32 inner_err) {
  u32 mapped = lk_sf_ind_err_to_ad_err(irc);
  if (irc != 0u) {
    if (inner_err == 15u) {
      return 15u;
    }
    if ((irc == 14u || irc == 15u) && inner_err != 0u) {
      return inner_err;
    }
  }
  return mapped;
}

extern \"C\" void lk_sf_sync_ctx_env(LkTcState *st, LkEnv *env) {
  u64 cur_ver = ((u64)env != 0ULL)
    ? (env->version ^ (((u64)env) * 0x9E3779B97F4A7C15ULL)) : 0ULL;
  if (st->env != env) {
    lk_tc_state_clear_caches(st);
    st->env = env;
    st->env_ver = cur_ver;
    return;
  }
  if (st->env_ver != cur_ver) {
    lk_tc_state_clear_caches(st);
    st->env_ver = cur_ver;
  }
}

extern \"C\" LkTypeChecker * lk_sf_alloc_tc(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  LkTcState *st = ctx->st;
  lk_sf_sync_ctx_env(st, env);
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

extern \"C\" void lk_sf_free_tc(LkTypeChecker *tc) {
  if ((u64)tc == 0ULL) {
    return;
  }
  LkRuntime *rt = tc->st->rt;
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, (u64)tc);
}

/* ---- 6 `LkIndTcOps` Single-File Adapters ---- */

extern \"C\" u64 lk_sf_ind_whnf(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkSfCtx *ctx = (LkSfCtx *)tc_ctx;
  LkTypeChecker *tc = lk_sf_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_whnf(tc, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_sf_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_ind_infer(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkSfCtx *ctx = (LkSfCtx *)tc_ctx;
  LkTypeChecker *tc = lk_sf_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_infer(tc, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_sf_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_ind_check(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e, u64 lparams) {
  LkSfCtx *ctx = (LkSfCtx *)tc_ctx;
  LkTypeChecker *tc = lk_sf_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_sf_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_ind_ensure_sort(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkSfCtx *ctx = (LkSfCtx *)tc_ctx;
  LkTypeChecker *tc = lk_sf_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_sort(tc, e, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_sf_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_ind_ensure_type(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e) {
  LkSfCtx *ctx = (LkSfCtx *)tc_ctx;
  LkTypeChecker *tc = lk_sf_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_type(tc, e);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_sf_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_ind_is_def_eq(
    void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 a, u64 b) {
  LkSfCtx *ctx = (LkSfCtx *)tc_ctx;
  LkTypeChecker *tc = lk_sf_alloc_tc(ctx, env, lctx, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)ctx != 0ULL) { ctx->last_err = 15u; }
    return LK_TC_ERR;
  }
  u32 r = lk_tc_is_def_eq(tc, a, b);
  u32 te = tc->diag.err;
  if (te != LK_ERR_OK) {
    u32 m = lk_sf_tc_err_to_ad_err(te);
    if (m == 15u || ctx->last_err == 0u) { ctx->last_err = m; }
  }
  lk_sf_free_tc(tc);
  return r;
}
"

lk_cpp0! lkSfAddIndSrc "
#include \"lk_single_file.hpp\"

extern \"C\" {
  u32 lk_sf_resolve_ind_err(u32 irc, u32 inner_err);
  u64 lk_sf_ind_whnf(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u64 lk_sf_ind_infer(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u64 lk_sf_ind_check(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e, u64 lparams);
  u64 lk_sf_ind_ensure_sort(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u64 lk_sf_ind_ensure_type(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 e);
  u32 lk_sf_ind_is_def_eq(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, u64 a, u64 b);
}

extern \"C\" u32 lk_sf_ad_add_inductive_run(
    LkSfCtx *parent, LkTcState *ind_st, LkSfCtx *ind_ctx,
    LkSfIndTcOps *ind_ops, u64 decl, u32 *out_err) {
  LkRuntime *rt = ind_st->rt;
  BiPool *pool = ind_st->pool;
  LkEnv *env = ind_st->env;
  ind_ctx->st = ind_st;
  ind_ctx->hooks = parent->hooks;
  ind_ctx->max_rec_depth = parent->max_rec_depth;
  ind_ctx->fuel = parent->fuel;
  ind_ctx->last_err = 0u;
  ind_ctx->_pad = 0u;
  ind_ops->whnf_fn = lk_sf_ind_whnf;
  ind_ops->infer_fn = lk_sf_ind_infer;
  ind_ops->check_fn = lk_sf_ind_check;
  ind_ops->ensure_sort_fn = lk_sf_ind_ensure_sort;
  ind_ops->ensure_type_fn = lk_sf_ind_ensure_type;
  ind_ops->is_def_eq_fn = lk_sf_ind_is_def_eq;
  ind_ops->tc_ctx = (void *)ind_ctx;
  u32 irc = lk_env_add_inductive(rt, pool, env, decl, ind_ops);
  u32 inner_err = ind_ctx->last_err;
  lk_tc_state_destroy(ind_st);
  c0_mheap_free(&rt->mh, (u64)ind_ops);
  c0_mheap_free(&rt->mh, (u64)ind_ctx);
  c0_mheap_free(&rt->mh, (u64)ind_st);
  u32 mapped = lk_sf_resolve_ind_err(irc, inner_err);
  if ((u64)out_err != 0ULL) { *out_err = mapped; }
  return mapped;
}

extern \"C\" u32 lk_sf_ad_add_inductive(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  if ((u64)tc_ctx == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 13u; }
    return 13u;
  }
  LkSfCtx *parent = (LkSfCtx *)tc_ctx;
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
  return lk_sf_ad_add_inductive_run(
      parent, ind_st, (LkSfCtx *)ctx_raw, (LkSfIndTcOps *)ops_raw, decl, out_err);
}
"

/-! ## 4. Layer 3b: `LkAddDeclTcOps` Adapters, Verified `lk_sf_mode_v_cb`, & Single-File Drivers -/

lk_cpp0! lkSfAdCbSrc "
#include \"lk_single_file.hpp\"

extern \"C\" {
  u32 lk_sf_tc_err_to_ad_err(u32 tc_err);
  LkTypeChecker * lk_sf_alloc_tc(LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety);
  void lk_sf_free_tc(LkTypeChecker *tc);
}

extern \"C\" u64 lk_sf_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 err = lk_sf_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) {
    err = 13u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e);
  u32 err = lk_sf_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) {
    err = 7u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_prop(tc, ty);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_sf_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_free_tc(tc);
  return ret;
}

extern \"C\" u32 lk_sf_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_sf_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_free_tc(tc);
  return ret;
}
"

lk_cpp0! lkSfModeVSrc "
#include \"lk_single_file.hpp\"

extern \"C\" {
  void lk_sf_sync_ctx_env(LkTcState *st, LkEnv *env);
}

/* Construct 3-arg application `head prog_lit inbuf_lit scr_lit` with RAII OOM cleanup. */
extern \"C\" u64 lk_sf_mk_cs_app3(LkRuntime *rt, u64 head, LkSfWpTrigger *trig) {
  lk_inc(trig->prog_nat);
  u64 e_prog = lk_cpp0_mk_nat_lit_expr(rt, trig->prog_nat);
  if (e_prog == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_p(rt, e_prog);
  lk_inc(trig->inbuf_nat);
  u64 e_in = lk_cpp0_mk_nat_lit_expr(rt, trig->inbuf_nat);
  if (e_in == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_i(rt, e_in);
  u64 scr_nat = lk_nat_from_u64(rt, trig->scr_len);
  if (scr_nat == 0ULL) {
    return 0ULL;
  }
  u64 e_scr = lk_cpp0_mk_nat_lit_expr(rt, scr_nat);
  if (e_scr == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_s(rt, e_scr);
  lk_inc(head);
  u64 a1 = lk_expr_mk_app(rt, head, own_p.steal());
  if (a1 == 0ULL) {
    return 0ULL;
  }
  u64 a2 = lk_expr_mk_app(rt, a1, own_i.steal());
  if (a2 == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_app(rt, a2, own_s.steal());
}

/* Construct expected proof type `CallSafeWithin prog inBuf scrLen fuel` (kind == 2) or
   `CallSafe prog inBuf scrLen` (kind == 3) with RAII zero-leak OOM cleanup. */
extern \"C\" u64 lk_sf_mk_expected_cs_type(
    LkRuntime *rt, LkSfModeVCtx *mctx, LkSfWpTrigger *trig) {
  u32 kind = trig->kind;
  u64 head = (kind == LK_SF_TRIG_RUN_SAFE_LQB0_WP) ? mctx->cs_within_head : mctx->cs_head;
  if (head == 0ULL) {
    return 0ULL;
  }
  u64 a3 = lk_sf_mk_cs_app3(rt, head, trig);
  if (a3 == 0ULL) {
    return 0ULL;
  }
  if (kind == LK_SF_TRIG_EVAL_WP_LQB0) {
    return a3;
  }
  lean::scoped_obj_ref own_a3(rt, a3);
  u64 fuel_nat = lk_nat_from_u64(rt, trig->fuel);
  if (fuel_nat == 0ULL) {
    return 0ULL;
  }
  u64 e_fuel = lk_cpp0_mk_nat_lit_expr(rt, fuel_nat);
  if (e_fuel == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_app(rt, own_a3.steal(), e_fuel);
}

/* Typecheck & def-eq check `trig->proof_expr : CallSafe[Within] ...` directly on `wctx->env`
   with empty `lctx` and `hooks = NULL` (non-reentrant). Returns `1u` on match, `0u` otherwise. */
extern \"C\" u32 lk_sf_mode_v_check_proof(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx) {
  LkEnv *env = wctx->env;
  LkSfWpTrigger *trig = mctx->trig_buf;
  u64 exp_ty = lk_sf_mk_expected_cs_type(rt, mctx, trig);
  if (exp_ty == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  lean::scoped_obj_ref own_exp(rt, exp_ty);
  /* [STD3-CLEAN-CACHE] ~200 ns top-level const-proof fast path (skips inner LkTypeChecker). */
  if (lk_env_const_proof_fastpath(
        rt, (BiPool *)0ULL, env, trig->proof_expr, own_exp.raw()) != 0u) {
    return 1u;
  }
  LkTcState *tc_st = mctx->tc_st;
  lk_sf_sync_ctx_env(tc_st, env);
  u64 tc_raw = c0_mheap_malloc(&rt->mh, 120ULL);
  if (tc_raw == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  LkTypeChecker *tc = (LkTypeChecker *)tc_raw;
  lk_tc_init(tc, tc_st, LK_SAFETY_SAFE, mctx->max_rec_depth, mctx->fuel,
             (lean::AccelHooks *)0ULL);
  u64 inf_ty = lk_tc_check(tc, trig->proof_expr, lk_list_nil());
  u32 chk_err = tc->diag.err;
  if (inf_ty == 0ULL || chk_err != LK_ERR_OK) {
    if (inf_ty != 0ULL) { lk_dec(rt, inf_ty); }
    lk_tc_destroy(tc);
    c0_mheap_free(&rt->mh, tc_raw);
    if (chk_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  u32 deq = lk_tc_is_def_eq(tc, inf_ty, own_exp.raw());
  u32 deq_err = tc->diag.err;
  lk_dec(rt, inf_ty);
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, tc_raw);
  if (deq != LK_TC_TRUE || deq_err != LK_ERR_OK) {
    if (deq_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  return 1u;
}

/* Post-proof-check Mode-V JIT runner: invokes verified `mctx->jit_exec_fn` and constructs
   `Res.ok (Prod.mk rc out)` (`kind == 2`) or `Prod.mk rc out` (`kind == 3`). */
extern \"C\" u64 lk_sf_mode_v_run_jit(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx, u32 kind) {
  LkSfWpTrigger *trig = mctx->trig_buf;
  mctx->out_rc_nat = 0ULL;
  mctx->out_buf_nat = 0ULL;
  u32 ok = mctx->jit_exec_fn(
      rt, trig->prog_nat, trig->inbuf_nat, trig->scr_len,
      &mctx->out_rc_nat, &mctx->out_buf_nat);
  u64 rc_nat = mctx->out_rc_nat;
  u64 buf_nat = mctx->out_buf_nat;
  mctx->out_rc_nat = 0ULL;
  mctx->out_buf_nat = 0ULL;
  if (ok == 0u || rc_nat == 0ULL || buf_nat == 0ULL) {
    if (rc_nat != 0ULL) { lk_dec(rt, rc_nat); }
    if (buf_nat != 0ULL) { lk_dec(rt, buf_nat); }
    return 0ULL;
  }
  u64 out_e = 0ULL;
  if (kind == LK_SF_TRIG_RUN_SAFE_LQB0_WP) {
    out_e = lk_cpp0_mk_res_ok_pair_expr(
        rt, mctx->res_ok_head, mctx->prod_mk_head, rc_nat, buf_nat);
  } else {
    out_e = lk_cpp0_mk_prod_nat_nat_expr(rt, mctx->prod_mk_head, rc_nat, buf_nat);
  }
  if (out_e == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  return out_e;
}

/* Post-gate Mode-V execution phase: checks proof type via `lk_sf_mode_v_check_proof`, then runs
   verified `mctx->jit_exec_fn` & builds result expression via `lk_sf_mode_v_run_jit`. */
extern \"C\" u64 lk_sf_mode_v_exec(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx, u32 kind) {
  if (lk_sf_mode_v_check_proof(rt, wctx, mctx) == 0u) {
    return 0ULL;
  }
  return lk_sf_mode_v_run_jit(rt, wctx, mctx, kind);
}

/* Direct local-`LkEnv` proof-term `<= std3` + `EnvPinned` gate stage before `lk_sf_mode_v_exec`. */
extern \"C\" u64 lk_sf_mode_v_cb_gates(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx, u32 kind) {
  LkEnv *env = wctx->env;
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfWpTrigger *trig = mctx->trig_buf;
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) {
    return 0ULL;
  }
  if (lk_sf_verify_env_pinned(rt, env, cfg->pins, cfg->num_pins) == 0u) {
    return 0ULL;
  }
  return lk_sf_mode_v_exec(rt, wctx, mctx, kind);
}

/* Verified C0/C++0 Mode-V callback (`0` C++17 leanchecker shim, `0` stackalloc, ZERO split-view!):
   1. Single-file guard (`wctx->env != 0 && wctx->env->upstream_env == 0ULL`)
   2. Ground trigger decode (`lk_ro_recognize_wp_trigger`) + P1-1 null-head guards
   3. Delegates to `lk_sf_mode_v_cb_gates` (`lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned`
      + `lk_sf_mode_v_exec`, inspecting `wctx->env : LkEnv *` directly!). */
extern \"C\" u64 lk_sf_mode_v_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) {
    return 0ULL;
  }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) {
    return 0ULL;
  }
  LkSfModeVCtx *mctx = (LkSfModeVCtx *)cb_ctx;
  if ((u64)mctx->tc_st == 0ULL || (u64)mctx->hook_cfg == 0ULL ||
      (u64)mctx->trig_buf == 0ULL || mctx->jit_exec_fn == nullptr ||
      mctx->prod_mk_head == 0ULL) {
    return 0ULL;
  }
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfWpTrigger *trig = mctx->trig_buf;
  u32 trig_rc = lk_ro_recognize_wp_trigger(e, cfg->rsl_wp_name, cfg->eval_wp_name, trig);
  if (trig_rc != 0u) {
    return 0ULL;
  }
  u32 kind = trig->kind;
  if (kind != LK_SF_TRIG_RUN_SAFE_LQB0_WP && kind != LK_SF_TRIG_EVAL_WP_LQB0) {
    return 0ULL;
  }
  if (kind == LK_SF_TRIG_RUN_SAFE_LQB0_WP && mctx->res_ok_head == 0ULL) {
    return 0ULL;
  }
  return lk_sf_mode_v_cb_gates(rt, wctx, mctx, kind);
}
"

lk_cpp0! lkSfEntrySrc "
#include \"lk_single_file.hpp\"

extern \"C\" {
  u64 lk_sf_ad_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_sf_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_sf_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_sf_ad_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_sf_ad_add_inductive(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u64 lk_sf_mode_v_cb(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
}

/* Single-declaration checker with optional Mode-V `hooks` (`upstream_env == NULL` enforced). */
extern \"C\" u32 lk_sf_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u32 check_flag,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)st == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) {
    return 13u;
  }
  LkEnv *env = st->env;
  if (env->upstream_env != 0ULL) {
    return 13u;
  }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL);
  if (ctx_raw == 0ULL) {
    return 15u;
  }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ctx_raw);
    return 15u;
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st;
  ctx->hooks = hooks;
  ctx->max_rec_depth = 0ULL;
  ctx->fuel = 0ULL;
  ctx->last_err = 0u;
  ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_ad_check;
  ops->ensure_sort_fn = lk_sf_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_ad_is_prop;
  ops->is_def_eq_fn = lk_sf_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_ad_add_inductive;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u;
  ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, check_flag, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_check_decl(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u32 check_flag) {
  return lk_sf_check_decl_hooks(rt, pool, st, decl, check_flag, (lean::AccelHooks *)0ULL);
}

/* Single-file declaration-sequence checker (`check = 1u` unconditionally, fails closed on
   non-null `env->upstream_env` or first declaration error, zero leaked `LkTcState`). */
extern \"C\" u32 lk_sf_check_decls_hooks(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL) {
    return 13u;
  }
  if (env->upstream_env != 0ULL) {
    return 13u;
  }
  if (n_decls != 0ULL && (u64)decls == 0ULL) {
    return 13u;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) {
    return 15u;
  }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, pool, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw);
    return 15u;
  }
  u64 i = 0ULL;
  u32 rc = 0u;
  while (i < n_decls) {
    rc = lk_sf_check_decl_hooks(rt, pool, st, decls[i], 1u, hooks);
    if (rc != 0u) {
      break;
    }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  c0_mheap_free(&rt->mh, st_raw);
  return rc;
}

extern \"C\" u32 lk_sf_check_decls(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls) {
  return lk_sf_check_decls_hooks(rt, pool, env, decls, n_decls, (lean::AccelHooks *)0ULL);
}

/* Self-contained single-file checker starting from a fresh empty `LkEnv` (`upstream_env = 0ULL`),
   checking all `n_decls` declarations in order (`check = 1u`), and cleanly destroying `LkEnv`
   so `rt->live_objs` returns to its entry value on every exit path! */
extern \"C\" u32 lk_sf_check_file_from_empty(
    LkRuntime *rt, BiPool *pool, u64 *decls, u64 n_decls, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) {
    return 13u;
  }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 64ULL);
  if (env_raw == 0ULL) {
    return 15u;
  }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_check_decls_hooks(rt, pool, env, decls, n_decls, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

/* ---- All-`i64` Native ABI Entrypoints (`NativeAbi` / `QbeCallSpec` / `byteSem`) ---- */

extern \"C\" u64 lk_sf_check_decls_native(
    u64 rt, u64 pool, u64 env, u64 decls, u64 n_decls, u64 hooks) {
  u32 rc = lk_sf_check_decls_hooks(
      (LkRuntime *)rt, (BiPool *)pool, (LkEnv *)env, (u64 *)decls, n_decls,
      (lean::AccelHooks *)hooks);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_check_file_native(
    u64 rt, u64 pool, u64 decls, u64 n_decls, u64 hooks) {
  u32 rc = lk_sf_check_file_from_empty(
      (LkRuntime *)rt, (BiPool *)pool, (u64 *)decls, n_decls, (lean::AccelHooks *)hooks);
  return (u64)rc;
}

/* In-arena Mode-V driver: allocates & initializes `AccelHooks` (`lk_sf_mode_v_cb` +
   `lk_sf_corevm_exec_cb`) strictly inside `rt->mh`, runs `lk_sf_check_file_from_empty`,
   and writes exact `hooks->hits` to offset `0` of `*out_hits_ptr`. */
extern \"C\" u32 lk_sf_check_file_mode_v(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) {
    return 13u;
  }
  /* Single 448-byte Mode-V arena control block (`0` stackalloc):
     +0:   LkTcState     (216 B)
     +216: LkSfHookCfg   (32 B)
     +248: LkSfWpTrigger (48 B)
     +296: LkSfModeVCtx  (104 B)
     +400: AccelHooks    (48 B) */
  u64 blk = c0_mheap_malloc(&rt->mh, 448ULL);
  if (blk == 0ULL) {
    return 15u;
  }
  LkTcState *tc_st = (LkTcState *)blk;
  if (lk_tc_state_init(tc_st, rt, (BiPool *)0ULL, (LkEnv *)0ULL) == 0u) {
    c0_mheap_free(&rt->mh, blk);
    return 15u;
  }
  LkSfHookCfg *cfg = (LkSfHookCfg *)(blk + 216ULL);
  cfg->rsl_wp_name = mv->rsl_wp_name;
  cfg->eval_wp_name = mv->eval_wp_name;
  cfg->pins = mv->pins;
  cfg->num_pins = mv->num_pins;
  LkSfWpTrigger *trig = (LkSfWpTrigger *)(blk + 248ULL);
  trig->kind = 0u;
  trig->_pad = 0u;
  trig->prog_nat = 0ULL;
  trig->inbuf_nat = 0ULL;
  trig->scr_len = 0ULL;
  trig->fuel = 0ULL;
  trig->proof_expr = 0ULL;
  LkSfModeVCtx *mctx = (LkSfModeVCtx *)(blk + 296ULL);
  mctx->tc_st = tc_st;
  mctx->hook_cfg = cfg;
  mctx->trig_buf = trig;
  mctx->res_ok_head = mv->res_ok_head;
  mctx->prod_mk_head = mv->prod_mk_head;
  mctx->cs_within_head = mv->cs_within_head;
  mctx->cs_head = mv->cs_head;
  mctx->jit_exec_fn = lk_sf_corevm_exec_cb;
  mctx->out_rc_nat = 0ULL;
  mctx->out_buf_nat = 0ULL;
  mctx->max_rec_depth = 0ULL;
  mctx->fuel = 0ULL;
  mctx->_reserved = 0ULL;
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  lk_cpp0_accel_hooks_init(hooks, lk_sf_mode_v_cb, (void *)mctx, 1u);
  u32 rc = lk_sf_check_file_from_empty(rt, (BiPool *)0ULL, decls, n_decls, hooks);
  if ((u64)out_hits_ptr != 0ULL) {
    *out_hits_ptr = hooks->hits;
  }
  lk_tc_state_destroy(tc_st);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

/* Decode untrusted flat `LKSF` declaration stream `file_ptr[0..file_len)` inside `rt->mh`,
   decode optional caller-owned trusted `LKMV` Mode-V config/pins strictly from `trusted_mv_ptr`
   (NEVER from `file_ptr`!), run plain or Mode-V checking, and cleanly release all objects. */
extern \"C\" u64 lk_sf_run_arena_decoded(
    LkRuntime *rt, u8 *file_ptr, u64 file_len, u8 *trusted_mv_ptr, u64 *out_hits_ptr) {
  u64 ab_raw = c0_mheap_malloc(&rt->mh, 88ULL);
  if (ab_raw == 0ULL) {
    return 15ULL;
  }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)ab_raw;
  ab->decls = (u64 *)0ULL;
  ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL;
  ab->mv.eval_wp_name = 0ULL;
  ab->mv.res_ok_head = 0ULL;
  ab->mv.prod_mk_head = 0ULL;
  ab->mv.cs_within_head = 0ULL;
  ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL;
  ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u;
  ab->mv._pad = 0u;
  u32 drc = lk_sf_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) {
    c0_mheap_free(&rt->mh, ab_raw);
    return (u64)drc;
  }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    rc = lk_sf_check_file_mode_v(rt, ab->decls, ab->n_decls, &ab->mv, out_hits_ptr);
  } else {
    rc = lk_sf_check_file_from_empty(
        rt, (BiPool *)0ULL, ab->decls, ab->n_decls, (lean::AccelHooks *)0ULL);
  }
  lk_sf_free_mode_v_spec(rt, &ab->mv);
  lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

/* All-`i64` position-independent single-file native arena entrypoint (`NativeAbi`, `6` args):
   - `file_ptr[0..file_len)` (`ins[0]`): untrusted flat `LKSF` declaration stream (`0` host ptrs!)
   - `trusted_mv_ptr` (`0ULL` for plain mode, or `ins[1]` caller-owned read-only `LKMV` buffer
     prefixed by 8-byte LE `total_len` + trusted Mode-V heads/pins; NEVER read from `file_ptr`!)
   - `out_hits_ptr != 0` receives exact `u64 hits` at offset `0` (`outs := #[(1, 8)]`)! */
extern \"C\" u64 lk_sf_check_arena_native(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 trusted_mv_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) {
    *(u64 *)out_hits_ptr = 0ULL;
  }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) {
    return 15ULL;
  }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 rc = lk_sf_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) {
    return 13ULL;
  }
  return rc;
}
"

/-! ## 5. Portable SWAR `popcnt64` & Strictly Acyclic 5-Stage Single-File DAG (0 `UpstreamEnv`) -/

/-- Pure 64-bit SWAR popcount body (`0` hardware `POPCNT`, `0` memory accesses, `0` exits)
used by AArch64 (`popcnt := false`) in place of `OpCode.popcnt 64`. -/
@[expose] def lk_sf_popcnt64_swarBody : Func [i64] [i64] := fun _ _ (x, ()) =>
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
@[expose] def lk_sf_popcnt64_swar : Fn :=
  ⟨"lk_sf_popcnt64_swar", [i64], [i64], lk_sf_popcnt64_swarBody⟩

theorem lk_sf_popcnt64_swar_wf : lk_sf_popcnt64_swar.Wf :=
  Func.wf_of_reify rfl

@[expose] def sfReplacePopcnt64Code {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig ts : List Ty} → (code : OpCode sig ts) → Tup (Arg V) sig →
    (Tup V ts → Expr V L rs) → Expr V L rs
  | _, _, .popcnt n, args, k =>
    if h : n = 64 then
      .call "lk_sf_popcnt64_swar" (as := [.bits 64]) (bs := [.bits 64])
        (h ▸ args) (fun r => k (h.symm ▸ r)) .auto
    else .let_ ⟨.popcnt n, args⟩ k
  | _, _, code, args, k => .let_ ⟨code, args⟩ k

mutual
@[expose] def sfReplacePopcnt64Expr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ ⟨code, args⟩ k =>
    sfReplacePopcnt64Code code args (fun r => sfReplacePopcnt64Expr (k r))
  | .roAddr s k => .roAddr s (fun v => sfReplacePopcnt64Expr (k v))
  | .fnAddr s k => .fnAddr s (fun v => sfReplacePopcnt64Expr (k v))
  | .load t a k => .load t a (fun v => sfReplacePopcnt64Expr (k v))
  | .store v a k => .store v a (sfReplacePopcnt64Expr k)
  | .call f args k hinl => .call f args (fun r => sfReplacePopcnt64Expr (k r)) hinl
  | .callTable tbl idx args k =>
    .callTable tbl idx args (fun r => sfReplacePopcnt64Expr (k r))
  | .callInd fn args k => .callInd fn args (fun r => sfReplacePopcnt64Expr (k r))
  | .stackalloc sz al body k =>
    .stackalloc sz al (fun p l => sfReplacePopcnt64Expr (body p l))
      (fun r => sfReplacePopcnt64Expr (k r))
  | .jnz c t e => .jnz c (sfReplacePopcnt64Expr t) (sfReplacePopcnt64Expr e)
  | .jump l args => .jump l args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bs k =>
    .group (fun ls => sfReplacePopcnt64Blocks (bs ls))
      (fun ls => sfReplacePopcnt64Expr (k ls))

@[expose] def sfReplacePopcnt64Blocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => sfReplacePopcnt64Expr (b xs)) (sfReplacePopcnt64Blocks bs)
end

@[expose] def sfReplacePopcnt64Fn (f : Fn) : Fn :=
  { f with body := fun V L xs => sfReplacePopcnt64Expr (f.body V L xs) }

private theorem sfReplacePopcnt64Code_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {rs sig ts : List Ty} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    (code : OpCode sig ts) {args₁ : Tup (Arg V₁) sig} {args₂ : Tup (Arg V₂) sig}
    {k₁ : Tup V₁ ts → Expr V₁ L₁ rs} {k₂ : Tup V₂ ts → Expr V₂ L₂ rs}
    (hargs : TRel (ArgRel G) args₁ args₂)
    (hk : ∀ xs₁ xs₂, Wf (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    Wf G D (sfReplacePopcnt64Code code args₁ k₁) (sfReplacePopcnt64Code code args₂ k₂) := by
  cases code with
  | popcnt n =>
    dsimp only [sfReplacePopcnt64Code]
    by_cases hn : n = 64
    · subst hn; simp only [↓reduceDIte]; exact Wf.call "lk_sf_popcnt64_swar" hargs hk
    · simp only [hn, ↓reduceDIte]; exact Wf.let_ (OpRel.mk _ hargs) hk
  | _ => exact Wf.let_ (OpRel.mk _ hargs) hk

mutual
theorem sfReplacePopcnt64Expr_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (h : Wf G D e₁ e₂) : Wf G D (sfReplacePopcnt64Expr e₁) (sfReplacePopcnt64Expr e₂) := by
  cases h with
  | let_ hop hk =>
    cases hop with
    | mk code hargs =>
      exact sfReplacePopcnt64Code_wf code hargs fun xs₁ xs₂ =>
        sfReplacePopcnt64Expr_wf (hk xs₁ xs₂)
  | roAddr s hk => exact Wf.roAddr s fun v₁ v₂ => sfReplacePopcnt64Expr_wf (hk v₁ v₂)
  | fnAddr s hk => exact Wf.fnAddr s fun v₁ v₂ => sfReplacePopcnt64Expr_wf (hk v₁ v₂)
  | load t ha hk => exact Wf.load t ha fun v₁ v₂ => sfReplacePopcnt64Expr_wf (hk v₁ v₂)
  | store hv ha hk => exact Wf.store hv ha (sfReplacePopcnt64Expr_wf hk)
  | call f ha hk => exact Wf.call f ha fun xs₁ xs₂ => sfReplacePopcnt64Expr_wf (hk xs₁ xs₂)
  | callTable tbl hi ha hk =>
    exact Wf.callTable tbl hi ha fun xs₁ xs₂ => sfReplacePopcnt64Expr_wf (hk xs₁ xs₂)
  | callInd hf ha hk => exact Wf.callInd hf ha fun xs₁ xs₂ => sfReplacePopcnt64Expr_wf (hk xs₁ xs₂)
  | stackalloc sz al hbody hk =>
    exact Wf.stackalloc sz al (fun p₁ p₂ l₁ l₂ => sfReplacePopcnt64Expr_wf (hbody p₁ p₂ l₁ l₂))
      (fun xs₁ xs₂ => sfReplacePopcnt64Expr_wf (hk xs₁ xs₂))
  | jnz hc ht he => exact Wf.jnz hc (sfReplacePopcnt64Expr_wf ht) (sfReplacePopcnt64Expr_wf he)
  | jump hl ha => exact Wf.jump hl ha
  | ret hv => exact Wf.ret hv
  | exit f ha => exact Wf.exit f ha
  | hlt => exact Wf.hlt
  | group hbs hk =>
    exact Wf.group (fun ls₁ ls₂ => sfReplacePopcnt64Blocks_wf (hbs ls₁ ls₂))
      (fun ls₁ ls₂ => sfReplacePopcnt64Expr_wf (hk ls₁ ls₂))

theorem sfReplacePopcnt64Blocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {bs₁ : Blocks V₁ L₁ rs sig} {bs₂ : Blocks V₂ L₂ rs sig}
    (h : WfB G D bs₁ bs₂) :
    WfB G D (sfReplacePopcnt64Blocks bs₁) (sfReplacePopcnt64Blocks bs₂) := by
  cases h with
  | nil => exact WfB.nil
  | cons hb hbs =>
    exact WfB.cons (fun xs₁ xs₂ => sfReplacePopcnt64Expr_wf (hb xs₁ xs₂))
      (sfReplacePopcnt64Blocks_wf hbs)
end

theorem sfReplacePopcnt64Fn_wf {f : Fn} (hwf : f.Wf) : (sfReplacePopcnt64Fn f).Wf :=
  fun V₁ V₂ L₁ L₂ xs₁ xs₂ => sfReplacePopcnt64Expr_wf (hwf V₁ V₂ L₁ L₂ xs₁ xs₂)

/-- Pure `noStackAlloc` `Buffer` runtime primitives (`lk_buf8_*`). -/
@[expose] def lkSfBufferCore_fns : List Fn :=
  [lk_buf8_init, lk_buf8_push, lk_buf8_pop, lk_buf8_get, lk_buf8_destroy]

meta def mkSfTyExpr : Ty → Lean.Expr
  | .bool => Lean.mkConst ``LeanQbe.T.Ty.bool
  | .bits n => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) (Lean.mkNatLit n)
  | .float .h => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.h)
  | .float .s => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.s)
  | .float .d => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.d)
  | .float .q => Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.q)
  | .pair a b => Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.pair) (mkSfTyExpr a) (mkSfTyExpr b)

meta def mkSfExternListExpr (exts : List Extern) : Lean.Expr :=
  let mkList (ty : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
    es.foldr (fun e acc => Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) ty e acc)
      (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) ty)
  let tyTy := Lean.mkConst ``LeanQbe.T.Ty
  let extTy := Lean.mkConst ``LeanQbe.T.Extern
  let mkExt (e : Extern) : Lean.Expr :=
    Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.Extern.mk)
      (Lean.toExpr e.name)
      (mkList tyTy (e.as.map mkSfTyExpr))
      (mkList tyTy (e.rs.map mkSfTyExpr))
  mkList extTy (exts.map mkExt)

/-- Backward call-graph reachability filter on an acyclic topological `List Fn`. -/
@[expose] def filterSfReachableFns (seeds : List String) (fns : List Fn) : List Fn :=
  let reach := fns.reverse.foldl (fun acc f =>
    if acc.contains f.name then
      f.callees.foldl (fun s c => if s.contains c.1 then s else c.1 :: s) acc
    else acc) seeds
  fns.filter fun f => reach.contains f.name

/-- Local-only replacement of `Env/Environment.lean`'s core functions: drops `attach_upstream` &
`detach_upstream`, replaces the 4 upstream-calling functions with `lk_sf_env_*_local` (`0`
`lk_up_*` calls!), and exposes `lk_sf_env_find_local` & `lk_sf_env_contains_local`. -/
@[expose] def lkSfEnvLocalCore_fns : List Fn :=
  [lk_sf_env_find_local, lk_sf_env_contains_local] ++
  (lkEnv_fns.filter fun f =>
    f.name != "lk_env_attach_upstream" && f.name != "lk_env_detach_upstream").map fun f =>
    if f.name == "lk_env_is_quot_init" then { lk_sf_env_is_quot_init with name := f.name }
    else if f.name == "lk_env_trust_level" then { lk_sf_env_trust_level with name := f.name }
    else if f.name == "lk_env_find_raw" then { lk_sf_env_find_local with name := f.name }
    else if f.name == "lk_env_insert_core" then
      { lk_sf_env_insert_core_local with name := f.name }
    else f

/-- Local-only replacement of `Env/Environment.lean`'s `lkEnvRt_fns`: replaces `lk_env_find_rt`
and `lk_env_contains_rt` with `lk_sf_env_{find,contains}_rt_local` (`0` `lk_up_*` calls!). -/
@[expose] def lkSfEnvLocalRt_fns : List Fn :=
  lkEnvRt_fns.map fun f =>
    if f.name == "lk_env_find_rt" then { lk_sf_env_find_rt_local with name := f.name }
    else if f.name == "lk_env_contains_rt" then { lk_sf_env_contains_rt_local with name := f.name }
    else f

/-- Layer 1 base pool for single-file verification (x86-64 hardware `POPCNT`):
100% acyclic, `0` externs, `0` `callInd`, **ZERO `UpstreamEnv` (`lk_up_*`) functions**,
including `lkWpHookMod` (`71` strictly read-only `CoreVM` + `ProofGate` + `DispatchWp` fns). -/
@[expose] def lkSfRtCoreEnv_fns : List Fn :=
  lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
  lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++ lkRbMap_fns ++ lkSfBufferCore_fns ++
  lkExprMap_fns ++ lkLocalCtx_fns ++ lkQuot_fns ++ lkWpHookMod.fns ++ lkSfDecodeLayer1_fns

/-- Portable SWAR-`popcnt` Layer 1 base pool (`0` `OpCode.popcnt`, ready for AArch64). -/
@[expose] def lkSfRtCoreEnvSwar_fns : List Fn :=
  lk_sf_popcnt64_swar ::
  lkSfRtCoreEnv_fns.map fun f =>
    if f.name == "c0_slab_alloc" || f.name == "c0_slab_free" then sfReplacePopcnt64Fn f
    else f

/-- **Layer 1b (`lkSfAccHookMod`, `13` fns):** `lk_tc_set_err` + `TypeChecker/AccelHook` + live
`lk_tc_accel_dispatch`, calling ONLY Layer 1 + Mode-V callback via `callInd`. -/
@[expose] def lkSfAccHook_fns : List Fn :=
  lk_tc_set_err :: (lkTcAccel_fns ++ lkTcAccelLive_fns)

/-- Exact Layer 1 external callees of Layer 1b (materialized literal list). -/
@[expose] def lkSfAccHookExterns : List Extern :=
  by_elab return mkSfExternListExpr (collectUsedExterns lkSfAccHook_fns lkSfRtCoreEnv_fns)

/-- Layer 1b acyclic `DirectCertGen` module. -/
@[expose] def lkSfAccHookMod : LeanQbe.T.Module :=
  { fns := lkSfAccHook_fns, externs := lkSfAccHookExterns, exits := [] }

/-- **Layer 2 (`lkSfTcEngineSccMod`, `135` fns):** full cyclic Lean `4.38.0` `TypeChecker` with
Mode-V-aware `lk_tc_unfold_definition` (`0` `callInd`, `0` `fnAddr`). -/
@[expose] def lkSfTcEngine_fns : List Fn :=
  lk_sf_tc_unfold_app_spine ::
  ((lkTcEngineOwn_fns.filter (fun f => f.name != "lk_tc_set_err")).map fun f =>
    if f.name == "lk_tc_unfold_definition" then
      { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" }
    else f)

/-- Exact external callees of Layer 2 resolved strictly from Layer 1 + Layer 1b. -/
@[expose] def lkSfTcEngineExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfTcEngine_fns (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns))

/-- Layer 2 Tarjan-SCC module. -/
@[expose] def lkSfTcEngineSccMod : LeanQbe.T.Module :=
  { fns := lkSfTcEngine_fns, externs := lkSfTcEngineExterns, exits := [] }

/-- **Layer 3a (`lkSfIndLayerMod`):** single-file error/TC helpers + 6 `lk_sf_ind_*` callbacks +
`Env/{Inductive,InductiveNested}` + `lk_sf_ad_add_inductive`. -/
@[expose] def lkSfIndLayer_fns : List Fn :=
  lkSfIndHelperSrc_fns ++ lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns

/-- Exact external callees of Layer 3a resolved strictly from Layer 1 + 1b + 2. -/
@[expose] def lkSfIndLayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfIndLayer_fns
        (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns))

/-- Layer 3a acyclic `DirectCertGen` module. -/
@[expose] def lkSfIndLayerMod : LeanQbe.T.Module :=
  { fns := lkSfIndLayer_fns, externs := lkSfIndLayerExterns, exits := [] }

/-- **Layer 3b (`lkSfAdLayerMod`):** 4 `lk_sf_ad_*` callbacks + `Env/AddDecl` +
verified C0/C++0 `lk_sf_mode_v_cb` + all top-level `lk_sf_check_*` single-file entrypoints. -/
@[expose] def lkSfAdLayer_fns : List Fn :=
  lkSfAdCbSrc_fns ++ lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns

/-- Exact external callees of Layer 3b resolved strictly from Layer 1 + 1b + 2 + 3a. -/
@[expose] def lkSfAdLayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfAdLayer_fns
        (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ lkSfIndLayer_fns))

/-- Layer 3b acyclic `DirectCertGen` module. -/
@[expose] def lkSfAdLayerMod : LeanQbe.T.Module :=
  { fns := lkSfAdLayer_fns, externs := lkSfAdLayerExterns, exits := [] }

/-- Public Layer 1 local-only seeds preserved in `lkSfRtLiveMod` alongside cross-layer callees. -/
@[expose] def lkSfExtraL1Seeds : List String :=
  [ "lk_sf_env_find_local", "lk_sf_env_contains_local"
  , "lk_env_init", "lk_env_destroy", "lk_env_len"
  , "lk_rt_init", "lk_rt_destroy", "lk_rt_add_region"
  , "lk_sf_check_canon_std3_axiom", "lk_sf_check_expr_std3", "lk_sf_verify_env_pinned"
  , "lk_sf_decode_file", "lk_sf_decode_mode_v_blob", "lk_sf_corevm_exec_cb"
  , "lqb0_exec"
  ]

/-- All seeds entering Layer 1 from Layers 1b, 2, 3a, 3b, and single-file public exports. -/
@[expose] def lkSfRtLiveSeeds : List String :=
  lkSfAccHookExterns.map Extern.name ++
  lkSfTcEngineExterns.map Extern.name ++
  lkSfIndLayerExterns.map Extern.name ++
  lkSfAdLayerExterns.map Extern.name ++
  lkSfExtraL1Seeds

/-- Materialized literal list of live reachable Layer 1 symbol names (`0` `lk_up_*`!). -/
@[expose] def lkSfRtLiveNames : List String :=
  by_elab
    return Lean.toExpr ((filterSfReachableFns lkSfRtLiveSeeds lkSfRtCoreEnv_fns).map Fn.name)

/-- Exact live reachable Layer 1 closure (x86-64, `0` externs, `0` `callInd`, `0` `UpstreamEnv`). -/
@[expose] def lkSfRtLive_fns : List Fn :=
  lkSfRtCoreEnv_fns.filter fun f => lkSfRtLiveNames.contains f.name

/-- Exact live reachable Layer 1 closure for AArch64 (SWAR `popcnt64`, `0` `UpstreamEnv`). -/
@[expose] def lkSfRtLiveSwar_fns : List Fn :=
  lk_sf_popcnt64_swar ::
  lkSfRtLive_fns.map fun f =>
    if f.name == "c0_slab_alloc" || f.name == "c0_slab_free" then sfReplacePopcnt64Fn f
    else f

/-- Layer 1 live closed acyclic single-file module (x86-64). -/
@[expose] def lkSfRtLiveMod : LeanQbe.T.Module :=
  { fns := lkSfRtLive_fns, externs := [], exits := [] }

/-- Layer 1 live closed acyclic single-file module (AArch64 SWAR). -/
@[expose] def lkSfRtLiveSwarMod : LeanQbe.T.Module :=
  { fns := lkSfRtLiveSwar_fns, externs := [], exits := [] }

/-- Complete self-contained single-file Lean 4.38.0 kernel module (x86-64, `0` externs, `0`
`UpstreamEnv`, `0` `.exit`, `0` `stackalloc`). -/
@[expose] def lkSfFullMod : LeanQbe.T.Module :=
  { fns := lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfIndLayer_fns ++ lkSfAdLayer_fns
    externs := []
    exits := [] }

/-- Complete self-contained single-file Lean 4.38.0 kernel module (AArch64 SWAR). -/
@[expose] def lkSfFullSwarMod : LeanQbe.T.Module :=
  { fns := lkSfRtLiveSwar_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfIndLayer_fns ++ lkSfAdLayer_fns
    externs := []
    exits := [] }

/-- All newly authored single-file glue functions (`7` local-env + `12` ind-helper + `2` add-ind +
`4` ad-cb + `7` mode-V + `10` single-file entrypoints = `42` fns). -/
@[expose] def lkSfOwnGlue_fns : List Fn :=
  lkSfEnvLocalSrc_fns ++ lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns ++
  lkSfAdCbSrc_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns

/-- Public single-file entrypoints exported by `lkSfFullMod`. -/
@[expose] def lkSfPublicSyms : List String :=
  [ "lk_sf_env_find_local", "lk_sf_env_contains_local"
  , "lk_sf_check_canon_std3_axiom", "lk_sf_check_expr_std3", "lk_sf_verify_env_pinned"
  , "lk_sf_decode_file", "lk_sf_decode_mode_v_blob", "lk_sf_corevm_exec_cb"
  , "lk_sf_check_decl_hooks", "lk_sf_check_decl"
  , "lk_sf_check_decls_hooks", "lk_sf_check_decls"
  , "lk_sf_check_file_from_empty", "lk_sf_check_file_mode_v", "lk_sf_run_arena_decoded"
  , "lk_sf_check_decls_native", "lk_sf_check_file_native", "lk_sf_check_arena_native"
  , "lk_sf_mode_v_cb", "lk_tc_accel_dispatch"
  ]

end

/-! ## 6. Compile-Time Structural, Zero-UpstreamEnv, & Acyclic DAG Guards -/

#guard lkSfEnvLocalSrc_fns.length == 7
#guard lkSfIndHelperSrc_fns.length == 12
#guard lkSfAddIndSrc_fns.length == 2
#guard lkSfAdCbSrc_fns.length == 4
#guard lkSfModeVSrc_fns.length == 7
#guard lkSfEntrySrc_fns.length == 10
#guard lkSfOwnGlue_fns.length == 42
#guard lkSfOwnGlue_fns.all Fn.noStackAlloc
#guard lkSfOwnGlue_fns.all (fun f => f.as.length <= 6)
#guard lkSfFullMod.fns.all Fn.noStackAlloc
#guard lkSfFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfFullMod.exits == []
#guard lkSfFullSwarMod.exits == []
-- ZERO `UpstreamEnv` (`lk_up_*`) or `attach/detach_upstream` code linked!
#guard lkSfFullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream")
#guard (lkSfFullMod.fns.map Fn.name).eraseDups.length == lkSfFullMod.fns.length
#guard (lkSfFullSwarMod.fns.map Fn.name).eraseDups.length == lkSfFullSwarMod.fns.length
-- Strictly acyclic 5-stage DAG + Tarjan SCC verification!
#guard lkSfRtLiveMod.checkAcyclicTrie == true
#guard lkSfRtLiveSwarMod.checkAcyclicTrie == true
#guard lkSfAccHookMod.checkAcyclicTrie == true
#guard checkModuleSccOrder lkSfTcEngineSccMod (sccOrder lkSfTcEngineSccMod.fns) == true
#guard lkSfIndLayerMod.checkAcyclicTrie == true
#guard lkSfAdLayerMod.checkAcyclicTrie == true
#guard lkSfAccHookExterns.all (fun e => (lkSfRtLive_fns.map Fn.name).contains e.name)
#guard lkSfTcEngineExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name || (lkSfAccHook_fns.map Fn.name).contains e.name)
#guard lkSfIndLayerExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name)
#guard lkSfAdLayerExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name ||
  (lkSfIndLayer_fns.map Fn.name).contains e.name)
#guard lkSfPublicSyms.all (fun s => (lkSfFullMod.fns.map Fn.name).contains s)

/-! ## 7. Machine-Checked `Fn.Wf` & DAG Order Proofs (`<= std3`, `#assert_std3`) -/

public section

private theorem lkSfMpzLimbPrims_wf : ∀ f ∈ Runtime.MpzBridge.lkMpzLimbPrims, f.Wf := by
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

private theorem lkSfBufferCore_fns_wf : ∀ f ∈ lkSfBufferCore_fns, f.Wf := by
  intro f hf
  simp only [lkSfBufferCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact lkBuffer_fns_wf _ (by simp [lkBuffer_fns, lkBufferSrc_fns])

theorem lkSfEnvLocalCore_fns_wf : ∀ f ∈ lkSfEnvLocalCore_fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with hloc | hrest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
    rcases hloc with rfl | rfl
    · exact lk_sf_env_find_local_wf
    · exact lk_sf_env_contains_local_wf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrest
    have hgf := lkEnv_fns_wf g (List.mem_filter.mp hg).1
    split
    · exact lk_sf_env_is_quot_init_wf
    · split
      · exact lk_sf_env_trust_level_wf
      · split
        · exact lk_sf_env_find_local_wf
        · split
          · exact lk_sf_env_insert_core_local_wf
          · exact hgf

theorem lkSfEnvLocalRt_fns_wf : ∀ f ∈ lkSfEnvLocalRt_fns, f.Wf := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  split
  · exact lk_sf_env_find_rt_local_wf
  · split
    · exact lk_sf_env_contains_rt_local_wf
    · exact lkEnvRt_fns_wf g hg

private theorem lkSfCoreVm_fns_wf : ∀ f ∈ Accel.CoreVM.coreVm_module.fns, f.Wf := by
  intro f hf
  simp only [Accel.CoreVM.coreVm_module, Accel.CoreVM.coreVm_fns,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Accel.CoreVM.lqb0_load_le_wf
  · exact Accel.CoreVM.lqb0_store_le_wf
  · exact Accel.CoreVM.lqb0_copy_bytes_wf
  · exact Accel.CoreVM.lqb0_zero_bytes_wf
  · exact Accel.CoreVM.lqb0_copy_u64s_wf
  · exact Accel.CoreVM.lqb0_zero_u64s_wf
  · exact Accel.CoreVM.lqb0_eval_binop_wf
  · exact Accel.CoreVM.lqb0_mem_width_wf
  · exact Accel.CoreVM.lqb0_validate_mod_wf
  · exact Accel.CoreVM.lqb0_find_fn_wf
  · exact Accel.CoreVM.lqb0_step_call_wf
  · exact Accel.CoreVM.lqb0_step_ret_wf
  · exact Accel.CoreVM.lqb0_step_wf
  · exact Accel.CoreVM.lqb0_run_wf
  · exact Accel.CoreVM.lqb0_exec_wf

theorem lkSfEnvLocalSrc_fns_wf : ∀ f ∈ lkSfEnvLocalSrc_fns, f.Wf := by
  intro f hf
  simp only [lkSfEnvLocalSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_sf_env_is_quot_init_wf
  · exact lk_sf_env_trust_level_wf
  · exact lk_sf_env_find_local_wf
  · exact lk_sf_env_contains_local_wf
  · exact lk_sf_env_find_rt_local_wf
  · exact lk_sf_env_contains_rt_local_wf
  · exact lk_sf_env_insert_core_local_wf

private theorem lkWpHookMod_fns_wf : ∀ f ∈ lkWpHookMod.fns, f.Wf := by
  intro f hf
  simp only [lkWpHookMod, Accel.Hook.Dispatch.lkHookDispatchMod, Accel.Hook.EnvPinned.lkHookEnvMod,
    Accel.Hook.Codec.lkHookCodecMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6
  · exact lkSfCoreVm_fns_wf f h1
  · exact Accel.Hook.Codec.lkHookCodec_fns_wf f h2
  · exact Accel.Hook.EnvPinned.lkHookEnv_fns_wf f h3
  · exact Accel.Hook.Dispatch.lkHookDispatch_fns_wf f h4
  · exact Accel.Hook.ProofGate.lkHookProofGate_fns_wf f h5
  · exact lkHookDispatchWp_fns_wf f h6

theorem lkSfRtCoreEnv_fns_wf : ∀ f ∈ lkSfRtCoreEnv_fns, f.Wf := by
  intro f hf
  simp only [lkSfRtCoreEnv_fns, lkCoreFullMod, Core.ExprEq.lkExprEqMod,
    Core.Expr.lkExprMod, Core.Level.lkLevelMod, Core.Name.lkNameMod,
    Runtime.MpzBridge.lkMpzBridgeMod, List.mem_append, or_assoc] at hf
  rcases hf with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h
  · exact Runtime.LeanObj.lkLeanObjMod_wf f (by simp [Runtime.LeanObj.lkLeanObjMod, h])
  · exact lkSfMpzLimbPrims_wf f h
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
  · exact lkDecl_fns_wf f h
  · exact lkSfEnvLocalCore_fns_wf f h
  · exact lkSfEnvLocalRt_fns_wf f h
  · exact lkStd3CleanCache_fns_wf f h
  · exact lkWhnfCore_fns_wf f h
  · exact lkC0pp1Util_fns_wf f h
  · exact lkRbMap_fns_wf f h
  · exact lkSfBufferCore_fns_wf f h
  · exact lkExprMap_fns_wf f h
  · exact lkLocalCtx_fns_wf f h
  · exact lkQuot_fns_wf f h
  · exact lkWpHookMod_fns_wf f h
  · exact lkSfDecodeLayer1_fns_wf f h

theorem lkSfRtLive_fns_wf : ∀ f ∈ lkSfRtLive_fns, f.Wf :=
  fun f hf => lkSfRtCoreEnv_fns_wf f (List.mem_filter.mp hf).1

theorem lkSfRtLiveSwar_fns_wf : ∀ f ∈ lkSfRtLiveSwar_fns, f.Wf := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hrest
  · exact lk_sf_popcnt64_swar_wf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrest
    split
    · exact sfReplacePopcnt64Fn_wf (lkSfRtLive_fns_wf g hg)
    · exact lkSfRtLive_fns_wf g hg

theorem lkSfAccHook_fns_wf : ∀ f ∈ lkSfAccHook_fns, f.Wf := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hrest
  · exact lk_tc_set_err_wf
  · rcases List.mem_append.mp hrest with h1 | h2
    · exact lkTcAccel_fns_wf f h1
    · exact lkTcAccelLive_fns_wf f h2

theorem lkSfTcEngine_fns_wf : ∀ f ∈ lkSfTcEngine_fns, f.Wf := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hrest
  · exact lk_sf_tc_unfold_app_spine_wf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrest
    split
    · exact lk_sf_tc_unfold_definition_wf
    · exact lkTcEngineOwn_fns_wf g (List.mem_filter.mp hg).1

theorem lkSfIndLayer_fns_wf : ∀ f ∈ lkSfIndLayer_fns, f.Wf := by
  intro f hf
  simp only [lkSfIndLayer_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4
  · exact lkSfIndHelperSrc_fns_wf f h1
  · exact lkInd_fns_wf f h2
  · exact lkIndNested_fns_wf f h3
  · exact lkSfAddIndSrc_fns_wf f h4

theorem lkSfAdLayer_fns_wf : ∀ f ∈ lkSfAdLayer_fns, f.Wf := by
  intro f hf
  simp only [lkSfAdLayer_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4
  · exact lkSfAdCbSrc_fns_wf f h1
  · exact lkAddDecl_fns_wf f h2
  · exact lkSfModeVSrc_fns_wf f h3
  · exact lkSfEntrySrc_fns_wf f h4

theorem lkSfOwnGlue_fns_wf : ∀ f ∈ lkSfOwnGlue_fns, f.Wf := by
  intro f hf
  simp only [lkSfOwnGlue_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6
  · exact lkSfEnvLocalSrc_fns_wf f h1
  · exact lkSfIndHelperSrc_fns_wf f h2
  · exact lkSfAddIndSrc_fns_wf f h3
  · exact lkSfAdCbSrc_fns_wf f h4
  · exact lkSfModeVSrc_fns_wf f h5
  · exact lkSfEntrySrc_fns_wf f h6

theorem lkSfFullMod_wf : ∀ f ∈ lkSfFullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfFullMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfRtLive_fns_wf f h1
  · exact lkSfAccHook_fns_wf f h2
  · exact lkSfTcEngine_fns_wf f h3
  · exact lkSfIndLayer_fns_wf f h4
  · exact lkSfAdLayer_fns_wf f h5

theorem lkSfFullSwarMod_wf : ∀ f ∈ lkSfFullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfFullSwarMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfRtLiveSwar_fns_wf f h1
  · exact lkSfAccHook_fns_wf f h2
  · exact lkSfTcEngine_fns_wf f h3
  · exact lkSfIndLayer_fns_wf f h4
  · exact lkSfAdLayer_fns_wf f h5

theorem lkSfAccHookMod_checkAcyclic : lkSfAccHookMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkSfRtLiveNames_nodup : lkSfRtLiveNames.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfRtLiveNames = true)

end

private theorem lkSfKernel_std3_bundle : True := by
  let _ := @lkSfEnvLocalSrc_fns_wf
  let _ := @lkSfIndHelperSrc_fns_wf
  let _ := @lkSfAddIndSrc_fns_wf
  let _ := @lkSfAdCbSrc_fns_wf
  let _ := @lkSfModeVSrc_fns_wf
  let _ := @lkSfEntrySrc_fns_wf
  let _ := @lkSfEnvLocalCore_fns_wf
  let _ := @lkSfEnvLocalRt_fns_wf
  let _ := @lkSfRtLive_fns_wf
  let _ := @lkSfRtLiveSwar_fns_wf
  let _ := @lkSfAccHook_fns_wf
  let _ := @lkSfTcEngine_fns_wf
  let _ := @lkSfIndLayer_fns_wf
  let _ := @lkSfAdLayer_fns_wf
  let _ := @lkSfOwnGlue_fns_wf
  let _ := @lkSfFullMod_wf
  let _ := @lkSfFullSwarMod_wf
  let _ := @lkSfAccHookMod_checkAcyclic
  let _ := @lkSfRtLiveNames_nodup
  trivial

#assert_std3 lkSfKernel_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
