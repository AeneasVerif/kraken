/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Native.Std3Guard

/-!
# Lean 4.38.0 `TypeChecker` State, Diagnostics, RAII Guards, & Core Helpers (`TypeChecker/State`)

100% architecture-free (`0` ISA imports, `<= std3`) foundation for `LK-3a.3` registering
`cpp0_header! "lk_tc_engine.hpp"` and compiling the acyclic state, diagnostic, spine, level,
delta-unfolding, and Mode-V acceleration dispatch helpers:
1. **`LkKernelErr` (`0..17`) & `LkKernelDiag` (`32` B)**: exact error codes matching upstream
   `src/kernel/kernel_exception.h:14-217` plus `OOM`/`NAT_TOO_BIG`/`FUEL`, with RC-owned
   diagnostic payloads (`expr1`, `expr2`, `name`) preserving the first root-cause error.
2. **`LkTcState` (`216` B, `.memOnly`)**: exact counterpart of `type_checker::state`
   (`type_checker.h:25-49`) holding `rt`, `pool`, `env`, monotonic `LkNameGen`, both
   `infer_type` caches (`infer_only = 0/1`), `whnf_core_cache`, `whnf_cache`, `unfold_cache`,
   symmetric `defeq_success`/`defeq_failure`, and `env_ver` for automatic invalidation.
3. **`LkTypeChecker` (`120` B, `.memOnly`)**: exact counterpart of `type_checker`
   (`type_checker.h:51-63`) with `st`, `lctx`, `def_safety`, `eager_reduce`, `lparams`,
   `rec_depth`/`max_rec_depth`, `fuel`, `diag`, optional Mode-V `lean::AccelHooks *hooks`,
   and configurable `nat_max_size` (default 128 MB).
4. **`.sroa` Lexical RAII Guards (`namespace lean`)**: `ScopedRecDepth`, `ScopedEagerReduce`,
   `ScopedLparams`, `ScopedObjVec` (RC-owned heap vector), `ScopedU64Vec` (borrowed spine vector).
5. **Acyclic State/Spine/Delta/Level/Nat-Bound Helpers** + Mode-V `lk_tc_accel_dispatch_live`
   (delegating to `lk_cpp0_try_reduce_accel_gated`) and 0-`callInd` `lk_tc_accel_dispatch_noop`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.State

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.State leaked arch imports: {arch.toList}"

public section

cpp0_header! "lk_tc_engine.hpp" "
#ifndef LK_TC_ENGINE_HPP
#define LK_TC_ENGINE_HPP

#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_object_ref.hpp\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_expr_map.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_whnf.h\"
#include \"lk_local_ctx.hpp\"
#include \"lk_tc_accel.hpp\"

/* Upstream `kernel_exception.h:14-217` + resource exhaustion codes (`0..17`). */
#define LK_ERR_OK                   0u
#define LK_ERR_UNKNOWN_CONSTANT     1u
#define LK_ERR_ALREADY_DECLARED     2u
#define LK_ERR_DECL_TYPE_MISMATCH   3u
#define LK_ERR_DECL_HAS_MVARS       4u
#define LK_ERR_DECL_HAS_FVARS       5u
#define LK_ERR_FUN_EXPECTED         6u
#define LK_ERR_TYPE_EXPECTED        7u
#define LK_ERR_LET_TYPE_MISMATCH    8u
#define LK_ERR_EXPR_TYPE_MISMATCH   9u
#define LK_ERR_APP_TYPE_MISMATCH    10u
#define LK_ERR_INVALID_PROJ         11u
#define LK_ERR_THM_TYPE_IS_NOT_PROP 12u
#define LK_ERR_OTHER                13u
#define LK_ERR_DEEP_RECURSION       14u
#define LK_ERR_OOM                  15u
#define LK_ERR_NAT_TOO_BIG          16u
#define LK_ERR_FUEL                 17u

/* Tri-state / quad-state return encodings (`is_def_eq`, `lbool`, `reduction_status`). */
#define LK_TC_FALSE                 0u
#define LK_TC_TRUE                  1u
#define LK_TC_ERR                   2u

#define LK_LBOOL_FALSE              0u
#define LK_LBOOL_TRUE               1u
#define LK_LBOOL_UNDEF              2u
#define LK_LBOOL_ERR                3u

#define LK_RED_CONTINUE             0u
#define LK_RED_UNKNOWN              1u
#define LK_RED_EQUAL                2u
#define LK_RED_DIFF                 3u
#define LK_RED_ERR                  4u

#define LK_TC_DEFAULT_MAX_REC_DEPTH 4096ULL
#define LK_TC_DEFAULT_FUEL          100000000ULL

struct LkKernelDiag {
  u32 err;
  u32 pad;
  u64 expr1;
  u64 expr2;
  u64 name;
};

static_assert(sizeof(LkKernelDiag) == 32ULL, \"LkKernelDiag size must be 32 bytes\");
static_assert(offsetof(LkKernelDiag, err) == 0ULL, \"LkKernelDiag.err offset\");
static_assert(offsetof(LkKernelDiag, expr1) == 8ULL, \"LkKernelDiag.expr1 offset\");
static_assert(offsetof(LkKernelDiag, expr2) == 16ULL, \"LkKernelDiag.expr2 offset\");
static_assert(offsetof(LkKernelDiag, name) == 24ULL, \"LkKernelDiag.name offset\");

struct LkTcState {
  LkRuntime     *rt;
  BiPool        *pool;
  LkEnv         *env;
  LkNameGen      ngen;
  LkExprMap      infer_type_chk;
  LkExprMap      infer_type_inf;
  LkExprMap      whnf_core_cache;
  LkExprMap      whnf_cache;
  LkExprMap      unfold_cache;
  LkExprPairSet  defeq_success;
  LkExprPairSet  defeq_failure;
  u64            env_ver;
};

static_assert(sizeof(LkTcState) == 216ULL, \"LkTcState size must be 216 bytes\");
static_assert(offsetof(LkTcState, rt) == 0ULL, \"LkTcState.rt offset\");
static_assert(offsetof(LkTcState, pool) == 8ULL, \"LkTcState.pool offset\");
static_assert(offsetof(LkTcState, env) == 16ULL, \"LkTcState.env offset\");
static_assert(offsetof(LkTcState, ngen) == 24ULL, \"LkTcState.ngen offset\");
static_assert(offsetof(LkTcState, infer_type_chk) == 40ULL, \"LkTcState.infer_type_chk offset\");
static_assert(offsetof(LkTcState, infer_type_inf) == 64ULL, \"LkTcState.infer_type_inf offset\");
static_assert(offsetof(LkTcState, whnf_core_cache) == 88ULL, \"LkTcState.whnf_core_cache offset\");
static_assert(offsetof(LkTcState, whnf_cache) == 112ULL, \"LkTcState.whnf_cache offset\");
static_assert(offsetof(LkTcState, unfold_cache) == 136ULL, \"LkTcState.unfold_cache offset\");
static_assert(offsetof(LkTcState, defeq_success) == 160ULL, \"LkTcState.defeq_success offset\");
static_assert(offsetof(LkTcState, defeq_failure) == 184ULL, \"LkTcState.defeq_failure offset\");
static_assert(offsetof(LkTcState, env_ver) == 208ULL, \"LkTcState.env_ver offset\");

struct LkTypeChecker {
  LkTcState        *st;
  LkLocalCtx        lctx;
  u32               def_safety;
  u32               eager_reduce;
  u64               lparams;
  u64               rec_depth;
  u64               max_rec_depth;
  u64               fuel;
  LkKernelDiag      diag;
  lean::AccelHooks *hooks;
  u64               nat_max_size;
};

static_assert(sizeof(LkTypeChecker) == 120ULL, \"LkTypeChecker size must be 120 bytes\");
static_assert(offsetof(LkTypeChecker, st) == 0ULL, \"LkTypeChecker.st offset\");
static_assert(offsetof(LkTypeChecker, lctx) == 8ULL, \"LkTypeChecker.lctx offset\");
static_assert(offsetof(LkTypeChecker, def_safety) == 32ULL, \"LkTypeChecker.def_safety offset\");
static_assert(offsetof(LkTypeChecker, eager_reduce) == 36ULL, \"LkTypeChecker.eager_reduce off\");
static_assert(offsetof(LkTypeChecker, lparams) == 40ULL, \"LkTypeChecker.lparams offset\");
static_assert(offsetof(LkTypeChecker, rec_depth) == 48ULL, \"LkTypeChecker.rec_depth offset\");
static_assert(offsetof(LkTypeChecker, max_rec_depth) == 56ULL, \"LkTypeChecker.max_rec_depth\");
static_assert(offsetof(LkTypeChecker, fuel) == 64ULL, \"LkTypeChecker.fuel offset\");
static_assert(offsetof(LkTypeChecker, diag) == 72ULL, \"LkTypeChecker.diag offset\");
static_assert(offsetof(LkTypeChecker, hooks) == 104ULL, \"LkTypeChecker.hooks offset\");
static_assert(offsetof(LkTypeChecker, nat_max_size) == 112ULL, \"LkTypeChecker.nat_max_size\");

extern \"C\" {
  /* Runtime / Alloc / MpzBridge */
  u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
  void c0_mheap_free(C0MultiHeap *mh, u64 p);
  u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
  u64 lk_nat_size_in_bytes(u64 a);
  u64 lk_nat_to_u64_sat(u64 o);
  u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
  u64 lk_nat_succ(LkRuntime *rt, BiPool *pool, u64 a);
  u64 lk_nat_sub(LkRuntime *rt, BiPool *pool, u64 a, u64 b);

  /* Core: Name / Level / Expr / ExprEq / Instantiate / ExprMap */
  u64 lk_list_nil(void);
  u64 lk_list_head(u64 l);
  u64 lk_list_tail(u64 l);
  u64 lk_list_length(u64 xs);
  u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
  u64 lk_level_mk_imax(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
  u32 lk_level_normalizes_to_zero(LkRuntime *rt, u64 u);
  u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
  u64 lk_level_check_structural(LkRuntime *rt, BiPool *pool, u64 l, u64 lparams);
  u32 lk_expr_has_fvar(u64 e);
  u32 lk_expr_has_loose_bvars(u64 e);
  u32 lk_expr_binder_info(u64 e);
  u32 lk_lit_eq(BiPool *pool, u64 a, u64 b);
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
  u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
  u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);
  u64 lk_lit_type(LkRuntime *rt, u64 lit);
  u64 lk_expr_get_app_fn(u64 e);
  u64 lk_expr_get_app_num_args(u64 e);
  u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
  u64 lk_expr_instantiate(LkRuntime *rt, u64 e, u64 n, u64 *subst);
  u64 lk_expr_instantiate_rev(LkRuntime *rt, u64 e, u64 n, u64 *subst);
  u64 lk_expr_instantiate1(LkRuntime *rt, u64 e, u64 v);
  u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
  u64 lk_expr_cheap_beta_reduce(LkRuntime *rt, u64 e);
  void lk_expr_map_init(LkExprMap *m);
  void lk_expr_map_clear(LkRuntime *rt, LkExprMap *m);
  void lk_expr_map_destroy(LkRuntime *rt, LkExprMap *m);
  u64 lk_expr_map_find(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key);
  u32 lk_expr_map_insert(LkRuntime *rt, BiPool *pool, LkExprMap *m, u64 key, u64 val);
  void lk_expr_pset_init(LkExprPairSet *s);
  void lk_expr_pset_clear(LkRuntime *rt, LkExprPairSet *s);
  void lk_expr_pset_destroy(LkRuntime *rt, LkExprPairSet *s);
  u32 lk_expr_pset_contains(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u);
  u32 lk_expr_pset_insert(LkRuntime *rt, BiPool *pool, LkExprPairSet *s, u64 t, u64 u);

  /* Env: Decl / Environment / WhnfLit */
  u32 lk_rh_is_regular(u64 h);
  u32 lk_rh_compare(u64 h1, u64 h2);
  u32 lk_defn_val_safety(u64 v);
  u64 lk_induct_val_nparams(u64 v);
  u64 lk_induct_val_ctors(u64 v);
  u32 lk_induct_val_has_projections(u64 v);
  u32 lk_induct_val_has_eta(u64 v);
  u32 lk_induct_val_has_large_elim(u64 v);
  u64 lk_ctor_val_induct(u64 v);
  u64 lk_ctor_val_nparams(u64 v);
  u64 lk_ctor_val_nfields(u64 v);
  u64 lk_rec_rule_ctor(u64 r);
  u64 lk_rec_rule_nfields(u64 r);
  u64 lk_rec_rule_rhs(u64 r);
  u64 lk_rec_val_nparams(u64 v);
  u64 lk_rec_val_nmotives(u64 v);
  u64 lk_rec_val_nminors(u64 v);
  u64 lk_rec_val_rules(u64 v);
  u32 lk_rec_val_k(u64 v);
  u64 lk_rec_val_get_major_idx(u64 v);
  u64 lk_rec_val_get_major_induct(u64 v);
  u32 lk_cinfo_kind(u64 ci);
  u64 lk_cinfo_val(u64 ci);
  u64 lk_cinfo_name(u64 ci);
  u64 lk_cinfo_lparams(u64 ci);
  u64 lk_cinfo_type(u64 ci);
  u64 lk_cinfo_num_lparams(u64 ci);
  u32 lk_cinfo_has_value(u64 ci, u32 allow_opaque);
  u64 lk_cinfo_value_or_null(u64 ci, u32 allow_opaque);
  u64 lk_cinfo_hints(u64 ci);
  u32 lk_cinfo_is_unsafe(u64 ci);
  u32 lk_cinfo_is_defn(u64 ci);
  u32 lk_cinfo_is_ctor(u64 ci);
  u32 lk_cinfo_is_induct(u64 ci);
  u32 lk_cinfo_is_rec(u64 ci);
  u32 lk_env_is_quot_init(LkEnv *env);
  u64 lk_env_find_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
  u32 lk_str_eq_u64_le(u64 s, u64 len, u64 w0, u64 w1);
  u32 lk_name_is_str1(u64 nm, u64 len, u64 w0);
  u32 lk_name_is_nat_op(u64 nm);
  u64 lk_mk_const_str1(LkRuntime *rt, u64 len, u64 w, u64 us);
  u64 lk_mk_const_str2(LkRuntime *rt, u64 l1, u64 w1, u64 l2, u64 w2, u64 us);
  u64 lk_expr_to_nat_val(u64 e);
  u64 lk_nat_lit_to_ctor(LkRuntime *rt, BiPool *pool, u64 lit_expr);
  u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr);
  u32 lk_is_str_oflist_app(u64 e);
  u64 lk_reduce_nat_binop(LkRuntime *rt, BiPool *pool, u32 op, u64 na, u64 nb);
  u64 lk_apply_rev_args(LkRuntime *rt, u64 fn_owned, u64 *rev_args, u64 k);

  /* LocalCtx & AccelHook */
  u32 lk_ngen_init_kernel_fresh(LkRuntime *rt, LkNameGen *ng);
  void lk_ngen_destroy(LkRuntime *rt, LkNameGen *ng);
  void lk_lctx_init(LkLocalCtx *lctx, BiPool *pool);
  void lk_lctx_destroy(LkRuntime *rt, LkLocalCtx *lctx);
  u64 lk_lctx_mk_cdecl_fresh(
      LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng, u64 user_name, u64 type, u32 bi);
  u64 lk_lctx_mk_ldecl_fresh(
      LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng, u64 user_name, u64 type, u64 val);
  u64 lk_lctx_find_decl_fvar(LkLocalCtx *lctx, u64 e);
  u32 lk_lctx_is_let_fvar(LkLocalCtx *lctx, u64 e);
  u64 lk_lctx_whnf_fvar(LkLocalCtx *lctx, u64 e);
  u64 lk_lctx_mk_lambda(
      LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars, u64 body, u32 remove_dead_let);
  u64 lk_lctx_mk_pi(
      LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars, u64 body, u32 remove_dead_let);
  u64 lk_cpp0_try_reduce_accel_gated(
      LkRuntime *rt, LkWhnfCtx *ctx, lean::AccelHooks *hooks, u64 e, u32 flags);

  /* TypeChecker State & Core Helpers (State.lean) */
  u32 lk_tc_state_init(LkTcState *st, LkRuntime *rt, BiPool *pool, LkEnv *env);
  void lk_tc_state_clear_caches(LkTcState *st);
  void lk_tc_state_destroy(LkTcState *st);
  void lk_tc_init(LkTypeChecker *tc, LkTcState *st, u32 def_safety,
      u64 max_rec_depth, u64 fuel, lean::AccelHooks *hooks);
  void lk_tc_destroy(LkTypeChecker *tc);
  void lk_tc_set_err(LkTypeChecker *tc, u32 code, u64 e1, u64 e2, u64 nm);
  void lk_tc_clear_err(LkTypeChecker *tc);
  u32 lk_tc_has_err(LkTypeChecker *tc);
  void lk_tc_sync_env(LkTypeChecker *tc);
  u64 lk_tc_mk_app_slice(LkRuntime *rt, u64 fn_owned, u64 *args, u64 start, u64 count);
  u32 lk_tc_is_eager_reduce(u64 e);
  u32 lk_tc_is_bool_true(u64 e);
  u32 lk_tc_is_quot_name(u64 nm);
  u64 lk_tc_mk_dont_care(LkRuntime *rt);
  u64 lk_tc_to_proj_idx(u64 idx_nat);
  u32 lk_tc_is_nat_zero(u64 e);
  u64 lk_tc_is_nat_succ(LkTypeChecker *tc, u64 e);
  u32 lk_tc_level_list_equiv(LkTypeChecker *tc, u64 ls1, u64 ls2);
  u32 lk_tc_check_level(LkTypeChecker *tc, u64 l);
  u32 lk_tc_check_nat_size(LkTypeChecker *tc, u64 num_bytes);
  u64 lk_tc_get_count_arg(LkTypeChecker *tc, u64 count_nat);
  u64 lk_tc_is_delta(LkTypeChecker *tc, u64 e);
  u64 lk_tc_unfold_definition_core(LkTypeChecker *tc, u64 e);
  u64 lk_tc_unfold_definition(LkTypeChecker *tc, u64 e);
  u32 lk_tc_has_eta(LkTypeChecker *tc, u64 decl_name);
  u32 lk_tc_is_constructor_app(LkTypeChecker *tc, u64 e);
  u64 lk_tc_get_first_cnstr(LkTypeChecker *tc, u64 d_name);
  u64 lk_tc_get_rec_rule_for(LkTypeChecker *tc, u64 rec_val, u64 major);
  void lk_tc_obj_vec_free(LkRuntime *rt, u64 *data, u64 size);
  void lk_tc_u64_vec_free(C0MultiHeap *mh, u64 *data);
  u64 lk_tc_vec_next_cap(u64 cap, u64 want);
  u64 lk_tc_u64_vec_alloc(C0MultiHeap *mh, u64 *data, u64 n);
  u64 lk_tc_u64_vec_fill_fwd(u64 e, u64 *data, u64 n);
  u64 lk_tc_u64_vec_fill_rev(u64 e, u64 *data, u64 n);
  u64 lk_tc_accel_dispatch(LkTypeChecker *tc, u64 e);

  /* Mutually Recursive TypeChecker Engine (Recursor / Whnf / Infer / DefEq) */
  u64 lk_tc_inductive_reduce_rec(LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj);
  u64 lk_tc_reduce_recursor(LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj);
  u64 lk_tc_reduce_proj_core(LkTypeChecker *tc, u64 c, u64 sname, u64 idx);
  u64 lk_tc_reduce_proj(LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj);
  u64 lk_tc_whnf_fvar(LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj);
  u64 lk_tc_whnf_core_cached(
      LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj, u32 cache);
  u64 lk_tc_whnf_core(LkTypeChecker *tc, u64 e, u32 cheap_rec, u32 cheap_proj);
  u64 lk_tc_reduce_nat(LkTypeChecker *tc, u64 e);
  u64 lk_tc_whnf(LkTypeChecker *tc, u64 e);
  u64 lk_tc_ensure_sort_core(LkTypeChecker *tc, u64 e, u64 s);
  u64 lk_tc_ensure_pi_core(LkTypeChecker *tc, u64 e, u64 s);
  u64 lk_tc_ensure_sort(LkTypeChecker *tc, u64 e, u64 s);
  u64 lk_tc_ensure_pi(LkTypeChecker *tc, u64 e, u64 s);
  u64 lk_tc_ensure_type(LkTypeChecker *tc, u64 e);
  u32 lk_tc_is_prop(LkTypeChecker *tc, u64 e);
  u64 lk_tc_infer_type_core(LkTypeChecker *tc, u64 e, u32 infer_only);
  u64 lk_tc_infer(LkTypeChecker *tc, u64 e);
  u64 lk_tc_check(LkTypeChecker *tc, u64 e, u64 lparams);
  u64 lk_tc_eta_expand_iota_reduce_recursor(LkTypeChecker *tc, u64 s);
  u32 lk_tc_is_def_eq_core(LkTypeChecker *tc, u64 t, u64 s);
  u32 lk_tc_is_def_eq(LkTypeChecker *tc, u64 t, u64 s);
}

namespace lean {

/* Lexical .sroa recursion-depth + fuel guard matching upstream `scope_rec_depth`. */
class ScopedRecDepth {
private:
  LkTypeChecker *m_tc;
  u32            m_ok;
  u32            m_pad;
public:
  inline ScopedRecDepth(LkTypeChecker *tc) : m_tc(tc), m_ok(0u), m_pad(0u) {
    if (tc->diag.err != LK_ERR_OK) {
      return;
    }
    if (tc->rec_depth >= tc->max_rec_depth) {
      lk_tc_set_err(tc, LK_ERR_DEEP_RECURSION, 0ULL, 0ULL, 0ULL);
      return;
    }
    if (tc->fuel == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_FUEL, 0ULL, 0ULL, 0ULL);
      return;
    }
    tc->rec_depth = tc->rec_depth + 1ULL;
    tc->fuel = tc->fuel - 1ULL;
    m_ok = 1u;
  }
  ScopedRecDepth(const ScopedRecDepth &) = delete;
  ScopedRecDepth & operator=(const ScopedRecDepth &) = delete;
  inline ~ScopedRecDepth() {
    if (m_ok != 0u) {
      m_tc->rec_depth = m_tc->rec_depth - 1ULL;
    }
  }
  inline u32 ok(void) const { return m_ok; }
};

static_assert(sizeof(ScopedRecDepth) == 16ULL, \"ScopedRecDepth must be 16 bytes\");

/* Lexical .sroa guard matching `flet<bool> scope(m_eager_reduce, val)`. */
class ScopedEagerReduce {
private:
  LkTypeChecker *m_tc;
  u32            m_prev;
  u32            m_pad;
public:
  inline ScopedEagerReduce(LkTypeChecker *tc, u32 val)
    : m_tc(tc), m_prev(tc->eager_reduce), m_pad(0u) {
    tc->eager_reduce = val;
  }
  ScopedEagerReduce(const ScopedEagerReduce &) = delete;
  ScopedEagerReduce & operator=(const ScopedEagerReduce &) = delete;
  inline ~ScopedEagerReduce() {
    m_tc->eager_reduce = m_prev;
  }
};

static_assert(sizeof(ScopedEagerReduce) == 16ULL, \"ScopedEagerReduce must be 16 bytes\");

/* Lexical .sroa guard matching `flet<names const *> updt(m_lparams, lps)`. */
class ScopedLparams {
private:
  LkTypeChecker *m_tc;
  u64            m_prev;
public:
  inline ScopedLparams(LkTypeChecker *tc, u64 lparams)
    : m_tc(tc), m_prev(tc->lparams) {
    tc->lparams = lparams;
  }
  ScopedLparams(const ScopedLparams &) = delete;
  ScopedLparams & operator=(const ScopedLparams &) = delete;
  inline ~ScopedLparams() {
    m_tc->lparams = m_prev;
  }
};

static_assert(sizeof(ScopedLparams) == 16ULL, \"ScopedLparams must be 16 bytes\");

#ifndef LK_C0PP1_PRELUDE_HPP
#define LK_SCOPED_OBJ_VEC_DEFINED
#define LK_SCOPED_U64_VEC_DEFINED
/* Heap-backed .sroa vector of RC-owned `LkObj` handles (0 stackalloc, automatic `lk_dec`!). */
class ScopedObjVec {
private:
  LkRuntime *m_rt;
  u64       *m_data;
  u64        m_size;
  u64        m_cap;
public:
  inline ScopedObjVec(LkRuntime *rt)
    : m_rt(rt), m_data(nullptr), m_size(0ULL), m_cap(0ULL) {}
  ScopedObjVec(const ScopedObjVec &) = delete;
  ScopedObjVec & operator=(const ScopedObjVec &) = delete;
  inline ~ScopedObjVec() {
    lk_tc_obj_vec_free(m_rt, m_data, m_size);
    m_data = nullptr;
    m_size = 0ULL;
    m_cap = 0ULL;
  }
  inline u64 size(void) const { return m_size; }
  inline u64 *data(void) const { return m_data; }
  inline u64 get(u64 i) const { return m_data[i]; }
  inline u32 reserve(u64 want) {
    if (want <= m_cap) {
      return 1u;
    }
    u64 ncap = lk_tc_vec_next_cap(m_cap, want);
    if (ncap == 0ULL) {
      return 0u;
    }
    u64 raw = lk_tc_u64_vec_alloc(&m_rt->mh, m_data, ncap);
    if (raw == 0ULL) {
      return 0u;
    }
    m_data = reinterpret_cast<u64 *>(raw);
    m_cap = ncap;
    return 1u;
  }
  inline u32 push_owned(u64 o) {
    if (m_size == m_cap) {
      if (reserve(m_size + 1ULL) == 0u) {
        lk_dec(m_rt, o);
        return 0u;
      }
    }
    m_data[m_size] = o;
    m_size = m_size + 1ULL;
    return 1u;
  }
  inline u32 push_borrowed(u64 o) {
    lk_inc(o);
    return push_owned(o);
  }
};

static_assert(sizeof(ScopedObjVec) == 32ULL, \"ScopedObjVec must be 32 bytes\");

/* Heap-backed .sroa vector of NON-OWNING borrowed `u64` entries (e.g. `get_app_args` spine).
   Zero allocation when `nargs == 0`! */
class ScopedU64Vec {
private:
  C0MultiHeap *m_mh;
  u64         *m_data;
  u64          m_size;
  u64          m_cap;
public:
  inline ScopedU64Vec(C0MultiHeap *mh)
    : m_mh(mh), m_data(nullptr), m_size(0ULL), m_cap(0ULL) {}
  ScopedU64Vec(const ScopedU64Vec &) = delete;
  ScopedU64Vec & operator=(const ScopedU64Vec &) = delete;
  inline ~ScopedU64Vec() {
    lk_tc_u64_vec_free(m_mh, m_data);
    m_data = nullptr;
    m_size = 0ULL;
    m_cap = 0ULL;
  }
  inline u64 size(void) const { return m_size; }
  inline u64 *data(void) const { return m_data; }
  inline u64 get(u64 i) const { return m_data[i]; }
  inline void shrink(u64 n) {
    if (n < m_size) {
      m_size = n;
    }
  }
  /* Upstream `get_app_args(e, buf)`: forward order `data[0]..data[n-1]`. Returns `0ULL` on OOM. */
  inline u64 collect_app_args(u64 e) {
    u64 n = lk_expr_get_app_num_args(e);
    m_size = 0ULL;
    if (n == 0ULL) {
      return e;
    }
    if (n > m_cap) {
      u64 raw = lk_tc_u64_vec_alloc(m_mh, m_data, n);
      if (raw == 0ULL) {
        return 0ULL;
      }
      m_data = reinterpret_cast<u64 *>(raw);
      m_cap = n;
    }
    m_size = n;
    return lk_tc_u64_vec_fill_fwd(e, m_data, n);
  }
  /* Upstream `get_app_rev_args(e, buf)`: reverse order `data[0]=last..data[n-1]=first`. */
  inline u64 collect_app_rev_args(u64 e) {
    u64 n = lk_expr_get_app_num_args(e);
    m_size = 0ULL;
    if (n == 0ULL) {
      return e;
    }
    if (n > m_cap) {
      u64 raw = lk_tc_u64_vec_alloc(m_mh, m_data, n);
      if (raw == 0ULL) {
        return 0ULL;
      }
      m_data = reinterpret_cast<u64 *>(raw);
      m_cap = n;
    }
    m_size = n;
    return lk_tc_u64_vec_fill_rev(e, m_data, n);
  }
};

static_assert(sizeof(ScopedU64Vec) == 32ULL, \"ScopedU64Vec must be 32 bytes\");
#endif

} // namespace lean

#endif
"

cpp0_header! "lk_tc_c0pp1.hpp" "
#ifndef LK_TC_C0PP1_HPP
#define LK_TC_C0PP1_HPP

/* Safe guard ordering for Wave 4 `c0++1` TypeChecker modules (`W4-1` / `W4-2`):
   1. `lk_local_ctx.hpp` makes `LkLocalCtx` complete so `lk_c0pp1_prelude.hpp` enables 24B
      `ScopedLctxCtx` (0 m_rt) while keeping legacy `ScopedLctx` untouched for `LocalCtxProofs`.
   2. `lk_c0pp1_prelude.hpp` defines `LK_C0PP1_PRELUDE_HPP`, `LK_CORE_CPP_HPP`, `LK_DECL_CPP_HPP`
      plus 8B borrowed views, 8B owned RAII handles, 16B `ExprPair`, and 24B `ScopedObjVec` /
      `ScopedU64Vec`.
   3. `lk_tc_engine.hpp` skips only the legacy 32B `ScopedObjVec`/`ScopedU64Vec` under
      `#ifndef LK_C0PP1_PRELUDE_HPP` while providing `LkTypeChecker`, `LkTcState`, `LkKernelDiag`,
      `LK_ERR_*`, `ScopedRecDepth`, `ScopedEagerReduce`, `ScopedLparams`, and all `extern \"C\"`
      TypeChecker prototypes with ZERO breakage to pre-W4a.1 modules and `EngineWpState*`. */
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_tc_engine.hpp\"

namespace lean {

/* ---- 1. Diagnostics & `expected<..., KernelErr>` Adoption Helpers ---- */

static inline KernelErr tc_fail(
    LkTypeChecker *tc, KernelErr code, u64 e1, u64 e2, u64 nm) {
  lk_tc_set_err(tc, code, e1, e2, nm);
  return (tc->diag.err != LK_ERR_OK) ? tc->diag.err : code;
}

static inline KernelErr tc_fail_code(LkTypeChecker *tc, KernelErr code) {
  return tc_fail(tc, code, 0ULL, 0ULL, 0ULL);
}

static inline KernelErr tc_fail_oom(LkTypeChecker *tc) {
  return tc_fail(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
}

static inline void tc_ensure_err(LkTypeChecker *tc, KernelErr code) {
  if (tc->diag.err == LK_ERR_OK && code != LK_ERR_OK) {
    lk_tc_set_err(tc, code, 0ULL, 0ULL, 0ULL);
  }
}

static inline expected<expr, KernelErr> adopt_tc_expr(LkTypeChecker *tc, u64 raw) {
  if (raw == 0ULL) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<expr, KernelErr>::ok(expr::adopt(raw));
}

static inline expected<level, KernelErr> adopt_tc_level(LkTypeChecker *tc, u64 raw) {
  if (raw == 0ULL) {
    return expected<level, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<level, KernelErr>::ok(level::adopt(raw));
}

static inline expected<expr, KernelErr> adopt_tc_res(LkTypeChecker *tc, u64 raw) {
  if (tc->diag.err != LK_ERR_OK) {
    if (raw != 0ULL) {
      lk_dec(__lk_rt, raw);
    }
    return expected<expr, KernelErr>::err(tc->diag.err);
  }
  if (raw == 0ULL) {
    return expected<expr, KernelErr>::err(tc_fail_oom(tc));
  }
  return expected<expr, KernelErr>::ok(expr::adopt(raw));
}

static inline expected<optional<expr>, KernelErr> adopt_tc_opt_res(
    LkTypeChecker *tc, u64 raw) {
  if (tc->diag.err != LK_ERR_OK) {
    if (raw != 0ULL) {
      lk_dec(__lk_rt, raw);
    }
    return expected<optional<expr>, KernelErr>::err(tc->diag.err);
  }
  if (raw == 0ULL) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(expr::adopt(raw)));
}

static inline expected<void, KernelErr> tc_expect_guard(LkTypeChecker *tc, u32 guard_ok) {
  if (guard_ok == 0u) {
    KernelErr code = (tc->diag.err != LK_ERR_OK)
      ? tc->diag.err : tc_fail_code(tc, LK_ERR_DEEP_RECURSION);
    return expected<void, KernelErr>::err(code);
  }
  return expected<void, KernelErr>::ok();
}

/* ---- 2. Environment Queries with 3-Valued `unknown_constant` Propagation (P1-7) ---- */

static inline bcinfo tc_find_cinfo(LkTypeChecker *tc, bname decl_name) {
  LkEnv *env = tc->st->env;
  if (env == nullptr) {
    return bcinfo(0ULL);
  }
  return bcinfo(lk_env_find_rt(tc->st->rt, tc->st->pool, env, decl_name.raw()));
}

static inline expected<bcinfo, KernelErr> tc_get_cinfo(LkTypeChecker *tc, bname decl_name) {
  bcinfo ci = tc_find_cinfo(tc, decl_name);
  if (ci.is_null()) {
    return expected<bcinfo, KernelErr>::err(
      tc_fail(tc, LK_ERR_UNKNOWN_CONSTANT, 0ULL, 0ULL, decl_name.raw()));
  }
  return expected<bcinfo, KernelErr>::ok(ci);
}

/* Upstream: src/kernel/inductive.cpp:28-33 @ 6cb9bf8b09 (has_eta) [DIV-EXN] */
static inline expected<bool, KernelErr> tc_has_eta(LkTypeChecker *tc, bname decl_name) {
  TRY(bcinfo ci, tc_get_cinfo(tc, decl_name));
  if (!ci.is_induct()) {
    return expected<bool, KernelErr>::ok(false);
  }
  return expected<bool, KernelErr>::ok(ci.to_induct_val().has_eta());
}

/* Upstream: src/kernel/inductive.h:24,80; src/kernel/declaration.h:314 @ 6cb9bf8b09
   (has_large_elim) [DIV-EXN] */
static inline expected<bool, KernelErr> tc_has_large_elim(LkTypeChecker *tc, bname decl_name) {
  TRY(bcinfo ci, tc_get_cinfo(tc, decl_name));
  if (!ci.is_induct()) {
    return expected<bool, KernelErr>::ok(false);
  }
  return expected<bool, KernelErr>::ok(ci.to_induct_val().has_large_elim());
}

/* ---- 3. `W4-2` `DefEq` `ExprPair` Unfold / Reduction Helpers (P1-8) ---- */

/* Precondition: `lk_tc_is_delta(tc, e.raw()) != 0ULL` (otherwise `lk_tc_unfold_definition`
   returns `0ULL` without setting `tc->diag.err`, which `adopt_tc_res` treats as `LK_ERR_OOM`).
   Use `tc_try_unfold_whnf_core` when `e` may not be delta-reducible. */
static inline expected<expr, KernelErr> tc_unfold_whnf_core(LkTypeChecker *tc, bexpr e) {
  u64 u = lk_tc_unfold_definition(tc, e.raw());
  TRY(expr unfolded, adopt_tc_res(tc, u));
  u64 w = lk_tc_whnf_core(tc, unfolded.raw(), 0u, 1u);
  return adopt_tc_res(tc, w);
}

static inline expected<optional<expr>, KernelErr> tc_try_unfold_whnf_core(
    LkTypeChecker *tc, bexpr e) {
  u64 u = lk_tc_unfold_definition(tc, e.raw());
  TRY(optional<expr> opt_u, adopt_tc_opt_res(tc, u));
  if (!opt_u.has_value()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  expr unfolded = std::move(opt_u).value();
  u64 w = lk_tc_whnf_core(tc, unfolded.raw(), 0u, 1u);
  TRY(expr wn, adopt_tc_res(tc, w));
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(wn)));
}

} // namespace lean

#endif
"

lk_cpp0! lkTcStateSrc "
#include \"lk_tc_engine.hpp\"

/* ---- 0. Outlined RAII Vector Helpers (eliminating inline destructor/loop bloat) ---- */

extern \"C\" void lk_tc_obj_vec_free(LkRuntime *rt, u64 *data, u64 size) {
  if ((u64)data != 0ULL) {
    u64 i = 0ULL;
    while (i < size) {
      lk_dec(rt, data[i]);
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)data);
  }
}

extern \"C\" void lk_tc_u64_vec_free(C0MultiHeap *mh, u64 *data) {
  if ((u64)data != 0ULL) {
    c0_mheap_free(mh, (u64)data);
  }
}

extern \"C\" u64 lk_tc_vec_next_cap(u64 cap, u64 want) {
  if (want > 0x01000000ULL) {
    return 0ULL;
  }
  u64 ncap = (cap == 0ULL) ? 8ULL : (cap << 1ULL);
  if (ncap < want) {
    ncap = want;
  }
  if (ncap > 0x01000000ULL) {
    ncap = want;
  }
  return ncap;
}

extern \"C\" u64 lk_tc_u64_vec_alloc(C0MultiHeap *mh, u64 *data, u64 n) {
  if (n > 0x01000000ULL) {
    return 0ULL;
  }
  if ((u64)data == 0ULL) {
    return c0_mheap_malloc(mh, n << 3ULL);
  }
  return c0_mheap_realloc(mh, (u64)data, n << 3ULL);
}

extern \"C\" u64 lk_tc_u64_vec_fill_fwd(u64 e, u64 *data, u64 n) {
  u64 cur = e;
  u64 i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    data[i] = lk_ctor_get(cur, 1u);
    cur = lk_ctor_get(cur, 0u);
  }
  return cur;
}

extern \"C\" u64 lk_tc_u64_vec_fill_rev(u64 e, u64 *data, u64 n) {
  u64 cur = e;
  u64 i = 0ULL;
  while (i < n) {
    data[i] = lk_ctor_get(cur, 1u);
    cur = lk_ctor_get(cur, 0u);
    i = i + 1ULL;
  }
  return cur;
}

/* ---- 1. `LkTcState` & `LkTypeChecker` Lifecycle + Diagnostics ---- */

extern \"C\" u32 lk_tc_state_init(LkTcState *st, LkRuntime *rt, BiPool *pool, LkEnv *env) {
  st->rt = rt;
  st->pool = pool;
  st->env = env;
  lk_expr_map_init(&st->infer_type_chk);
  lk_expr_map_init(&st->infer_type_inf);
  lk_expr_map_init(&st->whnf_core_cache);
  lk_expr_map_init(&st->whnf_cache);
  lk_expr_map_init(&st->unfold_cache);
  lk_expr_pset_init(&st->defeq_success);
  lk_expr_pset_init(&st->defeq_failure);
  /* Panelist 1 P1-6: mix `(u64)env * 0x9E3779B97F4A7C15ULL` into `env_ver` (bijective in both
     `env` pointer identity and `env->version` while keeping `sizeof(LkTcState) == 216`). */
  st->env_ver = ((u64)env != 0ULL)
    ? (env->version ^ (((u64)env) * 0x9E3779B97F4A7C15ULL)) : 0ULL;
  if (lk_ngen_init_kernel_fresh(rt, &st->ngen) == 0u) {
    return 0u;
  }
  return 1u;
}

extern \"C\" void lk_tc_state_clear_caches(LkTcState *st) {
  LkRuntime *rt = st->rt;
  lk_expr_map_clear(rt, &st->infer_type_chk);
  lk_expr_map_clear(rt, &st->infer_type_inf);
  lk_expr_map_clear(rt, &st->whnf_core_cache);
  lk_expr_map_clear(rt, &st->whnf_cache);
  lk_expr_map_clear(rt, &st->unfold_cache);
  lk_expr_pset_clear(rt, &st->defeq_success);
  lk_expr_pset_clear(rt, &st->defeq_failure);
}

extern \"C\" void lk_tc_state_destroy(LkTcState *st) {
  LkRuntime *rt = st->rt;
  lk_ngen_destroy(rt, &st->ngen);
  lk_expr_map_destroy(rt, &st->infer_type_chk);
  lk_expr_map_destroy(rt, &st->infer_type_inf);
  lk_expr_map_destroy(rt, &st->whnf_core_cache);
  lk_expr_map_destroy(rt, &st->whnf_cache);
  lk_expr_map_destroy(rt, &st->unfold_cache);
  lk_expr_pset_destroy(rt, &st->defeq_success);
  lk_expr_pset_destroy(rt, &st->defeq_failure);
  st->env = nullptr;
  st->env_ver = 0ULL;
}

extern \"C\" void lk_tc_init(
    LkTypeChecker *tc, LkTcState *st, u32 def_safety,
    u64 max_rec_depth, u64 fuel, lean::AccelHooks *hooks) {
  tc->st = st;
  lk_lctx_init(&tc->lctx, st->pool);
  tc->def_safety = def_safety;
  tc->eager_reduce = 0u;
  tc->lparams = 0ULL;
  tc->rec_depth = 0ULL;
  tc->max_rec_depth = (max_rec_depth == 0ULL) ? LK_TC_DEFAULT_MAX_REC_DEPTH : max_rec_depth;
  tc->fuel = (fuel == 0ULL) ? LK_TC_DEFAULT_FUEL : fuel;
  tc->diag.err = LK_ERR_OK;
  tc->diag.pad = 0u;
  tc->diag.expr1 = 0ULL;
  tc->diag.expr2 = 0ULL;
  tc->diag.name = 0ULL;
  tc->hooks = hooks;
  tc->nat_max_size = LK_NAT_MAX_SIZE;
}

extern \"C\" void lk_tc_clear_err(LkTypeChecker *tc) {
  LkRuntime *rt = tc->st->rt;
  u64 e1 = tc->diag.expr1;
  u64 e2 = tc->diag.expr2;
  u64 nm = tc->diag.name;
  tc->diag.err = LK_ERR_OK;
  tc->diag.expr1 = 0ULL;
  tc->diag.expr2 = 0ULL;
  tc->diag.name = 0ULL;
  if (e1 != 0ULL) { lk_dec(rt, e1); }
  if (e2 != 0ULL) { lk_dec(rt, e2); }
  if (nm != 0ULL) { lk_dec(rt, nm); }
}

extern \"C\" void lk_tc_set_err(LkTypeChecker *tc, u32 code, u64 e1, u64 e2, u64 nm) {
  if (tc->diag.err != LK_ERR_OK) {
    return;
  }
  tc->diag.err = code;
  if (e1 != 0ULL) {
    lk_inc(e1);
    tc->diag.expr1 = e1;
  }
  if (e2 != 0ULL) {
    lk_inc(e2);
    tc->diag.expr2 = e2;
  }
  if (nm != 0ULL) {
    lk_inc(nm);
    tc->diag.name = nm;
  }
}

extern \"C\" u32 lk_tc_has_err(LkTypeChecker *tc) {
  return (tc->diag.err != LK_ERR_OK) ? 1u : 0u;
}

extern \"C\" void lk_tc_destroy(LkTypeChecker *tc) {
  lk_tc_clear_err(tc);
  lk_lctx_destroy(tc->st->rt, &tc->lctx);
  tc->lparams = 0ULL;
  tc->hooks = nullptr;
}

/* Panelist 1 P1-6: detects BOTH `env->version` mutations and `st->env` pointer swaps! */
extern \"C\" void lk_tc_sync_env(LkTypeChecker *tc) {
  LkTcState *st = tc->st;
  LkEnv *env = st->env;
  u64 cur_ver = ((u64)env != 0ULL)
    ? (env->version ^ (((u64)env) * 0x9E3779B97F4A7C15ULL)) : 0ULL;
  if (cur_ver != st->env_ver) {
    lk_tc_state_clear_caches(st);
    st->env_ver = cur_ver;
  }
}

/* ---- 2. App-Spine, Constant-Name Predicates, & Literal/Level Helpers ---- */

extern \"C\" u64 lk_tc_mk_app_slice(
    LkRuntime *rt, u64 fn_owned, u64 *args, u64 start, u64 count) {
  u64 cur = fn_owned;
  u64 i = 0ULL;
  while (i < count) {
    u64 a = args[start + i];
    lk_inc(a);
    cur = lk_expr_mk_app(rt, cur, a);
    if (cur == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return cur;
}

/* Upstream `is_eager_reduce` (`type_checker.cpp:169-171 @ 6cb9bf8b09`): `eagerReduce _ _`. */
extern \"C\" u32 lk_tc_is_eager_reduce(u64 e) {
  if (lk_expr_get_app_num_args(e) != 2ULL) {
    return 0u;
  }
  u64 fn = lk_expr_get_app_fn(e);
  if (lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0u;
  }
  u64 nm = lk_ctor_get(fn, 0u);
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  if ((lk_ctor_get(nm, 0u) & LK_SCALAR_MASK) == 0ULL) {
    return 0u;
  }
  /* \"eagerReduce\" (11 bytes): \"eagerRed\" = 0x6465527265676165, \"uce\" = 0x00656375 */
  return lk_str_eq_u64_le(lk_ctor_get(nm, 1u), 11ULL,
    0x6465527265676165ULL, 0x0000000000656375ULL);
}

/* Matches `Expr.const `Bool.true _`. */
extern \"C\" u32 lk_tc_is_bool_true(u64 e) {
  if (lk_obj_tag(e) != LK_EXPR_CONST) {
    return 0u;
  }
  u64 nm = lk_ctor_get(e, 0u);
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  if (lk_name_is_str1(lk_ctor_get(nm, 0u), 4ULL, 0x000000006C6F6F42ULL) == 0u) {
    return 0u;
  }
  return lk_str_eq_u64_le(lk_ctor_get(nm, 1u), 4ULL, 0x0000000065757274ULL, 0ULL);
}

/* Returns `1u` for `Quot.mk`, `2u` for `Quot.lift`, `3u` for `Quot.ind`, else `0u`. */
extern \"C\" u32 lk_tc_is_quot_name(u64 nm) {
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  /* \"Quot\" = 0x746F7551 */
  if (lk_name_is_str1(lk_ctor_get(nm, 0u), 4ULL, 0x00000000746F7551ULL) == 0u) {
    return 0u;
  }
  u64 s = lk_ctor_get(nm, 1u);
  if (lk_str_eq_u64_le(s, 2ULL, 0x0000000000006B6DULL, 0ULL) != 0u) { return 1u; }
  if (lk_str_eq_u64_le(s, 4ULL, 0x000000007466696CULL, 0ULL) != 0u) { return 2u; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646E69ULL, 0ULL) != 0u) { return 3u; }
  return 0u;
}

/* Upstream `*g_dont_care` (`type_checker.cpp:1338 @ 6cb9bf8b09`): `Expr.const `dontcare []`. */
extern \"C\" u64 lk_tc_mk_dont_care(LkRuntime *rt) {
  /* \"dontcare\" = 0x65726163746E6F64 */
  return lk_mk_const_str1(rt, 8ULL, 0x65726163746E6F64ULL, lk_list_nil());
}

/* Upstream `to_proj_idx` (`type_checker.cpp:233-238 @ 6cb9bf8b09`): `UINT64_MAX` if large. */
extern \"C\" u64 lk_tc_to_proj_idx(u64 idx_nat) {
  if ((idx_nat & LK_SCALAR_MASK) == 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  return idx_nat >> 1ULL;
}

/* Upstream `is_nat_zero` (`type_checker.cpp:1072-1074 @ 6cb9bf8b09`). */
extern \"C\" u32 lk_tc_is_nat_zero(u64 e) {
  u32 t = lk_obj_tag(e);
  if (t == LK_EXPR_LIT) {
    u64 lit = lk_ctor_get(e, 0u);
    if (lk_obj_tag(lit) == LK_LIT_NAT && lk_ctor_get(lit, 0u) == 1ULL) {
      return 1u;
    }
    return 0u;
  }
  if (t == LK_EXPR_CONST) {
    if (lk_name_is_nat_op(lk_ctor_get(e, 0u)) == LK_NAT_OP_ZERO &&
        (lk_ctor_get(e, 1u) & LK_SCALAR_MASK) != 0ULL) {
      return 1u;
    }
  }
  return 0u;
}

/* Upstream `is_nat_succ` (`type_checker.cpp:1076-1088 @ 6cb9bf8b09`): owned pred or `0ULL`. */
extern \"C\" u64 lk_tc_is_nat_succ(LkTypeChecker *tc, u64 e) {
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u32 t = lk_obj_tag(e);
  if (t == LK_EXPR_LIT) {
    u64 lit = lk_ctor_get(e, 0u);
    if (lk_obj_tag(lit) == LK_LIT_NAT) {
      u64 val = lk_ctor_get(lit, 0u);
      if (val != 1ULL) {
        u64 pred = lk_nat_sub(rt, pool, val, 3ULL);
        if (pred == 0ULL) {
          lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
          return 0ULL;
        }
        u64 plit = lk_lit_mk_nat(rt, pred);
        if (plit == 0ULL) {
          lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
          return 0ULL;
        }
        u64 pe = lk_expr_mk_lit(rt, plit);
        if (pe == 0ULL) {
          lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
        }
        return pe;
      }
    }
    return 0ULL;
  }
  if (t == LK_EXPR_APP) {
    u64 fn = lk_ctor_get(e, 0u);
    if (lk_obj_tag(fn) == LK_EXPR_CONST &&
        lk_name_is_nat_op(lk_ctor_get(fn, 0u)) == LK_NAT_OP_SUCC &&
        (lk_ctor_get(fn, 1u) & LK_SCALAR_MASK) != 0ULL) {
      u64 arg = lk_ctor_get(e, 1u);
      lk_inc(arg);
      return arg;
    }
  }
  return 0ULL;
}

/* Upstream `is_def_eq(levels, levels)` (`type_checker.cpp:788-798 @ 6cb9bf8b09`): `0/1/2`. */
extern \"C\" u32 lk_tc_level_list_equiv(LkTypeChecker *tc, u64 ls1, u64 ls2) {
  LkRuntime *rt = tc->st->rt;
  BiPool *pool = tc->st->pool;
  u64 a = ls1;
  u64 b = ls2;
  while ((a & LK_SCALAR_MASK) == 0ULL && (b & LK_SCALAR_MASK) == 0ULL) {
    u32 eq = lk_level_is_equivalent(rt, pool, lk_list_head(a), lk_list_head(b));
    if (eq == LK_RES_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return LK_TC_ERR;
    }
    if (eq == 0u) {
      return LK_TC_FALSE;
    }
    a = lk_list_tail(a);
    b = lk_list_tail(b);
  }
  if ((a & LK_SCALAR_MASK) != 0ULL && (b & LK_SCALAR_MASK) != 0ULL) {
    return LK_TC_TRUE;
  }
  return LK_TC_FALSE;
}

/* Upstream `check_level` (`type_checker.cpp:85-91 @ 6cb9bf8b09`). Returns `1u` ok, `0u` err set.
   TCB-P0-2: calls cache-distrusting `lk_level_check_structural` rejecting `Level.mvar`, forged
   `Level.Data`, and undefined `Level.param`s even when `Level.Data == 0`! */
extern \"C\" u32 lk_tc_check_level(LkTypeChecker *tc, u64 l) {
  if (tc->lparams == 0ULL) {
    return 1u;
  }
  u64 undef = lk_level_check_structural(tc->st->rt, tc->st->pool, l, tc->lparams);
  if (undef == 0ULL) {
    return 1u;
  }
  if (undef == LK_LEVEL_STRUCT_OOM) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0u;
  }
  if (undef == LK_LEVEL_STRUCT_MVAR) {
    lk_tc_set_err(tc, LK_ERR_DECL_HAS_MVARS, 0ULL, 0ULL, 0ULL);
    return 0u;
  }
  if (undef == LK_LEVEL_STRUCT_BAD) {
    lk_tc_set_err(tc, LK_ERR_OTHER, 0ULL, 0ULL, 0ULL);
    return 0u;
  }
  lk_tc_set_err(tc, LK_ERR_OTHER, 0ULL, 0ULL, undef);
  return 0u;
}

/* Upstream `check_nat_size` (`type_checker.cpp:289-297 @ 6cb9bf8b09`). `1u` ok, `0u` err set. */
extern \"C\" u32 lk_tc_check_nat_size(LkTypeChecker *tc, u64 num_bytes) {
  if (num_bytes > tc->nat_max_size) {
    lk_tc_set_err(tc, LK_ERR_NAT_TOO_BIG, 0ULL, 0ULL, 0ULL);
    return 0u;
  }
  return 1u;
}

/* Upstream `get_count_arg` (`type_checker.cpp:299-306 @ 6cb9bf8b09`): `UINT64_MAX` on err. */
extern \"C\" u64 lk_tc_get_count_arg(LkTypeChecker *tc, u64 count_nat) {
  if ((count_nat & LK_SCALAR_MASK) == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_NAT_TOO_BIG, 0ULL, 0ULL, 0ULL);
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 v = count_nat >> 1ULL;
  if (v > LK_NAT_UINT_MAX) {
    lk_tc_set_err(tc, LK_ERR_NAT_TOO_BIG, 0ULL, 0ULL, 0ULL);
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  return v;
}

/* ---- 3. Delta Unfolding & Environment Structure Queries ---- */

/* Upstream `is_delta` (`type_checker.cpp:554-562 @ 6cb9bf8b09`): borrowed `ConstantInfo`/`0`. */
extern \"C\" u64 lk_tc_is_delta(LkTypeChecker *tc, u64 e) {
  u64 f = lk_expr_get_app_fn(e);
  if (lk_obj_tag(f) != LK_EXPR_CONST) {
    return 0ULL;
  }
  LkEnv *env = tc->st->env;
  if ((u64)env == 0ULL) {
    return 0ULL;
  }
  u64 ci = lk_env_find_rt(tc->st->rt, tc->st->pool, env, lk_ctor_get(f, 0u));
  if (ci == 0ULL) {
    return 0ULL;
  }
  if (lk_cinfo_has_value(ci, 0u) == 0u) {
    return 0ULL;
  }
  if (lk_list_length(lk_ctor_get(f, 1u)) != lk_cinfo_num_lparams(ci)) {
    return 0ULL;
  }
  return ci;
}

/* Upstream `unfold_definition_core` (`type_checker.cpp:564-585 @ 6cb9bf8b09`): `unfold_cache`. */
extern \"C\" u64 lk_tc_unfold_definition_core(LkTypeChecker *tc, u64 e) {
  if (lk_obj_tag(e) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 ci = lk_tc_is_delta(tc, e);
  if (ci == 0ULL) {
    return 0ULL;
  }
  LkTcState *st = tc->st;
  LkRuntime *rt = st->rt;
  BiPool *pool = st->pool;
  u64 us = lk_ctor_get(e, 1u);
  if ((us & LK_SCALAR_MASK) == 0ULL) {
    lk_tc_sync_env(tc);
    u64 hit = lk_expr_map_find(rt, pool, &st->unfold_cache, e);
    if (hit == LK_EMAP_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    if (hit != 0ULL) {
      lk_inc(hit);
      return hit;
    }
    u64 val = lk_cinfo_value_or_null(ci, 0u);
    u64 res = lk_expr_instantiate_lparams(rt, pool, val, lk_cinfo_lparams(ci), us);
    if (res == 0ULL) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    u32 ins = lk_expr_map_insert(rt, pool, &st->unfold_cache, e, res);
    if (ins == 2u) {
      lk_dec(rt, res);
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
      return 0ULL;
    }
    return res;
  }
  u64 val = lk_cinfo_value_or_null(ci, 0u);
  lk_inc(val);
  return val;
}

/* Upstream `unfold_definition` (`type_checker.cpp:588-601 @ 6cb9bf8b09`). */
extern \"C\" u64 lk_tc_unfold_definition(LkTypeChecker *tc, u64 e) {
  if (lk_obj_tag(e) == LK_EXPR_APP) {
    u64 f0 = lk_expr_get_app_fn(e);
    u64 f = lk_tc_unfold_definition_core(tc, f0);
    if (f == 0ULL) {
      return 0ULL;
    }
    LkRuntime *rt = tc->st->rt;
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

/* Upstream `has_eta` (`inductive.cpp:28-33 @ 6cb9bf8b09`): `0/1` or `LK_TC_ERR (2u)` (`P1-06`). */
extern \"C\" u32 lk_tc_has_eta(LkTypeChecker *tc, u64 decl_name) {
  LkEnv *env = tc->st->env;
  if ((u64)env == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, 0ULL, 0ULL, decl_name);
    return LK_TC_ERR;
  }
  u64 ci = lk_env_find_rt(tc->st->rt, tc->st->pool, env, decl_name);
  if (ci == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_UNKNOWN_CONSTANT, 0ULL, 0ULL, decl_name);
    return LK_TC_ERR;
  }
  if (lk_cinfo_is_induct(ci) == 0u) {
    return 0u;
  }
  return lk_induct_val_has_eta(lk_cinfo_val(ci));
}

/* Upstream `is_constructor_app` (`inductive.cpp:41-48 @ 6cb9bf8b09`). */
extern \"C\" u32 lk_tc_is_constructor_app(LkTypeChecker *tc, u64 e) {
  u64 fn = lk_expr_get_app_fn(e);
  if (lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0u;
  }
  LkEnv *env = tc->st->env;
  if ((u64)env == 0ULL) {
    return 0u;
  }
  u64 ci = lk_env_find_rt(tc->st->rt, tc->st->pool, env, lk_ctor_get(fn, 0u));
  if (ci == 0ULL) {
    return 0u;
  }
  return lk_cinfo_is_ctor(ci);
}

/* Upstream `get_first_cnstr(inductive_val)` (`inductive.cpp:68-74 @ 6cb9bf8b09`); C ABI accepts
   inductive `d_name`, looks up via `lk_env_find_rt`, and returns borrowed ctor `Name` or `0`. */
extern \"C\" u64 lk_tc_get_first_cnstr(LkTypeChecker *tc, u64 d_name) {
  LkEnv *env = tc->st->env;
  if ((u64)env == 0ULL) {
    return 0ULL;
  }
  u64 ci = lk_env_find_rt(tc->st->rt, tc->st->pool, env, d_name);
  if (ci == 0ULL || lk_cinfo_is_induct(ci) == 0u) {
    return 0ULL;
  }
  u64 ctors = lk_induct_val_ctors(lk_cinfo_val(ci));
  if ((ctors & LK_SCALAR_MASK) != 0ULL) {
    return 0ULL;
  }
  return lk_list_head(ctors);
}

/* Upstream `get_rec_rule_for` (`inductive.cpp:99-107 @ 6cb9bf8b09`): borrowed rule or `0ULL`. */
extern \"C\" u64 lk_tc_get_rec_rule_for(LkTypeChecker *tc, u64 rec_val, u64 major) {
  u64 fn = lk_expr_get_app_fn(major);
  if (lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 fn_nm = lk_ctor_get(fn, 0u);
  BiPool *pool = tc->st->pool;
  u64 rules = lk_rec_val_rules(rec_val);
  while ((rules & LK_SCALAR_MASK) == 0ULL) {
    u64 rule = lk_list_head(rules);
    if (lk_name_eq(pool, lk_rec_rule_ctor(rule), fn_nm) != 0u) {
      return rule;
    }
    rules = lk_list_tail(rules);
  }
  return 0ULL;
}
"

-- Live Mode-V `AccelHook` dispatch (`realFnPtr := true`, bridges `LkTypeChecker` to
-- `lk_cpp0_try_reduce_accel_gated` with `LK_WHNF_FLAG_DELTA` at `whnf` entry).
lk_cpp0! lkTcAccelLiveSrc "
#include \"lk_tc_engine.hpp\"

extern \"C\" u64 lk_tc_accel_dispatch(LkTypeChecker *tc, u64 e) {
  lean::AccelHooks *hooks = tc->hooks;
  if ((u64)hooks == 0ULL) {
    return 0ULL;
  }
  lean::AccelReduceCb cb = hooks->accel_cb;
  if (cb == nullptr || hooks->wp_mode_enabled == 0u || hooks->in_accel_hook != 0u) {
    return 0ULL;
  }
  if (e == 0ULL || lk_is_scalar(e) != 0u || lk_obj_tag(e) != LK_EXPR_APP ||
      lk_expr_is_ground(e) == 0u) {
    hooks->rejected = hooks->rejected + 1ULL;
    return 0ULL;
  }
  LkRuntime *rt = tc->st->rt;
  u64 raw = c0_mheap_malloc(&rt->mh, 96ULL);
  if (raw == 0ULL) {
    lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    return 0ULL;
  }
  LkWhnfCtx *wctx = (LkWhnfCtx *)raw;
  wctx->env = tc->st->env;
  wctx->whnf_cache.entries = nullptr;
  wctx->whnf_cache.cap = 0ULL;
  wctx->whnf_cache.len = 0ULL;
  wctx->defeq_cache.entries = nullptr;
  wctx->defeq_cache.cap = 0ULL;
  wctx->defeq_cache.len = 0ULL;
  wctx->fuel = tc->fuel;
  wctx->last_err = LK_WHNF_ERR_OK;
  wctx->use_cache = 0u;
  wctx->proof_irrel_ok = 1u;
  wctx->cached_pi = 1u;
  wctx->cached_env = tc->st->env;
  wctx->cached_ver = ((u64)tc->st->env != 0ULL) ? tc->st->env->version : 0ULL;
  u64 r = lk_cpp0_try_reduce_accel_gated(rt, wctx, hooks, e, LK_WHNF_FLAG_DELTA);
  tc->fuel = wctx->fuel;
  u32 werr = wctx->last_err;
  c0_mheap_free(&rt->mh, raw);
  if (werr != LK_WHNF_ERR_OK) {
    if (r != 0ULL) {
      lk_dec(rt, r);
    }
    if (werr == LK_WHNF_ERR_OOM) {
      lk_tc_set_err(tc, LK_ERR_OOM, 0ULL, 0ULL, 0ULL);
    } else if (werr == LK_WHNF_ERR_NAT_TOO_BIG) {
      lk_tc_set_err(tc, LK_ERR_NAT_TOO_BIG, 0ULL, 0ULL, 0ULL);
    } else {
      lk_tc_set_err(tc, LK_ERR_FUEL, 0ULL, 0ULL, 0ULL);
    }
    return 0ULL;
  }
  return r;
}
"

-- Pure 0-`callInd` `lk_tc_accel_dispatch` stub for closed `MainLinkSccAuto` & `FlatInterp`.
lk_cpp0! lkTcAccelNoopSrc "
#include \"lk_tc_engine.hpp\"

extern \"C\" u64 lk_tc_accel_dispatch_noop(LkTypeChecker *tc, u64 e) {
  if ((u64)tc == 0ULL || e == 0ULL) {
    return 0ULL;
  }
  return 0ULL;
}
"

/-- All `34` acyclic `TypeChecker/State` helper functions (`0` `callInd`). -/
@[expose] def lkTcState_fns : List Fn :=
  lkTcStateSrc_fns

/-- Live Mode-V `lk_tc_accel_dispatch` function (delegates to `lk_cpp0_try_reduce_accel_gated`). -/
@[expose] def lkTcAccelLive_fns : List Fn :=
  lkTcAccelLiveSrc_fns

/-- 0-`callInd` `lk_tc_accel_dispatch` function renamed to `"lk_tc_accel_dispatch"` for closed
`MainLinkSccAuto` / `FlatInterp` / `FastInterp` linking. -/
@[expose] def lkTcAccelNoopAsDispatch : Fn :=
  { lk_tc_accel_dispatch_noop with name := "lk_tc_accel_dispatch" }

end

#guard lkTcState_fns.length == 34
#guard lkTcState_fns.all (fun f => f.as.length <= 6)
#guard lkTcAccelLive_fns.length == 1
#guard lkTcAccelNoopAsDispatch.as.length == 2

public section

theorem lkTcState_fns_wf : ∀ f ∈ lkTcState_fns, f.Wf :=
  lkTcStateSrc_fns_wf

theorem lkTcAccelLive_fns_wf : ∀ f ∈ lkTcAccelLive_fns, f.Wf :=
  lkTcAccelLiveSrc_fns_wf

theorem lkTcAccelNoopAsDispatch_wf : lkTcAccelNoopAsDispatch.Wf :=
  lk_tc_accel_dispatch_noop_wf

end

private theorem lkTcState_std3_bundle : True := by
  let _ := @lkTcState_fns_wf
  let _ := @lkTcAccelLive_fns_wf
  let _ := @lkTcAccelNoopAsDispatch_wf
  trivial

#assert_std3 lkTcState_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.State
