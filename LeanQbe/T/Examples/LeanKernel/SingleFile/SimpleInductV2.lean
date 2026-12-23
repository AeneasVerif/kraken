/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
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
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B Single Non-Nested Phase-1 Inductive Handler (`SingleFile/SimpleInductV2`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `0` `stackalloc`, `<= 6` args, `0` `.exit`, `0`
`maxHeartbeats`, `0` `sorry`, **ZERO dependency on Layer-3a `Env/Inductive*` /
`Env/InductiveNested*`**) self-contained C++0 Phase-1 inductive checker for Option-B `KernelV2`:

1. **Explicit Finite Stack-Safe TC Bounds (`LK_SF_V2_MAX_REC_DEPTH = 64`, `LK_SF_V2_FUEL = 128`):**
   - `lk_sf_v2_alloc_tc` clamps `0` or out-of-range budgets to `(64, 128)`, matching `MR 118`
     (`minFloor + 26 * (128 + 1) * 1024 <= sccB` inside the `8 MiB` x86-64 stack budget).
2. **Strict Single Non-Nested Phase-1 Inductive Acceptance (`lk_sf_v2_ad_add_inductive`):**
   - Rejects mutual (`ntypes != 1`), unsafe (`is_unsafe != 0`), oversized (`nparams > 16`,
     `nindices > 16`, `nctors > 64`, `nfields > 64`), nested, non-positive, non-uniform,
     index-occurring, duplicate-name/lparam, universe-too-big, and invalid-flag inductives with
     `rc != 0`, atomic rollback (`lk_env_erase`), and `0` leaked `live_objs`.
   - Accepts all valid single non-nested Phase-1 inductives (including all `6` `bs_kissat`
     inductives `False`, `Nat`, `String`, `ByteArray`, `Eq.{u}`, 4-index `NativeBinWp`, plus
     `nb4` `Qbe3WpSing`, `Prod`, `Res`, and general user single non-nested inductives) and builds
     exact Lean `4.38.0` `.inductInfo`, `.ctorInfo`, and `.recInfo` (with full recursor rules and
     defensive recursor self-check) using ONLY Layer-1 `lkSfRtLiveMod` + Layer-2
     `lkSfTcEngineSccMod` functions!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.SimpleInductV2 leaked arch imports: {arch.toList}"

public section

/-! ## 1. C++0 ABI Header (`lk_sf_v2_ind.hpp`) -/

cpp0_header! "lk_sf_v2_ind.hpp" "
#ifndef LK_SF_V2_IND_HPP
#define LK_SF_V2_IND_HPP

#include \"lk_single_file.hpp\"

/* Explicit finite stack-safe Option-B TypeChecker budgets (MR 118). */
#define LK_SF_V2_MAX_REC_DEPTH  64ULL
#define LK_SF_V2_FUEL           128ULL
#define LK_SF_V2_MAX_EXPR_DEPTH 64ULL

/* Static single-inductive structural capacities (0 dynamic realloc, 0 stackalloc). */
#define LK_V2_IND_MAX_PARAMS    16ULL
#define LK_V2_IND_MAX_INDICES   16ULL
#define LK_V2_IND_MAX_ARGS      32ULL
#define LK_V2_IND_MAX_CTORS     64ULL
#define LK_V2_IND_MAX_FIELDS    64ULL
#define LK_V2_IND_MAX_XS        32ULL
#define LK_V2_IND_MAX_ADDED     68ULL
#define LK_V2_IND_DFS_CAP       512ULL

/* Kernel error codes matching `Env/AddDecl` (`KernelErr`). */
#define LK_V2_AD_OK             0u
#define LK_V2_AD_ALREADY_DECL   2u
#define LK_V2_AD_DUP_UNIV       4u
#define LK_V2_AD_TYPE_EXPECTED  7u
#define LK_V2_AD_OTHER          13u
#define LK_V2_AD_OOM            15u

#define LK_V2_ENV_OK            0u
#define LK_V2_ENV_DUP           1u
#define LK_V2_RES_OOM           2u

/* Flat heap-allocated state for single non-nested Phase-1 inductive checking. */
struct LkSimpleIndSt {
  LkRuntime        *rt;
  BiPool           *pool;
  LkEnv            *env;
  LkTcState        *tc_st;
  lean::AccelHooks *hooks;
  u64               lparams;
  u64               nparams;
  u64               ind_type;
  u64               ind_name;
  u64               orig_ty;
  u64               ctors;
  u64               nctors;
  u64               levels;
  u64               ind_const;
  u64               result_level;
  u64               elim_level;
  u64               rec_name;
  u32               is_not_zero;
  u32               is_impred;
  u32               is_k;
  u32               has_projs;
  u32               has_eta;
  u32               has_large_elim;
  u32               is_rec;
  u32               tmp_err;
  LkLocalCtx        lctx;
  LkNameGen         ngen;
  u64               n_params_init;
  u64               nindices;
  u64               n_indices_init;
  u64               m_major;
  u64               m_C;
  u64               nminors;
  u64               n_added;
  u64               tmp_fvar;
  u64               params[16];
  u64               indices[16];
  u64               minors[64];
  u64               added[68];
  u64               seen_ctors[64];
  u64               tmp_args[32];
  u64               tmp_idxs[16];
  u64               u_idxs[16];
  u64               b_u[64];
  u64               u_vec[64];
  u64               v_vec[64];
  u64               xs[32];
  u64               rules_arr[64];
  LkSfCtx           tc_ctx;
};

static_assert(offsetof(LkSimpleIndSt, rt) == 0ULL, \"LkSimpleIndSt.rt\");
static_assert(offsetof(LkSimpleIndSt, lctx) == 168ULL, \"LkSimpleIndSt.lctx\");
static_assert(offsetof(LkSimpleIndSt, ngen) == 192ULL, \"LkSimpleIndSt.ngen\");

/* Layer-1 (`lkSfRtLiveMod`) prototypes not declared in `lk_tc_engine.hpp`. */
extern \"C\" {
  u64 lk_name_anon(void);
  u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
  u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
  u64 lk_name_append_after(LkRuntime *rt, u64 n, u64 suffix_str);
  u64 lk_name_append_index_after(LkRuntime *rt, u64 n, u64 idx);
  u64 lk_name_replace_prefix(LkRuntime *rt, BiPool *pool, u64 n, u64 prefix, u64 new_prefix);
  u64 lk_mk_rec_name(LkRuntime *rt, u64 decl_name);
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_list_len(u64 l);
  u64 lk_level_zero(void);
  u64 lk_level_mk_param(LkRuntime *rt, u64 name);
  u32 lk_level_is_never_zero(LkRuntime *rt, u64 u);
  u32 lk_level_is_geq(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
  u64 lk_level_lparams_to_levels(LkRuntime *rt, u64 lparams);
  u32 lk_expr_has_mvar(u64 e);
  u32 lk_expr_check_structural(LkRuntime *rt, u64 e);
  u64 lk_expr_infer_implicit(LkRuntime *rt, u64 e, u32 strict);
  u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
  u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
  u64 lk_induct_val_mk(LkRuntime *rt, u64 cv, u64 np, u64 ni, u64 all, u64 ctors);
  u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags);
  u64 lk_ctor_val_mk(LkRuntime *rt, u64 cv, u64 ind, u64 cidx, u64 np, u64 nf);
  u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe);
  u64 lk_rec_rule_mk(LkRuntime *rt, u64 ctor, u64 nfields, u64 rhs);
  u64 lk_rec_val_mk(LkRuntime *rt, u64 cv, u64 all, u64 np, u64 ni, u64 nm);
  u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nmin, u64 rules, u32 flags);
  u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v);
  u64 lk_ctor_decl_name(u64 cd);
  u64 lk_ctor_decl_type(u64 cd);
  u64 lk_indtype_name(u64 it);
  u64 lk_indtype_type(u64 it);
  u64 lk_indtype_ctors(u64 it);
  u32 lk_indtype_is_impredicative(u64 it);
  u32 lk_indtype_is_k(u64 it);
  u32 lk_indtype_has_projections(u64 it);
  u32 lk_indtype_has_eta(u64 it);
  u32 lk_indtype_has_large_elim(u64 it);
  u32 lk_decl_kind(u64 d);
  u32 lk_decl_is_unsafe_induct(u64 d);
  u64 lk_decl_induct_lparams(u64 d);
  u64 lk_decl_induct_nparams(u64 d);
  u64 lk_decl_induct_types(u64 d);
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_update_clean_induct_block(
      LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *names, u64 num_names);
  u64 lk_lctx_find_decl(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_lctx_get_type(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_ldecl_user_name(u64 d);
}

#endif
"

/-! ## 2. V2 Sync & Stack-Safe TC Allocation Helpers (ZERO Layer-3a Dependency!) -/

lk_cpp0! lkSfV2SyncSrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err) {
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

extern \"C\" void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env) {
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

/* Always enforces explicit finite Option-B stack-safe TC budgets:
   `max_rec_depth in [1, 64]` and `fuel in [1, 128]`. */
extern \"C\" LkTypeChecker * lk_sf_v2_alloc_tc(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  LkTcState *st = ctx->st;
  lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  u64 max_rd = ctx->max_rec_depth;
  if (max_rd == 0ULL || max_rd > LK_SF_V2_MAX_REC_DEPTH) {
    max_rd = LK_SF_V2_MAX_REC_DEPTH;
  }
  u64 fuel = ctx->fuel;
  if (fuel == 0ULL || fuel > LK_SF_V2_FUEL) {
    fuel = LK_SF_V2_FUEL;
  }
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

extern \"C\" void lk_sf_v2_free_tc(LkTypeChecker *tc) {
  if ((u64)tc == 0ULL) {
    return;
  }
  LkRuntime *rt = tc->st->rt;
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, (u64)tc);
}
"

/-! ## 3. Pure Single-Inductive Helpers & Direct Layer-2 TC Wrappers -/

lk_cpp0! lkSfV2IndHelperSrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" {
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  LkTypeChecker * lk_sf_v2_alloc_tc(LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
}

extern \"C\" void lk_v2_ind_dec_arr(LkRuntime *rt, u64 *arr, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    u64 o = arr[i];
    arr[i] = 0ULL;
    if (o != 0ULL) { lk_dec(rt, o); }
    i = i + 1ULL;
  }
}

extern \"C\" u64 lk_v2_ind_mk_short_str(LkRuntime *rt, u64 w_le, u64 len) {
  u64 s = lk_alloc_string(rt, len + 1ULL, len + 1ULL, len);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  u64 i = 0ULL;
  while (i < len) {
    d[i] = (u8)((w_le >> (i << 3ULL)) & 0xFFULL);
    i = i + 1ULL;
  }
  d[len] = 0u;
  return s;
}

extern \"C\" u64 lk_v2_ind_mk_short_name(LkRuntime *rt, u64 w_le, u64 len) {
  u64 s = lk_v2_ind_mk_short_str(rt, w_le, len);
  if (s == 0ULL) { return 0ULL; }
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u32 lk_v2_ind_name_in_list(BiPool *pool, u64 xs, u64 target) {
  while (lk_is_scalar(xs) == 0u) {
    if (lk_name_eq(pool, lk_ctor_get(xs, 0u), target) != 0u) { return 1u; }
    xs = lk_ctor_get(xs, 1u);
  }
  return 0u;
}

extern \"C\" u32 lk_v2_ind_check_dup_lparams(BiPool *pool, u64 lparams) {
  u64 cur = lparams;
  while (lk_is_scalar(cur) == 0u) {
    u64 p = lk_ctor_get(cur, 0u);
    u64 tl = lk_ctor_get(cur, 1u);
    if (lk_v2_ind_name_in_list(pool, tl, p) != 0u) { return LK_V2_AD_DUP_UNIV; }
    cur = tl;
  }
  return LK_V2_AD_OK;
}

extern \"C\" u32 lk_v2_ind_check_no_mvar_fvar(u64 e) {
  if (e == 0ULL || lk_is_scalar(e) != 0u) { return LK_V2_AD_OTHER; }
  u64 hdr = *(u64 *)e;
  u32 tag = (u32)(hdr >> 56ULL);
  if (tag == LK_EXPR_MVAR || tag == LK_EXPR_FVAR || tag > LK_EXPR_PROJ) {
    return LK_V2_AD_OTHER;
  }
  u64 cs = (hdr >> 32ULL) & 0xFFFFULL;
  u64 no = (hdr >> 48ULL) & 255ULL;
  if (cs < 16ULL + (no << 3ULL)) { return LK_V2_AD_OTHER; }
  if (lk_expr_has_mvar(e) != 0u || lk_expr_has_fvar(e) != 0u) { return LK_V2_AD_OTHER; }
  return LK_V2_AD_OK;
}

extern \"C\" u64 lk_v2_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args) {
  u64 acc = fn_owned;
  u64 i = 0ULL;
  while (i < n) {
    u64 a = args[i];
    lk_inc(a);
    acc = lk_expr_mk_app(rt, acc, a);
    if (acc == 0ULL) { return 0ULL; }
    i = i + 1ULL;
  }
  return acc;
}

/* Iterative DFS checking whether `Expr.const ind_name _` occurs anywhere in `e`.
   Returns `0u` (absent), `1u` (present), or `2u` (OOM / DFS cap exceeded). */
extern \"C\" u32 lk_v2_ind_has_occ(LkRuntime *rt, BiPool *pool, u64 ind_name, u64 e) {
  if (e == 0ULL || lk_is_scalar(e) != 0u) { return 0u; }
  u64 raw = c0_mheap_malloc(&rt->mh, LK_V2_IND_DFS_CAP << 3ULL);
  if (raw == 0ULL) { return LK_V2_RES_OOM; }
  u64 *stk = (u64 *)raw;
  u64 sp = 1ULL;
  stk[0ULL] = e;
  u32 res = 0u;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 cur = stk[sp];
    if (cur == 0ULL || lk_is_scalar(cur) != 0u) { continue; }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_CONST) {
      if (lk_name_eq(pool, lk_ctor_get(cur, 0u), ind_name) != 0u) {
        res = 1u;
        break;
      }
    } else if (tag == LK_EXPR_APP) {
      if (sp + 2ULL > LK_V2_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 0u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 1u);
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      if (sp + 2ULL > LK_V2_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 1u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 2u);
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LETE) {
      if (sp + 3ULL > LK_V2_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 1u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 2u);
      stk[sp + 2ULL] = lk_ctor_get(cur, 3u);
      sp = sp + 3ULL;
    } else if (tag == LK_EXPR_MDATA) {
      if (sp + 1ULL > LK_V2_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 1u);
      sp = sp + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      if (sp + 1ULL > LK_V2_IND_DFS_CAP) { res = LK_V2_RES_OOM; break; }
      stk[sp] = lk_ctor_get(cur, 2u);
      sp = sp + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, raw);
  return res;
}

/* Direct Layer-2 TC wrappers (`0` `callInd`, always explicit `(64, 128)` bounds). */
extern \"C\" u64 lk_v2_ind_tc_whnf(LkSimpleIndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v2_alloc_tc(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_whnf(tc, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v2_ind_tc_infer(LkSimpleIndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v2_alloc_tc(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_infer(tc, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v2_ind_tc_check(LkSimpleIndSt *st, u64 e, u64 lparams) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v2_alloc_tc(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v2_ind_tc_ensure_sort(LkSimpleIndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v2_alloc_tc(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, e, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_TYPE_EXPECTED;
    return 0ULL;
  }
  return r;
}

extern \"C\" u32 lk_v2_ind_tc_is_def_eq(LkSimpleIndSt *st, u64 t, u64 s) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v2_alloc_tc(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0u; }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == LK_TC_ERR || te != LK_ERR_OK) {
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0u;
  }
  return (r == LK_TC_TRUE) ? 1u : 0u;
}

extern \"C\" u64 lk_v2_ind_mk_local_for(LkSimpleIndSt *st, u64 pi_expr) {
  u64 uname = lk_ctor_get(pi_expr, 0u);
  u64 dom = lk_ctor_get(pi_expr, 1u);
  u32 bi = lk_expr_binder_info(pi_expr);
  return lk_lctx_mk_cdecl_fresh(st->rt, &st->lctx, &st->ngen, uname, dom, bi);
}

/* Check `t` is exact `I params[0..nparams) idx[0..nindices)` with no `I` in `idx`.
   If `out_idxs != 0`, stores borrowed `idx[0..nindices)` into `out_idxs`.
   Returns `1u` valid, `0u` invalid, `2u` OOM. */
extern \"C\" u32 lk_v2_ind_is_valid_app(LkSimpleIndSt *st, u64 t, u64 *out_idxs) {
  u64 need = st->nparams + st->nindices;
  u64 cur = t;
  u64 cnt = 0ULL;
  while (lk_is_scalar(cur) == 0u && lk_obj_tag(cur) == LK_EXPR_APP) {
    if (cnt >= LK_V2_IND_MAX_ARGS) { return 0u; }
    st->tmp_args[cnt] = lk_ctor_get(cur, 1u);
    cnt = cnt + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  if (cnt != need) { return 0u; }
  u64 lo = 0ULL;
  u64 hi = cnt;
  while (lo + 1ULL < hi) {
    hi = hi - 1ULL;
    u64 sw = st->tmp_args[lo];
    st->tmp_args[lo] = st->tmp_args[hi];
    st->tmp_args[hi] = sw;
    lo = lo + 1ULL;
  }
  u32 heq = lk_expr_eqv(st->rt, st->pool, cur, st->ind_const);
  if (heq == LK_V2_RES_OOM) { return LK_V2_RES_OOM; }
  if (heq == 0u) { return 0u; }
  u64 i = 0ULL;
  while (i < st->nparams) {
    u32 peq = lk_expr_eqv(st->rt, st->pool, st->params[i], st->tmp_args[i]);
    if (peq == LK_V2_RES_OOM) { return LK_V2_RES_OOM; }
    if (peq == 0u) { return 0u; }
    i = i + 1ULL;
  }
  while (i < cnt) {
    u32 ho = lk_v2_ind_has_occ(st->rt, st->pool, st->ind_name, st->tmp_args[i]);
    if (ho == LK_V2_RES_OOM) { return LK_V2_RES_OOM; }
    if (ho != 0u) { return 0u; }
    if ((u64)out_idxs != 0ULL) { out_idxs[i - st->nparams] = st->tmp_args[i]; }
    i = i + 1ULL;
  }
  return 1u;
}

/* Strict positivity & non-nestedness check: rejects negative AND nested occurrences of `I`. */
extern \"C\" u32 lk_v2_ind_check_positivity(LkSimpleIndSt *st, u64 t) {
  LkRuntime *rt = st->rt;
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  lk_inc(t);
  u64 cur = t;
  u32 rc = LK_V2_AD_OK;
  u64 steps = 0ULL;
  while (steps < 256ULL) {
    u64 w = lk_v2_ind_tc_whnf(st, cur);
    lk_dec(rt, cur);
    if (w == 0ULL) { cur = 0ULL; rc = st->tmp_err; break; }
    cur = w;
    u32 ho = lk_v2_ind_has_occ(rt, st->pool, st->ind_name, cur);
    if (ho == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; break; }
    if (ho == 0u) { rc = LK_V2_AD_OK; break; }
    if (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
      u32 dho = lk_v2_ind_has_occ(rt, st->pool, st->ind_name, lk_ctor_get(cur, 1u));
      if (dho == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; break; }
      if (dho != 0u) { rc = LK_V2_AD_OTHER; break; }
      u64 loc = lk_v2_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
      lk_dec(rt, loc);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
      steps = steps + 1ULL;
    } else {
      u32 vid = lk_v2_ind_is_valid_app(st, cur, (u64 *)0ULL);
      if (vid == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
      else if (vid == 0u) { rc = LK_V2_AD_OTHER; }
      break;
    }
  }
  if (steps >= 256ULL && rc == LK_V2_AD_OK) { rc = LK_V2_AD_OTHER; }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  return rc;
}

extern \"C\" u32 lk_v2_ind_is_rec_arg(LkSimpleIndSt *st, u64 t) {
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  u64 cur = lk_v2_ind_tc_whnf(st, t);
  if (cur == 0ULL) {
    u64 old_h = st->lctx.head;
    st->lctx.head = saved_head;
    st->lctx.num_indices = saved_num;
    lk_dec(rt, old_h);
    return 0u;
  }
  u64 steps = 0ULL;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && steps < 256ULL) {
    u64 loc = lk_v2_ind_mk_local_for(st, cur);
    if (loc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; break; }
    u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
    lk_dec(rt, loc);
    lk_dec(rt, cur);
    if (inst == 0ULL) { cur = 0ULL; st->tmp_err = LK_V2_AD_OOM; break; }
    cur = lk_v2_ind_tc_whnf(st, inst);
    lk_dec(rt, inst);
    if (cur == 0ULL) { break; }
    steps = steps + 1ULL;
  }
  u32 ret = 0u;
  if (st->tmp_err == LK_V2_AD_OK && cur != 0ULL && steps < 256ULL) {
    u32 vid = lk_v2_ind_is_valid_app(st, cur, (u64 *)0ULL);
    if (vid == LK_V2_RES_OOM) { st->tmp_err = LK_V2_AD_OOM; }
    else { ret = vid; }
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  return ret;
}
"

/-! ## 4. Steps 1-4: Validation & Induct/Ctor Declaration -/

lk_cpp0! lkSfV2IndCheckSrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" {
  void lk_v2_ind_dec_arr(LkRuntime *rt, u64 *arr, u64 n);
  u64 lk_v2_ind_mk_short_str(LkRuntime *rt, u64 w_le, u64 len);
  u64 lk_v2_ind_mk_short_name(LkRuntime *rt, u64 w_le, u64 len);
  u32 lk_v2_ind_name_in_list(BiPool *pool, u64 xs, u64 target);
  u32 lk_v2_ind_check_dup_lparams(BiPool *pool, u64 lparams);
  u32 lk_v2_ind_check_no_mvar_fvar(u64 e);
  u64 lk_v2_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u32 lk_v2_ind_has_occ(LkRuntime *rt, BiPool *pool, u64 ind_name, u64 e);
  u64 lk_v2_ind_tc_whnf(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_infer(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_check(LkSimpleIndSt *st, u64 e, u64 lparams);
  u64 lk_v2_ind_tc_ensure_sort(LkSimpleIndSt *st, u64 e);
  u32 lk_v2_ind_tc_is_def_eq(LkSimpleIndSt *st, u64 t, u64 s);
  u64 lk_v2_ind_mk_local_for(LkSimpleIndSt *st, u64 pi_expr);
  u32 lk_v2_ind_is_valid_app(LkSimpleIndSt *st, u64 t, u64 *out_idxs);
  u32 lk_v2_ind_check_positivity(LkSimpleIndSt *st, u64 t);
  u32 lk_v2_ind_is_rec_arg(LkSimpleIndSt *st, u64 t);
}

extern \"C\" void lk_v2_ind_destroy(LkSimpleIndSt *st, u32 do_rollback) {
  LkRuntime *rt = st->rt;
  if (do_rollback != 0u) {
    u64 k = st->n_added;
    while (k > 0ULL) {
      k = k - 1ULL;
      (void)lk_env_erase(rt, st->pool, st->env, st->added[k]);
    }
  }
  lk_v2_ind_dec_arr(rt, st->minors, st->nminors);
  lk_v2_ind_dec_arr(rt, st->indices, st->n_indices_init);
  lk_v2_ind_dec_arr(rt, st->params, st->n_params_init);
  if (st->m_C != 0ULL) { lk_dec(rt, st->m_C); }
  if (st->m_major != 0ULL) { lk_dec(rt, st->m_major); }
  if (st->rec_name != 0ULL) { lk_dec(rt, st->rec_name); }
  if (st->elim_level != 0ULL) { lk_dec(rt, st->elim_level); }
  if (st->result_level != 0ULL) { lk_dec(rt, st->result_level); }
  if (st->ind_const != 0ULL) { lk_dec(rt, st->ind_const); }
  if (st->levels != 0ULL) { lk_dec(rt, st->levels); }
  lk_lctx_destroy(rt, &st->lctx);
  lk_ngen_destroy(rt, &st->ngen);
  c0_mheap_free(&rt->mh, (u64)st);
}

extern \"C\" u32 lk_v2_ind_add_const(LkSimpleIndSt *st, u64 ci, u64 nm) {
  if (st->n_added >= LK_V2_IND_MAX_ADDED) { return LK_V2_AD_OTHER; }
  u32 arc = lk_env_add_const(st->rt, st->pool, st->env, ci);
  if (arc == LK_V2_ENV_DUP) { return LK_V2_AD_ALREADY_DECL; }
  if (arc != LK_V2_ENV_OK) { return LK_V2_AD_OOM; }
  st->added[st->n_added] = nm;
  st->n_added = st->n_added + 1ULL;
  return LK_V2_AD_OK;
}

/* Step 1: Validate inductive name, type, parameters, indices, result sort, and `ind_const`. */
extern \"C\" u32 lk_v2_ind_check_type(LkSimpleIndSt *st) {
  LkRuntime *rt = st->rt;
  if (lk_env_contains(st->pool, st->env, st->ind_name) != 0u) { return LK_V2_AD_ALREADY_DECL; }
  u64 rnm = lk_mk_rec_name(rt, st->ind_name);
  if (rnm == 0ULL) { return LK_V2_AD_OOM; }
  st->rec_name = rnm;
  if (lk_env_contains(st->pool, st->env, rnm) != 0u) { return LK_V2_AD_ALREADY_DECL; }
  u32 sr = lk_expr_check_structural(rt, st->orig_ty);
  if (sr != 0u) { return (sr == 15u) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
  if (lk_expr_has_loose_bvars(st->orig_ty) != 0u) { return LK_V2_AD_OTHER; }
  u32 nf = lk_v2_ind_check_no_mvar_fvar(st->orig_ty);
  if (nf != LK_V2_AD_OK) { return nf; }
  u64 chk = lk_v2_ind_tc_check(st, st->orig_ty, st->lparams);
  if (chk == 0ULL) { return st->tmp_err; }
  lk_dec(rt, chk);
  u64 lvls = lk_level_lparams_to_levels(rt, st->lparams);
  if (lvls == 0ULL) { return LK_V2_AD_OOM; }
  st->levels = lvls;
  u64 cur = lk_v2_ind_tc_whnf(st, st->orig_ty);
  if (cur == 0ULL) { return st->tmp_err; }
  u64 i = 0ULL;
  u64 nidx = 0ULL;
  u64 saved_head = 0ULL;
  u64 saved_num = 0ULL;
  u32 have_saved = 0u;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
    if (i < st->nparams) {
      u64 pfv = lk_v2_ind_mk_local_for(st, cur);
      if (pfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->params[i] = pfv;
      st->n_params_init = i + 1ULL;
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), pfv);
      lk_dec(rt, cur);
      if (inst == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = lk_v2_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (cur == 0ULL) { rc = st->tmp_err; break; }
      i = i + 1ULL;
    } else {
      if (have_saved == 0u) {
        saved_head = st->lctx.head;
        saved_num = st->lctx.num_indices;
        lk_inc(saved_head);
        have_saved = 1u;
      }
      if (nidx >= LK_V2_IND_MAX_INDICES) { rc = LK_V2_AD_OTHER; break; }
      u64 lfv = lk_v2_ind_mk_local_for(st, cur);
      if (lfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), lfv);
      lk_dec(rt, lfv);
      lk_dec(rt, cur);
      if (inst == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = lk_v2_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (cur == 0ULL) { rc = st->tmp_err; break; }
      nidx = nidx + 1ULL;
    }
  }
  if (rc == LK_V2_AD_OK && i != st->nparams) { rc = LK_V2_AD_OTHER; }
  if (rc == LK_V2_AD_OK) {
    u64 se = lk_v2_ind_tc_ensure_sort(st, cur);
    if (se == 0ULL) {
      rc = st->tmp_err;
    } else {
      u64 rl = lk_ctor_get(se, 0u);
      lk_inc(rl);
      lk_dec(rt, se);
      st->result_level = rl;
      u32 nz = lk_level_is_never_zero(rt, rl);
      if (nz == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
      else { st->is_not_zero = nz; }
    }
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  if (have_saved != 0u) {
    u64 old_h = st->lctx.head;
    st->lctx.head = saved_head;
    st->lctx.num_indices = saved_num;
    lk_dec(rt, old_h);
  }
  if (rc != LK_V2_AD_OK) { return rc; }
  st->nindices = nidx;
  lk_inc(st->ind_name);
  lk_inc(st->levels);
  u64 ic = lk_expr_mk_const(rt, st->ind_name, st->levels);
  if (ic == 0ULL) { return LK_V2_AD_OOM; }
  st->ind_const = ic;
  return LK_V2_AD_OK;
}

/* Step 2: Compute `is_rec`, validate Lean 4.38.0 flags, and initialize `elim_level`. */
extern \"C\" u32 lk_v2_ind_check_flags_and_elim(LkSimpleIndSt *st) {
  LkRuntime *rt = st->rt;
  st->is_impred = (lk_indtype_is_impredicative(st->ind_type) != 0u) ? 1u : 0u;
  st->is_k = (lk_indtype_is_k(st->ind_type) != 0u) ? 1u : 0u;
  st->has_projs = (lk_indtype_has_projections(st->ind_type) != 0u) ? 1u : 0u;
  st->has_eta = (lk_indtype_has_eta(st->ind_type) != 0u) ? 1u : 0u;
  st->has_large_elim = (lk_indtype_has_large_elim(st->ind_type) != 0u) ? 1u : 0u;
  if (st->is_impred != 0u) {
    u32 z = lk_level_normalizes_to_zero(rt, st->result_level);
    if (z == LK_V2_RES_OOM) { return LK_V2_AD_OOM; }
    if (z == 0u) { return LK_V2_AD_OTHER; }
  }
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u) {
    u64 t = lk_ctor_decl_type(lk_ctor_get(cs, 0u));
    while (lk_is_scalar(t) == 0u && lk_obj_tag(t) == LK_EXPR_FORALLE) {
      u32 ho = lk_v2_ind_has_occ(rt, st->pool, st->ind_name, lk_ctor_get(t, 1u));
      if (ho == LK_V2_RES_OOM) { return LK_V2_AD_OOM; }
      if (ho != 0u) { st->is_rec = 1u; break; }
      t = lk_ctor_get(t, 2u);
    }
    if (st->is_rec != 0u) { break; }
    cs = lk_ctor_get(cs, 1u);
  }
  if (st->has_projs == 0u) {
    if (st->has_eta != 0u) { return LK_V2_AD_OTHER; }
  } else {
    if (st->nctors != 1ULL || st->nindices != 0ULL || st->is_impred != 0u) {
      return LK_V2_AD_OTHER;
    }
    if (st->has_eta != 0u && st->is_rec != 0u) { return LK_V2_AD_OTHER; }
  }
  if (st->is_k != 0u) {
    u32 nz = lk_level_normalizes_to_zero(rt, st->result_level);
    if (nz == LK_V2_RES_OOM) { return LK_V2_AD_OOM; }
    if (nz == 0u || st->nctors != 1ULL) { return LK_V2_AD_OTHER; }
    u64 ct = lk_ctor_decl_type(lk_ctor_get(st->ctors, 0u));
    u64 k = 0ULL;
    while (lk_is_scalar(ct) == 0u && lk_obj_tag(ct) == LK_EXPR_FORALLE) {
      if (k >= st->nparams) { return LK_V2_AD_OTHER; }
      ct = lk_ctor_get(ct, 2u);
      k = k + 1ULL;
    }
  }
  if (st->has_large_elim != 0u) {
    if (st->is_impred != 0u) { return LK_V2_AD_OTHER; }
    if (st->is_not_zero == 0u) {
      if (st->nctors > 1ULL) { return LK_V2_AD_OTHER; }
      if (st->nctors == 1ULL && st->has_eta == 0u && st->is_k == 0u) {
        return LK_V2_AD_OTHER;
      }
    }
    u64 u_base = lk_v2_ind_mk_short_name(rt, 0x75ULL, 1ULL);
    if (u_base == 0ULL) { return LK_V2_AD_OOM; }
    lk_inc(u_base);
    u64 u_cur = u_base;
    u64 idx = 1ULL;
    while (lk_v2_ind_name_in_list(st->pool, st->lparams, u_cur) != 0u) {
      u64 nu = lk_name_append_index_after(rt, u_base, idx);
      lk_dec(rt, u_cur);
      if (nu == 0ULL) { lk_dec(rt, u_base); return LK_V2_AD_OOM; }
      u_cur = nu;
      idx = idx + 1ULL;
    }
    lk_dec(rt, u_base);
    u64 el = lk_level_mk_param(rt, u_cur);
    if (el == 0ULL) { return LK_V2_AD_OOM; }
    st->elim_level = el;
  } else {
    if (st->is_k != 0u) { return LK_V2_AD_OTHER; }
    st->elim_level = lk_level_zero();
  }
  return LK_V2_AD_OK;
}

/* Step 3: Temporarily add `I` as axiom and verify every constructor's type, universe,
   positivity (rejecting negative/nested), and return type. */
extern \"C\" u32 lk_v2_ind_check_ctors(LkSimpleIndSt *st) {
  LkRuntime *rt = st->rt;
  lk_inc(st->ind_name);
  lk_inc(st->lparams);
  lk_inc(st->orig_ty);
  u64 cval = lk_cval_mk(rt, st->ind_name, st->lparams, st->orig_ty);
  if (cval == 0ULL) { return LK_V2_AD_OOM; }
  u64 aval = lk_ax_val_mk(rt, cval, 0u);
  if (aval == 0ULL) { return LK_V2_AD_OOM; }
  u64 aci = lk_cinfo_mk_ax(rt, aval);
  if (aci == 0ULL) { return LK_V2_AD_OOM; }
  u32 arc = lk_env_add_const(rt, st->pool, st->env, aci);
  lk_dec(rt, aci);
  if (arc != LK_V2_ENV_OK) {
    return (arc == LK_V2_ENV_DUP) ? LK_V2_AD_ALREADY_DECL : LK_V2_AD_OOM;
  }
  u32 rc = LK_V2_AD_OK;
  u64 seen_n = 0ULL;
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u && rc == LK_V2_AD_OK) {
    u64 cnstr = lk_ctor_get(cs, 0u);
    u64 cnm = lk_ctor_decl_name(cnstr);
    u64 t0 = lk_ctor_decl_type(cnstr);
    u64 sj = 0ULL;
    while (sj < seen_n) {
      if (lk_name_eq(st->pool, st->seen_ctors[sj], cnm) != 0u) { rc = LK_V2_AD_OTHER; break; }
      sj = sj + 1ULL;
    }
    if (rc != LK_V2_AD_OK) { break; }
    if (lk_env_contains(st->pool, st->env, cnm) != 0u ||
        lk_name_eq(st->pool, cnm, st->rec_name) != 0u) {
      rc = LK_V2_AD_ALREADY_DECL;
      break;
    }
    st->seen_ctors[seen_n] = cnm;
    seen_n = seen_n + 1ULL;
    u32 sr = lk_expr_check_structural(rt, t0);
    if (sr != 0u) { rc = (sr == 15u) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; break; }
    if (lk_expr_has_loose_bvars(t0) != 0u) { rc = LK_V2_AD_OTHER; break; }
    rc = lk_v2_ind_check_no_mvar_fvar(t0);
    if (rc != LK_V2_AD_OK) { break; }
    u64 chk = lk_v2_ind_tc_check(st, t0, st->lparams);
    if (chk == 0ULL) { rc = st->tmp_err; break; }
    lk_dec(rt, chk);
    u64 saved_head = st->lctx.head;
    u64 saved_num = st->lctx.num_indices;
    lk_inc(saved_head);
    lk_inc(t0);
    u64 cur = t0;
    u64 i = 0ULL;
    while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      u64 dom = lk_ctor_get(cur, 1u);
      if (i < st->nparams) {
        u64 pty = lk_lctx_get_type(&st->lctx, lk_ctor_get(st->params[i], 0u));
        u32 deq = lk_v2_ind_tc_is_def_eq(st, dom, pty);
        if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
        if (deq == 0u) { rc = LK_V2_AD_OTHER; break; }
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
        lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt;
      } else {
        if (i - st->nparams >= LK_V2_IND_MAX_FIELDS) { rc = LK_V2_AD_OTHER; break; }
        u64 dty = lk_v2_ind_tc_infer(st, dom);
        if (dty == 0ULL) { rc = st->tmp_err; break; }
        u64 ds = lk_v2_ind_tc_ensure_sort(st, dty);
        lk_dec(rt, dty);
        if (ds == 0ULL) { rc = st->tmp_err; break; }
        if (st->is_impred == 0u) {
          u32 geq = lk_level_is_geq(rt, st->pool, st->result_level, lk_ctor_get(ds, 0u));
          if (geq == LK_V2_RES_OOM) { lk_dec(rt, ds); rc = LK_V2_AD_OOM; break; }
          if (geq == 0u) {
            u32 prop_ok = 0u;
            if (st->has_large_elim == 0u && st->has_projs == 0u) {
              u32 z0 = lk_level_normalizes_to_zero(rt, st->result_level);
              if (z0 == LK_V2_RES_OOM) { lk_dec(rt, ds); rc = LK_V2_AD_OOM; break; }
              prop_ok = z0;
            }
            if (prop_ok == 0u) { lk_dec(rt, ds); rc = LK_V2_AD_OTHER; break; }
          }
        }
        lk_dec(rt, ds);
        rc = lk_v2_ind_check_positivity(st, dom);
        if (rc != LK_V2_AD_OK) { break; }
        u64 loc = lk_v2_ind_mk_local_for(st, cur);
        if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
        lk_dec(rt, loc);
        lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt;
      }
      i = i + 1ULL;
    }
    if (rc == LK_V2_AD_OK && i < st->nparams) { rc = LK_V2_AD_OTHER; }
    if (rc == LK_V2_AD_OK) {
      u32 vid = lk_v2_ind_is_valid_app(st, cur, (u64 *)0ULL);
      if (vid == LK_V2_RES_OOM) { rc = LK_V2_AD_OOM; }
      else if (vid == 0u) { rc = LK_V2_AD_OTHER; }
    }
    if (cur != 0ULL) { lk_dec(rt, cur); }
    u64 old_h = st->lctx.head;
    st->lctx.head = saved_head;
    st->lctx.num_indices = saved_num;
    lk_dec(rt, old_h);
    cs = lk_ctor_get(cs, 1u);
  }
  (void)lk_env_erase(rt, st->pool, st->env, st->ind_name);
  return rc;
}

/* Step 4: Declare `.inductInfo` and all `.ctorInfo` constants in `st->env`. */
extern \"C\" u32 lk_v2_ind_declare_ind_ctors(LkSimpleIndSt *st) {
  LkRuntime *rt = st->rt;
  lk_inc(st->ind_name);
  u64 all = lk_list_cons(rt, st->ind_name, lk_list_nil());
  if (all == 0ULL) { return LK_V2_AD_OOM; }
  u64 cn_list = lk_list_nil();
  u64 ci_idx = st->nctors;
  while (ci_idx > 0ULL) {
    ci_idx = ci_idx - 1ULL;
    u64 cnm = st->seen_ctors[ci_idx];
    lk_inc(cnm);
    u64 node = lk_list_cons(rt, cnm, cn_list);
    if (node == 0ULL) { lk_dec(rt, all); return LK_V2_AD_OOM; }
    cn_list = node;
  }
  lk_inc(st->ind_name);
  lk_inc(st->lparams);
  lk_inc(st->orig_ty);
  u64 cval = lk_cval_mk(rt, st->ind_name, st->lparams, st->orig_ty);
  if (cval == 0ULL) { lk_dec(rt, all); lk_dec(rt, cn_list); return LK_V2_AD_OOM; }
  u32 flags = (st->is_rec & 1u) | ((st->is_impred & 1u) << 2u) | ((st->is_k & 1u) << 3u) |
    ((st->has_projs & 1u) << 4u) | ((st->has_eta & 1u) << 5u) | ((st->has_large_elim & 1u) << 6u);
  u64 ival0 = lk_induct_val_mk(
      rt, cval, lk_box(st->nparams), lk_box(st->nindices), all, cn_list);
  u64 ival = lk_induct_val_finish(rt, ival0, lk_box(0ULL), flags);
  if (ival == 0ULL) { return LK_V2_AD_OOM; }
  u64 ici = lk_cinfo_mk_induct(rt, ival);
  if (ici == 0ULL) { return LK_V2_AD_OOM; }
  u32 rc = lk_v2_ind_add_const(st, ici, st->ind_name);
  lk_dec(rt, ici);
  if (rc != LK_V2_AD_OK) { return rc; }
  u64 cidx = 0ULL;
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u) {
    u64 cnstr = lk_ctor_get(cs, 0u);
    u64 cnm = lk_ctor_decl_name(cnstr);
    u64 cty = lk_ctor_decl_type(cnstr);
    u64 arity = 0ULL;
    u64 t = cty;
    while (lk_is_scalar(t) == 0u && lk_obj_tag(t) == LK_EXPR_FORALLE) {
      t = lk_ctor_get(t, 2u);
      arity = arity + 1ULL;
    }
    if (arity < st->nparams) { return LK_V2_AD_OTHER; }
    lk_inc(cnm);
    lk_inc(st->lparams);
    lk_inc(cty);
    u64 ccval = lk_cval_mk(rt, cnm, st->lparams, cty);
    if (ccval == 0ULL) { return LK_V2_AD_OOM; }
    lk_inc(st->ind_name);
    u64 ctorv = lk_ctor_val_mk(
        rt, ccval, st->ind_name, lk_box(cidx), lk_box(st->nparams), lk_box(arity - st->nparams));
    ctorv = lk_ctor_val_set_unsafe(ctorv, 0u);
    if (ctorv == 0ULL) { return LK_V2_AD_OOM; }
    u64 cci = lk_cinfo_mk_ctor(rt, ctorv);
    if (cci == 0ULL) { return LK_V2_AD_OOM; }
    rc = lk_v2_ind_add_const(st, cci, cnm);
    lk_dec(rt, cci);
    if (rc != LK_V2_AD_OK) { return rc; }
    cidx = cidx + 1ULL;
    cs = lk_ctor_get(cs, 1u);
  }
  return LK_V2_AD_OK;
}
"

/-! ## 4b. Step 5a/5b: Minor Premise & Recursor Rule Builders -/

lk_cpp0! lkSfV2IndBuildSrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" {
  void lk_v2_ind_dec_arr(LkRuntime *rt, u64 *arr, u64 n);
  u64 lk_v2_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u64 lk_v2_ind_tc_whnf(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_infer(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_mk_local_for(LkSimpleIndSt *st, u64 pi_expr);
  u32 lk_v2_ind_is_valid_app(LkSimpleIndSt *st, u64 t, u64 *out_idxs);
  u32 lk_v2_ind_is_rec_arg(LkSimpleIndSt *st, u64 t);
}

/* Build one constructor minor premise fvar in `st->lctx` (cleanly freeing scratch on error). */
extern \"C\" u64 lk_v2_ind_build_minor(LkSimpleIndSt *st, u64 cnstr, u64 ih_str) {
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 cnm = lk_ctor_decl_name(cnstr);
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  u64 cur = lk_ctor_decl_type(cnstr);
  lk_inc(cur);
  u64 n_bu = 0ULL;
  u64 n_u = 0ULL;
  u64 n_v = 0ULL;
  u64 i = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
    if (i < st->nparams) {
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    } else {
      u64 loc = lk_v2_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->b_u[n_bu] = loc;
      n_bu = n_bu + 1ULL;
      u32 is_r = lk_v2_ind_is_rec_arg(st, lk_ctor_get(cur, 1u));
      if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
      if (is_r != 0u) {
        st->u_vec[n_u] = loc;
        n_u = n_u + 1ULL;
      }
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    }
    i = i + 1ULL;
  }
  u64 c_app = 0ULL;
  if (rc == LK_V2_AD_OK) {
    u32 vid = lk_v2_ind_is_valid_app(st, cur, st->tmp_idxs);
    if (vid != 1u) { rc = (vid == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
  }
  if (rc == LK_V2_AD_OK) {
    lk_inc(st->m_C);
    u64 ca0 = lk_v2_ind_mk_app_n(rt, st->m_C, st->nindices, st->tmp_idxs);
    lk_inc(cnm);
    lk_inc(st->levels);
    u64 in0 = lk_expr_mk_const(rt, cnm, st->levels);
    u64 in1 = (in0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in0, st->nparams, st->params) : 0ULL;
    u64 intro = (in1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in1, n_bu, st->b_u) : 0ULL;
    if (ca0 == 0ULL || intro == 0ULL) {
      if (ca0 != 0ULL) { lk_dec(rt, ca0); }
      if (intro != 0ULL) { lk_dec(rt, intro); }
      rc = LK_V2_AD_OOM;
    } else {
      c_app = lk_expr_mk_app(rt, ca0, intro);
      if (c_app == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  u64 ui = 0ULL;
  while (ui < n_u && rc == LK_V2_AD_OK) {
    u64 u_i = st->u_vec[ui];
    u64 u_inf = lk_v2_ind_tc_infer(st, u_i);
    if (u_inf == 0ULL) { rc = st->tmp_err; break; }
    u64 u_ty = lk_v2_ind_tc_whnf(st, u_inf);
    lk_dec(rt, u_inf);
    if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    u64 xs_h = st->lctx.head;
    u64 xs_num = st->lctx.num_indices;
    lk_inc(xs_h);
    u64 n_xs = 0ULL;
    while (lk_obj_tag(u_ty) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      if (n_xs >= LK_V2_IND_MAX_XS) { rc = LK_V2_AD_OTHER; break; }
      u64 xfv = lk_v2_ind_mk_local_for(st, u_ty);
      if (xfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->xs[n_xs] = xfv;
      n_xs = n_xs + 1ULL;
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(u_ty, 2u), xfv);
      lk_dec(rt, u_ty);
      if (inst == 0ULL) { u_ty = 0ULL; rc = LK_V2_AD_OOM; break; }
      u_ty = lk_v2_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    }
    u64 vi_ty = 0ULL;
    if (rc == LK_V2_AD_OK) {
      u32 uv = lk_v2_ind_is_valid_app(st, u_ty, st->u_idxs);
      if (uv != 1u) { rc = (uv == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    }
    if (rc == LK_V2_AD_OK) {
      lk_inc(st->m_C);
      u64 uc0 = lk_v2_ind_mk_app_n(rt, st->m_C, st->nindices, st->u_idxs);
      lk_inc(u_i);
      u64 ua = lk_v2_ind_mk_app_n(rt, u_i, n_xs, st->xs);
      u64 uc2 = (uc0 != 0ULL && ua != 0ULL) ? lk_expr_mk_app(rt, uc0, ua) : 0ULL;
      if (uc2 == 0ULL) {
        if (uc0 != 0ULL && ua == 0ULL) { lk_dec(rt, uc0); }
        if (ua != 0ULL && uc0 == 0ULL) { lk_dec(rt, ua); }
        rc = LK_V2_AD_OOM;
      } else {
        vi_ty = lk_lctx_mk_pi(rt, &st->lctx, n_xs, st->xs, uc2, 0u);
        lk_dec(rt, uc2);
        if (vi_ty == 0ULL) { rc = LK_V2_AD_OOM; }
      }
    }
    if (u_ty != 0ULL) { lk_dec(rt, u_ty); }
    lk_v2_ind_dec_arr(rt, st->xs, n_xs);
    u64 old_xh = st->lctx.head;
    st->lctx.head = xs_h;
    st->lctx.num_indices = xs_num;
    lk_dec(rt, old_xh);
    if (rc == LK_V2_AD_OK) {
      u64 udecl = lk_lctx_find_decl(&st->lctx, lk_ctor_get(u_i, 0u));
      u64 vnm = lk_name_append_after(rt, lk_ldecl_user_name(udecl), ih_str);
      if (vnm == 0ULL) { lk_dec(rt, vi_ty); rc = LK_V2_AD_OOM; break; }
      u64 v_i = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, vnm, vi_ty, LK_BI_DEFAULT);
      lk_dec(rt, vnm);
      lk_dec(rt, vi_ty);
      if (v_i == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->v_vec[n_v] = v_i;
      n_v = n_v + 1ULL;
    }
    ui = ui + 1ULL;
  }
  u64 minor_ty = 0ULL;
  if (rc == LK_V2_AD_OK) {
    u64 mt1 = lk_lctx_mk_pi(rt, &st->lctx, n_v, st->v_vec, c_app, 0u);
    if (mt1 == 0ULL) { rc = LK_V2_AD_OOM; }
    else {
      minor_ty = lk_lctx_mk_pi(rt, &st->lctx, n_bu, st->b_u, mt1, 0u);
      lk_dec(rt, mt1);
      if (minor_ty == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  if (c_app != 0ULL) { lk_dec(rt, c_app); }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  lk_v2_ind_dec_arr(rt, st->v_vec, n_v);
  lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  if (rc != LK_V2_AD_OK) {
    if (minor_ty != 0ULL) { lk_dec(rt, minor_ty); }
    st->tmp_err = rc;
    return 0ULL;
  }
  u64 mnm = lk_name_replace_prefix(rt, st->pool, cnm, st->ind_name, lk_name_anon());
  if (mnm == 0ULL) { lk_dec(rt, minor_ty); st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 mfv = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, mnm, minor_ty, LK_BI_DEFAULT);
  lk_dec(rt, mnm);
  lk_dec(rt, minor_ty);
  if (mfv == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  return mfv;
}

/* Build one `LkRecRule` for constructor `cidx`. */
extern \"C\" u64 lk_v2_ind_build_rule(LkSimpleIndSt *st, u64 cnstr, u64 cidx, u64 rec_lvls) {
  LkRuntime *rt = st->rt;
  st->tmp_err = LK_V2_AD_OK;
  u64 cnm = lk_ctor_decl_name(cnstr);
  u64 saved_head = st->lctx.head;
  u64 saved_num = st->lctx.num_indices;
  lk_inc(saved_head);
  u64 cur = lk_ctor_decl_type(cnstr);
  lk_inc(cur);
  u64 n_bu = 0ULL;
  u64 n_u = 0ULL;
  u64 n_v = 0ULL;
  u64 i = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
    if (i < st->nparams) {
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    } else {
      u64 loc = lk_v2_ind_mk_local_for(st, cur);
      if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->b_u[n_bu] = loc;
      n_bu = n_bu + 1ULL;
      u32 is_r = lk_v2_ind_is_rec_arg(st, lk_ctor_get(cur, 1u));
      if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; break; }
      if (is_r != 0u) {
        st->u_vec[n_u] = loc;
        n_u = n_u + 1ULL;
      }
      u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
      lk_dec(rt, cur);
      if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
      cur = nxt;
    }
    i = i + 1ULL;
  }
  u64 ui = 0ULL;
  while (ui < n_u && rc == LK_V2_AD_OK) {
    u64 u_i = st->u_vec[ui];
    u64 u_inf = lk_v2_ind_tc_infer(st, u_i);
    if (u_inf == 0ULL) { rc = st->tmp_err; break; }
    u64 u_ty = lk_v2_ind_tc_whnf(st, u_inf);
    lk_dec(rt, u_inf);
    if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    u64 xs_h = st->lctx.head;
    u64 xs_num = st->lctx.num_indices;
    lk_inc(xs_h);
    u64 n_xs = 0ULL;
    while (lk_obj_tag(u_ty) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      if (n_xs >= LK_V2_IND_MAX_XS) { rc = LK_V2_AD_OTHER; break; }
      u64 xfv = lk_v2_ind_mk_local_for(st, u_ty);
      if (xfv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->xs[n_xs] = xfv;
      n_xs = n_xs + 1ULL;
      u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(u_ty, 2u), xfv);
      lk_dec(rt, u_ty);
      if (inst == 0ULL) { u_ty = 0ULL; rc = LK_V2_AD_OOM; break; }
      u_ty = lk_v2_ind_tc_whnf(st, inst);
      lk_dec(rt, inst);
      if (u_ty == 0ULL) { rc = st->tmp_err; break; }
    }
    u64 v_lam = 0ULL;
    if (rc == LK_V2_AD_OK) {
      u32 uv = lk_v2_ind_is_valid_app(st, u_ty, st->u_idxs);
      if (uv != 1u) { rc = (uv == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    }
    if (rc == LK_V2_AD_OK) {
      lk_inc(st->rec_name);
      lk_inc(rec_lvls);
      u64 r0 = lk_expr_mk_const(rt, st->rec_name, rec_lvls);
      u64 r1 = (r0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r0, st->nparams, st->params) : 0ULL;
      u64 r2 = 0ULL;
      if (r1 != 0ULL) {
        lk_inc(st->m_C);
        r2 = lk_expr_mk_app(rt, r1, st->m_C);
      }
      u64 r3 = (r2 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r2, st->nminors, st->minors) : 0ULL;
      u64 r4 = (r3 != 0ULL) ? lk_v2_ind_mk_app_n(rt, r3, st->nindices, st->u_idxs) : 0ULL;
      lk_inc(u_i);
      u64 ua = lk_v2_ind_mk_app_n(rt, u_i, n_xs, st->xs);
      u64 rf = (r4 != 0ULL && ua != 0ULL) ? lk_expr_mk_app(rt, r4, ua) : 0ULL;
      if (rf == 0ULL) {
        if (r4 != 0ULL && ua == 0ULL) { lk_dec(rt, r4); }
        if (ua != 0ULL && r4 == 0ULL) { lk_dec(rt, ua); }
        rc = LK_V2_AD_OOM;
      } else {
        v_lam = lk_lctx_mk_lambda(rt, &st->lctx, n_xs, st->xs, rf, 0u);
        lk_dec(rt, rf);
        if (v_lam == 0ULL) { rc = LK_V2_AD_OOM; }
      }
    }
    if (u_ty != 0ULL) { lk_dec(rt, u_ty); }
    lk_v2_ind_dec_arr(rt, st->xs, n_xs);
    u64 old_xh = st->lctx.head;
    st->lctx.head = xs_h;
    st->lctx.num_indices = xs_num;
    lk_dec(rt, old_xh);
    if (rc == LK_V2_AD_OK) {
      st->v_vec[n_v] = v_lam;
      n_v = n_v + 1ULL;
    }
    ui = ui + 1ULL;
  }
  u64 rhs = 0ULL;
  if (rc == LK_V2_AD_OK) {
    lk_inc(st->minors[cidx]);
    u64 e0 = lk_v2_ind_mk_app_n(rt, st->minors[cidx], n_bu, st->b_u);
    u64 ea = (e0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, e0, n_v, st->v_vec) : 0ULL;
    if (ea == 0ULL) { rc = LK_V2_AD_OOM; }
    else {
      u64 l1 = lk_lctx_mk_lambda(rt, &st->lctx, n_bu, st->b_u, ea, 0u);
      lk_dec(rt, ea);
      u64 l2 = (l1 != 0ULL)
        ? lk_lctx_mk_lambda(rt, &st->lctx, st->nminors, st->minors, l1, 0u) : 0ULL;
      if (l1 != 0ULL) { lk_dec(rt, l1); }
      st->tmp_fvar = st->m_C;
      u64 l3 = (l2 != 0ULL) ? lk_lctx_mk_lambda(rt, &st->lctx, 1ULL, &st->tmp_fvar, l2, 0u) : 0ULL;
      if (l2 != 0ULL) { lk_dec(rt, l2); }
      rhs = (l3 != 0ULL)
        ? lk_lctx_mk_lambda(rt, &st->lctx, st->nparams, st->params, l3, 0u) : 0ULL;
      if (l3 != 0ULL) { lk_dec(rt, l3); }
      if (rhs == 0ULL) { rc = LK_V2_AD_OOM; }
    }
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  lk_v2_ind_dec_arr(rt, st->v_vec, n_v);
  lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
  u64 old_h = st->lctx.head;
  st->lctx.head = saved_head;
  st->lctx.num_indices = saved_num;
  lk_dec(rt, old_h);
  if (rc != LK_V2_AD_OK) { st->tmp_err = rc; return 0ULL; }
  lk_inc(cnm);
  u64 rule = lk_rec_rule_mk(rt, cnm, lk_box(n_bu), rhs);
  if (rule == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  return rule;
}
"

/-! ## 4c. Steps 5c-6 & Entrypoint (`lk_sf_v2_ad_add_inductive`) -/

lk_cpp0! lkSfV2IndEntrySrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" {
  void lk_v2_ind_dec_arr(LkRuntime *rt, u64 *arr, u64 n);
  u64 lk_v2_ind_mk_short_str(LkRuntime *rt, u64 w_le, u64 len);
  u64 lk_v2_ind_mk_short_name(LkRuntime *rt, u64 w_le, u64 len);
  u32 lk_v2_ind_check_dup_lparams(BiPool *pool, u64 lparams);
  u64 lk_v2_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u64 lk_v2_ind_tc_whnf(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_infer(LkSimpleIndSt *st, u64 e);
  u64 lk_v2_ind_tc_check(LkSimpleIndSt *st, u64 e, u64 lparams);
  u32 lk_v2_ind_tc_is_def_eq(LkSimpleIndSt *st, u64 t, u64 s);
  u64 lk_v2_ind_mk_local_for(LkSimpleIndSt *st, u64 pi_expr);
  u32 lk_v2_ind_is_valid_app(LkSimpleIndSt *st, u64 t, u64 *out_idxs);
  void lk_v2_ind_destroy(LkSimpleIndSt *st, u32 do_rollback);
  u32 lk_v2_ind_add_const(LkSimpleIndSt *st, u64 ci, u64 nm);
  u32 lk_v2_ind_check_type(LkSimpleIndSt *st);
  u32 lk_v2_ind_check_flags_and_elim(LkSimpleIndSt *st);
  u32 lk_v2_ind_check_ctors(LkSimpleIndSt *st);
  u32 lk_v2_ind_declare_ind_ctors(LkSimpleIndSt *st);
  u64 lk_v2_ind_build_minor(LkSimpleIndSt *st, u64 cnstr, u64 ih_str);
  u64 lk_v2_ind_build_rule(LkSimpleIndSt *st, u64 cnstr, u64 cidx, u64 rec_lvls);
}

/* Step 5: Build motive, minors, recursor type & rules, and declare `I.rec` in `st->env`. */
extern \"C\" u32 lk_v2_ind_declare_rec(LkSimpleIndSt *st) {
  LkRuntime *rt = st->rt;
  /* Pass 5a: Populate `st->indices[0..nindices)` in `st->lctx`, plus `m_major` and `m_C`. */
  u64 cur = lk_v2_ind_tc_whnf(st, st->orig_ty);
  if (cur == 0ULL) { return st->tmp_err; }
  u64 i = 0ULL;
  u64 idx_k = 0ULL;
  u32 rc = LK_V2_AD_OK;
  while (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
    u64 arg_fv = 0ULL;
    if (i < st->nparams) {
      arg_fv = st->params[i];
    } else {
      if (idx_k >= st->nindices) { rc = LK_V2_AD_OTHER; break; }
      u64 ifv = lk_v2_ind_mk_local_for(st, cur);
      if (ifv == 0ULL) { rc = LK_V2_AD_OOM; break; }
      st->indices[idx_k] = ifv;
      idx_k = idx_k + 1ULL;
      st->n_indices_init = idx_k;
      arg_fv = ifv;
    }
    u64 inst = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), arg_fv);
    lk_dec(rt, cur);
    if (inst == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
    cur = lk_v2_ind_tc_whnf(st, inst);
    lk_dec(rt, inst);
    if (cur == 0ULL) { rc = st->tmp_err; break; }
    i = i + 1ULL;
  }
  if (cur != 0ULL) { lk_dec(rt, cur); }
  if (rc != LK_V2_AD_OK) { return rc; }
  if (idx_k != st->nindices) { return LK_V2_AD_OTHER; }
  lk_inc(st->ind_const);
  u64 mty0 = lk_v2_ind_mk_app_n(rt, st->ind_const, st->nparams, st->params);
  u64 mty = (mty0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, mty0, st->nindices, st->indices) : 0ULL;
  if (mty == 0ULL) { return LK_V2_AD_OOM; }
  u64 nm_t = lk_v2_ind_mk_short_name(rt, 0x74ULL, 1ULL);
  if (nm_t == 0ULL) { lk_dec(rt, mty); return LK_V2_AD_OOM; }
  u64 maj = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_t, mty, LK_BI_DEFAULT);
  lk_dec(rt, nm_t);
  lk_dec(rt, mty);
  if (maj == 0ULL) { return LK_V2_AD_OOM; }
  st->m_major = maj;
  lk_inc(st->elim_level);
  u64 cty0 = lk_expr_mk_sort(rt, st->elim_level);
  st->tmp_fvar = st->m_major;
  u64 cty1 = (cty0 != 0ULL) ? lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, cty0, 0u) : 0ULL;
  if (cty0 != 0ULL) { lk_dec(rt, cty0); }
  u64 cty2 = (cty1 != 0ULL)
    ? lk_lctx_mk_pi(rt, &st->lctx, st->nindices, st->indices, cty1, 0u) : 0ULL;
  if (cty1 != 0ULL) { lk_dec(rt, cty1); }
  if (cty2 == 0ULL) { return LK_V2_AD_OOM; }
  u64 nm_mot = lk_v2_ind_mk_short_name(rt, 0x0000657669746F6DULL, 6ULL);
  if (nm_mot == 0ULL) { lk_dec(rt, cty2); return LK_V2_AD_OOM; }
  u64 cfv = lk_lctx_mk_cdecl_fresh(rt, &st->lctx, &st->ngen, nm_mot, cty2, LK_BI_DEFAULT);
  lk_dec(rt, nm_mot);
  lk_dec(rt, cty2);
  if (cfv == 0ULL) { return LK_V2_AD_OOM; }
  st->m_C = cfv;
  /* Pass 5b: Build minor premise fvars for each constructor. */
  u64 ih_str = lk_v2_ind_mk_short_str(rt, 0x000000000068695FULL, 3ULL);
  if (ih_str == 0ULL) { return LK_V2_AD_OOM; }
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u) {
    u64 mfv = lk_v2_ind_build_minor(st, lk_ctor_get(cs, 0u), ih_str);
    if (mfv == 0ULL) { lk_dec(rt, ih_str); return st->tmp_err; }
    st->minors[st->nminors] = mfv;
    st->nminors = st->nminors + 1ULL;
    cs = lk_ctor_get(cs, 1u);
  }
  lk_dec(rt, ih_str);
  /* Pass 5c: Build recursor type, `rec_lparams`, `rec_levels`, and rules. */
  lk_inc(st->m_C);
  u64 ca0 = lk_v2_ind_mk_app_n(rt, st->m_C, st->nindices, st->indices);
  lk_inc(st->m_major);
  u64 capp = (ca0 != 0ULL) ? lk_expr_mk_app(rt, ca0, st->m_major) : 0ULL;
  if (capp == 0ULL) { if (ca0 == 0ULL) { lk_dec(rt, st->m_major); } return LK_V2_AD_OOM; }
  st->tmp_fvar = st->m_major;
  u64 rt1 = lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, capp, 0u);
  lk_dec(rt, capp);
  u64 rt2 = (rt1 != 0ULL)
    ? lk_lctx_mk_pi(rt, &st->lctx, st->nindices, st->indices, rt1, 0u) : 0ULL;
  if (rt1 != 0ULL) { lk_dec(rt, rt1); }
  u64 rt3 = (rt2 != 0ULL)
    ? lk_lctx_mk_pi(rt, &st->lctx, st->nminors, st->minors, rt2, 0u) : 0ULL;
  if (rt2 != 0ULL) { lk_dec(rt, rt2); }
  st->tmp_fvar = st->m_C;
  u64 rt4 = (rt3 != 0ULL) ? lk_lctx_mk_pi(rt, &st->lctx, 1ULL, &st->tmp_fvar, rt3, 0u) : 0ULL;
  if (rt3 != 0ULL) { lk_dec(rt, rt3); }
  u64 rt5 = (rt4 != 0ULL)
    ? lk_lctx_mk_pi(rt, &st->lctx, st->nparams, st->params, rt4, 0u) : 0ULL;
  if (rt4 != 0ULL) { lk_dec(rt, rt4); }
  u64 rec_ty = (rt5 != 0ULL) ? lk_expr_infer_implicit(rt, rt5, 1u) : 0ULL;
  if (rt5 != 0ULL) { lk_dec(rt, rt5); }
  if (rec_ty == 0ULL) { return LK_V2_AD_OOM; }
  u64 rec_lps = 0ULL;
  u64 rec_lvls = 0ULL;
  if (lk_is_scalar(st->elim_level) == 0u && lk_obj_tag(st->elim_level) == LK_LEVEL_TAG_PARAM) {
    u64 pid = lk_ctor_get(st->elim_level, 0u);
    lk_inc(pid);
    lk_inc(st->lparams);
    rec_lps = lk_list_cons(rt, pid, st->lparams);
    lk_inc(st->elim_level);
    lk_inc(st->levels);
    rec_lvls = lk_list_cons(rt, st->elim_level, st->levels);
  } else {
    lk_inc(st->lparams);
    rec_lps = st->lparams;
    lk_inc(st->levels);
    rec_lvls = st->levels;
  }
  if (rec_lps == 0ULL || rec_lvls == 0ULL) {
    lk_dec(rt, rec_ty);
    if (rec_lps != 0ULL) { lk_dec(rt, rec_lps); }
    if (rec_lvls != 0ULL) { lk_dec(rt, rec_lvls); }
    return LK_V2_AD_OOM;
  }
  u64 rules = lk_list_nil();
  if (st->has_large_elim != 0u) {
    u64 cidx = 0ULL;
    cs = st->ctors;
    while (lk_is_scalar(cs) == 0u) {
      u64 rule = lk_v2_ind_build_rule(st, lk_ctor_get(cs, 0u), cidx, rec_lvls);
      if (rule == 0ULL) {
        lk_v2_ind_dec_arr(rt, st->rules_arr, cidx);
        lk_dec(rt, rec_ty);
        lk_dec(rt, rec_lps);
        lk_dec(rt, rec_lvls);
        return st->tmp_err;
      }
      st->rules_arr[cidx] = rule;
      cidx = cidx + 1ULL;
      cs = lk_ctor_get(cs, 1u);
    }
    lk_dec(rt, rec_lvls);
    u64 rj = cidx;
    while (rj > 0ULL) {
      rj = rj - 1ULL;
      u64 node = lk_list_cons(rt, st->rules_arr[rj], rules);
      st->rules_arr[rj] = 0ULL;
      if (node == 0ULL) {
        lk_v2_ind_dec_arr(rt, st->rules_arr, rj);
        lk_dec(rt, rec_ty);
        lk_dec(rt, rec_lps);
        return LK_V2_AD_OOM;
      }
      rules = node;
    }
  } else {
    lk_dec(rt, rec_lvls);
  }
  lk_inc(st->ind_name);
  u64 all = lk_list_cons(rt, st->ind_name, lk_list_nil());
  if (all == 0ULL) {
    lk_dec(rt, rules); lk_dec(rt, rec_ty); lk_dec(rt, rec_lps); return LK_V2_AD_OOM;
  }
  lk_inc(st->rec_name);
  u64 rcval = lk_cval_mk(rt, st->rec_name, rec_lps, rec_ty);
  if (rcval == 0ULL) { lk_dec(rt, all); lk_dec(rt, rules); return LK_V2_AD_OOM; }
  u64 rv0 = lk_rec_val_mk(
      rt, rcval, all, lk_box(st->nparams), lk_box(st->nindices), lk_box(1ULL));
  u64 rval = lk_rec_val_finish(rt, rv0, lk_box(st->nminors), rules, st->is_k & 1u);
  if (rval == 0ULL) { return LK_V2_AD_OOM; }
  u64 rci = lk_cinfo_mk_rec(rt, rval);
  if (rci == 0ULL) { return LK_V2_AD_OOM; }
  rc = lk_v2_ind_add_const(st, rci, st->rec_name);
  lk_dec(rt, rci);
  return rc;
}

/* Step 6: Defensive Lean 4.38.0 recursor type & reduction self-check. */
extern \"C\" u32 lk_v2_ind_check_rec(LkSimpleIndSt *st) {
  LkRuntime *rt = st->rt;
  u64 rec_ci = lk_env_find_rt(rt, st->pool, st->env, st->rec_name);
  if (rec_ci == 0ULL) { return LK_V2_AD_OTHER; }
  u64 rec_lps = lk_cinfo_lparams(rec_ci);
  u64 chk = lk_v2_ind_tc_check(st, lk_cinfo_type(rec_ci), rec_lps);
  if (chk == 0ULL) { return st->tmp_err; }
  lk_dec(rt, chk);
  if (st->has_large_elim == 0u) { return LK_V2_AD_OK; }
  u64 rec_lvls = lk_level_lparams_to_levels(rt, rec_lps);
  if (rec_lvls == 0ULL) { return LK_V2_AD_OOM; }
  lk_inc(st->rec_name);
  u64 rp0 = lk_expr_mk_const(rt, st->rec_name, rec_lvls);
  u64 rp1 = (rp0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, rp0, st->nparams, st->params) : 0ULL;
  u64 rp2 = 0ULL;
  if (rp1 != 0ULL) { lk_inc(st->m_C); rp2 = lk_expr_mk_app(rt, rp1, st->m_C); }
  u64 rec_pre = (rp2 != 0ULL) ? lk_v2_ind_mk_app_n(rt, rp2, st->nminors, st->minors) : 0ULL;
  if (rec_pre == 0ULL) { return LK_V2_AD_OOM; }
  u32 rc = LK_V2_AD_OK;
  u64 cs = st->ctors;
  while (lk_is_scalar(cs) == 0u && rc == LK_V2_AD_OK) {
    u64 cnstr = lk_ctor_get(cs, 0u);
    u64 cnm = lk_ctor_decl_name(cnstr);
    u64 saved_head = st->lctx.head;
    u64 saved_num = st->lctx.num_indices;
    lk_inc(saved_head);
    u64 cur = lk_ctor_decl_type(cnstr);
    lk_inc(cur);
    u64 n_bu = 0ULL;
    u64 i = 0ULL;
    while (lk_obj_tag(cur) == LK_EXPR_FORALLE && rc == LK_V2_AD_OK) {
      if (i < st->nparams) {
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), st->params[i]);
        lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt;
      } else {
        u64 loc = lk_v2_ind_mk_local_for(st, cur);
        if (loc == 0ULL) { rc = LK_V2_AD_OOM; break; }
        st->b_u[n_bu] = loc;
        n_bu = n_bu + 1ULL;
        u64 nxt = lk_expr_instantiate1(rt, lk_ctor_get(cur, 2u), loc);
        lk_dec(rt, cur);
        if (nxt == 0ULL) { cur = 0ULL; rc = LK_V2_AD_OOM; break; }
        cur = nxt;
      }
      i = i + 1ULL;
    }
    if (rc == LK_V2_AD_OK) {
      u32 vid = lk_v2_ind_is_valid_app(st, cur, st->tmp_idxs);
      if (vid != 1u) { rc = (vid == LK_V2_RES_OOM) ? LK_V2_AD_OOM : LK_V2_AD_OTHER; }
    }
    if (rc == LK_V2_AD_OK) {
      lk_inc(cnm);
      lk_inc(st->levels);
      u64 in0 = lk_expr_mk_const(rt, cnm, st->levels);
      u64 in1 = (in0 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in0, st->nparams, st->params) : 0ULL;
      u64 intro = (in1 != 0ULL) ? lk_v2_ind_mk_app_n(rt, in1, n_bu, st->b_u) : 0ULL;
      lk_inc(rec_pre);
      u64 l0 = lk_v2_ind_mk_app_n(rt, rec_pre, st->nindices, st->tmp_idxs);
      u64 lhs = (l0 != 0ULL && intro != 0ULL) ? lk_expr_mk_app(rt, l0, intro) : 0ULL;
      if (lhs == 0ULL) {
        if (l0 != 0ULL && intro == 0ULL) { lk_dec(rt, l0); }
        if (intro != 0ULL && l0 == 0ULL) { lk_dec(rt, intro); }
        rc = LK_V2_AD_OOM;
      } else {
        u64 exp_ty = lk_v2_ind_tc_infer(st, lhs);
        u64 red = (exp_ty != 0ULL) ? lk_v2_ind_tc_whnf(st, lhs) : 0ULL;
        u64 act_ty = (red != 0ULL) ? lk_v2_ind_tc_infer(st, red) : 0ULL;
        if (exp_ty == 0ULL || red == 0ULL || act_ty == 0ULL) {
          rc = st->tmp_err;
        } else {
          u32 eq = lk_v2_ind_tc_is_def_eq(st, act_ty, exp_ty);
          if (st->tmp_err != LK_V2_AD_OK) { rc = st->tmp_err; }
          else if (eq == 0u) { rc = LK_V2_AD_OTHER; }
        }
        if (act_ty != 0ULL) { lk_dec(rt, act_ty); }
        if (red != 0ULL) { lk_dec(rt, red); }
        if (exp_ty != 0ULL) { lk_dec(rt, exp_ty); }
        lk_dec(rt, lhs);
      }
    }
    if (cur != 0ULL) { lk_dec(rt, cur); }
    lk_v2_ind_dec_arr(rt, st->b_u, n_bu);
    u64 old_h = st->lctx.head;
    st->lctx.head = saved_head;
    st->lctx.num_indices = saved_num;
    lk_dec(rt, old_h);
    cs = lk_ctor_get(cs, 1u);
  }
  lk_dec(rt, rec_pre);
  return rc;
}

/* Option-B `LkSfAddIndCb` entrypoint: single safe non-nested Phase-1 inductives ONLY. */
extern \"C\" u32 lk_sf_v2_ad_add_inductive(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  if ((u64)tc_ctx == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL ||
      decl == 0ULL || lk_is_scalar(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_INDUCT || lk_decl_is_unsafe_induct(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 np_box = lk_decl_induct_nparams(decl);
  if (lk_is_scalar(np_box) == 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 nparams = np_box >> 1ULL;
  u64 types = lk_decl_induct_types(decl);
  if (nparams > LK_V2_IND_MAX_PARAMS || lk_is_scalar(types) != 0u ||
      lk_is_scalar(lk_ctor_get(types, 1u)) == 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 lparams = lk_decl_induct_lparams(decl);
  u32 drc = lk_v2_ind_check_dup_lparams((BiPool *)pool, lparams);
  if (drc != LK_V2_AD_OK) {
    if ((u64)out_err != 0ULL) { *out_err = drc; }
    return drc;
  }
  u64 ind_type = lk_ctor_get(types, 0u);
  u64 ctors = lk_indtype_ctors(ind_type);
  u64 nctors = lk_list_len(ctors);
  if (nctors > LK_V2_IND_MAX_CTORS) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  LkSfCtx *parent = (LkSfCtx *)tc_ctx;
  if ((u64)parent->st == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, sizeof(LkSimpleIndSt));
  if (st_raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OOM; }
    return LK_V2_AD_OOM;
  }
  LkSimpleIndSt *st = (LkSimpleIndSt *)st_raw;
  st->rt = rt;
  st->pool = (BiPool *)pool;
  st->env = env;
  st->tc_st = parent->st;
  st->hooks = parent->hooks;
  st->lparams = lparams;
  st->nparams = nparams;
  st->ind_type = ind_type;
  st->ind_name = lk_indtype_name(ind_type);
  st->orig_ty = lk_indtype_type(ind_type);
  st->ctors = ctors;
  st->nctors = nctors;
  st->levels = 0ULL;
  st->ind_const = 0ULL;
  st->result_level = 0ULL;
  st->elim_level = 0ULL;
  st->rec_name = 0ULL;
  st->is_not_zero = 0u;
  st->is_impred = 0u;
  st->is_k = 0u;
  st->has_projs = 0u;
  st->has_eta = 0u;
  st->has_large_elim = 0u;
  st->is_rec = 0u;
  st->tmp_err = 0u;
  st->n_params_init = 0ULL;
  st->nindices = 0ULL;
  st->n_indices_init = 0ULL;
  st->m_major = 0ULL;
  st->m_C = 0ULL;
  st->nminors = 0ULL;
  st->n_added = 0ULL;
  st->tmp_fvar = 0ULL;
  st->tc_ctx.st = parent->st;
  st->tc_ctx.hooks = (lean::AccelHooks *)0ULL;
  st->tc_ctx.max_rec_depth = LK_SF_V2_MAX_REC_DEPTH;
  st->tc_ctx.fuel = LK_SF_V2_FUEL;
  st->tc_ctx.last_err = 0u;
  st->tc_ctx._pad = 0u;
  lk_lctx_init(&st->lctx, (BiPool *)pool);
  if (lk_ngen_init_kernel_fresh(rt, &st->ngen) == 0u) {
    lk_lctx_destroy(rt, &st->lctx);
    c0_mheap_free(&rt->mh, st_raw);
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OOM; }
    return LK_V2_AD_OOM;
  }
  u32 rc = lk_v2_ind_check_type(st);
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_flags_and_elim(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_ctors(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_declare_ind_ctors(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_declare_rec(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_rec(st); }
  if (rc == LK_V2_AD_OK) {
    (void)lk_env_update_clean_induct_block(rt, st->pool, env, st->added, st->n_added);
    lk_v2_ind_destroy(st, 0u);
  } else {
    lk_v2_ind_destroy(st, 1u);
  }
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}
"

/-! ## 5. Acyclic Module Packaging & Zero-Layer-3a Structural Guards -/

/-- All V2 sync/TC-alloc + single non-nested Phase-1 inductive functions
(`4 + 17 + 6 + 2 + 3 = 32` fns). -/
@[expose] def lkSfV2SimpleInd_fns : List Fn :=
  lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++
  lkSfV2IndBuildSrc_fns ++ lkSfV2IndEntrySrc_fns

/-- Exact external callees of `lkSfV2SimpleInd_fns` resolved strictly from Layer 1 (`lkSfRtLiveMod`)
and Layer 2 (`lkSfTcEngineSccMod`) — ZERO `Env/Inductive*` or `Env/InductiveNested*` externs! -/
@[expose] def lkSfV2SimpleIndExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV2SimpleInd_fns (lkSfRtLive_fns ++ lkSfTcEngine_fns))

/-- Acyclic `DirectCertGen` module for `SimpleInductV2`. -/
@[expose] def lkSfV2SimpleIndMod : LeanQbe.T.Module :=
  { fns := lkSfV2SimpleInd_fns, externs := lkSfV2SimpleIndExterns, exits := [] }

end

#guard lkSfV2SyncSrc_fns.length == 4
#guard lkSfV2IndHelperSrc_fns.length == 17
#guard lkSfV2IndCheckSrc_fns.length == 6
#guard lkSfV2IndBuildSrc_fns.length == 2
#guard lkSfV2IndEntrySrc_fns.length == 3
#guard lkSfV2SimpleInd_fns.length == 32
#guard lkSfV2SimpleInd_fns.all Fn.noStackAlloc
#guard lkSfV2SimpleInd_fns.all (fun f => f.as.length <= 6)
#guard lkSfV2SimpleIndMod.exits == []
#guard lkSfV2SimpleIndMod.checkAcyclicTrie == true
#guard (lkSfV2SimpleInd_fns.map Fn.name).eraseDups.length == lkSfV2SimpleInd_fns.length
-- Every external callee resolves strictly in Layer 1 (`lkSfRtLiveMod`) or Layer 2 (`lkSfTcEngine`)!
#guard lkSfV2SimpleIndExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name || (lkSfTcEngine_fns.map Fn.name).contains e.name)
-- ZERO calls into `Env/Inductive*`, `Env/InductiveNested*`, or Layer-3a `lkSfIndLayer_fns`!
#guard lkSfV2SimpleIndExterns.all (fun e => !(lkSfIndLayer_fns.map Fn.name).contains e.name)
#guard lkSfV2SimpleInd_fns.all (fun f => !(lkSfFullMod.fns.map Fn.name).contains f.name)

/-! ## 6. Machine-Checked `Fn.Wf` & Acyclicity Proofs (`<= std3`, `#assert_std3`) -/

public section

theorem lkSfV2SimpleInd_fns_wf : ∀ f ∈ lkSfV2SimpleInd_fns, f.Wf := by
  intro f hf
  simp only [lkSfV2SimpleInd_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfV2SyncSrc_fns_wf f h1
  · exact lkSfV2IndHelperSrc_fns_wf f h2
  · exact lkSfV2IndCheckSrc_fns_wf f h3
  · exact lkSfV2IndBuildSrc_fns_wf f h4
  · exact lkSfV2IndEntrySrc_fns_wf f h5

theorem lkSfV2SimpleIndMod_checkAcyclic : lkSfV2SimpleIndMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV2SimpleInd_names_nodup : (lkSfV2SimpleInd_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV2SimpleInd_fns.map Fn.name) = true)

end

#assert_std3 lkSfV2SyncSrc_fns_wf
#assert_std3 lkSfV2IndHelperSrc_fns_wf
#assert_std3 lkSfV2IndCheckSrc_fns_wf
#assert_std3 lkSfV2IndBuildSrc_fns_wf
#assert_std3 lkSfV2IndEntrySrc_fns_wf
#assert_std3 lkSfV2SimpleInd_fns_wf
#assert_std3 lkSfV2SimpleIndMod_checkAcyclic
#assert_std3 lkSfV2SimpleInd_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
