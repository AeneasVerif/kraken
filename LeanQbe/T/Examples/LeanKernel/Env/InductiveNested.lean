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
public import LeanQbe.T.Examples.LeanKernel.Core.ForEach
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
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
meta import LeanQbe.T.Examples.LeanKernel.Core.ForEach
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.Inductive
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase 2 Nested Inductives & Full Entrypoint (`Env/InductiveNested`, `LK-3b.3`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `0` `stackalloc`, acyclic, `<= 6`
args, `<= std3`) C++0 port of upstream Lean `4.38.0` `src/kernel/inductive.cpp` lines `877-1356`:
1. **`elim_nested_inductive_fn` (`lk_nested_elim`)**:
   - Worklist loop (`qhead < new_types.size`), `is_nested_inductive_app` (`I Ds is` where `I` is an
     existing inductive, `Ds` contain some `T ∈ new_types`, and `Ds` have no loose bvars),
   - `replace_if_nested` (`m_nested_aux` structural dedup, copying the entire mutual block
     `I_val.all` as `_nested.<J>_<idx>` with 4.38.0 flags `(new_types[0].is_impredicative,
     J_info.is_k, J_info.has_projections, false, new_types[0].has_large_elim)`), preserving all 5
     flags on every `InductiveType`, handling multi-level nesting (`Tree2 -> Array -> List`).
2. **Throwaway `aux_env`, Aux Recursor Map, & 3-Pass Restoration (`inductive.cpp:1251-1356`)**:
   - Clones `env` into a throwaway `aux_env`, runs Phase 1 `lk_ind_add_core(..., nnested, ops)`,
     maps `_nested.*.rec` to `<main>.rec_1`, `<main>.rec_2`, ..., then restores in 4.38.0 order:
     Pass 1 (all 7-flag `InductiveVal`s) -> `m_aux2nested` check in `params_lctx` (BEFORE ctors &
     recs exist!) -> Pass 2 (`ConstructorVal`s + `RecursorVal`s + `aux_rec_names`) -> Pass 3
     (defensive post-restoration `tc.check`), with full transactional rollback on any failure/OOM.
3. **Top-Level Entrypoint (`lk_env_add_inductive`)**:
   - Runs `lk_ind_precheck_decl` (no mvar/fvar, no loose bvars, no `_nested` prefix, uniform occs),
     eliminates nested occurrences, dispatches `nnested == 0` fast-path vs nested path!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNested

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
open LeanQbe.T.Examples.LeanKernel.Core.ForEach
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveNested leaked forbidden imports: {bad.toList}"

public section

cpp0_header! "lk_inductive_nested.hpp" "
#ifndef LK_INDUCTIVE_NESTED_HPP
#define LK_INDUCTIVE_NESTED_HPP

#include \"lk_inductive.hpp\"
#include \"lk_replace_cpp.hpp\"

/* Heap-allocated Phase 2 nested elimination + restoration state (zero stackalloc). */
struct LkNestedState {
  LkRuntime   *rt;
  BiPool      *pool;
  LkEnv       *env;
  LkIndTcOps  *ops;
  LkNameGen    ngen;
  LkLocalCtx   params_lctx;
  u64          lparams;
  u64          nparams;
  u32          is_unsafe;
  u32          safety;
  u32          err;
  u32          _pad;
  u64          lvls;
  u64          g_nested;
  u64          next_idx;
  u64          orig_ntypes;
  LkIndObjVec  params;
  LkIndObjVec  nested_exprs;
  LkIndObjVec  nested_aux_names;
  LkIndObjVec  new_types;
  LkIndObjVec  aux_rec_old_names;
  LkIndObjVec  aux_rec_new_names;
  LkIndObjVec  new_rec_names;
  LkIndObjVec  restored_names;
};

extern \"C\" {
  void lk_nested_state_destroy(LkNestedState *st, u32 do_rollback);
  LkNestedState * lk_nested_state_new(LkRuntime *rt, BiPool *pool, LkEnv *env,
      u64 decl, LkIndTcOps *ops);
  u64 lk_nested_mk_unique_name(LkNestedState *st, u64 base);
  u64 lk_nested_get_params(LkNestedState *st, u64 type, LkLocalCtx *lctx, LkIndObjVec *out_params);
  u64 lk_nested_replace_params(LkNestedState *st, u64 e, LkIndObjVec *As);
  u64 lk_nested_is_nested_app(LkNestedState *st, u64 e);
  u64 lk_nested_inst_pi_params(LkNestedState *st, u64 e, u64 nparams, u64 *args);
  u64 lk_nested_replace_if_nested(LkNestedState *st, LkLocalCtx *lctx, LkIndObjVec *As, u64 e);
  u64 lk_nested_elim(LkNestedState *st);
  LkEnv * lk_env_clone_for_nested(LkRuntime *rt, BiPool *pool, LkEnv *src);
  u32 lk_nested_mk_aux_rec_map(LkNestedState *st, LkEnv *aux_env, u64 orig_decl);
  u64 lk_nested_find_aux_idx(LkNestedState *st, u64 aux_name);
  u64 lk_nested_restore_ctor_name(LkNestedState *st, LkEnv *aux_env, u64 cnstr_name);
  u64 lk_nested_restore_expr(LkNestedState *st, LkEnv *aux_env, u64 e, u32 use_rec_map);
  u32 lk_nested_process_rec(LkNestedState *st, LkEnv *aux_env, u64 rec_name, u64 all_ind_names);
  u32 lk_nested_post_checks(LkNestedState *st, u64 orig_decl);
  u32 lk_env_add_inductive(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, LkIndTcOps *ops);
}

#endif
"

/-! ## 1. Nested Inductive Elimination (`elim_nested_inductive_fn`, `inductive.cpp:973-1168`) -/

lk_cpp0! lkIndNestedElimSrc "
#include \"lk_inductive_nested.hpp\"

extern \"C\" void lk_nested_state_destroy(LkNestedState *st, u32 do_rollback) {
  if ((u64)st == 0ULL) {
    return;
  }
  LkRuntime *rt = st->rt;
  if (do_rollback != 0u) {
    u64 k = st->restored_names.size;
    while (k > 0ULL) {
      k = k - 1ULL;
      lk_env_erase(rt, st->pool, st->env, st->restored_names.data[k]);
    }
  }
  lk_ind_objvec_destroy(rt, &st->restored_names);
  lk_ind_objvec_destroy(rt, &st->new_rec_names);
  lk_ind_objvec_destroy(rt, &st->aux_rec_new_names);
  lk_ind_objvec_destroy(rt, &st->aux_rec_old_names);
  lk_ind_objvec_destroy(rt, &st->new_types);
  lk_ind_objvec_destroy(rt, &st->nested_aux_names);
  lk_ind_objvec_destroy(rt, &st->nested_exprs);
  lk_ind_objvec_destroy(rt, &st->params);
  lk_dec(rt, st->g_nested);
  lk_dec(rt, st->lvls);
  lk_lctx_destroy(rt, &st->params_lctx);
  lk_ngen_destroy(rt, &st->ngen);
  c0_mheap_free(&rt->mh, (u64)st);
}

extern \"C\" LkNestedState * lk_nested_state_new(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, LkIndTcOps *ops) {
  u64 np_obj = lk_decl_induct_nparams(decl);
  if (lk_is_scalar(np_obj) == 0u) {
    return (LkNestedState *)0ULL;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, sizeof(LkNestedState));
  if (raw == 0ULL) {
    return (LkNestedState *)0ULL;
  }
  LkNestedState *st = (LkNestedState *)raw;
  st->rt = rt;
  st->pool = pool;
  st->env = env;
  st->ops = ops;
  st->ngen.prefix = LK_NAME_ANON;
  st->ngen.next_idx = 0ULL;
  lk_lctx_init(&st->params_lctx, pool);
  st->lparams = lk_decl_induct_lparams(decl);
  st->nparams = lk_unbox(np_obj);
  st->is_unsafe = (lk_decl_is_unsafe_induct(decl) != 0u) ? 1u : 0u;
  st->safety = (st->is_unsafe != 0u) ? LK_SAFETY_UNSAFE : LK_SAFETY_SAFE;
  st->err = LK_IND_OK;
  st->_pad = 0u;
  st->lvls = LK_LIST_NIL;
  st->g_nested = LK_NAME_ANON;
  st->next_idx = 1ULL;
  st->orig_ntypes = 0ULL;
  lk_ind_objvec_init(&st->params);
  lk_ind_objvec_init(&st->nested_exprs);
  lk_ind_objvec_init(&st->nested_aux_names);
  lk_ind_objvec_init(&st->new_types);
  lk_ind_objvec_init(&st->aux_rec_old_names);
  lk_ind_objvec_init(&st->aux_rec_new_names);
  lk_ind_objvec_init(&st->new_rec_names);
  lk_ind_objvec_init(&st->restored_names);
  u64 pfx = lk_ind_mk_nested_fresh_name(rt);
  if (pfx == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return (LkNestedState *)0ULL;
  }
  lk_ngen_init(&st->ngen, pfx);
  lk_dec(rt, pfx);
  u64 gn = lk_ind_mk_nested_name(rt);
  if (gn == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return (LkNestedState *)0ULL;
  }
  st->g_nested = gn;
  u64 lvls = lk_level_lparams_to_levels(rt, st->lparams);
  if (lvls == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return (LkNestedState *)0ULL;
  }
  st->lvls = lvls;
  u64 ts = lk_decl_induct_types(decl);
  while (lk_is_scalar(ts) == 0u) {
    if (lk_ind_objvec_push_borrowed(rt, &st->new_types, lk_ctor_get(ts, 0u)) == 0u) {
      lk_nested_state_destroy(st, 0u);
      return (LkNestedState *)0ULL;
    }
    ts = lk_ctor_get(ts, 1u);
  }
  st->orig_ntypes = st->new_types.size;
  return st;
}

extern \"C\" u64 lk_nested_mk_unique_name(LkNestedState *st, u64 base) {
  while (1) {
    u64 idx = st->next_idx;
    st->next_idx = idx + 1ULL;
    u64 r = lk_name_append_index_after(st->rt, base, idx);
    if (r == 0ULL) {
      st->err = LK_IND_ERR_OOM;
      return 0ULL;
    }
    if (lk_env_contains(st->pool, st->env, r) == 0u) {
      return r;
    }
    lk_dec(st->rt, r);
  }
  return 0ULL;
}

extern \"C\" u64 lk_nested_get_params(
    LkNestedState *st, u64 type, LkLocalCtx *lctx, LkIndObjVec *out_params) {
  lk_inc(type);
  lean::scoped_obj_ref own_cur(st->rt, type);
  u64 i = 0ULL;
  while (i < st->nparams) {
    if (lk_obj_tag(own_cur.raw()) != LK_EXPR_FORALLE) {
      st->err = LK_IND_ERR_PARAM_MISMATCH;
      return 0ULL;
    }
    u64 fv = lk_lctx_mk_cdecl_fresh(
      st->rt, lctx, &st->ngen,
      lk_ctor_get(own_cur.raw(), 0u), lk_ctor_get(own_cur.raw(), 1u),
      lk_expr_binder_info(own_cur.raw()));
    if (fv == 0ULL) {
      st->err = LK_IND_ERR_OOM;
      return 0ULL;
    }
    if (lk_ind_objvec_push_owned(st->rt, out_params, fv) == 0u) {
      st->err = LK_IND_ERR_OOM;
      return 0ULL;
    }
    u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_cur.raw(), 2u), fv);
    if (nxt == 0ULL) {
      st->err = LK_IND_ERR_OOM;
      return 0ULL;
    }
    own_cur.reset(nxt);
    i = i + 1ULL;
  }
  return own_cur.steal();
}

extern \"C\" u64 lk_nested_replace_params(LkNestedState *st, u64 e, LkIndObjVec *As) {
  u64 abs = lk_expr_abstract(st->rt, st->pool, e, As->size, As->data);
  if (abs == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return 0ULL;
  }
  lean::scoped_obj_ref own_abs(st->rt, abs);
  u64 res = lk_expr_instantiate_rev(st->rt, own_abs.raw(), st->params.size, st->params.data);
  if (res == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return 0ULL;
  }
  return res;
}

/* Upstream `is_nested_inductive_app` (`inductive.cpp:1011-1043`). Returns borrowed `InductiveVal`
   or `0ULL` (check `st->err != LK_IND_OK` for loose-bvar/OOM errors). */
extern \"C\" u64 lk_nested_is_nested_app(LkNestedState *st, u64 e) {
  if (lk_obj_tag(e) != LK_EXPR_APP) {
    return 0ULL;
  }
  u64 fn = lk_expr_get_app_fn(e);
  if (lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 info = lk_env_find(st->pool, st->env, lk_ctor_get(fn, 0u));
  if (info == 0ULL || lk_cinfo_kind(info) != LK_CINFO_INDUCT) {
    return 0ULL;
  }
  u64 ival = lk_cinfo_val(info);
  u64 i_nparams = lk_nat_to_u64_sat(lk_induct_val_nparams(ival));
  LkIndObjVec *args_raw = lk_ind_objvec_new(st->rt);
  if ((u64)args_raw == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return 0ULL;
  }
  lean::ScopedObjVec args(st->rt, args_raw);
  if (lk_ind_get_app_args(st->rt, e, args.ptr()) == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return 0ULL;
  }
  if (i_nparams > args.ptr()->size) {
    return 0ULL;
  }
  u32 is_nested = 0u;
  u32 loose_bvars = 0u;
  u64 i = 0ULL;
  while (i < i_nparams) {
    u64 arg = args.ptr()->data[i];
    if (lk_expr_has_loose_bvars(arg) != 0u) {
      loose_bvars = 1u;
    }
    u64 found = lean::find_tpl(st->rt, arg, [st](u64 t, u64) -> bool {
      if (lk_obj_tag(t) != LK_EXPR_CONST) {
        return false;
      }
      u64 nm = lk_ctor_get(t, 0u);
      u64 k = 0ULL;
      while (k < st->new_types.size) {
        if (lk_name_eq(st->pool, nm, lk_indtype_name(st->new_types.data[k])) != 0u) {
          return true;
        }
        k = k + 1ULL;
      }
      return false;
    });
    if (found == LK_FIND_OOM) {
      st->err = LK_IND_ERR_OOM;
      return 0ULL;
    }
    if (found != 0ULL) {
      is_nested = 1u;
    }
    i = i + 1ULL;
  }
  if (is_nested == 0u) {
    return 0ULL;
  }
  if (loose_bvars != 0u) {
    st->err = LK_IND_ERR_NESTED_LOOSE_BV;
    return 0ULL;
  }
  return ival;
}

extern \"C\" u64 lk_nested_inst_pi_params(LkNestedState *st, u64 e, u64 nparams, u64 *args) {
  u64 cur = e;
  u64 i = 0ULL;
  while (i < nparams) {
    if (lk_obj_tag(cur) != LK_EXPR_FORALLE) {
      st->err = LK_IND_ERR_INVALID;
      return 0ULL;
    }
    cur = lk_ctor_get(cur, 2u);
    i = i + 1ULL;
  }
  u64 res = lk_expr_instantiate_rev(st->rt, cur, nparams, args);
  if (res == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return 0ULL;
  }
  return res;
}

/* Upstream `replace_if_nested` (`inductive.cpp:1054-1119`): returns `0ULL` to descend,
   `LK_REP_ERR (2ULL)` on error/OOM, or owned replacement `Iaux As is`. */
extern \"C\" u64 lk_nested_replace_if_nested(
    LkNestedState *st, LkLocalCtx *lctx, LkIndObjVec *As, u64 e) {
  u64 ival = lk_nested_is_nested_app(st, e);
  if (st->err != LK_IND_OK) {
    return LK_REP_ERR;
  }
  if (ival == 0ULL) {
    return 0ULL;
  }
  LkIndObjVec *args_raw = lk_ind_objvec_new(st->rt);
  if ((u64)args_raw == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return LK_REP_ERR;
  }
  lean::ScopedObjVec args(st->rt, args_raw);
  u64 fn = lk_ind_get_app_args(st->rt, e, args.ptr());
  if (fn == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return LK_REP_ERR;
  }
  u64 i_name = lk_ctor_get(fn, 0u);
  u64 i_lvls = lk_ctor_get(fn, 1u);
  u64 i_nparams = lk_nat_to_u64_sat(lk_induct_val_nparams(ival));
  u64 extra = args.ptr()->size - i_nparams;
  u64 i_as = lk_ind_mk_app_borrowed(st->rt, fn, i_nparams, args.ptr()->data);
  if (i_as == 0ULL) {
    st->err = LK_IND_ERR_OOM;
    return LK_REP_ERR;
  }
  lean::scoped_obj_ref own_ias(st->rt, i_as);
  u64 i_params = lk_nested_replace_params(st, own_ias.raw(), As);
  if (i_params == 0ULL) {
    return LK_REP_ERR;
  }
  lean::scoped_obj_ref own_iparams(st->rt, i_params);
  u64 k = 0ULL;
  while (k < st->nested_exprs.size) {
    u32 eq = lk_expr_eqv(st->rt, st->pool, st->nested_exprs.data[k], own_iparams.raw());
    if (eq == LK_RES_OOM) {
      st->err = LK_IND_ERR_OOM;
      return LK_REP_ERR;
    }
    if (eq == 1u) {
      u64 aux_nm = st->nested_aux_names.data[k];
      lk_inc(aux_nm);
      lk_inc(st->lvls);
      u64 aux_i = lk_expr_mk_const(st->rt, aux_nm, st->lvls);
      aux_i = lk_ind_mk_app_n(st->rt, aux_i, As->size, As->data);
      if (aux_i != 0ULL && extra > 0ULL) {
        aux_i = lk_ind_mk_app_n(st->rt, aux_i, extra, args.ptr()->data + i_nparams);
      }
      if (aux_i == 0ULL) {
        st->err = LK_IND_ERR_OOM;
        return LK_REP_ERR;
      }
      return aux_i;
    }
    k = k + 1ULL;
  }

  /* Not yet seen: copy every inductive `J` in `I_val.all` into `st->new_types`. */
  lean::scoped_obj_ref own_result(st->rt, 0ULL);
  u64 all = lk_induct_val_all(ival);
  while (lk_is_scalar(all) == 0u) {
    u64 j_name = lk_ctor_get(all, 0u);
    u64 j_info = lk_env_find(st->pool, st->env, j_name);
    if (j_info == 0ULL || lk_cinfo_kind(j_info) != LK_CINFO_INDUCT) {
      st->err = LK_IND_ERR_INVALID;
      return LK_REP_ERR;
    }
    lk_inc(j_name);
    lk_inc(i_lvls);
    u64 j_const = lk_expr_mk_const(st->rt, j_name, i_lvls);
    u64 j_as = lk_ind_mk_app_n(st->rt, j_const, i_nparams, args.ptr()->data);
    if (j_as == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::scoped_obj_ref own_jas(st->rt, j_as);
    u64 j_base = lk_name_append(st->rt, st->g_nested, j_name);
    if (j_base == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::scoped_obj_ref own_jbase(st->rt, j_base);
    u64 aux_j_name = lk_nested_mk_unique_name(st, own_jbase.raw());
    if (aux_j_name == 0ULL) { return LK_REP_ERR; }
    lean::scoped_obj_ref own_auxj_nm(st->rt, aux_j_name);
    u64 j_lps = lk_cinfo_lparams(j_info);
    if (lk_list_len(j_lps) != lk_list_len(i_lvls)) {
      st->err = LK_IND_ERR_INVALID;
      return LK_REP_ERR;
    }
    u64 j_ty0 = lk_expr_instantiate_lparams_checked(
      st->rt, st->pool, lk_cinfo_type(j_info), j_lps, i_lvls);
    if (j_ty0 == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::scoped_obj_ref own_jty0(st->rt, j_ty0);
    u64 j_ty1 = lk_nested_inst_pi_params(st, own_jty0.raw(), i_nparams, args.ptr()->data);
    if (j_ty1 == 0ULL) { return LK_REP_ERR; }
    lean::scoped_obj_ref own_jty1(st->rt, j_ty1);
    u64 aux_j_ty = lk_lctx_mk_pi(st->rt, lctx, As->size, As->data, own_jty1.raw(), 1u);
    if (aux_j_ty == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::scoped_obj_ref own_auxj_ty(st->rt, aux_j_ty);
    u64 j_params = lk_nested_replace_params(st, own_jas.raw(), As);
    if (j_params == 0ULL) { return LK_REP_ERR; }
    if (lk_ind_objvec_push_owned(st->rt, &st->nested_exprs, j_params) == 0u) {
      st->err = LK_IND_ERR_OOM;
      return LK_REP_ERR;
    }
    if (lk_ind_objvec_push_borrowed(st->rt, &st->nested_aux_names, own_auxj_nm.raw()) == 0u) {
      st->err = LK_IND_ERR_OOM;
      return LK_REP_ERR;
    }
    if (lk_name_eq(st->pool, j_name, i_name) != 0u) {
      lk_inc(own_auxj_nm.raw());
      lk_inc(st->lvls);
      u64 aux_i = lk_expr_mk_const(st->rt, own_auxj_nm.raw(), st->lvls);
      aux_i = lk_ind_mk_app_n(st->rt, aux_i, As->size, As->data);
      if (aux_i != 0ULL && extra > 0ULL) {
        aux_i = lk_ind_mk_app_n(st->rt, aux_i, extra, args.ptr()->data + i_nparams);
      }
      if (aux_i == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      own_result.reset(aux_i);
    }
    LkIndObjVec *ac_raw = lk_ind_objvec_new(st->rt);
    if ((u64)ac_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::ScopedObjVec aux_ctors(st->rt, ac_raw);
    u64 j_cs = lk_induct_val_ctors(lk_cinfo_val(j_info));
    while (lk_is_scalar(j_cs) == 0u) {
      u64 jc_nm = lk_ctor_get(j_cs, 0u);
      u64 jc_info = lk_env_find(st->pool, st->env, jc_nm);
      if (jc_info == 0ULL) { st->err = LK_IND_ERR_INVALID; return LK_REP_ERR; }
      u64 ac_nm = lk_ind_name_replace_prefix(
        st->rt, st->pool, jc_nm, j_name, own_auxj_nm.raw());
      if (ac_nm == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      lean::scoped_obj_ref own_acnm(st->rt, ac_nm);
      u64 jc_lps = lk_cinfo_lparams(jc_info);
      if (lk_list_len(jc_lps) != lk_list_len(i_lvls)) {
        st->err = LK_IND_ERR_INVALID;
        return LK_REP_ERR;
      }
      u64 jc_ty0 = lk_expr_instantiate_lparams_checked(
        st->rt, st->pool, lk_cinfo_type(jc_info), jc_lps, i_lvls);
      if (jc_ty0 == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      lean::scoped_obj_ref own_jcty0(st->rt, jc_ty0);
      u64 jc_ty1 = lk_nested_inst_pi_params(st, own_jcty0.raw(), i_nparams, args.ptr()->data);
      if (jc_ty1 == 0ULL) { return LK_REP_ERR; }
      lean::scoped_obj_ref own_jcty1(st->rt, jc_ty1);
      u64 ac_ty = lk_lctx_mk_pi(st->rt, lctx, As->size, As->data, own_jcty1.raw(), 1u);
      if (ac_ty == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      u64 cd = lk_ctor_decl_mk(st->rt, own_acnm.steal(), ac_ty);
      if (cd == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      if (lk_ind_objvec_push_owned(st->rt, aux_ctors.ptr(), cd) == 0u) {
        st->err = LK_IND_ERR_OOM;
        return LK_REP_ERR;
      }
      j_cs = lk_ctor_get(j_cs, 1u);
    }
    u64 ac_list = lk_ind_vec_to_list(st->rt, aux_ctors.ptr()->data, aux_ctors.ptr()->size);
    if (ac_list == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    u64 j_val = lk_cinfo_val(j_info);
    u64 nt0 = st->new_types.data[0ULL];
    u32 aux_flags = ((lk_indtype_is_impredicative(nt0) != 0u) ? 1u : 0u) |
      (((lk_induct_val_is_k(j_val) != 0u) ? 1u : 0u) << 1u) |
      (((lk_induct_val_has_projections(j_val) != 0u) ? 1u : 0u) << 2u) |
      (((lk_indtype_has_large_elim(nt0) != 0u) ? 1u : 0u) << 4u);
    u64 aux_it = lk_indtype_mk_flags(
      st->rt, own_auxj_nm.steal(), own_auxj_ty.steal(), ac_list, aux_flags);
    if (aux_it == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    if (lk_ind_objvec_push_owned(st->rt, &st->new_types, aux_it) == 0u) {
      st->err = LK_IND_ERR_OOM;
      return LK_REP_ERR;
    }
    all = lk_ctor_get(all, 1u);
  }
  if (own_result.raw() == 0ULL) {
    st->err = LK_IND_ERR_INVALID;
    return LK_REP_ERR;
  }
  return own_result.steal();
}

/* Main nested-elimination worklist loop (`inductive.cpp:1136-1167`). Returns owned `aux_decl`. */
"

lk_cpp0! lkIndNestedWorklistSrc "
#include \"lk_inductive_nested.hpp\"

extern \"C\" u64 lk_nested_elim(LkNestedState *st) {
  if (st->new_types.size == 0ULL) {
    st->err = LK_IND_ERR_INVALID;
    return 0ULL;
  }
  u64 body0 = lk_nested_get_params(
    st, lk_indtype_type(st->new_types.data[0ULL]), &st->params_lctx, &st->params);
  if (body0 == 0ULL) {
    return 0ULL;
  }
  lk_dec(st->rt, body0);
  u64 qhead = 0ULL;
  while (qhead < st->new_types.size) {
    u64 it = st->new_types.data[qhead];
    lk_inc(it);
    lean::scoped_obj_ref own_it(st->rt, it);
    LkIndObjVec *nc_raw = lk_ind_objvec_new(st->rt);
    if ((u64)nc_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
    lean::ScopedObjVec new_cnstrs(st->rt, nc_raw);
    u64 cs = lk_indtype_ctors(own_it.raw());
    while (lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u);
      u64 cnm = lk_ctor_decl_name(cnstr);
      u64 lctx_raw = c0_mheap_malloc(&st->rt->mh, sizeof(LkLocalCtx));
      if (lctx_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
      LkLocalCtx *lctx = (LkLocalCtx *)lctx_raw;
      lk_lctx_init(lctx, st->pool);
      LkIndObjVec *as_raw = lk_ind_objvec_new(st->rt);
      if ((u64)as_raw == 0ULL) {
        lk_lctx_destroy(st->rt, lctx);
        c0_mheap_free(&st->rt->mh, lctx_raw);
        st->err = LK_IND_ERR_OOM;
        return 0ULL;
      }
      u64 final_cty = 0ULL;
      {
        lean::ScopedObjVec As(st->rt, as_raw);
        u64 cty_body = lk_nested_get_params(st, lk_ctor_decl_type(cnstr), lctx, As.ptr());
        if (cty_body != 0ULL) {
          lean::scoped_obj_ref own_body(st->rt, cty_body);
          LkIndObjVec *as_p = As.ptr();
          u64 rep = lean::replace_tpl_all(st->rt, own_body.raw(),
            [st, lctx, as_p](u64 cur, u64) -> u64 {
              return lk_nested_replace_if_nested(st, lctx, as_p, cur);
            }, true);
          if (rep != 0ULL) {
            lean::scoped_obj_ref own_rep(st->rt, rep);
            final_cty = lk_lctx_mk_pi(st->rt, lctx, as_p->size, as_p->data, own_rep.raw(), 1u);
            if (final_cty == 0ULL) {
              st->err = LK_IND_ERR_OOM;
            }
          } else if (st->err == LK_IND_OK) {
            st->err = LK_IND_ERR_OOM;
          }
        }
      }
      lk_lctx_destroy(st->rt, lctx);
      c0_mheap_free(&st->rt->mh, lctx_raw);
      if (final_cty == 0ULL) { return 0ULL; }
      lk_inc(cnm);
      u64 ncd = lk_ctor_decl_mk(st->rt, cnm, final_cty);
      if (ncd == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
      if (lk_ind_objvec_push_owned(st->rt, new_cnstrs.ptr(), ncd) == 0u) {
        st->err = LK_IND_ERR_OOM;
        return 0ULL;
      }
      cs = lk_ctor_get(cs, 1u);
    }
    u64 nc_list = lk_ind_vec_to_list(st->rt, new_cnstrs.ptr()->data, new_cnstrs.ptr()->size);
    if (nc_list == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
    u64 it_raw = own_it.raw();
    u64 it_nm = lk_indtype_name(it_raw);
    u64 it_ty = lk_indtype_type(it_raw);
    u32 it_flags = ((lk_indtype_is_impredicative(it_raw) != 0u) ? 1u : 0u) |
      (((lk_indtype_is_k(it_raw) != 0u) ? 1u : 0u) << 1u) |
      (((lk_indtype_has_projections(it_raw) != 0u) ? 1u : 0u) << 2u) |
      (((lk_indtype_has_eta(it_raw) != 0u) ? 1u : 0u) << 3u) |
      (((lk_indtype_has_large_elim(it_raw) != 0u) ? 1u : 0u) << 4u);
    lk_inc(it_nm);
    lk_inc(it_ty);
    u64 upd_it = lk_indtype_mk_flags(st->rt, it_nm, it_ty, nc_list, it_flags);
    if (upd_it == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
    u64 old_it = st->new_types.data[qhead];
    st->new_types.data[qhead] = upd_it;
    lk_dec(st->rt, old_it);
    qhead = qhead + 1ULL;
  }
  u64 types_list = lk_ind_vec_to_list(st->rt, st->new_types.data, st->new_types.size);
  if (types_list == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
  lk_inc(st->lparams);
  u64 aux_decl = lk_decl_mk_induct(
    st->rt, st->lparams, lk_box(st->nparams), types_list, st->is_unsafe);
  if (aux_decl == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
  return aux_decl;
}
"

/-! ## 2. Restoration, Post-Checks, & Top-Level `lk_env_add_inductive` -/

lk_cpp0! lkIndNestedRestoreSrc "
#include \"lk_inductive_nested.hpp\"

extern \"C\" LkEnv * lk_env_clone_for_nested(LkRuntime *rt, BiPool *pool, LkEnv *src) {
  u64 raw = c0_mheap_malloc(&rt->mh, sizeof(LkEnv));
  if (raw == 0ULL) {
    return (LkEnv *)0ULL;
  }
  LkEnv *dst = (LkEnv *)raw;
  lk_env_init(dst, src->trust_level);
  dst->quot_init = src->quot_init;
  if (src->cap != 0ULL && (u64)src->entries != 0ULL) {
    u64 i = 0ULL;
    while (i < src->cap) {
      if (src->entries[i].state == LK_SLOT_USED) {
        u32 rc = lk_env_add_const(rt, pool, dst, src->entries[i].cinfo);
        if (rc != LK_ENV_OK) {
          lk_env_destroy(rt, dst);
          c0_mheap_free(&rt->mh, raw);
          return (LkEnv *)0ULL;
        }
      }
      i = i + 1ULL;
    }
  }
  dst->upstream_env = src->upstream_env;
  dst->upstream_gen = src->upstream_gen;
  return dst;
}

extern \"C\" u64 lk_nested_find_aux_idx(LkNestedState *st, u64 aux_name) {
  u64 i = 0ULL;
  while (i < st->nested_aux_names.size) {
    if (lk_name_eq(st->pool, st->nested_aux_names.data[i], aux_name) != 0u) {
      return i;
    }
    i = i + 1ULL;
  }
  return LK_IND_NOT_FOUND;
}

static u64 find_aux_rec_idx(LkNestedState *st, u64 rec_name) {
  u64 i = 0ULL;
  while (i < st->aux_rec_old_names.size) {
    if (lk_name_eq(st->pool, st->aux_rec_old_names.data[i], rec_name) != 0u) {
      return i;
    }
    i = i + 1ULL;
  }
  return LK_IND_NOT_FOUND;
}

/* Upstream `mk_aux_rec_name_map` (`inductive.cpp:1179-1205`). */
extern \"C\" u32 lk_nested_mk_aux_rec_map(LkNestedState *st, LkEnv *aux_env, u64 orig_decl) {
  u64 orig_ts = lk_decl_induct_types(orig_decl);
  u64 main_nm = lk_indtype_name(lk_ctor_get(orig_ts, 0u));
  u64 main_ci = lk_env_find(st->pool, aux_env, main_nm);
  if (main_ci == 0ULL || lk_cinfo_kind(main_ci) != LK_CINFO_INDUCT) {
    return LK_IND_ERR_NESTED_RESTORE;
  }
  u64 main_rec_base = lk_mk_rec_name(st->rt, main_nm);
  if (main_rec_base == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_base(st->rt, main_rec_base);
  u64 all = lk_induct_val_all(lk_cinfo_val(main_ci));
  u64 i = 0ULL;
  u64 next_idx = 1ULL;
  while (lk_is_scalar(all) == 0u) {
    if (i >= st->orig_ntypes) {
      u64 ind_nm = lk_ctor_get(all, 0u);
      u64 old_rec = lk_mk_rec_name(st->rt, ind_nm);
      if (old_rec == 0ULL) { return LK_IND_ERR_OOM; }
      u64 new_rec = lk_name_append_index_after(st->rt, own_base.raw(), next_idx);
      if (new_rec == 0ULL) {
        lk_dec(st->rt, old_rec);
        return LK_IND_ERR_OOM;
      }
      if (lk_ind_objvec_push_owned(st->rt, &st->aux_rec_old_names, old_rec) == 0u) {
        lk_dec(st->rt, new_rec);
        return LK_IND_ERR_OOM;
      }
      if (lk_ind_objvec_push_owned(st->rt, &st->aux_rec_new_names, new_rec) == 0u) {
        return LK_IND_ERR_OOM;
      }
      next_idx = next_idx + 1ULL;
    }
    i = i + 1ULL;
    all = lk_ctor_get(all, 1u);
  }
  return LK_IND_OK;
}

/* Upstream `restore_constructor_name` (`inductive.cpp:904-913`). */
extern \"C\" u64 lk_nested_restore_ctor_name(LkNestedState *st, LkEnv *aux_env, u64 cnstr_name) {
  u64 ci = lk_env_find(st->pool, aux_env, cnstr_name);
  if (ci == 0ULL || lk_cinfo_kind(ci) != LK_CINFO_CTOR) {
    st->err = LK_IND_ERR_NESTED_RESTORE;
    return 0ULL;
  }
  u64 aux_i_nm = lk_ctor_val_induct(lk_cinfo_val(ci));
  u64 k = lk_nested_find_aux_idx(st, aux_i_nm);
  if (k == LK_IND_NOT_FOUND) {
    st->err = LK_IND_ERR_NESTED_RESTORE;
    return 0ULL;
  }
  u64 i_fn = lk_expr_get_app_fn(st->nested_exprs.data[k]);
  if (lk_obj_tag(i_fn) != LK_EXPR_CONST) {
    st->err = LK_IND_ERR_NESTED_RESTORE;
    return 0ULL;
  }
  u64 res = lk_ind_name_replace_prefix(
    st->rt, st->pool, cnstr_name, aux_i_nm, lk_ctor_get(i_fn, 0u));
  if (res == 0ULL) {
    st->err = LK_IND_ERR_OOM;
  }
  return res;
}

static u64 restore_nested_cb(
    LkNestedState *st, LkEnv *aux_env, LkIndObjVec *As, u64 t, u32 use_rec_map) {
  if (use_rec_map != 0u && lk_obj_tag(t) == LK_EXPR_CONST) {
    u64 rk = find_aux_rec_idx(st, lk_ctor_get(t, 0u));
    if (rk != LK_IND_NOT_FOUND) {
      u64 nr = st->aux_rec_new_names.data[rk];
      u64 ls = lk_ctor_get(t, 1u);
      lk_inc(nr);
      lk_inc(ls);
      u64 out = lk_expr_mk_const(st->rt, nr, ls);
      if (out == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      return out;
    }
  }
  u64 fn = lk_expr_get_app_fn(t);
  if (lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 fn_nm = lk_ctor_get(fn, 0u);
  u64 ak = lk_nested_find_aux_idx(st, fn_nm);
  if (ak != LK_IND_NOT_FOUND) {
    LkIndObjVec *args_raw = lk_ind_objvec_new(st->rt);
    if ((u64)args_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::ScopedObjVec args(st->rt, args_raw);
    if (lk_ind_get_app_args(st->rt, t, args.ptr()) == 0ULL) {
      st->err = LK_IND_ERR_OOM;
      return LK_REP_ERR;
    }
    if (args.ptr()->size < st->params.size) {
      st->err = LK_IND_ERR_NESTED_RESTORE;
      return LK_REP_ERR;
    }
    u64 abs = lk_expr_abstract(
      st->rt, st->pool, st->nested_exprs.data[ak], st->params.size, st->params.data);
    if (abs == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    lean::scoped_obj_ref own_abs(st->rt, abs);
    u64 new_t = lk_expr_instantiate_rev(st->rt, own_abs.raw(), As->size, As->data);
    if (new_t == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    u64 extra = args.ptr()->size - st->params.size;
    if (extra > 0ULL) {
      new_t = lk_ind_mk_app_n(st->rt, new_t, extra, args.ptr()->data + st->params.size);
      if (new_t == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
    }
    return new_t;
  }
  u64 c_ci = lk_env_find(st->pool, aux_env, fn_nm);
  if (c_ci != 0ULL && lk_cinfo_kind(c_ci) == LK_CINFO_CTOR) {
    u64 aux_i_nm = lk_ctor_val_induct(lk_cinfo_val(c_ci));
    u64 ck = lk_nested_find_aux_idx(st, aux_i_nm);
    if (ck != LK_IND_NOT_FOUND) {
      LkIndObjVec *args_raw = lk_ind_objvec_new(st->rt);
      if ((u64)args_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      lean::ScopedObjVec args(st->rt, args_raw);
      if (lk_ind_get_app_args(st->rt, t, args.ptr()) == 0ULL) {
        st->err = LK_IND_ERR_OOM;
        return LK_REP_ERR;
      }
      if (args.ptr()->size < st->params.size) {
        st->err = LK_IND_ERR_NESTED_RESTORE;
        return LK_REP_ERR;
      }
      u64 abs = lk_expr_abstract(
        st->rt, st->pool, st->nested_exprs.data[ck], st->params.size, st->params.data);
      if (abs == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      lean::scoped_obj_ref own_abs(st->rt, abs);
      u64 new_nested = lk_expr_instantiate_rev(st->rt, own_abs.raw(), As->size, As->data);
      if (new_nested == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      lean::scoped_obj_ref own_nn(st->rt, new_nested);
      LkIndObjVec *ia_raw = lk_ind_objvec_new(st->rt);
      if ((u64)ia_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      lean::ScopedObjVec i_args(st->rt, ia_raw);
      u64 i_head = lk_ind_get_app_args(st->rt, own_nn.raw(), i_args.ptr());
      if (i_head == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      if (lk_obj_tag(i_head) != LK_EXPR_CONST) {
        st->err = LK_IND_ERR_NESTED_RESTORE;
        return LK_REP_ERR;
      }
      u64 new_fn_nm = lk_ind_name_replace_prefix(
        st->rt, st->pool, fn_nm, aux_i_nm, lk_ctor_get(i_head, 0u));
      if (new_fn_nm == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      u64 i_lvls = lk_ctor_get(i_head, 1u);
      lk_inc(i_lvls);
      u64 new_fn = lk_expr_mk_const(st->rt, new_fn_nm, i_lvls);
      u64 new_t = lk_ind_mk_app_n(st->rt, new_fn, i_args.ptr()->size, i_args.ptr()->data);
      u64 extra = args.ptr()->size - st->params.size;
      if (new_t != 0ULL && extra > 0ULL) {
        new_t = lk_ind_mk_app_n(st->rt, new_t, extra, args.ptr()->data + st->params.size);
      }
      if (new_t == 0ULL) { st->err = LK_IND_ERR_OOM; return LK_REP_ERR; }
      return new_t;
    }
  }
  return 0ULL;
}

/* Upstream `restore_nested` (`inductive.cpp:915-963`). */
extern \"C\" u64 lk_nested_restore_expr(
    LkNestedState *st, LkEnv *aux_env, u64 e, u32 use_rec_map) {
  u64 lctx_raw = c0_mheap_malloc(&st->rt->mh, sizeof(LkLocalCtx));
  if (lctx_raw == 0ULL) { st->err = LK_IND_ERR_OOM; return 0ULL; }
  LkLocalCtx *lctx = (LkLocalCtx *)lctx_raw;
  lk_lctx_init(lctx, st->pool);
  LkIndObjVec *as_raw = lk_ind_objvec_new(st->rt);
  if ((u64)as_raw == 0ULL) {
    lk_lctx_destroy(st->rt, lctx);
    c0_mheap_free(&st->rt->mh, lctx_raw);
    st->err = LK_IND_ERR_OOM;
    return 0ULL;
  }
  u64 out = 0ULL;
  {
    lean::ScopedObjVec As(st->rt, as_raw);
    u32 is_pi_flag = (lk_obj_tag(e) == LK_EXPR_FORALLE) ? 1u : 0u;
    lk_inc(e);
    lean::scoped_obj_ref own_cur(st->rt, e);
    u64 i = 0ULL;
    u32 ok = 1u;
    while (i < st->params.size) {
      u32 tag = lk_obj_tag(own_cur.raw());
      if (tag != LK_EXPR_FORALLE && tag != LK_EXPR_LAM) {
        st->err = LK_IND_ERR_NESTED_RESTORE;
        ok = 0u;
        break;
      }
      u64 fv = lk_lctx_mk_cdecl_fresh(
        st->rt, lctx, &st->ngen,
        lk_ctor_get(own_cur.raw(), 0u), lk_ctor_get(own_cur.raw(), 1u),
        lk_expr_binder_info(own_cur.raw()));
      if (fv == 0ULL || lk_ind_objvec_push_owned(st->rt, As.ptr(), fv) == 0u) {
        st->err = LK_IND_ERR_OOM;
        ok = 0u;
        break;
      }
      u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_cur.raw(), 2u), fv);
      if (nxt == 0ULL) { st->err = LK_IND_ERR_OOM; ok = 0u; break; }
      own_cur.reset(nxt);
      i = i + 1ULL;
    }
    if (ok != 0u) {
      LkIndObjVec *as_p = As.ptr();
      u64 rep = lean::replace_tpl_all(st->rt, own_cur.raw(),
        [st, aux_env, as_p, use_rec_map](u64 t, u64) -> u64 {
          return restore_nested_cb(st, aux_env, as_p, t, use_rec_map);
        }, true);
      if (rep != 0ULL) {
        lean::scoped_obj_ref own_rep(st->rt, rep);
        out = (is_pi_flag != 0u)
          ? lk_lctx_mk_pi(st->rt, lctx, as_p->size, as_p->data, own_rep.raw(), 1u)
          : lk_lctx_mk_lambda(st->rt, lctx, as_p->size, as_p->data, own_rep.raw(), 1u);
        if (out == 0ULL) { st->err = LK_IND_ERR_OOM; }
      } else if (st->err == LK_IND_OK) {
        st->err = LK_IND_ERR_OOM;
      }
    }
  }
  lk_lctx_destroy(st->rt, lctx);
  c0_mheap_free(&st->rt->mh, lctx_raw);
  return out;
}

"

/-! ## 3. Process Recursor, Post-Checks, & Top-Level `lk_env_add_inductive` -/

lk_cpp0! lkIndNestedEntrySrc "
#include \"lk_inductive_nested.hpp\"

static u64 entry_find_aux_rec_idx(LkNestedState *st, u64 rec_name) {
  u64 i = 0ULL;
  while (i < st->aux_rec_old_names.size) {
    if (lk_name_eq(st->pool, st->aux_rec_old_names.data[i], rec_name) != 0u) {
      return i;
    }
    i = i + 1ULL;
  }
  return LK_IND_NOT_FOUND;
}

static u32 entry_add_const_tracked(LkNestedState *st, u64 ci, u64 nm) {
  u32 rc = lk_env_add_const(st->rt, st->pool, st->env, ci);
  if (rc == LK_ENV_DUP) { return LK_IND_ERR_DUP_NAME; }
  if (rc != LK_ENV_OK) { return LK_IND_ERR_OOM; }
  if (lk_ind_objvec_push_borrowed(st->rt, &st->restored_names, nm) == 0u) {
    lk_env_erase(st->rt, st->pool, st->env, nm);
    return LK_IND_ERR_OOM;
  }
  return LK_IND_OK;
}

/* Upstream `process_rec` (`inductive.cpp:1253-1277`). */
extern \"C\" u32 lk_nested_process_rec(
    LkNestedState *st, LkEnv *aux_env, u64 rec_name, u64 all_ind_names) {
  u64 rk = entry_find_aux_rec_idx(st, rec_name);
  u64 new_rec_nm = (rk != LK_IND_NOT_FOUND) ? st->aux_rec_new_names.data[rk] : rec_name;
  u32 is_aux_rec = (rk != LK_IND_NOT_FOUND) ? 1u : 0u;
  u64 rec_ci = lk_env_find(st->pool, aux_env, rec_name);
  if (rec_ci == 0ULL || lk_cinfo_kind(rec_ci) != LK_CINFO_REC) {
    return LK_IND_ERR_NESTED_RESTORE;
  }
  u64 new_rec_ty = lk_nested_restore_expr(st, aux_env, lk_cinfo_type(rec_ci), 1u);
  if (new_rec_ty == 0ULL) {
    return (st->err != LK_IND_OK) ? st->err : LK_IND_ERR_OOM;
  }
  lean::scoped_obj_ref own_rty(st->rt, new_rec_ty);
  u64 rval = lk_cinfo_val(rec_ci);
  LkIndObjVec *nr_raw = lk_ind_objvec_new(st->rt);
  if ((u64)nr_raw == 0ULL) { return LK_IND_ERR_OOM; }
  lean::ScopedObjVec new_rules(st->rt, nr_raw);
  u64 rs = lk_rec_val_rules(rval);
  while (lk_is_scalar(rs) == 0u) {
    u64 rule = lk_ctor_get(rs, 0u);
    u64 new_rhs = lk_nested_restore_expr(st, aux_env, lk_rec_rule_rhs(rule), 1u);
    if (new_rhs == 0ULL) {
      return (st->err != LK_IND_OK) ? st->err : LK_IND_ERR_OOM;
    }
    lean::scoped_obj_ref own_rhs(st->rt, new_rhs);
    u64 cnm = lk_rec_rule_ctor(rule);
    u64 new_cnm = 0ULL;
    if (is_aux_rec != 0u) {
      new_cnm = lk_nested_restore_ctor_name(st, aux_env, cnm);
      if (new_cnm == 0ULL) {
        return (st->err != LK_IND_OK) ? st->err : LK_IND_ERR_NESTED_RESTORE;
      }
    } else {
      lk_inc(cnm);
      new_cnm = cnm;
    }
    u64 nf = lk_rec_rule_nfields(rule);
    lk_inc(nf);
    u64 nr = lk_rec_rule_mk(st->rt, new_cnm, nf, own_rhs.steal());
    if (nr == 0ULL) { return LK_IND_ERR_OOM; }
    if (lk_ind_objvec_push_owned(st->rt, new_rules.ptr(), nr) == 0u) {
      return LK_IND_ERR_OOM;
    }
    rs = lk_ctor_get(rs, 1u);
  }
  if (lk_env_contains(st->pool, st->env, new_rec_nm) != 0u) {
    return LK_IND_ERR_DUP_NAME;
  }
  u64 nr_list = lk_ind_vec_to_list(st->rt, new_rules.ptr()->data, new_rules.ptr()->size);
  if (nr_list == 0ULL) { return LK_IND_ERR_OOM; }
  u64 rlps = lk_cinfo_lparams(rec_ci);
  lk_inc(new_rec_nm);
  lk_inc(rlps);
  u64 cval = lk_cval_mk(st->rt, new_rec_nm, rlps, own_rty.steal());
  if (cval == 0ULL) {
    lk_dec(st->rt, nr_list);
    return LK_IND_ERR_OOM;
  }
  u64 np = lk_rec_val_nparams(rval);
  u64 ni = lk_rec_val_nindices(rval);
  u64 nmot = lk_rec_val_nmotives(rval);
  u64 nmin = lk_rec_val_nminors(rval);
  lk_inc(all_ind_names); lk_inc(np); lk_inc(ni); lk_inc(nmot); lk_inc(nmin);
  u32 flags = (lk_rec_val_k(rval) & 1u) | ((lk_rec_val_is_unsafe(rval) & 1u) << 1u);
  u64 nv = lk_rec_val_mk(st->rt, cval, all_ind_names, np, ni, nmot);
  nv = lk_rec_val_finish(st->rt, nv, nmin, nr_list, flags);
  if (nv == 0ULL) { return LK_IND_ERR_OOM; }
  u64 ci = lk_cinfo_mk_rec(st->rt, nv);
  if (ci == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_ci(st->rt, ci);
  u32 arc = entry_add_const_tracked(st, own_ci.raw(), new_rec_nm);
  if (arc != LK_IND_OK) { return arc; }
  if (lk_ind_objvec_push_borrowed(st->rt, &st->new_rec_names, new_rec_nm) == 0u) {
    return LK_IND_ERR_OOM;
  }
  return LK_IND_OK;
}

static u32 check_aux2nested_params(LkNestedState *st, u64 orig_decl) {
  u64 lps = lk_decl_induct_lparams(orig_decl);
  u64 i = 0ULL;
  while (i < st->nested_exprs.size) {
    u64 chk = st->ops->check_fn(
      st->ops->tc_ctx, st->env, &st->params_lctx, st->safety, st->nested_exprs.data[i], lps);
    if (chk == 0ULL) { return LK_IND_ERR_TC_FAILED; }
    lk_dec(st->rt, chk);
    i = i + 1ULL;
  }
  return LK_IND_OK;
}

/* Post-restoration defensive re-check (`inductive.cpp:1339-1353`) on ctors & recursors. */
extern \"C\" u32 lk_nested_post_checks(LkNestedState *st, u64 orig_decl) {
  u64 lps = lk_decl_induct_lparams(orig_decl);
  u64 empty_raw = c0_mheap_malloc(&st->rt->mh, sizeof(LkLocalCtx));
  if (empty_raw == 0ULL) { return LK_IND_ERR_OOM; }
  LkLocalCtx *elctx = (LkLocalCtx *)empty_raw;
  lk_lctx_init(elctx, st->pool);
  u32 rc = LK_IND_OK;
  u64 ts = lk_decl_induct_types(orig_decl);
  while (lk_is_scalar(ts) == 0u && rc == LK_IND_OK) {
    u64 cs = lk_indtype_ctors(lk_ctor_get(ts, 0u));
    while (lk_is_scalar(cs) == 0u && rc == LK_IND_OK) {
      u64 cnm = lk_ctor_decl_name(lk_ctor_get(cs, 0u));
      u64 cci = lk_env_find(st->pool, st->env, cnm);
      if (cci == 0ULL) { rc = LK_IND_ERR_NESTED_RESTORE; break; }
      u64 chk = st->ops->check_fn(
        st->ops->tc_ctx, st->env, elctx, st->safety, lk_cinfo_type(cci), lps);
      if (chk == 0ULL) { rc = LK_IND_ERR_TC_FAILED; break; }
      lk_dec(st->rt, chk);
      cs = lk_ctor_get(cs, 1u);
    }
    ts = lk_ctor_get(ts, 1u);
  }
  u64 ri = 0ULL;
  while (ri < st->new_rec_names.size && rc == LK_IND_OK) {
    u64 rci = lk_env_find(st->pool, st->env, st->new_rec_names.data[ri]);
    if (rci == 0ULL) { rc = LK_IND_ERR_NESTED_RESTORE; break; }
    u64 rlps = lk_cinfo_lparams(rci);
    u64 chk = st->ops->check_fn(
      st->ops->tc_ctx, st->env, elctx, st->safety, lk_cinfo_type(rci), rlps);
    if (chk == 0ULL) { rc = LK_IND_ERR_REC_CHECK; break; }
    lk_dec(st->rt, chk);
    u64 rs = lk_rec_val_rules(lk_cinfo_val(rci));
    while (lk_is_scalar(rs) == 0u && rc == LK_IND_OK) {
      u64 rchk = st->ops->check_fn(
        st->ops->tc_ctx, st->env, elctx, st->safety, lk_rec_rule_rhs(lk_ctor_get(rs, 0u)), rlps);
      if (rchk == 0ULL) { rc = LK_IND_ERR_REC_CHECK; break; }
      lk_dec(st->rt, rchk);
      rs = lk_ctor_get(rs, 1u);
    }
    ri = ri + 1ULL;
  }
  lk_lctx_destroy(st->rt, elctx);
  c0_mheap_free(&st->rt->mh, empty_raw);
  return rc;
}

static u64 orig_all_names_list(LkRuntime *rt, u64 orig_decl) {
  LkIndObjVec *v_raw = lk_ind_objvec_new(rt);
  if ((u64)v_raw == 0ULL) { return 0ULL; }
  lean::ScopedObjVec v(rt, v_raw);
  u64 ts = lk_decl_induct_types(orig_decl);
  while (lk_is_scalar(ts) == 0u) {
    if (lk_ind_objvec_push_borrowed(rt, v.ptr(), lk_indtype_name(lk_ctor_get(ts, 0u))) == 0u) {
      return 0ULL;
    }
    ts = lk_ctor_get(ts, 1u);
  }
  return lk_ind_vec_to_list(rt, v.ptr()->data, v.ptr()->size);
}

/* Top-level `environment::add_inductive` (`inductive.cpp:1235-1355`). */
extern \"C\" u32 lk_env_add_inductive(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, LkIndTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || (u64)ops == 0ULL || decl == 0ULL) {
    return LK_IND_ERR_INVALID;
  }
  if (lk_decl_kind(decl) != LK_DECL_INDUCT || lk_is_scalar(lk_decl_induct_nparams(decl)) == 0u) {
    return LK_IND_ERR_INVALID;
  }
  u32 pre_rc = lk_ind_precheck_decl(rt, pool, decl);
  if (pre_rc != LK_IND_OK) {
    return pre_rc;
  }
  LkNestedState *st = lk_nested_state_new(rt, pool, env, decl, ops);
  if ((u64)st == 0ULL) {
    return LK_IND_ERR_OOM;
  }
  u64 aux_decl = lk_nested_elim(st);
  if (aux_decl == 0ULL) {
    u32 rc = (st->err != LK_IND_OK) ? st->err : LK_IND_ERR_OOM;
    lk_nested_state_destroy(st, 0u);
    return rc;
  }
  lean::scoped_obj_ref own_aux_decl(rt, aux_decl);
  u64 nnested = st->nested_aux_names.size;
  if (nnested == 0ULL) {
    u32 rc = lk_ind_add_core(rt, pool, env, own_aux_decl.raw(), 0ULL, ops);
    lk_nested_state_destroy(st, 0u);
    return rc;
  }

  /* Nested path: run Phase 1 in throwaway `aux_env`, then 3-pass restore into `env`. */
  LkEnv *aux_env = lk_env_clone_for_nested(rt, pool, env);
  if ((u64)aux_env == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return LK_IND_ERR_OOM;
  }
  u32 rc = lk_ind_add_core(rt, pool, aux_env, own_aux_decl.raw(), nnested, ops);
  if (rc == LK_IND_OK) {
    rc = lk_nested_mk_aux_rec_map(st, aux_env, decl);
  }
  if (rc == LK_IND_OK) {
    u64 all_names = orig_all_names_list(rt, decl);
    if (all_names == 0ULL) {
      rc = LK_IND_ERR_OOM;
    } else {
      lean::scoped_obj_ref own_all(rt, all_names);
      /* Pass 1: Add all restored 7-flag `InductiveVal`s (`inductive.cpp:1292-1303`). */
      u64 ts = lk_decl_induct_types(decl);
      while (lk_is_scalar(ts) == 0u && rc == LK_IND_OK) {
        u64 it = lk_ctor_get(ts, 0u);
        u64 inm = lk_indtype_name(it);
        u64 ici = lk_env_find(pool, aux_env, inm);
        if (ici == 0ULL || lk_cinfo_kind(ici) != LK_CINFO_INDUCT) {
          rc = LK_IND_ERR_NESTED_RESTORE;
          break;
        }
        if (lk_env_contains(pool, env, inm) != 0u) {
          rc = LK_IND_ERR_DUP_NAME;
          break;
        }
        u64 iv = lk_cinfo_val(ici);
        u64 ilps = lk_cinfo_lparams(ici);
        u64 ity = lk_cinfo_type(ici);
        u64 inp = lk_induct_val_nparams(iv);
        u64 ini = lk_induct_val_nindices(iv);
        u64 ictors = lk_induct_val_ctors(iv);
        u64 inn = lk_induct_val_nnested(iv);
        u32 iflags = (lk_induct_val_is_rec(iv) & 1u) |
          ((lk_induct_val_is_unsafe(iv) & 1u) << 1u) |
          ((lk_induct_val_is_impredicative(iv) & 1u) << 2u) |
          ((lk_induct_val_is_k(iv) & 1u) << 3u) |
          ((lk_induct_val_has_projections(iv) & 1u) << 4u) |
          ((lk_induct_val_has_eta(iv) & 1u) << 5u) |
          ((lk_induct_val_has_large_elim(iv) & 1u) << 6u);
        lk_inc(inm); lk_inc(ilps); lk_inc(ity);
        u64 cval = lk_cval_mk(rt, inm, ilps, ity);
        if (cval == 0ULL) { rc = LK_IND_ERR_OOM; break; }
        lk_inc(inp); lk_inc(ini); lk_inc(own_all.raw()); lk_inc(ictors); lk_inc(inn);
        u64 niv = lk_induct_val_mk(rt, cval, inp, ini, own_all.raw(), ictors);
        niv = lk_induct_val_finish(rt, niv, inn, iflags);
        u64 nci = (niv != 0ULL) ? lk_cinfo_mk_induct(rt, niv) : 0ULL;
        if (nci == 0ULL) { rc = LK_IND_ERR_OOM; break; }
        lean::scoped_obj_ref own_nci(rt, nci);
        rc = entry_add_const_tracked(st, own_nci.raw(), inm);
        ts = lk_ctor_get(ts, 1u);
      }
      /* Nested param check BEFORE constructors/recursors exist (`inductive.cpp:1308-1313`)! */
      if (rc == LK_IND_OK) {
        rc = check_aux2nested_params(st, decl);
      }
      /* Pass 2: Add restored `ConstructorVal`s and `RecursorVal`s (`inductive.cpp:1314-1330`). */
      ts = lk_decl_induct_types(decl);
      while (lk_is_scalar(ts) == 0u && rc == LK_IND_OK) {
        u64 it = lk_ctor_get(ts, 0u);
        u64 inm = lk_indtype_name(it);
        u64 ici = lk_env_find(pool, aux_env, inm);
        if (ici == 0ULL || lk_cinfo_kind(ici) != LK_CINFO_INDUCT) {
          rc = LK_IND_ERR_NESTED_RESTORE;
          break;
        }
        u64 cs = lk_induct_val_ctors(lk_cinfo_val(ici));
        while (lk_is_scalar(cs) == 0u && rc == LK_IND_OK) {
          u64 cnm = lk_ctor_get(cs, 0u);
          u64 cci = lk_env_find(pool, aux_env, cnm);
          if (cci == 0ULL || lk_cinfo_kind(cci) != LK_CINFO_CTOR) {
            rc = LK_IND_ERR_NESTED_RESTORE;
            break;
          }
          if (lk_env_contains(pool, env, cnm) != 0u) {
            rc = LK_IND_ERR_DUP_NAME;
            break;
          }
          u64 new_cty = lk_nested_restore_expr(st, aux_env, lk_cinfo_type(cci), 0u);
          if (new_cty == 0ULL) {
            rc = (st->err != LK_IND_OK) ? st->err : LK_IND_ERR_OOM;
            break;
          }
          u64 cv = lk_cinfo_val(cci);
          u64 clps = lk_cinfo_lparams(cci);
          u64 cind = lk_ctor_val_induct(cv);
          u64 ccidx = lk_ctor_val_cidx(cv);
          u64 cnp = lk_ctor_val_nparams(cv);
          u64 cnf = lk_ctor_val_nfields(cv);
          lk_inc(cnm); lk_inc(clps);
          u64 ccval = lk_cval_mk(rt, cnm, clps, new_cty);
          if (ccval == 0ULL) { rc = LK_IND_ERR_OOM; break; }
          lk_inc(cind); lk_inc(ccidx); lk_inc(cnp); lk_inc(cnf);
          u64 ncv = lk_ctor_val_mk(rt, ccval, cind, ccidx, cnp, cnf);
          ncv = lk_ctor_val_set_unsafe(ncv, lk_ctor_val_is_unsafe(cv));
          u64 ncci = (ncv != 0ULL) ? lk_cinfo_mk_ctor(rt, ncv) : 0ULL;
          if (ncci == 0ULL) { rc = LK_IND_ERR_OOM; break; }
          lean::scoped_obj_ref own_ncci(rt, ncci);
          rc = entry_add_const_tracked(st, own_ncci.raw(), cnm);
          cs = lk_ctor_get(cs, 1u);
        }
        if (rc == LK_IND_OK) {
          u64 rnm = lk_mk_rec_name(rt, inm);
          if (rnm == 0ULL) {
            rc = LK_IND_ERR_OOM;
          } else {
            lean::scoped_obj_ref own_rnm(rt, rnm);
            rc = lk_nested_process_rec(st, aux_env, own_rnm.raw(), own_all.raw());
          }
        }
        ts = lk_ctor_get(ts, 1u);
      }
      u64 ai = 0ULL;
      while (ai < st->aux_rec_old_names.size && rc == LK_IND_OK) {
        rc = lk_nested_process_rec(st, aux_env, st->aux_rec_old_names.data[ai], own_all.raw());
        ai = ai + 1ULL;
      }
      /* Pass 3: Defensive post-restoration `tc.check` on ctors & recs (`inductive.cpp:1339`). */
      if (rc == LK_IND_OK) {
        rc = lk_nested_post_checks(st, decl);
      }
    }
  }
  lk_env_destroy(rt, aux_env);
  c0_mheap_free(&rt->mh, (u64)aux_env);
  lk_nested_state_destroy(st, (rc != LK_IND_OK) ? 1u : 0u);
  return rc;
}
"

/-- All Phase 2 nested-inductive & top-level `lk_env_add_inductive` C++0 functions. -/
@[expose] def lkIndNested_fns : List Fn :=
  lkIndNestedElimSrc_fns ++ lkIndNestedWorklistSrc_fns ++
  lkIndNestedRestoreSrc_fns ++ lkIndNestedEntrySrc_fns

/-- Closed acyclic module combining Phase 1 (`lkIndMod`) + Phase 2 (`lkIndNested_fns`). -/
@[expose] def lkIndFullMod : LeanQbe.T.Module :=
  { fns := lkIndMod.fns ++ lkIndNested_fns
    externs := []
    exits := [] }

end

#guard lkIndNested_fns.all (fun f => f.as.length <= 6)
#guard (lkIndFullMod.fns.map Fn.name).eraseDups.length == lkIndFullMod.fns.length
#guard lkIndFullMod.checkAcyclicTrie == true

public section

theorem lkIndFullMod_checkAcyclicTrie : lkIndFullMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkIndNested_fns_wf : ∀ f ∈ lkIndNested_fns, f.Wf := by
  intro f hf
  simp only [lkIndNested_fns, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact lkIndNestedElimSrc_fns_wf f h1
  · exact lkIndNestedWorklistSrc_fns_wf f h2
  · exact lkIndNestedRestoreSrc_fns_wf f h3
  · exact lkIndNestedEntrySrc_fns_wf f h4

end

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
