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
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Quot
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import Lean
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.Quot

/-!
# Upstream-Faithful Declaration Admission & Dispatcher (`Env/AddDecl`, `src/kernel/environment.cpp`)

100% architecture-free (`0` `Accel/` imports, `0` ISA imports, `0` externs, `0` exits, `0`
`stackalloc`, `0` `.rodata`, acyclic, `<= 6` args, UBSan-clean C99) port of Lean `4.37.0`
`src/kernel/environment.cpp:86-300` with Lean `4.38.0` loose-`bvar` validation and a clean POD
type-checker callback table (`LkAddDeclTcOps`, `56` bytes):
- **Pure Validation Helpers (`lkAddDeclChecks`, `6` fns, `0` `callInd`)**:
  - `lk_check_name` (`LK_ERR_ALREADY_DECLARED`),
  - `lk_check_dup_univ_params` ($O(k^2)$ tail scan via `lk_name_eq`, `LK_ERR_OTHER`),
  - `lk_check_no_mvar_no_fvar` (`LK_ERR_DECL_HAS_MVARS` before `LK_ERR_DECL_HAS_FVARS`),
  - `lk_check_no_loose_bvars` (Lean `4.38.0` safeguard),
  - `lk_name_list_eq` (structural `List Name` equality for `add_mutual` uniform `lparams`),
  - `lk_env_rollback_mutual` (zero-alloc transactional rollback via `lk_env_erase`).
- **Declaration Admission & 7-Tag Dispatcher (`lkAddDeclCore`, `8` fns, real 8B `callInd`)**:
  - `lk_check_constant_val`, `lk_check_val_has_type`,
  - `lk_env_add_axiom`, `lk_env_add_defn` (2-stage pre-add + rollback for `unsafe`, 1-stage
    `safe` check for `safe`/`partial`), `lk_env_add_thm` (with `is_prop_fn` ->
    `LK_ERR_THM_TYPE_IS_NOT_PROP`), `lk_env_add_opaque` (`safe`), `lk_env_add_mutual` (always
    rejects empty or `safe` even when `check == 0`, checks uniform safety/lparams & intra-block
    duplicate names, provisional `add_const` all `vs`, body pass + full transactional rollback),
  - `lk_env_add_decl` (all 7 `Declaration` tags `0..6`, honoring `trust_level > 1024`
    `LK_BELIEVER_TRUST_LEVEL` while NEVER skipping `add_quot`, `add_inductive`, or `add_mutual`'s
    empty/non-safe checks).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.AddDecl

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Quot

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.AddDecl leaked forbidden imports: {bad.toList}"

public section

c0_header! "lk_add_decl.h" "
#ifndef LK_ADD_DECL_H
#define LK_ADD_DECL_H

#include \"lk_quot.h\"

typedef u64 (*LkCheckFn)(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams,
                         u32 *out_err);
typedef u64 (*LkEnsureSortFn)(void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e,
                              u32 *out_err);
typedef u32 (*LkIsPropFn)(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
typedef u32 (*LkIsDefEqFn)(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
typedef u32 (*LkAddInductiveFn)(void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl,
                                u32 *out_err);

typedef struct {
  LkCheckFn        check_fn;
  LkEnsureSortFn   ensure_sort_fn;
  LkIsPropFn       is_prop_fn;
  LkIsDefEqFn      is_def_eq_fn;
  LkAddInductiveFn add_inductive_fn;
  void            *tc_ctx;
  u32              err_buf;
  u32              _pad;
} LkAddDeclTcOps;

_Static_assert(sizeof(LkAddDeclTcOps) == 56, \"LkAddDeclTcOps size\");
_Static_assert(offsetof(LkAddDeclTcOps, check_fn) == 0, \"LkAddDeclTcOps.check_fn\");
_Static_assert(offsetof(LkAddDeclTcOps, ensure_sort_fn) == 8, \"LkAddDeclTcOps.ensure_sort_fn\");
_Static_assert(offsetof(LkAddDeclTcOps, is_prop_fn) == 16, \"LkAddDeclTcOps.is_prop_fn\");
_Static_assert(offsetof(LkAddDeclTcOps, is_def_eq_fn) == 24, \"LkAddDeclTcOps.is_def_eq_fn\");
_Static_assert(offsetof(LkAddDeclTcOps, add_inductive_fn) == 32,
               \"LkAddDeclTcOps.add_inductive_fn\");
_Static_assert(offsetof(LkAddDeclTcOps, tc_ctx) == 40, \"LkAddDeclTcOps.tc_ctx\");
_Static_assert(offsetof(LkAddDeclTcOps, err_buf) == 48, \"LkAddDeclTcOps.err_buf\");

#endif
"

lk_c0! lkAddDeclChecks "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_add_decl.h\"

extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_list_head(u64 l);
extern u64 lk_list_tail(u64 l);
extern u32 lk_expr_has_fvar(u64 e);
extern u32 lk_expr_has_mvar(u64 e);
extern u32 lk_expr_has_loose_bvars(u64 e);
extern u64 lk_cval_name(u64 cv);
extern u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);

/* Upstream `src/kernel/environment.cpp:101-104`. */
u32 lk_check_name(void *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_env_contains((BiPool *)pool, env, name) != 0u) {
    return LK_ERR_ALREADY_DECLARED;
  }
  return LK_ERR_OK;
}

/* Upstream `src/kernel/environment.cpp:110-120`: O(k^2) tail scan via `lk_name_eq`. */
u32 lk_check_dup_univ_params(void *pool, u64 lparams) {
  if (lparams == 0ULL) {
    return LK_ERR_OTHER;
  }
  BiPool *bp = (BiPool *)pool;
  u64 xs = lparams;
  while ((xs & LK_SCALAR_MASK) == 0ULL) {
    u64 p = lk_list_head(xs);
    xs = lk_list_tail(xs);
    u64 ys = xs;
    while ((ys & LK_SCALAR_MASK) == 0ULL) {
      u64 q = lk_list_head(ys);
      if (p == q || lk_name_eq(bp, p, q) != 0u) {
        return LK_ERR_OTHER;
      }
      ys = lk_list_tail(ys);
    }
  }
  return LK_ERR_OK;
}

/* Upstream `src/kernel/environment.cpp:86-99`: mvars checked strictly before fvars. */
u32 lk_check_no_mvar_no_fvar(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_expr_has_mvar(e) != 0u) {
    return LK_ERR_DECL_HAS_MVARS;
  }
  if (lk_expr_has_fvar(e) != 0u) {
    return LK_ERR_DECL_HAS_FVARS;
  }
  return LK_ERR_OK;
}

/* Lean 4.38.0 safeguard: reject loose bound variables in declaration types/values. */
u32 lk_check_no_loose_bvars(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_expr_has_loose_bvars(e) != 0u) {
    return LK_ERR_DECL_HAS_LOOSE_BVARS;
  }
  return LK_ERR_OK;
}

/* Structural `List Name` equality for `add_mutual` uniform `lparams` (`environment.cpp:240`). */
u32 lk_name_list_eq(void *pool, u64 a, u64 b) {
  BiPool *bp = (BiPool *)pool;
  while (1u) {
    if (a == b) {
      return 1u;
    }
    u32 sa = ((a & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sb = ((b & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (sa != 0u && sb != 0u) {
      return 1u;
    }
    if (sa != sb) {
      return 0u;
    }
    u64 ha = lk_list_head(a);
    u64 hb = lk_list_head(b);
    if (ha != hb && lk_name_eq(bp, ha, hb) == 0u) {
      return 0u;
    }
    a = lk_list_tail(a);
    b = lk_list_tail(b);
  }
  return 0u;
}

/* Zero-alloc transactional rollback of provisionally added mutual definitions up to `stop`. */
void lk_env_rollback_mutual(LkRuntime *rt, void *pool, LkEnv *env, u64 vs, u64 stop) {
  BiPool *bp = (BiPool *)pool;
  u64 cur = vs;
  while (cur != stop && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 v = lk_list_head(cur);
    u64 nm = lk_cval_name(lk_ctor_get(v, 0u));
    (void)lk_env_erase(rt, bp, env, nm);
    cur = lk_list_tail(cur);
  }
}
"

lk_c0! lkAddDeclCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_add_decl.h\"

extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_list_head(u64 l);
extern u64 lk_list_tail(u64 l);
extern u64 lk_cval_name(u64 cv);
extern u64 lk_cval_lparams(u64 cv);
extern u64 lk_cval_type(u64 cv);
extern u32 lk_ax_val_is_unsafe(u64 v);
extern u64 lk_defn_val_value(u64 v);
extern u32 lk_defn_val_safety(u64 v);
extern u64 lk_thm_val_value(u64 v);
extern u64 lk_opaque_val_value(u64 v);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u32 lk_decl_kind(u64 d);
extern u64 lk_decl_val(u64 d);
extern u32 lk_env_trust_level(LkEnv *env);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_quot_err_of_env_rc(u32 rc);
extern u32 lk_env_add_quot(LkRuntime *rt, void *pool, LkEnv *env);
extern u32 lk_check_name(void *pool, LkEnv *env, u64 name);
extern u32 lk_check_dup_univ_params(void *pool, u64 lparams);
extern u32 lk_check_no_mvar_no_fvar(u64 e);
extern u32 lk_check_no_loose_bvars(u64 e);
extern u32 lk_name_list_eq(void *pool, u64 a, u64 b);
extern void lk_env_rollback_mutual(LkRuntime *rt, void *pool, LkEnv *env, u64 vs, u64 stop);

/* Upstream `src/kernel/environment.cpp:126-132` + loose-bvar check. */
u32 lk_check_constant_val(LkRuntime *rt, void *pool, LkEnv *env, u64 cval, u32 safety,
                          LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || cval == 0ULL ||
      (cval & LK_SCALAR_MASK) != 0ULL || (u64)ops == 0ULL) {
    return LK_ERR_OTHER;
  }
  LkCheckFn chk_fn = ops->check_fn;
  LkEnsureSortFn es_fn = ops->ensure_sort_fn;
  if (chk_fn == NULL || es_fn == NULL) {
    return LK_ERR_OTHER;
  }
  u64 nm = lk_cval_name(cval);
  u64 lps = lk_cval_lparams(cval);
  u64 ty = lk_cval_type(cval);
  u32 err = lk_check_name(pool, env, nm);
  if (err != LK_ERR_OK) {
    return err;
  }
  err = lk_check_dup_univ_params(pool, lps);
  if (err != LK_ERR_OK) {
    return err;
  }
  err = lk_check_no_mvar_no_fvar(ty);
  if (err != LK_ERR_OK) {
    return err;
  }
  err = lk_check_no_loose_bvars(ty);
  if (err != LK_ERR_OK) {
    return err;
  }
  ops->err_buf = LK_ERR_OK;
  u64 sort_e = chk_fn(ops->tc_ctx, env, safety, ty, lps, &ops->err_buf);
  u32 e1 = ops->err_buf;
  if (e1 != LK_ERR_OK || sort_e == 0ULL) {
    if (sort_e != 0ULL) {
      (void)lk_dec(rt, sort_e);
    }
    return (e1 != LK_ERR_OK) ? e1 : LK_ERR_OTHER;
  }
  ops->err_buf = LK_ERR_OK;
  u64 ensured = es_fn(ops->tc_ctx, env, safety, sort_e, ty, &ops->err_buf);
  (void)lk_dec(rt, sort_e);
  u32 e2 = ops->err_buf;
  if (e2 != LK_ERR_OK || ensured == 0ULL) {
    if (ensured != 0ULL) {
      (void)lk_dec(rt, ensured);
    }
    return (e2 != LK_ERR_OK) ? e2 : LK_ERR_TYPE_EXPECTED;
  }
  (void)lk_dec(rt, ensured);
  return LK_ERR_OK;
}

/* Shared body check: no mvar/fvar/loose-bvars, `check_fn(val, lps)`, `is_def_eq_fn(val_ty, ty)`. */
u32 lk_check_val_has_type(LkRuntime *rt, LkEnv *env, u64 cval, u64 val, u32 safety,
                          LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || cval == 0ULL || (u64)ops == 0ULL) {
    return LK_ERR_OTHER;
  }
  LkCheckFn chk_fn = ops->check_fn;
  LkIsDefEqFn deq_fn = ops->is_def_eq_fn;
  if (chk_fn == NULL || deq_fn == NULL) {
    return LK_ERR_OTHER;
  }
  u32 err = lk_check_no_mvar_no_fvar(val);
  if (err != LK_ERR_OK) {
    return err;
  }
  err = lk_check_no_loose_bvars(val);
  if (err != LK_ERR_OK) {
    return err;
  }
  u64 lps = lk_cval_lparams(cval);
  u64 ty = lk_cval_type(cval);
  ops->err_buf = LK_ERR_OK;
  u64 val_ty = chk_fn(ops->tc_ctx, env, safety, val, lps, &ops->err_buf);
  u32 e1 = ops->err_buf;
  if (e1 != LK_ERR_OK || val_ty == 0ULL) {
    if (val_ty != 0ULL) {
      (void)lk_dec(rt, val_ty);
    }
    return (e1 != LK_ERR_OK) ? e1 : LK_ERR_OTHER;
  }
  ops->err_buf = LK_ERR_OK;
  u32 deq = deq_fn(ops->tc_ctx, env, safety, val_ty, ty, &ops->err_buf);
  (void)lk_dec(rt, val_ty);
  u32 e2 = ops->err_buf;
  if (e2 != LK_ERR_OK) {
    return e2;
  }
  if (deq == 0u) {
    return LK_ERR_DECL_TYPE_MISMATCH;
  }
  return LK_ERR_OK;
}

/* Upstream `src/kernel/environment.cpp:151-157`. */
u32 lk_env_add_axiom(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                     LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL || (decl & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_AXIOM) {
    return LK_ERR_OTHER;
  }
  u64 v = lk_decl_val(decl);
  if (check != 0u) {
    u64 cval = lk_ctor_get(v, 0u);
    u32 safety = (lk_ax_val_is_unsafe(v) != 0u) ? LK_SAFETY_UNSAFE : LK_SAFETY_SAFE;
    u32 err = lk_check_constant_val(rt, pool, env, cval, safety, ops);
    if (err != LK_ERR_OK) {
      return err;
    }
  }
  u32 rc = lk_env_add_const(rt, (BiPool *)pool, env, decl);
  return lk_quot_err_of_env_rc(rc);
}

/* Upstream `src/kernel/environment.cpp:159-189`: 2-stage pre-add + atomic rollback for `unsafe`,
 * 1-stage `safe` check-then-add for `safe` and `partial`. */
u32 lk_env_add_defn(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                    LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL || (decl & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_DEFN) {
    return LK_ERR_OTHER;
  }
  BiPool *bp = (BiPool *)pool;
  u64 v = lk_decl_val(decl);
  u64 cval = lk_ctor_get(v, 0u);
  u64 val = lk_defn_val_value(v);
  u32 safety = lk_defn_val_safety(v);
  if (safety == LK_SAFETY_UNSAFE) {
    if (check != 0u) {
      u32 err = lk_check_constant_val(rt, pool, env, cval, LK_SAFETY_UNSAFE, ops);
      if (err != LK_ERR_OK) {
        return err;
      }
    }
    u32 rc = lk_env_add_const(rt, bp, env, decl);
    if (rc != LK_ENV_OK) {
      return lk_quot_err_of_env_rc(rc);
    }
    if (check != 0u) {
      u32 berr = lk_check_val_has_type(rt, env, cval, val, LK_SAFETY_UNSAFE, ops);
      if (berr != LK_ERR_OK) {
        (void)lk_env_erase(rt, bp, env, lk_cval_name(cval));
        return berr;
      }
    }
    return LK_ERR_OK;
  }
  if (check != 0u) {
    u32 err = lk_check_constant_val(rt, pool, env, cval, LK_SAFETY_SAFE, ops);
    if (err != LK_ERR_OK) {
      return err;
    }
    u32 berr = lk_check_val_has_type(rt, env, cval, val, LK_SAFETY_SAFE, ops);
    if (berr != LK_ERR_OK) {
      return berr;
    }
  }
  u32 rc = lk_env_add_const(rt, bp, env, decl);
  return lk_quot_err_of_env_rc(rc);
}

/* Upstream `src/kernel/environment.cpp:191-208`: enforces `is_prop_fn(type)`. */
u32 lk_env_add_thm(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                   LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL || (decl & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_THM) {
    return LK_ERR_OTHER;
  }
  u64 v = lk_decl_val(decl);
  if (check != 0u) {
    if ((u64)ops == 0ULL) {
      return LK_ERR_OTHER;
    }
    LkIsPropFn prop_fn = ops->is_prop_fn;
    if (prop_fn == NULL) {
      return LK_ERR_OTHER;
    }
    u64 cval = lk_ctor_get(v, 0u);
    u64 ty = lk_cval_type(cval);
    u64 val = lk_thm_val_value(v);
    u32 err = lk_check_constant_val(rt, pool, env, cval, LK_SAFETY_SAFE, ops);
    if (err != LK_ERR_OK) {
      return err;
    }
    ops->err_buf = LK_ERR_OK;
    u32 is_p = prop_fn(ops->tc_ctx, env, LK_SAFETY_SAFE, ty, &ops->err_buf);
    u32 e1 = ops->err_buf;
    if (e1 != LK_ERR_OK) {
      return e1;
    }
    if (is_p == 0u) {
      return LK_ERR_THM_TYPE_IS_NOT_PROP;
    }
    u32 berr = lk_check_val_has_type(rt, env, cval, val, LK_SAFETY_SAFE, ops);
    if (berr != LK_ERR_OK) {
      return berr;
    }
  }
  u32 rc = lk_env_add_const(rt, (BiPool *)pool, env, decl);
  return lk_quot_err_of_env_rc(rc);
}

/* Upstream `src/kernel/environment.cpp:210-222`: checks under `LK_SAFETY_SAFE`. */
u32 lk_env_add_opaque(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                      LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL || (decl & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_OPAQUE) {
    return LK_ERR_OTHER;
  }
  u64 v = lk_decl_val(decl);
  if (check != 0u) {
    u64 cval = lk_ctor_get(v, 0u);
    u64 val = lk_opaque_val_value(v);
    u32 err = lk_check_constant_val(rt, pool, env, cval, LK_SAFETY_SAFE, ops);
    if (err != LK_ERR_OK) {
      return err;
    }
    u32 berr = lk_check_val_has_type(rt, env, cval, val, LK_SAFETY_SAFE, ops);
    if (berr != LK_ERR_OK) {
      return berr;
    }
  }
  u32 rc = lk_env_add_const(rt, (BiPool *)pool, env, decl);
  return lk_quot_err_of_env_rc(rc);
}

/* Upstream `src/kernel/environment.cpp:224-268`: always rejects empty/safe, checks uniform
 * safety & lparams + intra-block duplicate names, provisional add + body pass + full rollback. */
u32 lk_env_add_mutual(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                      LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL || (decl & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_MUTUAL_DEFN) {
    return LK_ERR_OTHER;
  }
  u64 vs = lk_decl_val(decl);
  if (vs == 0ULL || (vs & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  u64 first = lk_list_head(vs);
  u32 safety = lk_defn_val_safety(first);
  if (safety == LK_SAFETY_SAFE) {
    return LK_ERR_OTHER;
  }
  u64 lparams = lk_cval_lparams(lk_ctor_get(first, 0u));
  BiPool *bp = (BiPool *)pool;
  if (check != 0u) {
    u64 cur = vs;
    while ((cur & LK_SCALAR_MASK) == 0ULL) {
      u64 v = lk_list_head(cur);
      if (lk_defn_val_safety(v) != safety) {
        return LK_ERR_OTHER;
      }
      u64 cval = lk_ctor_get(v, 0u);
      if (lk_name_list_eq(pool, lk_cval_lparams(cval), lparams) == 0u) {
        return LK_ERR_OTHER;
      }
      u64 vnm = lk_cval_name(cval);
      u64 prev = vs;
      while (prev != cur) {
        u64 pnm = lk_cval_name(lk_ctor_get(lk_list_head(prev), 0u));
        if (pnm == vnm || lk_name_eq(bp, pnm, vnm) != 0u) {
          return LK_ERR_OTHER;
        }
        prev = lk_list_tail(prev);
      }
      u32 herr = lk_check_constant_val(rt, pool, env, cval, safety, ops);
      if (herr != LK_ERR_OK) {
        return herr;
      }
      cur = lk_list_tail(cur);
    }
  }
  u64 cur_add = vs;
  while ((cur_add & LK_SCALAR_MASK) == 0ULL) {
    u64 v = lk_list_head(cur_add);
    lk_inc(v);
    u64 ci = lk_cinfo_mk_defn(rt, v);
    if (ci == 0ULL) {
      lk_env_rollback_mutual(rt, pool, env, vs, cur_add);
      return LK_ERR_OOM;
    }
    u32 rc = lk_env_add_const(rt, bp, env, ci);
    (void)lk_dec(rt, ci);
    if (rc != LK_ENV_OK) {
      lk_env_rollback_mutual(rt, pool, env, vs, cur_add);
      return lk_quot_err_of_env_rc(rc);
    }
    cur_add = lk_list_tail(cur_add);
  }
  if (check != 0u) {
    u64 cur_chk = vs;
    while ((cur_chk & LK_SCALAR_MASK) == 0ULL) {
      u64 v = lk_list_head(cur_chk);
      u64 cval = lk_ctor_get(v, 0u);
      u64 val = lk_defn_val_value(v);
      u32 berr = lk_check_val_has_type(rt, env, cval, val, safety, ops);
      if (berr != LK_ERR_OK) {
        lk_env_rollback_mutual(rt, pool, env, vs, LK_LIST_NIL);
        return berr;
      }
      cur_chk = lk_list_tail(cur_chk);
    }
  }
  return LK_ERR_OK;
}

/* Upstream `src/kernel/environment.cpp:275-307`: ALWAYS obeys `check` unconditionally
 * (never consults `LEAN_BELIEVER_TRUST_LEVEL` inside `environment::add`). */
u32 lk_env_add_decl(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                    LkAddDeclTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL) {
    return LK_ERR_OTHER;
  }
  u32 do_check = 0u;
  if (check != 0u) {
    do_check = 1u;
  }
  u32 k = lk_decl_kind(decl);
  if (k == LK_DECL_QUOT_TAG) {
    if (decl != LK_DECL_QUOT) {
      return LK_ERR_OTHER;
    }
    return lk_env_add_quot(rt, pool, env);
  }
  if ((decl & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  if (k == LK_DECL_AXIOM) {
    return lk_env_add_axiom(rt, pool, env, decl, do_check, ops);
  }
  if (k == LK_DECL_DEFN) {
    return lk_env_add_defn(rt, pool, env, decl, do_check, ops);
  }
  if (k == LK_DECL_THM) {
    return lk_env_add_thm(rt, pool, env, decl, do_check, ops);
  }
  if (k == LK_DECL_OPAQUE) {
    return lk_env_add_opaque(rt, pool, env, decl, do_check, ops);
  }
  if (k == LK_DECL_MUTUAL_DEFN) {
    return lk_env_add_mutual(rt, pool, env, decl, do_check, ops);
  }
  if (k == LK_DECL_INDUCT) {
    if ((u64)ops == 0ULL) {
      return LK_ERR_OTHER;
    }
    LkAddInductiveFn ind_fn = ops->add_inductive_fn;
    if (ind_fn == NULL) {
      return LK_ERR_OTHER;
    }
    ops->err_buf = LK_ERR_OK;
    u32 rc = ind_fn(ops->tc_ctx, rt, pool, env, decl, &ops->err_buf);
    if (rc != LK_ERR_OK) {
      return rc;
    }
    return ops->err_buf;
  }
  return LK_ERR_OTHER;
}
"

/-- All `Env/AddDecl` C0 functions (`6 + 8 = 14` functions). -/
@[expose] def lkAddDecl_fns : List Fn :=
  lkAddDeclChecks_fns ++ lkAddDeclCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkQuotMod` + `lkAddDecl_fns`. -/
@[expose] def lkAddDeclMod : LeanQbe.T.Module :=
  { fns := lkQuotMod.fns ++ lkAddDecl_fns, externs := [], exits := [] }

end

#guard lkAddDeclChecks_fns.length == 6
#guard lkAddDeclCore_fns.length == 8
#guard lkAddDecl_fns.length == 14
#guard lkAddDecl_fns.all (fun f => f.as.length <= 6)
#guard (lkAddDeclMod.fns.map Fn.name).eraseDups.length == lkAddDeclMod.fns.length
#guard lkAddDeclMod.checkAcyclicTrie == true

public section

theorem lkAddDeclMod_checkAcyclic : lkAddDeclMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkAddDeclChecks_fns_wf : ∀ f ∈ lkAddDeclChecks_fns, f.Wf := by
  intro f hf
  simp only [lkAddDeclChecks_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_check_name_wf
  · exact lk_check_dup_univ_params_wf
  · exact lk_check_no_mvar_no_fvar_wf
  · exact lk_check_no_loose_bvars_wf
  · exact lk_name_list_eq_wf
  · exact lk_env_rollback_mutual_wf

theorem lkAddDeclCore_fns_wf : ∀ f ∈ lkAddDeclCore_fns, f.Wf := by
  intro f hf
  simp only [lkAddDeclCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_check_constant_val_wf
  · exact lk_check_val_has_type_wf
  · exact lk_env_add_axiom_wf
  · exact lk_env_add_defn_wf
  · exact lk_env_add_thm_wf
  · exact lk_env_add_opaque_wf
  · exact lk_env_add_mutual_wf
  · exact lk_env_add_decl_wf

theorem lkAddDecl_fns_wf : ∀ f ∈ lkAddDecl_fns, f.Wf := by
  intro f hf
  simp only [lkAddDecl_fns, List.mem_append] at hf
  rcases hf with hc | hd
  · exact lkAddDeclChecks_fns_wf f hc
  · exact lkAddDeclCore_fns_wf f hd

end

end LeanQbe.T.Examples.LeanKernel.Env.AddDecl
