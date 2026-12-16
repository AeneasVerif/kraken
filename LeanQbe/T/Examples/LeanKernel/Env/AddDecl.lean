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
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
public import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
public import LeanQbe.T.Examples.LeanKernel.Env.Quot
public import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatLemmas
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
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.Env.Quot

/-!
# Upstream-Faithful `4.38.0` Declaration Admission & Dispatcher (`Env/AddDecl`, `environment.cpp`)

100% architecture-free (`0` `Accel/` imports, `0` ISA imports, `0` externs, `0` exits, `0`
`stackalloc`, `0` `.rodata`, acyclic, `<= 6` args, `c0++1` `contextParam`) 1:1 port of Lean
`4.38.0` (`6cb9bf8b09`) `src/kernel/environment.cpp:86-307` preserving the `56B` `LkAddDeclTcOps`
C ABI & all `14` pinned `extern "C"` entrypoints:
- **Pure Validation Helpers (`lkAddDeclChecks`, `6` fns, `0` `callInd`)**:
  - `lk_check_name`, `lk_check_dup_univ_params`, `lk_check_no_mvar_no_fvar`,
    `lk_check_no_loose_bvars`, `lk_name_list_eq`, `lk_env_rollback_mutual`.
- **`namespace lean::AddDeclTc` + 1:1 `c0++1` Admission & 7-Tag Dispatcher (`lkAddDeclCore`,
  `7` helpers + `8` `namespace lean` + `8` thin `extern "C"` wrappers = `23` fns, `callInd`)**:
  - `AddDeclTc` (`8B` `.regHandle`) encapsulates all `LkAddDeclTcOps *` callback & `err_buf`
    plumbing (zero `void *pool` casts or raw vtable checks inside `check_constant_val`,
    `check_val_has_type`, `add_axiom`, `add_defn`, `add_thm`, `add_opaque`, `add_mutual`,
    `add_decl`).
  - **Closes `P1-13`:** when `check == 0` (`lean_add_decl_without_checking`), overwrites existing
    constants via `lk_env_set_const` (matching upstream `environment::add_core`), while `check != 0`
    double-enforces freshness via `lk_env_add_const`.
  - **Preserves `P0-A1`:** `add_decl` ALWAYS obeys `check` unconditionally across all 7 tags
    `0..6` (never consulting `LEAN_BELIEVER_TRUST_LEVEL`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.AddDecl

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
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
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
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

lk_c0pp1! lkAddDeclChecks "
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_add_decl.h\"

extern \"C\" {
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
}

/* Upstream: src/kernel/environment.cpp:106-113 @ 6cb9bf8b09 (check_name) [DIV-EXN] */
extern \"C\" u32 lk_check_name(void *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_env_contains(static_cast<BiPool *>(pool), env, name) != 0u) {
    return LK_ERR_ALREADY_DECLARED;
  }
  return LK_ERR_OK;
}

/* Upstream: src/kernel/environment.cpp:115-129 @ 6cb9bf8b09 (check_duplicated_univ_params)
   [DIV-EXN]: O(k^2) tail scan via `lk_name_eq`. */
extern \"C\" u32 lk_check_dup_univ_params(void *pool, u64 lparams) {
  if (lparams == 0ULL) {
    return LK_ERR_OTHER;
  }
  BiPool *bp = static_cast<BiPool *>(pool);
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

/* Upstream: src/kernel/environment.cpp:86-99 @ 6cb9bf8b09 (check_no_metavar_no_fvar) [DIV-EXN]
   TCB-P0-2 / P1-2: root-tag + `cs_sz >= 16 + 8*nobjs` guards reject forged/truncated `Expr`s
   before `Expr.Data` load; full DAG validation runs in `lk_expr_check_structural`. */
extern \"C\" u32 lk_check_no_mvar_no_fvar(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  u64 hdr = *(u64 *)e;
  u32 tag = (u32)(hdr >> 56ULL);
  if (tag == LK_EXPR_MVAR) {
    return LK_ERR_DECL_HAS_MVARS;
  }
  if (tag > LK_EXPR_PROJ) {
    return LK_ERR_OTHER;
  }
  u64 cs = (hdr >> 32ULL) & 0xFFFFULL;
  u64 no = (hdr >> 48ULL) & 255ULL;
  if (cs < 16ULL + (no << 3ULL)) {
    return (tag == LK_EXPR_FVAR) ? LK_ERR_DECL_HAS_FVARS : LK_ERR_OTHER;
  }
  if (lk_expr_has_mvar(e) != 0u) {
    return LK_ERR_DECL_HAS_MVARS;
  }
  if (tag == LK_EXPR_FVAR) {
    return LK_ERR_DECL_HAS_FVARS;
  }
  if (lk_expr_has_fvar(e) != 0u) {
    return LK_ERR_DECL_HAS_FVARS;
  }
  return LK_ERR_OK;
}

/* Upstream: src/kernel/environment.cpp:101-104 @ 6cb9bf8b09 (check_no_loose_bvars) [DIV-EXN]
   TCB-P0-2 / P1-2: root-tag + `cs_sz >= 16 + 8*nobjs` guards reject forged/truncated `Expr`s. */
extern \"C\" u32 lk_check_no_loose_bvars(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return LK_ERR_OTHER;
  }
  u64 hdr = *(u64 *)e;
  u32 tag = (u32)(hdr >> 56ULL);
  if (tag == LK_EXPR_BVAR || tag > LK_EXPR_PROJ) {
    return LK_ERR_DECL_HAS_LOOSE_BVARS;
  }
  u64 cs = (hdr >> 32ULL) & 0xFFFFULL;
  u64 no = (hdr >> 48ULL) & 255ULL;
  if (cs < 16ULL + (no << 3ULL)) {
    return LK_ERR_OTHER;
  }
  if (lk_expr_has_loose_bvars(e) != 0u) {
    return LK_ERR_DECL_HAS_LOOSE_BVARS;
  }
  return LK_ERR_OK;
}

/* Upstream: src/kernel/environment.cpp:245 @ 6cb9bf8b09 (add_mutual/lparams_eq)
   Structural `List Name` equality for `add_mutual` uniform `lparams`. */
extern \"C\" u32 lk_name_list_eq(void *pool, u64 a, u64 b) {
  BiPool *bp = static_cast<BiPool *>(pool);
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

/* Upstream: src/kernel/environment.cpp:258-271 @ 6cb9bf8b09 (add_mutual/rollback) [DIV-ALLOC]
   Zero-alloc transactional rollback of provisionally added mutual definitions up to `stop`. */
extern \"C\" void lk_env_rollback_mutual(LkRuntime *rt, void *pool, LkEnv *env, u64 vs, u64 stop) {
  BiPool *bp = static_cast<BiPool *>(pool);
  u64 cur = vs;
  while (cur != stop && (cur & LK_SCALAR_MASK) == 0ULL) {
    u64 v = lk_list_head(cur);
    u64 nm = lk_cval_name(lk_ctor_get(v, 0u));
    (void)lk_env_erase(rt, bp, env, nm);
    cur = lk_list_tail(cur);
  }
}
"

lk_c0pp1! lkAddDeclCore "
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_add_decl.h\"

extern \"C\" {
  u32 lk_ax_val_is_unsafe(u64 v);
  u64 lk_defn_val_value(u64 v);
  u32 lk_defn_val_safety(u64 v);
  u64 lk_thm_val_value(u64 v);
  u64 lk_opaque_val_value(u64 v);
  u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
  u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  u32 lk_env_set_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  u32 lk_env_update_clean_single(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  void lk_env_invalidate_clean(LkEnv *env);
  u32 lk_quot_err_of_env_rc(u32 rc);
  u32 lk_env_add_quot(LkRuntime *rt, void *pool, LkEnv *env);
  u32 lk_check_name(void *pool, LkEnv *env, u64 name);
  u32 lk_check_dup_univ_params(void *pool, u64 lparams);
  u32 lk_check_no_mvar_no_fvar(u64 e);
  u32 lk_check_no_loose_bvars(u64 e);
  u32 lk_expr_check_structural(LkRuntime *rt, u64 e);
  u32 lk_name_list_eq(void *pool, u64 a, u64 b);
  void lk_env_rollback_mutual(LkRuntime *rt, void *pool, LkEnv *env, u64 vs, u64 stop);
}

namespace lean {

/* Out-of-line `LkAddDeclTcOps` indirect-call bridges (`P2-04`: prefixed `add_decl_tc_*` to avoid
   collision with `TypeChecker/` `lean__tc_{check,ensure_sort,is_prop,is_def_eq}`). */
expected<expr, KernelErr> add_decl_tc_check(
    LkAddDeclTcOps *ops, LkEnv *env, u32 safety, bexpr e, blist lparams) {
  ops->err_buf = LK_ERR_OK;
  u64 raw = ops->check_fn(ops->tc_ctx, env, safety, e.raw(), lparams.raw(), &ops->err_buf);
  u32 err = ops->err_buf;
  if (err != LK_ERR_OK || raw == 0ULL) {
    if (raw != 0ULL) {
      lk_dec(__lk_rt, raw);
    }
    return expected<expr, KernelErr>::err((err != LK_ERR_OK) ? err : LK_ERR_OTHER);
  }
  return expected<expr, KernelErr>::ok(expr::adopt(raw));
}

expected<expr, KernelErr> add_decl_tc_ensure_sort(
    LkAddDeclTcOps *ops, LkEnv *env, u32 safety, bexpr sort_e, bexpr orig_e) {
  ops->err_buf = LK_ERR_OK;
  u64 raw = ops->ensure_sort_fn(
      ops->tc_ctx, env, safety, sort_e.raw(), orig_e.raw(), &ops->err_buf);
  u32 err = ops->err_buf;
  if (err != LK_ERR_OK || raw == 0ULL) {
    if (raw != 0ULL) {
      lk_dec(__lk_rt, raw);
    }
    return expected<expr, KernelErr>::err((err != LK_ERR_OK) ? err : LK_ERR_TYPE_EXPECTED);
  }
  return expected<expr, KernelErr>::ok(expr::adopt(raw));
}

expected<bool, KernelErr> add_decl_tc_is_prop(
    LkAddDeclTcOps *ops, LkEnv *env, u32 safety, bexpr ty) {
  ops->err_buf = LK_ERR_OK;
  u32 r = ops->is_prop_fn(ops->tc_ctx, env, safety, ty.raw(), &ops->err_buf);
  u32 err = ops->err_buf;
  if (err != LK_ERR_OK) {
    return expected<bool, KernelErr>::err(err);
  }
  return expected<bool, KernelErr>::ok(r != 0u);
}

expected<bool, KernelErr> add_decl_tc_is_def_eq(
    LkAddDeclTcOps *ops, LkEnv *env, u32 safety, bexpr t, bexpr s) {
  ops->err_buf = LK_ERR_OK;
  u32 r = ops->is_def_eq_fn(ops->tc_ctx, env, safety, t.raw(), s.raw(), &ops->err_buf);
  u32 err = ops->err_buf;
  if (err != LK_ERR_OK) {
    return expected<bool, KernelErr>::err(err);
  }
  return expected<bool, KernelErr>::ok(r != 0u);
}

expected<void, KernelErr> add_decl_tc_add_inductive(
    LkAddDeclTcOps *ops, BiPool *pool, LkEnv *env, bdecl decl) {
  if ((u64)ops == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  LkAddInductiveFn fn = ops->add_inductive_fn;
  if (fn == nullptr) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  ops->err_buf = LK_ERR_OK;
  u32 rc = fn(ops->tc_ctx, __lk_rt, static_cast<void *>(pool), env, decl.raw(), &ops->err_buf);
  if (rc != LK_ERR_OK) {
    return expected<void, KernelErr>::err(rc);
  }
  if (ops->err_buf != LK_ERR_OK) {
    return expected<void, KernelErr>::err(ops->err_buf);
  }
  return expected<void, KernelErr>::ok();
}

/* 8B `.regHandle` wrapper over the pinned 56B `LkAddDeclTcOps` C ABI callback table.
   Hides all raw function-pointer checks, `err_buf` plumbing, and `void *` casts from
   `check_constant_val`, `check_val_has_type`, and `add_{axiom,defn,thm,opaque,mutual,decl}`. */
class AddDeclTc {
private:
  LkAddDeclTcOps *m_ops;
public:
  inline AddDeclTc(LkAddDeclTcOps *ops) : m_ops(ops) {}
  inline bool has_check_and_sort(void) const {
    return (u64)m_ops != 0ULL && m_ops->check_fn != nullptr && m_ops->ensure_sort_fn != nullptr;
  }
  inline bool has_check_and_defeq(void) const {
    return (u64)m_ops != 0ULL && m_ops->check_fn != nullptr && m_ops->is_def_eq_fn != nullptr;
  }
  inline bool has_is_prop(void) const {
    return (u64)m_ops != 0ULL && m_ops->is_prop_fn != nullptr;
  }
  inline expected<expr, KernelErr> check(
      LkEnv *env, u32 safety, bexpr e, blist lparams) const {
    return add_decl_tc_check(m_ops, env, safety, e, lparams);
  }
  inline expected<expr, KernelErr> ensure_sort(
      LkEnv *env, u32 safety, bexpr sort_e, bexpr orig_e) const {
    return add_decl_tc_ensure_sort(m_ops, env, safety, sort_e, orig_e);
  }
  inline expected<bool, KernelErr> is_prop(LkEnv *env, u32 safety, bexpr ty) const {
    return add_decl_tc_is_prop(m_ops, env, safety, ty);
  }
  inline expected<bool, KernelErr> is_def_eq(
      LkEnv *env, u32 safety, bexpr t, bexpr s) const {
    return add_decl_tc_is_def_eq(m_ops, env, safety, t, s);
  }
  inline expected<void, KernelErr> add_inductive(
      BiPool *pool, LkEnv *env, bdecl decl) const {
    return add_decl_tc_add_inductive(m_ops, pool, env, decl);
  }
};
static_assert(sizeof(AddDeclTc) == 8ULL, \"AddDeclTc must be 8B .regHandle\");

expected<void, KernelErr> expect_ok_rc(u32 err) {
  if (err != LK_ERR_OK) {
    return expected<void, KernelErr>::err(err);
  }
  return expected<void, KernelErr>::ok();
}

static inline expected<void, KernelErr> check_name_v(BiPool *pool, LkEnv *env, bname nm) {
  return expect_ok_rc(lk_check_name(static_cast<void *>(pool), env, nm.raw()));
}

static inline expected<void, KernelErr> check_dup_lparams_v(BiPool *pool, blist lps) {
  return expect_ok_rc(lk_check_dup_univ_params(static_cast<void *>(pool), lps.raw()));
}

static inline bool name_list_eq_v(BiPool *pool, blist a, blist b) {
  return lk_name_list_eq(static_cast<void *>(pool), a.raw(), b.raw()) != 0u;
}

static inline void rollback_mutual_v(BiPool *pool, LkEnv *env, blist vs, blist stop) {
  lk_env_rollback_mutual(__lk_rt, static_cast<void *>(pool), env, vs.raw(), stop.raw());
}

static inline expected<void, KernelErr> add_quot_v(BiPool *pool, LkEnv *env) {
  return expect_ok_rc(lk_env_add_quot(__lk_rt, static_cast<void *>(pool), env));
}

/* Upstream: src/kernel/environment.cpp:148-154 @ 6cb9bf8b09 (environment::add_core)
   When `check != 0u`, `lk_env_add_const` enforces freshness; when `check == 0u`
   (`lean_add_decl_without_checking`), `lk_env_set_const` overwrites existing constants (P1-13). */
expected<void, KernelErr> env_store_const(
    BiPool *pool, LkEnv *env, bcinfo ci, u32 check) {
  u32 rc = (check != 0u)
    ? lk_env_add_const(__lk_rt, pool, env, ci.raw())
    : lk_env_set_const(__lk_rt, pool, env, ci.raw());
  if (rc != LK_ENV_OK) {
    return expected<void, KernelErr>::err(lk_quot_err_of_env_rc(rc));
  }
  /* [STD3-CLEAN-CACHE] Incremental O(|d|) clean update (check==1); fail-closed (check==0). */
  if (check != 0u) {
    (void)lk_env_update_clean_single(__lk_rt, pool, env, ci.raw());
  } else {
    lk_env_invalidate_clean(env);
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/environment.cpp:131-146 @ 6cb9bf8b09 (check_constant_val) [DIV-EXN] */
expected<void, KernelErr> check_constant_val(
    BiPool *pool, LkEnv *env, bobj cval, u32 safety, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || cval.is_null() ||
      (cval.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (!tc.has_check_and_sort()) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  bname nm(lk_cval_name(cval.raw()));
  blist lps(lk_cval_lparams(cval.raw()));
  bexpr ty(lk_cval_type(cval.raw()));
  TRY_VOID(check_name_v(pool, env, nm));
  TRY_VOID(check_dup_lparams_v(pool, lps));
  TRY_VOID(expect_ok_rc(lk_expr_check_structural(__lk_rt, ty.raw())));
  TRY_VOID(expect_ok_rc(lk_check_no_mvar_no_fvar(ty.raw())));
  TRY_VOID(expect_ok_rc(lk_check_no_loose_bvars(ty.raw())));
  TRY(expr sort_e, tc.check(env, safety, ty, lps));
  TRY(expr ensured, tc.ensure_sort(env, safety, sort_e.ref(), ty));
  (void)ensured.raw();
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/environment.cpp:177-180,187-190,207-210,221-224,266-269 @ 6cb9bf8b09
   (check_val_has_type) [DIV-EXN] */
expected<void, KernelErr> check_val_has_type(
    LkEnv *env, bobj cval, bexpr val, u32 safety, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || cval.is_null() ||
      (cval.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (!tc.has_check_and_defeq()) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  TRY_VOID(expect_ok_rc(lk_expr_check_structural(__lk_rt, val.raw())));
  TRY_VOID(expect_ok_rc(lk_check_no_mvar_no_fvar(val.raw())));
  TRY_VOID(expect_ok_rc(lk_check_no_loose_bvars(val.raw())));
  blist lps(lk_cval_lparams(cval.raw()));
  bexpr ty(lk_cval_type(cval.raw()));
  TRY(expr val_ty, tc.check(env, safety, val, lps));
  TRY(bool deq, tc.is_def_eq(env, safety, val_ty.ref(), ty));
  if (!deq) {
    return expected<void, KernelErr>::err(LK_ERR_DECL_TYPE_MISMATCH);
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/environment.cpp:156-162 @ 6cb9bf8b09 (environment::add_axiom)
   [DIV-EXN][DIV-NOTRACE] */
expected<void, KernelErr> add_axiom(
    BiPool *pool, LkEnv *env, bdecl decl, u32 check, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || decl.is_null() ||
      (decl.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (decl.kind() != LK_DECL_AXIOM) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  bobj v = decl.val();
  if (check != 0u) {
    bobj cval = v.ctor_get(0u);
    u32 safety = (lk_ax_val_is_unsafe(v.raw()) != 0u) ? LK_SAFETY_UNSAFE : LK_SAFETY_SAFE;
    TRY_VOID(check_constant_val(pool, env, cval, safety, tc));
  }
  return env_store_const(pool, env, bcinfo(decl.raw()), check);
}

/* Upstream: src/kernel/environment.cpp:164-194 @ 6cb9bf8b09 (environment::add_definition)
   [DIV-EXN][DIV-NOTRACE]: 2-stage pre-add + rollback for `unsafe`, 1-stage `safe` otherwise. */
expected<void, KernelErr> add_defn(
    BiPool *pool, LkEnv *env, bdecl decl, u32 check, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || decl.is_null() ||
      (decl.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (decl.kind() != LK_DECL_DEFN) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  bobj v = decl.val();
  bobj cval = v.ctor_get(0u);
  bexpr val(lk_defn_val_value(v.raw()));
  u32 safety = lk_defn_val_safety(v.raw());
  if (safety == LK_SAFETY_UNSAFE) {
    if (check != 0u) {
      TRY_VOID(check_constant_val(pool, env, cval, LK_SAFETY_UNSAFE, tc));
    }
    TRY_VOID(env_store_const(pool, env, bcinfo(decl.raw()), check));
    if (check != 0u) {
      expected<void, KernelErr> bres = check_val_has_type(env, cval, val, LK_SAFETY_UNSAFE, tc);
      if (!bres.has_value()) {
        (void)lk_env_erase(__lk_rt, pool, env, lk_cval_name(cval.raw()));
        return bres;
      }
    }
    return expected<void, KernelErr>::ok();
  }
  if (check != 0u) {
    TRY_VOID(check_constant_val(pool, env, cval, LK_SAFETY_SAFE, tc));
    TRY_VOID(check_val_has_type(env, cval, val, LK_SAFETY_SAFE, tc));
  }
  return env_store_const(pool, env, bcinfo(decl.raw()), check);
}

/* Upstream: src/kernel/environment.cpp:196-213 @ 6cb9bf8b09 (environment::add_theorem)
   [DIV-EXN][DIV-ALLOC][DIV-NOTRACE] (omits non-semantic `sharecommon_persistent_fn`). */
expected<void, KernelErr> add_thm(
    BiPool *pool, LkEnv *env, bdecl decl, u32 check, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || decl.is_null() ||
      (decl.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (decl.kind() != LK_DECL_THM) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  bobj v = decl.val();
  if (check != 0u) {
    if (!tc.has_is_prop()) {
      return expected<void, KernelErr>::err(LK_ERR_OTHER);
    }
    bobj cval = v.ctor_get(0u);
    bexpr ty(lk_cval_type(cval.raw()));
    bexpr val(lk_thm_val_value(v.raw()));
    TRY_VOID(check_constant_val(pool, env, cval, LK_SAFETY_SAFE, tc));
    TRY(bool is_p, tc.is_prop(env, LK_SAFETY_SAFE, ty));
    if (!is_p) {
      return expected<void, KernelErr>::err(LK_ERR_THM_TYPE_IS_NOT_PROP);
    }
    TRY_VOID(check_val_has_type(env, cval, val, LK_SAFETY_SAFE, tc));
  }
  return env_store_const(pool, env, bcinfo(decl.raw()), check);
}

/* Upstream: src/kernel/environment.cpp:215-227 @ 6cb9bf8b09 (environment::add_opaque)
   [DIV-EXN][DIV-NOTRACE] */
expected<void, KernelErr> add_opaque(
    BiPool *pool, LkEnv *env, bdecl decl, u32 check, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || decl.is_null() ||
      (decl.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (decl.kind() != LK_DECL_OPAQUE) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  bobj v = decl.val();
  if (check != 0u) {
    bobj cval = v.ctor_get(0u);
    bexpr val(lk_opaque_val_value(v.raw()));
    TRY_VOID(check_constant_val(pool, env, cval, LK_SAFETY_SAFE, tc));
    TRY_VOID(check_val_has_type(env, cval, val, LK_SAFETY_SAFE, tc));
  }
  return env_store_const(pool, env, bcinfo(decl.raw()), check);
}

/* Upstream: src/kernel/environment.cpp:229-273 @ 6cb9bf8b09 (environment::add_mutual)
   [DIV-EXN][DIV-ALLOC][DIV-NOTRACE]: always rejects empty/safe even when `check == 0`. */
expected<void, KernelErr> add_mutual(
    BiPool *pool, LkEnv *env, bdecl decl, u32 check, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || decl.is_null() ||
      (decl.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (decl.kind() != LK_DECL_MUTUAL_DEFN) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  blist vs(decl.val().raw());
  if (!vs.is_cons()) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  bobj first = vs.head();
  u32 safety = lk_defn_val_safety(first.raw());
  if (safety == LK_SAFETY_SAFE) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  blist lparams(lk_cval_lparams(first.ctor_get(0u).raw()));
  if (check != 0u) {
    blist cur = vs;
    while (!cur.is_nil()) {
      bobj v = cur.head();
      if (lk_defn_val_safety(v.raw()) != safety) {
        return expected<void, KernelErr>::err(LK_ERR_OTHER);
      }
      bobj cval = v.ctor_get(0u);
      if (!name_list_eq_v(pool, blist(lk_cval_lparams(cval.raw())), lparams)) {
        return expected<void, KernelErr>::err(LK_ERR_OTHER);
      }
      bname vnm(lk_cval_name(cval.raw()));
      blist prev = vs;
      while (!prev.is_eqp(cur)) {
        bname pnm(lk_cval_name(prev.head().ctor_get(0u).raw()));
        if (pnm.eq(pool, vnm)) {
          return expected<void, KernelErr>::err(LK_ERR_OTHER);
        }
        prev = prev.tail();
      }
      TRY_VOID(check_constant_val(pool, env, cval, safety, tc));
      cur = cur.tail();
    }
  }
  blist cur_add = vs;
  while (!cur_add.is_nil()) {
    bobj v = cur_add.head();
    u64 ci_raw = lk_cinfo_mk_defn(__lk_rt, v.inc_raw());
    if (ci_raw == 0ULL) {
      rollback_mutual_v(pool, env, vs, cur_add);
      return expected<void, KernelErr>::err(LK_ERR_OOM);
    }
    constant_info ci = constant_info::adopt(ci_raw);
    expected<void, KernelErr> ares = env_store_const(pool, env, ci.ref(), check);
    if (!ares.has_value()) {
      rollback_mutual_v(pool, env, vs, cur_add);
      return ares;
    }
    cur_add = cur_add.tail();
  }
  if (check != 0u) {
    blist cur_chk = vs;
    while (!cur_chk.is_nil()) {
      bobj v = cur_chk.head();
      bobj cval = v.ctor_get(0u);
      bexpr val(lk_defn_val_value(v.raw()));
      expected<void, KernelErr> bres = check_val_has_type(env, cval, val, safety, tc);
      if (!bres.has_value()) {
        rollback_mutual_v(pool, env, vs, blist(LK_LIST_NIL));
        return bres;
      }
      cur_chk = cur_chk.tail();
    }
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/environment.cpp:275-307 @ 6cb9bf8b09 (environment::add)
   [DIV-EXN][DIV-NOTRACE]: ALWAYS obeys `check` unconditionally (P0-A1). */
expected<void, KernelErr> add_decl(
    BiPool *pool, LkEnv *env, bdecl decl, u32 check, AddDeclTc tc) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL || decl.is_null()) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  u32 k = decl.kind();
  if (k == LK_DECL_QUOT_TAG) {
    if (decl.raw() != LK_DECL_QUOT) {
      return expected<void, KernelErr>::err(LK_ERR_OTHER);
    }
    return add_quot_v(pool, env);
  }
  if ((decl.raw() & LK_SCALAR_MASK) != 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (k == LK_DECL_AXIOM) {
    return add_axiom(pool, env, decl, check, tc);
  }
  if (k == LK_DECL_DEFN) {
    return add_defn(pool, env, decl, check, tc);
  }
  if (k == LK_DECL_THM) {
    return add_thm(pool, env, decl, check, tc);
  }
  if (k == LK_DECL_OPAQUE) {
    return add_opaque(pool, env, decl, check, tc);
  }
  if (k == LK_DECL_MUTUAL_DEFN) {
    return add_mutual(pool, env, decl, check, tc);
  }
  if (k == LK_DECL_INDUCT) {
    return tc.add_inductive(pool, env, decl);
  }
  return expected<void, KernelErr>::err(LK_ERR_OTHER);
}

} // namespace lean

extern \"C\" u32 lk_check_constant_val(
    LkRuntime *rt, void *pool, LkEnv *env, u64 cval, u32 safety, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::check_constant_val(
      static_cast<BiPool *>(pool), env, lean::bobj(cval), safety, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_check_val_has_type(
    LkRuntime *rt, LkEnv *env, u64 cval, u64 val, u32 safety, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::check_val_has_type(
      env, lean::bobj(cval), lean::bexpr(val), safety, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_axiom(
    LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::add_axiom(
      static_cast<BiPool *>(pool), env, lean::bdecl(decl), check, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_defn(
    LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::add_defn(
      static_cast<BiPool *>(pool), env, lean::bdecl(decl), check, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_thm(
    LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::add_thm(
      static_cast<BiPool *>(pool), env, lean::bdecl(decl), check, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_opaque(
    LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::add_opaque(
      static_cast<BiPool *>(pool), env, lean::bdecl(decl), check, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_mutual(
    LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::add_mutual(
      static_cast<BiPool *>(pool), env, lean::bdecl(decl), check, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_decl(
    LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check, LkAddDeclTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::add_decl(
      static_cast<BiPool *>(pool), env, lean::bdecl(decl), check, lean::AddDeclTc(ops));
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}
"

/-- All `Env/AddDecl` `c0++1` functions (`6` checks + `23` core = `29` fns, `14` pinned C ABIs). -/
@[expose] def lkAddDecl_fns : List Fn :=
  lkAddDeclChecks_fns ++ lkAddDeclCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkQuotMod` + `lkAddDecl_fns`. -/
@[expose] def lkAddDeclMod : LeanQbe.T.Module :=
  { fns := lkQuotMod.fns ++ lkAddDecl_fns, externs := [], exits := [] }

end

#guard lkAddDeclChecks_fns.length == 6
#guard lkAddDeclCore_fns.length == 23
#guard lkAddDecl_fns.length == 29
#guard lkAddDecl_fns.all Fn.noStackAlloc
#guard lkAddDecl_fns.all (fun f => f.as.length <= 6)
#guard lkAddDecl_fns.all (fun f => f.checkCallsOk (lkAddDeclMod.fns.map Fn.sig) [])
#guard (lkAddDeclMod.fns.map Fn.name).eraseDups.length == lkAddDeclMod.fns.length
#guard lkAddDeclMod.checkAcyclicTrie == true

public section

theorem lkAddDeclMod_checkAcyclic : lkAddDeclMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkAddDecl_fns_wf : ∀ f ∈ lkAddDecl_fns, f.Wf := by
  intro f hf
  simp only [lkAddDecl_fns, List.mem_append] at hf
  rcases hf with hc | hd
  · exact lkAddDeclChecks_fns_wf f hc
  · exact lkAddDeclCore_fns_wf f hd

end

end LeanQbe.T.Examples.LeanKernel.Env.AddDecl
