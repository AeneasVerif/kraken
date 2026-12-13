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

/-!
# Standalone Upstream-Faithful Quotient Module (`Env/Quot`, `src/kernel/quot.cpp`)

100% standalone, architecture-free (`0` `Accel/` imports, `0` ISA imports, `0` externs, `0` exits,
`0` `stackalloc`, `0` `.rodata`, acyclic, `<= 5` args, UBSan-clean C99) port of Lean `4.37.0`
`src/kernel/quot.cpp`:
- Registers `c0_header! "lk_quot.h"` defining the canonical kernel error codes (`LK_ERR_OK = 0u`
  and `LK_ERR_UNKNOWN_CONSTANT = 1u` .. `LK_ERR_INTERRUPTED = 17u` matching `kernel_exception.h`,
  plus `LK_ERR_OOM` and `LK_BELIEVER_TRUST_LEVEL = 1024u`).
- `lk_quot_check_eq_type(rt, pool, env)`: looks up `"Eq"`, verifies `LK_CINFO_INDUCT`,
  `length(lparams) == 1`, `length(ctors) == 1`, compares `Eq` type against
  `{α : Sort u} → α → α → Prop` via `lk_expr_eqv`, fetches `head(ctors)` (`Eq.refl`), verifies
  `length(lparams) == 1`, and compares its type against `{α : Sort u} → (a : α) → @Eq.{u} α a a`
  via `lk_expr_eqv`, with zero RC leaks on all error/OOM paths.
- `lk_env_add_quot(rt, pool, env)`: idempotent on `lk_env_is_quot_init(env) != 0u`, runs
  `lk_quot_check_eq_type`, verifies freshness of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
  constructs all 4 `ConstantInfo.quotInfo` entries with exact upstream binder names/infos
  (`r` implicit on `Quot.lift`/`Quot.ind`, `α` implicit on all 4), atomically inserts all 4 via
  `lk_env_add_const` with full `lk_env_erase` rollback on any OOM/error, and calls
  `lk_env_mark_quot_init(env)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Quot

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

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.Quot leaked forbidden imports: {bad.toList}"

public section

c0_header! "lk_quot.h" "
#ifndef LK_QUOT_H
#define LK_QUOT_H

#include \"lk_env.h\"

/* Canonical kernel error codes (0 = OK; 1..17 map 1-to-1 to Kernel.Exception tags 0..16) */
#define LK_ERR_OK                     0u
#define LK_ERR_UNKNOWN_CONSTANT       1u
#define LK_ERR_ALREADY_DECLARED       2u
#define LK_ERR_DECL_TYPE_MISMATCH     3u
#define LK_ERR_DECL_HAS_MVARS         4u
#define LK_ERR_DECL_HAS_FVARS         5u
#define LK_ERR_FUN_EXPECTED           6u
#define LK_ERR_TYPE_EXPECTED          7u
#define LK_ERR_LET_TYPE_MISMATCH      8u
#define LK_ERR_EXPR_TYPE_MISMATCH     9u
#define LK_ERR_APP_TYPE_MISMATCH      10u
#define LK_ERR_INVALID_PROJ           11u
#define LK_ERR_THM_TYPE_IS_NOT_PROP   12u
#define LK_ERR_OTHER                  13u
#define LK_ERR_DETERMINISTIC_TIMEOUT  14u
#define LK_ERR_EXCESSIVE_MEMORY       15u
#define LK_ERR_DEEP_RECURSION         16u
#define LK_ERR_INTERRUPTED            17u
#define LK_ERR_OOM                    15u
#define LK_ERR_DECL_HAS_LOOSE_BVARS   13u

/* Upstream src/kernel/environment.h:23 LEAN_BELIEVER_TRUST_LEVEL */
#define LK_BELIEVER_TRUST_LEVEL       1024u

/* Packed short-string specs: (byte_len << 48) | (utf8_len << 32) | little_endian_bytes */
#define LK_QNM_EQ                     0x0002000200007145ULL
#define LK_QNM_QUOT                   0x00040004746F7551ULL
#define LK_QNM_MK                     0x0002000200006B6DULL
#define LK_QNM_LIFT                   0x000400047466696CULL
#define LK_QNM_IND                    0x0003000300646E69ULL
#define LK_QNM_U                      0x0001000100000075ULL
#define LK_QNM_V                      0x0001000100000076ULL
#define LK_QNM_ALPHA                  0x000200010000B1CEULL
#define LK_QNM_BETA                   0x000200010000B2CEULL
#define LK_QNM_R                      0x0001000100000072ULL
#define LK_QNM_A                      0x0001000100000061ULL
#define LK_QNM_B                      0x0001000100000062ULL
#define LK_QNM_F                      0x0001000100000066ULL
#define LK_QNM_Q                      0x0001000100000071ULL

#endif
"

lk_c0! lkQuotBuild "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_quot.h\"

extern u64 lk_box(u64 n);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 n);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
extern u64 lk_quot_val_mk(LkRuntime *rt, u64 cval, u32 kind);
extern u64 lk_cinfo_mk_quot(LkRuntime *rt, u64 v);

/* Map `lk_env_add_const` return code to canonical `LK_ERR_*`. */
u32 lk_quot_err_of_env_rc(u32 rc) {
  if (rc == LK_ENV_OK) {
    return LK_ERR_OK;
  }
  if (rc == LK_ENV_DUP) {
    return LK_ERR_ALREADY_DECLARED;
  }
  if (rc == LK_ENV_OOM) {
    return LK_ERR_OOM;
  }
  return LK_ERR_OTHER;
}

/* Return `1u` iff any of the 4 nullable handles is `0ULL`. */
u32 lk_quot_any_null4(u64 a, u64 b, u64 c, u64 d) {
  if (a == 0ULL) {
    return 1u;
  }
  if (b == 0ULL) {
    return 1u;
  }
  if (c == 0ULL) {
    return 1u;
  }
  if (d == 0ULL) {
    return 1u;
  }
  return 0u;
}

/* Build `[nm_u, nm_v]` borrowing `nm_u` and `nm_v` (`0` on OOM, zero leaks). */
u64 lk_quot_mk_lps_uv(LkRuntime *rt, u64 nm_u, u64 nm_v) {
  lk_inc(nm_v);
  u64 tail = lk_list_cons(rt, nm_v, LK_LIST_NIL);
  if (tail == 0ULL) {
    return 0ULL;
  }
  lk_inc(nm_u);
  return lk_list_cons(rt, nm_u, tail);
}

/* Decrement up to 4 nullable object handles cleanly. */
void lk_quot_dec4(LkRuntime *rt, u64 a, u64 b, u64 c, u64 d) {
  (void)lk_dec(rt, a);
  (void)lk_dec(rt, b);
  (void)lk_dec(rt, c);
  (void)lk_dec(rt, d);
}

/* Allocate a short (<= 4 byte) `Name.str pre s` from a packed spec (`0` on OOM). */
u64 lk_quot_mk_name(LkRuntime *rt, u64 pre_borrowed, u64 spec) {
  u64 blen = spec >> 48ULL;
  u64 ulen = (spec >> 32ULL) & 0xFFFFULL;
  u64 raw_b = spec & 0xFFFFFFFFULL;
  if (blen > 4ULL) {
    return 0ULL;
  }
  u64 s = lk_alloc_string(rt, blen + 1ULL, blen + 1ULL, ulen);
  if (s == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(s + 32ULL);
  u64 i = 0ULL;
  while (i < blen) {
    dst[i] = (u8)((raw_b >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  dst[blen] = (u8)0u;
  lk_inc(pre_borrowed);
  return lk_name_mk_str(rt, pre_borrowed, s);
}

/* Nil-absorbing `Expr.app` helper: consumes `f` and `a`, returns `0` on OOM/null. */
u64 lk_quot_mk_app(LkRuntime *rt, u64 f, u64 a) {
  if (f == 0ULL || a == 0ULL) {
    (void)lk_dec(rt, f);
    (void)lk_dec(rt, a);
    return 0ULL;
  }
  return lk_expr_mk_app(rt, f, a);
}

u64 lk_quot_mk_app2(LkRuntime *rt, u64 f, u64 a, u64 b) {
  u64 fa = lk_quot_mk_app(rt, f, a);
  return lk_quot_mk_app(rt, fa, b);
}

u64 lk_quot_mk_app3(LkRuntime *rt, u64 f, u64 a, u64 b, u64 c) {
  u64 fab = lk_quot_mk_app2(rt, f, a, b);
  return lk_quot_mk_app(rt, fab, c);
}

/* Nil-absorbing `Expr.forallE` helper: consumes `dom` and `body`, returns `0` on OOM/null. */
u64 lk_quot_mk_forall(LkRuntime *rt, u64 nm_spec, u64 dom, u64 body, u32 bi) {
  if (dom == 0ULL || body == 0ULL) {
    (void)lk_dec(rt, dom);
    (void)lk_dec(rt, body);
    return 0ULL;
  }
  u64 nm = lk_quot_mk_name(rt, LK_NAME_ANON, nm_spec);
  if (nm == 0ULL) {
    (void)lk_dec(rt, dom);
    (void)lk_dec(rt, body);
    return 0ULL;
  }
  return lk_expr_mk_forall(rt, nm, dom, body, bi);
}

/* Build `@nm.{lvl}` borrowing `nm` and `lvl` (`0` on OOM). */
u64 lk_quot_mk_const1(LkRuntime *rt, u64 nm, u64 lvl) {
  lk_inc(lvl);
  u64 us = lk_list_cons(rt, lvl, LK_LIST_NIL);
  if (us == 0ULL) {
    return 0ULL;
  }
  lk_inc(nm);
  return lk_expr_mk_const(rt, nm, us);
}

/* Shared relation type `bvar 0 → bvar 1 → Prop` (used by `Eq` and all 4 `Quot*` types). */
u64 lk_quot_mk_rel_ty(LkRuntime *rt) {
  u64 prop = lk_expr_mk_sort(rt, LK_LEVEL_ZERO);
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 inner = lk_quot_mk_forall(rt, LK_QNM_A, b1, prop, LK_BI_DEFAULT);
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  return lk_quot_mk_forall(rt, LK_QNM_A, b0, inner, LK_BI_DEFAULT);
}

/* `{α : Sort u} → α → α → Prop` matching `quot.cpp:30-32` & `Spec/Quot.vEqType`. */
u64 lk_quot_mk_expected_eq_type(LkRuntime *rt, u64 u_name) {
  lk_inc(u_name);
  u64 u = lk_level_mk_param(rt, u_name);
  if (u == 0ULL) {
    return 0ULL;
  }
  u64 sort_u = lk_expr_mk_sort(rt, u);
  u64 rel = lk_quot_mk_rel_ty(rt);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, rel, LK_BI_IMPLICIT);
}

/* `{α : Sort u} → (a : α) → @Eq.{u} α a a` matching `quot.cpp:38-41` & `Spec/Quot.vEqReflType`. */
u64 lk_quot_mk_expected_eq_refl_type(LkRuntime *rt, u64 nm_eq, u64 u_name) {
  lk_inc(u_name);
  u64 u = lk_level_mk_param(rt, u_name);
  if (u == 0ULL) {
    return 0ULL;
  }
  u64 eq_u = lk_quot_mk_const1(rt, nm_eq, u);
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 b0a = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b0b = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 body = lk_quot_mk_app3(rt, eq_u, b1, b0a, b0b);
  u64 a_ty = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 pi_a = lk_quot_mk_forall(rt, LK_QNM_A, a_ty, body, LK_BI_DEFAULT);
  u64 sort_u = lk_expr_mk_sort(rt, u);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, pi_a, LK_BI_IMPLICIT);
}

/* `{α : Sort u} → (r : α → α → Prop) → Sort u` (`quot.cpp:65-66`, `vQuotType`). */
u64 lk_quot_mk_type(LkRuntime *rt, u64 lvl_u) {
  lk_inc(lvl_u);
  u64 body = lk_expr_mk_sort(rt, lvl_u);
  u64 rel = lk_quot_mk_rel_ty(rt);
  u64 pi_r = lk_quot_mk_forall(rt, LK_QNM_R, rel, body, LK_BI_DEFAULT);
  lk_inc(lvl_u);
  u64 sort_u = lk_expr_mk_sort(rt, lvl_u);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, pi_r, LK_BI_IMPLICIT);
}

/* `{α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot.{u} α r` (`quot.cpp:69-70`). */
u64 lk_quot_mk_mk_type(LkRuntime *rt, u64 nm_quot, u64 lvl_u) {
  u64 q_u = lk_quot_mk_const1(rt, nm_quot, lvl_u);
  u64 b2 = lk_expr_mk_bvar(rt, lk_box(2ULL));
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 body = lk_quot_mk_app2(rt, q_u, b2, b1);
  u64 a_ty = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 pi_a = lk_quot_mk_forall(rt, LK_QNM_A, a_ty, body, LK_BI_DEFAULT);
  u64 rel = lk_quot_mk_rel_ty(rt);
  u64 pi_r = lk_quot_mk_forall(rt, LK_QNM_R, rel, pi_a, LK_BI_DEFAULT);
  lk_inc(lvl_u);
  u64 sort_u = lk_expr_mk_sort(rt, lvl_u);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, pi_r, LK_BI_IMPLICIT);
}

/* `(∀ a b : α, r a b → @Eq.{v} β (f a) (f b))` at depth 4 (`quot.cpp:85-87`). */
u64 lk_quot_mk_lift_sanity(LkRuntime *rt, u64 nm_eq, u64 lvl_v) {
  u64 eq_v = lk_quot_mk_const1(rt, nm_eq, lvl_v);
  u64 fa = lk_quot_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(3ULL)),
                          lk_expr_mk_bvar(rt, lk_box(2ULL)));
  u64 fb = lk_quot_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(3ULL)),
                          lk_expr_mk_bvar(rt, lk_box(1ULL)));
  u64 eq_app = lk_quot_mk_app3(rt, eq_v, lk_expr_mk_bvar(rt, lk_box(4ULL)), fa, fb);
  u64 r_ab = lk_quot_mk_app2(rt, lk_expr_mk_bvar(rt, lk_box(4ULL)),
                             lk_expr_mk_bvar(rt, lk_box(1ULL)),
                             lk_expr_mk_bvar(rt, lk_box(0ULL)));
  u64 arr = lk_quot_mk_forall(rt, LK_QNM_A, r_ab, eq_app, LK_BI_DEFAULT);
  u64 pi_b = lk_quot_mk_forall(rt, LK_QNM_B, lk_expr_mk_bvar(rt, lk_box(4ULL)),
                               arr, LK_BI_DEFAULT);
  return lk_quot_mk_forall(rt, LK_QNM_A, lk_expr_mk_bvar(rt, lk_box(3ULL)),
                           pi_b, LK_BI_DEFAULT);
}

/* `{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → sanity → Quot.{u} α r → β`. */
u64 lk_quot_mk_lift_type(LkRuntime *rt, u64 nm_eq, u64 nm_quot, u64 lvl_u, u64 lvl_v) {
  u64 q_u = lk_quot_mk_const1(rt, nm_quot, lvl_u);
  u64 quot_r5 = lk_quot_mk_app2(rt, q_u, lk_expr_mk_bvar(rt, lk_box(4ULL)),
                                lk_expr_mk_bvar(rt, lk_box(3ULL)));
  u64 arr_q = lk_quot_mk_forall(rt, LK_QNM_A, quot_r5,
                                lk_expr_mk_bvar(rt, lk_box(3ULL)), LK_BI_DEFAULT);
  u64 san = lk_quot_mk_lift_sanity(rt, nm_eq, lvl_v);
  u64 arr_s = lk_quot_mk_forall(rt, LK_QNM_A, san, arr_q, LK_BI_DEFAULT);
  u64 f_ty = lk_quot_mk_forall(rt, LK_QNM_A, lk_expr_mk_bvar(rt, lk_box(2ULL)),
                               lk_expr_mk_bvar(rt, lk_box(1ULL)), LK_BI_DEFAULT);
  u64 pi_f = lk_quot_mk_forall(rt, LK_QNM_F, f_ty, arr_s, LK_BI_DEFAULT);
  lk_inc(lvl_v);
  u64 sort_v = lk_expr_mk_sort(rt, lvl_v);
  u64 pi_b = lk_quot_mk_forall(rt, LK_QNM_BETA, sort_v, pi_f, LK_BI_IMPLICIT);
  u64 rel = lk_quot_mk_rel_ty(rt);
  u64 pi_r = lk_quot_mk_forall(rt, LK_QNM_R, rel, pi_b, LK_BI_IMPLICIT);
  lk_inc(lvl_u);
  u64 sort_u = lk_expr_mk_sort(rt, lvl_u);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, pi_r, LK_BI_IMPLICIT);
}

/* `{α : Sort u} → {r : α → α → Prop} → {β : Quot.{u} α r → Prop} →
    (mk : ∀ a : α, β (Quot.mk.{u} α r a)) → ∀ q : Quot.{u} α r, β q` (`quot.cpp:92-101`). */
u64 lk_quot_mk_ind_type(LkRuntime *rt, u64 nm_quot, u64 nm_quot_mk, u64 lvl_u) {
  u64 beta_q = lk_quot_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(2ULL)),
                              lk_expr_mk_bvar(rt, lk_box(0ULL)));
  u64 q_u4 = lk_quot_mk_const1(rt, nm_quot, lvl_u);
  u64 quot_r4 = lk_quot_mk_app2(rt, q_u4, lk_expr_mk_bvar(rt, lk_box(3ULL)),
                                lk_expr_mk_bvar(rt, lk_box(2ULL)));
  u64 pi_q = lk_quot_mk_forall(rt, LK_QNM_Q, quot_r4, beta_q, LK_BI_DEFAULT);
  u64 mk_u = lk_quot_mk_const1(rt, nm_quot_mk, lvl_u);
  u64 mk_a = lk_quot_mk_app3(rt, mk_u, lk_expr_mk_bvar(rt, lk_box(3ULL)),
                             lk_expr_mk_bvar(rt, lk_box(2ULL)),
                             lk_expr_mk_bvar(rt, lk_box(0ULL)));
  u64 beta_mk = lk_quot_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(1ULL)), mk_a);
  u64 all_q = lk_quot_mk_forall(rt, LK_QNM_A, lk_expr_mk_bvar(rt, lk_box(2ULL)),
                                beta_mk, LK_BI_DEFAULT);
  u64 pi_mk = lk_quot_mk_forall(rt, LK_QNM_MK, all_q, pi_q, LK_BI_DEFAULT);
  u64 q_u2 = lk_quot_mk_const1(rt, nm_quot, lvl_u);
  u64 quot_r2 = lk_quot_mk_app2(rt, q_u2, lk_expr_mk_bvar(rt, lk_box(1ULL)),
                                lk_expr_mk_bvar(rt, lk_box(0ULL)));
  u64 beta_ty = lk_quot_mk_forall(rt, LK_QNM_A, quot_r2,
                                  lk_expr_mk_sort(rt, LK_LEVEL_ZERO), LK_BI_DEFAULT);
  u64 pi_b = lk_quot_mk_forall(rt, LK_QNM_BETA, beta_ty, pi_mk, LK_BI_IMPLICIT);
  u64 rel = lk_quot_mk_rel_ty(rt);
  u64 pi_r = lk_quot_mk_forall(rt, LK_QNM_R, rel, pi_b, LK_BI_IMPLICIT);
  lk_inc(lvl_u);
  u64 sort_u = lk_expr_mk_sort(rt, lvl_u);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, pi_r, LK_BI_IMPLICIT);
}

/* Wrap `(nm, lps, ty_owned, kind)` into `ConstantInfo.quotInfo` (`0` on OOM, consumes `ty`). */
u64 lk_quot_mk_cinfo(LkRuntime *rt, u64 nm, u64 lps, u64 ty, u32 kind) {
  if (ty == 0ULL) {
    return 0ULL;
  }
  lk_inc(nm);
  lk_inc(lps);
  u64 cval = lk_cval_mk(rt, nm, lps, ty);
  if (cval == 0ULL) {
    return 0ULL;
  }
  u64 qval = lk_quot_val_mk(rt, cval, kind);
  if (qval == 0ULL) {
    return 0ULL;
  }
  return lk_cinfo_mk_quot(rt, qval);
}
"

lk_c0! lkQuotCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_quot.h\"

extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_list_head(u64 l);
extern u64 lk_list_length(u64 xs);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 n);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_val(u64 ci);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_cinfo_type(u64 ci);
extern u64 lk_induct_val_ctors(u64 v);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_is_quot_init(LkEnv *env);
extern void lk_env_mark_quot_init(LkEnv *env);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
extern u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_quot_err_of_env_rc(u32 rc);
extern u32 lk_quot_any_null4(u64 a, u64 b, u64 c, u64 d);
extern u64 lk_quot_mk_lps_uv(LkRuntime *rt, u64 nm_u, u64 nm_v);
extern void lk_quot_dec4(LkRuntime *rt, u64 a, u64 b, u64 c, u64 d);
extern u64 lk_quot_mk_name(LkRuntime *rt, u64 pre_borrowed, u64 spec);
extern u64 lk_quot_mk_expected_eq_type(LkRuntime *rt, u64 u_name);
extern u64 lk_quot_mk_expected_eq_refl_type(LkRuntime *rt, u64 nm_eq, u64 u_name);
extern u64 lk_quot_mk_type(LkRuntime *rt, u64 lvl_u);
extern u64 lk_quot_mk_mk_type(LkRuntime *rt, u64 nm_quot, u64 lvl_u);
extern u64 lk_quot_mk_lift_type(LkRuntime *rt, u64 nm_eq, u64 nm_quot, u64 lvl_u, u64 lvl_v);
extern u64 lk_quot_mk_ind_type(LkRuntime *rt, u64 nm_quot, u64 nm_quot_mk, u64 lvl_u);
extern u64 lk_quot_mk_cinfo(LkRuntime *rt, u64 nm, u64 lps, u64 ty, u32 kind);

/* Upstream `src/kernel/quot.cpp:19-45`: validate `Eq` inductive and `Eq.refl` constructor types. */
u32 lk_quot_check_eq_type(LkRuntime *rt, void *pool, LkEnv *env) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL) {
    return LK_ERR_OTHER;
  }
  u64 nm_eq = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_EQ);
  if (nm_eq == 0ULL) {
    return LK_ERR_OOM;
  }
  BiPool *bp = (BiPool *)pool;
  u64 eq_info = lk_env_find(bp, env, nm_eq);
  if (eq_info == 0ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_UNKNOWN_CONSTANT;
  }
  if (lk_cinfo_kind(eq_info) != LK_CINFO_INDUCT) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_OTHER;
  }
  u64 eq_lps = lk_cinfo_lparams(eq_info);
  if (lk_list_length(eq_lps) != 1ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_OTHER;
  }
  u64 eq_ctors = lk_induct_val_ctors(lk_cinfo_val(eq_info));
  if (lk_list_length(eq_ctors) != 1ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_OTHER;
  }
  u64 exp_eq = lk_quot_mk_expected_eq_type(rt, lk_list_head(eq_lps));
  if (exp_eq == 0ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_OOM;
  }
  u32 eq1 = lk_expr_eqv(rt, bp, exp_eq, lk_cinfo_type(eq_info));
  (void)lk_dec(rt, exp_eq);
  if (eq1 != 1u) {
    (void)lk_dec(rt, nm_eq);
    return (eq1 == LK_RES_OOM) ? LK_ERR_OOM : LK_ERR_OTHER;
  }
  u64 eq_refl_info = lk_env_find(bp, env, lk_list_head(eq_ctors));
  if (eq_refl_info == 0ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_UNKNOWN_CONSTANT;
  }
  u64 refl_lps = lk_cinfo_lparams(eq_refl_info);
  if (lk_list_length(refl_lps) != 1ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_OTHER;
  }
  u64 exp_refl = lk_quot_mk_expected_eq_refl_type(rt, nm_eq, lk_list_head(refl_lps));
  if (exp_refl == 0ULL) {
    (void)lk_dec(rt, nm_eq);
    return LK_ERR_OOM;
  }
  u32 eq2 = lk_expr_eqv(rt, bp, lk_cinfo_type(eq_refl_info), exp_refl);
  (void)lk_dec(rt, exp_refl);
  (void)lk_dec(rt, nm_eq);
  if (eq2 != 1u) {
    return (eq2 == LK_RES_OOM) ? LK_ERR_OOM : LK_ERR_OTHER;
  }
  return LK_ERR_OK;
}

/* Return `1u` iff either `n0` or `n1` is already declared in `env`. */
u32 lk_quot_any_present2(void *pool, LkEnv *env, u64 n0, u64 n1) {
  BiPool *bp = (BiPool *)pool;
  if (lk_env_contains(bp, env, n0) != 0u) {
    return 1u;
  }
  if (lk_env_contains(bp, env, n1) != 0u) {
    return 1u;
  }
  return 0u;
}

/* Atomically add two ConstantInfos (`ci0`, `ci1`), erasing `ci0` if `ci1` fails. */
u32 lk_quot_install_pair(LkRuntime *rt, void *pool, LkEnv *env, u64 ci0, u64 ci1) {
  BiPool *bp = (BiPool *)pool;
  u32 r0 = lk_env_add_const(rt, bp, env, ci0);
  if (r0 != LK_ENV_OK) {
    return lk_quot_err_of_env_rc(r0);
  }
  u32 r1 = lk_env_add_const(rt, bp, env, ci1);
  if (r1 != LK_ENV_OK) {
    (void)lk_env_erase(rt, bp, env, lk_cinfo_name(ci0));
    return lk_quot_err_of_env_rc(r1);
  }
  return LK_ERR_OK;
}

/* Upstream `src/kernel/quot.cpp:47-104`: idempotent, atomic quotient module initialization. */
u32 lk_env_add_quot(LkRuntime *rt, void *pool, LkEnv *env) {
  if ((u64)rt == 0ULL) {
    return LK_ERR_OTHER;
  }
  if ((u64)env == 0ULL) {
    return LK_ERR_OTHER;
  }
  if (lk_env_is_quot_init(env) != 0u) {
    return LK_ERR_OK;
  }
  u32 chk = lk_quot_check_eq_type(rt, pool, env);
  if (chk != LK_ERR_OK) {
    return chk;
  }
  u64 nm_q = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_QUOT);
  if (nm_q == 0ULL) {
    return LK_ERR_OOM;
  }
  u64 nm_mk = lk_quot_mk_name(rt, nm_q, LK_QNM_MK);
  u64 nm_lift = lk_quot_mk_name(rt, nm_q, LK_QNM_LIFT);
  u64 nm_ind = lk_quot_mk_name(rt, nm_q, LK_QNM_IND);
  if (lk_quot_any_null4(nm_q, nm_mk, nm_lift, nm_ind) != 0u) {
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return LK_ERR_OOM;
  }
  if (lk_quot_any_present2(pool, env, nm_q, nm_mk) != 0u) {
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return LK_ERR_ALREADY_DECLARED;
  }
  if (lk_quot_any_present2(pool, env, nm_lift, nm_ind) != 0u) {
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return LK_ERR_ALREADY_DECLARED;
  }
  u64 nm_eq = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_EQ);
  u64 nm_u = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_U);
  u64 nm_v = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_V);
  if (lk_quot_any_null4(nm_eq, nm_u, nm_v, 1ULL) != 0u) {
    lk_quot_dec4(rt, nm_v, nm_u, nm_eq, 0ULL);
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return LK_ERR_OOM;
  }
  lk_inc(nm_u);
  u64 lvl_u = lk_level_mk_param(rt, nm_u);
  lk_inc(nm_v);
  u64 lvl_v = lk_level_mk_param(rt, nm_v);
  lk_inc(nm_u);
  u64 lps_u = lk_list_cons(rt, nm_u, LK_LIST_NIL);
  u64 lps_uv = lk_quot_mk_lps_uv(rt, nm_u, nm_v);
  if (lk_quot_any_null4(lvl_u, lvl_v, lps_u, lps_uv) != 0u) {
    lk_quot_dec4(rt, lps_uv, lps_u, lvl_v, lvl_u);
    lk_quot_dec4(rt, nm_v, nm_u, nm_eq, 0ULL);
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return LK_ERR_OOM;
  }
  u64 ci_q = lk_quot_mk_cinfo(rt, nm_q, lps_u, lk_quot_mk_type(rt, lvl_u), LK_QUOT_TYPE);
  u64 ci_mk = lk_quot_mk_cinfo(rt, nm_mk, lps_u, lk_quot_mk_mk_type(rt, nm_q, lvl_u), LK_QUOT_CTOR);
  u64 ci_lift = lk_quot_mk_cinfo(rt, nm_lift, lps_uv,
    lk_quot_mk_lift_type(rt, nm_eq, nm_q, lvl_u, lvl_v), LK_QUOT_LIFT);
  u64 ci_ind = lk_quot_mk_cinfo(rt, nm_ind, lps_u,
    lk_quot_mk_ind_type(rt, nm_q, nm_mk, lvl_u), LK_QUOT_IND);
  lk_quot_dec4(rt, lps_uv, lps_u, lvl_v, lvl_u);
  lk_quot_dec4(rt, nm_v, nm_u, nm_eq, 0ULL);
  if (lk_quot_any_null4(ci_q, ci_mk, ci_lift, ci_ind) != 0u) {
    lk_quot_dec4(rt, ci_ind, ci_lift, ci_mk, ci_q);
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return LK_ERR_OOM;
  }
  u32 e01 = lk_quot_install_pair(rt, pool, env, ci_q, ci_mk);
  if (e01 != LK_ERR_OK) {
    lk_quot_dec4(rt, ci_ind, ci_lift, ci_mk, ci_q);
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return e01;
  }
  u32 e23 = lk_quot_install_pair(rt, pool, env, ci_lift, ci_ind);
  if (e23 != LK_ERR_OK) {
    BiPool *bp = (BiPool *)pool;
    (void)lk_env_erase(rt, bp, env, nm_mk);
    (void)lk_env_erase(rt, bp, env, nm_q);
    lk_quot_dec4(rt, ci_ind, ci_lift, ci_mk, ci_q);
    lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
    return e23;
  }
  lk_env_mark_quot_init(env);
  lk_quot_dec4(rt, ci_ind, ci_lift, ci_mk, ci_q);
  lk_quot_dec4(rt, nm_ind, nm_lift, nm_mk, nm_q);
  return LK_ERR_OK;
}
"

/-- All `Env/Quot` C0 functions (`23` functions). -/
@[expose] def lkQuot_fns : List Fn :=
  lkQuotBuild_fns ++ lkQuotCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkEnvMod`, `lkExprEq_fns`, and `lkQuot_fns`. -/
@[expose] def lkQuotMod : LeanQbe.T.Module :=
  { fns := lkEnvMod.fns ++ lkExprEq_fns ++ lkQuot_fns, externs := [], exits := [] }

end

#guard lkQuotBuild_fns.length == 19
#guard lkQuotCore_fns.length == 4
#guard lkQuot_fns.length == 23
#guard lkQuot_fns.all (fun f => f.as.length <= 5)
#guard (lkQuotMod.fns.map Fn.name).eraseDups.length == lkQuotMod.fns.length
#guard lkQuotMod.checkAcyclicTrie == true

public section

theorem lkQuotMod_checkAcyclic : lkQuotMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkQuotBuild_fns_wf : ∀ f ∈ lkQuotBuild_fns, f.Wf := by
  intro f hf
  simp only [lkQuotBuild_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_quot_err_of_env_rc_wf
  · exact lk_quot_any_null4_wf
  · exact lk_quot_mk_lps_uv_wf
  · exact lk_quot_dec4_wf
  · exact lk_quot_mk_name_wf
  · exact lk_quot_mk_app_wf
  · exact lk_quot_mk_app2_wf
  · exact lk_quot_mk_app3_wf
  · exact lk_quot_mk_forall_wf
  · exact lk_quot_mk_const1_wf
  · exact lk_quot_mk_rel_ty_wf
  · exact lk_quot_mk_expected_eq_type_wf
  · exact lk_quot_mk_expected_eq_refl_type_wf
  · exact lk_quot_mk_type_wf
  · exact lk_quot_mk_mk_type_wf
  · exact lk_quot_mk_lift_sanity_wf
  · exact lk_quot_mk_lift_type_wf
  · exact lk_quot_mk_ind_type_wf
  · exact lk_quot_mk_cinfo_wf

theorem lkQuotCore_fns_wf : ∀ f ∈ lkQuotCore_fns, f.Wf := by
  intro f hf
  simp only [lkQuotCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact lk_quot_check_eq_type_wf
  · exact lk_quot_any_present2_wf
  · exact lk_quot_install_pair_wf
  · exact lk_env_add_quot_wf

theorem lkQuot_fns_wf : ∀ f ∈ lkQuot_fns, f.Wf := by
  intro f hf
  simp only [lkQuot_fns, List.mem_append] at hf
  rcases hf with hb | hc
  · exact lkQuotBuild_fns_wf f hb
  · exact lkQuotCore_fns_wf f hc

end

end LeanQbe.T.Examples.LeanKernel.Env.Quot
