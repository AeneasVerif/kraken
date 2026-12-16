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

/-!
# Standalone Upstream-Faithful `4.38.0` Quotient Module (`Env/Quot`, `src/kernel/quot.cpp`)

100% standalone, architecture-free (`0` `Accel/` imports, `0` ISA imports, `0` externs, `0` exits,
`0` `stackalloc`, `0` `.rodata`, acyclic, `<= 5` args, `c0++1` `contextParam`) 1:1 port of Lean
`4.38.0` (`6cb9bf8b09`) `src/kernel/quot.cpp:19-105`:
- Registers `c0_header! "lk_quot.h"` defining the canonical kernel error codes (`LK_ERR_OK = 0u`
  and `LK_ERR_UNKNOWN_CONSTANT = 1u` .. `LK_ERR_INTERRUPTED = 17u` matching `kernel_exception.h`,
  plus `LK_ERR_OOM` and `LK_BELIEVER_TRUST_LEVEL = 1024u`).
- **Closes `P0-B3` (Soundness & `4.38.0` `Init.Prelude` parity):** `lk_quot_mk_type` emits
  `{α : Sort u} → (r : α → α → Prop) → Sort (max 1 u)` (`quot.cpp:63-67`).
- `lean::check_eq_type` / `lk_quot_check_eq_type(rt, pool, env)` (`quot.cpp:19-45`): validates
  `"Eq"` (`LK_CINFO_INDUCT`, `length(lparams) == 1`, `length(ctors) == 1`, `lk_expr_eqv`) and
  `head(ctors)` (`Eq.refl`, `length(lparams) == 1`, `lk_expr_eqv`) with 8B `.regHandle` RAII
  (`name`, `expr`) and `TRY` (zero manual `lk_dec` ladders).
- `lean::env_add_quot` / `lk_env_add_quot(rt, pool, env)` (`quot.cpp:47-105`): idempotent on
  `lk_env_is_quot_init(env) != 0u`, runs `check_eq_type`, verifies freshness of `Quot`, `Quot.mk`,
  `Quot.lift`, `Quot.ind`, constructs all 4 `ConstantInfo.quotInfo` entries with exact `4.38.0`
  binder names/infos (`r` implicit on `Quot.lift`/`Quot.ind`, `α` implicit on all 4), atomically
  inserts all 4 under branchless `.sroa` `QuotRollback` (retiring dead `lk_quot_{any_null4,dec4,
  any_present2,install_pair}`), and calls `lk_env_mark_quot_init(env)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Quot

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

lk_c0pp1! lkQuotBuild "
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_quot.h\"

extern \"C\" {
  u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
  u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_level_mk_one(LkRuntime *rt);
  u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
  u64 lk_level_mk_param(LkRuntime *rt, u64 n);
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
  u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
  u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
  u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
  u64 lk_quot_val_mk(LkRuntime *rt, u64 cval, u32 kind);
  u64 lk_cinfo_mk_quot(LkRuntime *rt, u64 v);
}

/* Map `lk_env_add_const` return code to canonical `LK_ERR_*` [DIV-EXN]. */
extern \"C\" u32 lk_quot_err_of_env_rc(u32 rc) {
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

/* Build `[nm_u, nm_v]` borrowing `nm_u` and `nm_v` (`0` on OOM, zero leaks) [DIV-ALLOC]. */
extern \"C\" u64 lk_quot_mk_lps_uv(LkRuntime *rt, u64 nm_u, u64 nm_v) {
  lk_inc(nm_v);
  u64 tail = lk_list_cons(rt, nm_v, LK_LIST_NIL);
  if (tail == 0ULL) {
    return 0ULL;
  }
  lk_inc(nm_u);
  return lk_list_cons(rt, nm_u, tail);
}

/* Upstream: src/kernel/quot.cpp:107-116 @ 6cb9bf8b09 (initialize_quot) [DIV-NOGLOB][DIV-ALLOC]
   Allocate a short (<= 4 byte) `Name.str pre s` from a packed spec (`0` on OOM). */
extern \"C\" u64 lk_quot_mk_name(LkRuntime *rt, u64 pre_borrowed, u64 spec) {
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
  u8 *dst = reinterpret_cast<u8 *>(s + 32ULL);
  u64 i = 0ULL;
  while (i < blen) {
    dst[i] = static_cast<u8>((raw_b >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  dst[blen] = static_cast<u8>(0u);
  lk_inc(pre_borrowed);
  return lk_name_mk_str(rt, pre_borrowed, s);
}

/* Nil-absorbing `Expr.app` helper: consumes `f` and `a`, returns `0` on OOM/null [DIV-ALLOC]. */
extern \"C\" u64 lk_quot_mk_app(LkRuntime *rt, u64 f, u64 a) {
  if (f == 0ULL || a == 0ULL) {
    lk_dec(rt, f);
    lk_dec(rt, a);
    return 0ULL;
  }
  return lk_expr_mk_app(rt, f, a);
}

extern \"C\" u64 lk_quot_mk_app2(LkRuntime *rt, u64 f, u64 a, u64 b) {
  u64 fa = lk_quot_mk_app(rt, f, a);
  return lk_quot_mk_app(rt, fa, b);
}

extern \"C\" u64 lk_quot_mk_app3(LkRuntime *rt, u64 f, u64 a, u64 b, u64 c) {
  u64 fab = lk_quot_mk_app2(rt, f, a, b);
  return lk_quot_mk_app(rt, fab, c);
}

/* Nil-absorbing `Expr.forallE` helper: consumes `dom` and `body`, returns `0` on OOM/null. */
extern \"C\" u64 lk_quot_mk_forall(LkRuntime *rt, u64 nm_spec, u64 dom, u64 body, u32 bi) {
  if (dom == 0ULL || body == 0ULL) {
    lk_dec(rt, dom);
    lk_dec(rt, body);
    return 0ULL;
  }
  u64 nm = lk_quot_mk_name(rt, LK_NAME_ANON, nm_spec);
  if (nm == 0ULL) {
    lk_dec(rt, dom);
    lk_dec(rt, body);
    return 0ULL;
  }
  return lk_expr_mk_forall(rt, nm, dom, body, bi);
}

/* Build `@nm.{lvl}` borrowing `nm` and `lvl` (`0` on OOM). */
extern \"C\" u64 lk_quot_mk_const1(LkRuntime *rt, u64 nm, u64 lvl) {
  lk_inc(lvl);
  u64 us = lk_list_cons(rt, lvl, LK_LIST_NIL);
  if (us == 0ULL) {
    return 0ULL;
  }
  lk_inc(nm);
  return lk_expr_mk_const(rt, nm, us);
}

/* Shared relation type `bvar 0 -> bvar 1 -> Prop` (used by `Eq` and all 4 `Quot*` types). */
extern \"C\" u64 lk_quot_mk_rel_ty(LkRuntime *rt) {
  u64 prop = lk_expr_mk_sort(rt, LK_LEVEL_ZERO);
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  u64 inner = lk_quot_mk_forall(rt, LK_QNM_A, b1, prop, LK_BI_DEFAULT);
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  return lk_quot_mk_forall(rt, LK_QNM_A, b0, inner, LK_BI_DEFAULT);
}

/* Upstream: src/kernel/quot.cpp:30-32 @ 6cb9bf8b09 (check_eq_type/expected_eq_type)
   `{α : Sort u} -> α -> α -> Prop` matching `Spec/Quot.vEqType`. */
extern \"C\" u64 lk_quot_mk_expected_eq_type(LkRuntime *rt, u64 u_name) {
  lk_inc(u_name);
  u64 u = lk_level_mk_param(rt, u_name);
  if (u == 0ULL) {
    return 0ULL;
  }
  u64 sort_u = lk_expr_mk_sort(rt, u);
  u64 rel = lk_quot_mk_rel_ty(rt);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, rel, LK_BI_IMPLICIT);
}

/* Upstream: src/kernel/quot.cpp:38-41 @ 6cb9bf8b09 (check_eq_type/expected_eq_refl_type)
   `{α : Sort u} -> (a : α) -> @Eq.{u} α a a` matching `Spec/Quot.vEqReflType`. */
extern \"C\" u64 lk_quot_mk_expected_eq_refl_type(LkRuntime *rt, u64 nm_eq, u64 u_name) {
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

/* Upstream: src/kernel/quot.cpp:63-67 @ 6cb9bf8b09 (environment::add_quot/Quot)
   `{α : Sort u} -> (r : α -> α -> Prop) -> Sort (max 1 u)` (Lean 4.38.0, closes P0-B3). */
extern \"C\" u64 lk_quot_mk_type(LkRuntime *rt, u64 lvl_u) {
  u64 one = lk_level_mk_one(rt);
  if (one == 0ULL) {
    return 0ULL;
  }
  lk_inc(lvl_u);
  u64 max_1_u = lk_level_mk_max_raw(rt, one, lvl_u);
  if (max_1_u == 0ULL) {
    return 0ULL;
  }
  u64 body = lk_expr_mk_sort(rt, max_1_u);
  u64 rel = lk_quot_mk_rel_ty(rt);
  u64 pi_r = lk_quot_mk_forall(rt, LK_QNM_R, rel, body, LK_BI_DEFAULT);
  lk_inc(lvl_u);
  u64 sort_u = lk_expr_mk_sort(rt, lvl_u);
  return lk_quot_mk_forall(rt, LK_QNM_ALPHA, sort_u, pi_r, LK_BI_IMPLICIT);
}

/* Upstream: src/kernel/quot.cpp:68-71 @ 6cb9bf8b09 (environment::add_quot/Quot.mk)
   `{α : Sort u} -> (r : α -> α -> Prop) -> (a : α) -> @Quot.{u} α r`. */
extern \"C\" u64 lk_quot_mk_mk_type(LkRuntime *rt, u64 nm_quot, u64 lvl_u) {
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

/* Upstream: src/kernel/quot.cpp:84-88 @ 6cb9bf8b09 (environment::add_quot/Quot.lift_sanity)
   `(∀ a b : α, r a b -> @Eq.{v} β (f a) (f b))` at depth 4. */
extern \"C\" u64 lk_quot_mk_lift_sanity(LkRuntime *rt, u64 nm_eq, u64 lvl_v) {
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

/* Upstream: src/kernel/quot.cpp:89-92 @ 6cb9bf8b09 (environment::add_quot/Quot.lift)
   `{α : Sort u} -> {r : α -> α -> Prop} -> {β : Sort v} ->`
   `(f : α -> β) -> sanity -> Quot α r -> β`. */
extern \"C\" u64 lk_quot_mk_lift_type(LkRuntime *rt, u64 nm_eq, u64 nm_quot, u64 lvl_u, u64 lvl_v) {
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

/* Upstream: src/kernel/quot.cpp:94-102 @ 6cb9bf8b09 (environment::add_quot/Quot.ind)
   `{α : Sort u} -> {r : α -> α -> Prop} -> {β : Quot.{u} α r -> Prop} ->
    (mk : ∀ a : α, β (Quot.mk.{u} α r a)) -> ∀ q : Quot.{u} α r, β q`. */
extern \"C\" u64 lk_quot_mk_ind_type(LkRuntime *rt, u64 nm_quot, u64 nm_quot_mk, u64 lvl_u) {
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
extern \"C\" u64 lk_quot_mk_cinfo(LkRuntime *rt, u64 nm, u64 lps, u64 ty, u32 kind) {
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

lk_c0pp1! lkQuotCore "
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_quot.h\"

extern \"C\" {
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_level_mk_param(LkRuntime *rt, u64 n);
  u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
  u64 lk_env_find_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_is_quot_init(LkEnv *env);
  void lk_env_mark_quot_init(LkEnv *env);
  u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  u32 lk_env_is_entry_clean(BiPool *pool, LkEnv *env, u64 name);
  void lk_env_mark_quot_clean4(
      BiPool *pool, LkEnv *env, u64 nm_q, u64 nm_mk, u64 nm_lift, u64 nm_ind);
  u32 lk_quot_err_of_env_rc(u32 rc);
  u64 lk_quot_mk_lps_uv(LkRuntime *rt, u64 nm_u, u64 nm_v);
  u64 lk_quot_mk_name(LkRuntime *rt, u64 pre_borrowed, u64 spec);
  u64 lk_quot_mk_expected_eq_type(LkRuntime *rt, u64 u_name);
  u64 lk_quot_mk_expected_eq_refl_type(LkRuntime *rt, u64 nm_eq, u64 u_name);
  u64 lk_quot_mk_type(LkRuntime *rt, u64 lvl_u);
  u64 lk_quot_mk_mk_type(LkRuntime *rt, u64 nm_quot, u64 lvl_u);
  u64 lk_quot_mk_lift_type(LkRuntime *rt, u64 nm_eq, u64 nm_quot, u64 lvl_u, u64 lvl_v);
  u64 lk_quot_mk_ind_type(LkRuntime *rt, u64 nm_quot, u64 nm_quot_mk, u64 lvl_u);
  u64 lk_quot_mk_cinfo(LkRuntime *rt, u64 nm, u64 lps, u64 ty, u32 kind);
}

namespace lean {

/* Branchless 40B (5-reg) zero-malloc `.sroa` rollback guard for atomic 4-constant `add_quot`
   installation (`<= 6` slots with `__lk_rt`, `0 stackalloc`, `0` dtor branches). */
class QuotRollback {
public:
  BiPool *m_pool;
  LkEnv  *m_env;
  u64     m_n0;
  u64     m_n1;
  u64     m_n2;

  inline QuotRollback(BiPool *pool, LkEnv *env)
    : m_pool(pool), m_env(env), m_n0(0ULL), m_n1(0ULL), m_n2(0ULL) {}
  QuotRollback(const QuotRollback &) = delete;
  QuotRollback & operator=(const QuotRollback &) = delete;
  inline ~QuotRollback() {
    (void)lk_env_erase(__lk_rt, m_pool, m_env, m_n2);
    (void)lk_env_erase(__lk_rt, m_pool, m_env, m_n1);
    (void)lk_env_erase(__lk_rt, m_pool, m_env, m_n0);
  }
  inline void commit(void) {
    m_n0 = 0ULL;
    m_n1 = 0ULL;
    m_n2 = 0ULL;
  }
};
static_assert(sizeof(QuotRollback) == 40ULL, \"QuotRollback must be 40B .sroa\");

expected<void, KernelErr> quot_check_fresh(BiPool *pool, LkEnv *env, bname nm) {
  if (lk_env_contains(pool, env, nm.raw()) != 0u) {
    return expected<void, KernelErr>::err(LK_ERR_ALREADY_DECLARED);
  }
  return expected<void, KernelErr>::ok();
}

expected<void, KernelErr> quot_add_const(BiPool *pool, LkEnv *env, bcinfo ci) {
  u32 rc = lk_env_add_const(__lk_rt, pool, env, ci.raw());
  if (rc != LK_ENV_OK) {
    return expected<void, KernelErr>::err(lk_quot_err_of_env_rc(rc));
  }
  return expected<void, KernelErr>::ok();
}

expected<name, KernelErr> quot_mk_name_exp(bname pre, u64 spec) {
  u64 raw = lk_quot_mk_name(__lk_rt, pre.raw(), spec);
  if (raw == 0ULL) {
    return expected<name, KernelErr>::err(LK_ERR_OOM);
  }
  return expected<name, KernelErr>::ok(name::adopt(raw));
}

expected<constant_info, KernelErr> quot_mk_cinfo_exp(
    bname nm, blist lps, u64 ty, u32 kind) {
  u64 raw = lk_quot_mk_cinfo(__lk_rt, nm.raw(), lps.raw(), ty, kind);
  if (raw == 0ULL) {
    return expected<constant_info, KernelErr>::err(LK_ERR_OOM);
  }
  return expected<constant_info, KernelErr>::ok(constant_info::adopt(raw));
}

/* Upstream: src/kernel/quot.cpp:19-45 @ 6cb9bf8b09 (check_eq_type) [DIV-EXN][DIV-ALLOC] */
expected<void, KernelErr> check_eq_type(BiPool *pool, LkEnv *env) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  TRY(name nm_eq, quot_mk_name_exp(bname(LK_NAME_ANON), LK_QNM_EQ));
  bcinfo eq_info(lk_env_find_rt(__lk_rt, pool, env, nm_eq.raw()));
  if (eq_info.is_null()) {
    return expected<void, KernelErr>::err(LK_ERR_UNKNOWN_CONSTANT);
  }
  if (!eq_info.is_induct()) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  blist eq_lps = eq_info.lparams();
  if (eq_lps.length() != 1ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  blist eq_ctors = eq_info.to_induct_val().ctors();
  if (eq_ctors.length() != 1ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  {
    u64 exp_eq_raw = lk_quot_mk_expected_eq_type(__lk_rt, eq_lps.head_raw());
    if (exp_eq_raw == 0ULL) {
      return expected<void, KernelErr>::err(LK_ERR_OOM);
    }
    expr exp_eq = expr::adopt(exp_eq_raw);
    u32 eq1 = lk_expr_eqv(__lk_rt, pool, exp_eq.raw(), eq_info.type().raw());
    if (eq1 == LK_RES_OOM) {
      return expected<void, KernelErr>::err(LK_ERR_OOM);
    }
    if (eq1 != 1u) {
      return expected<void, KernelErr>::err(LK_ERR_OTHER);
    }
  }
  {
    bcinfo eq_refl_info(lk_env_find_rt(__lk_rt, pool, env, eq_ctors.head_raw()));
    if (eq_refl_info.is_null()) {
      return expected<void, KernelErr>::err(LK_ERR_UNKNOWN_CONSTANT);
    }
    blist refl_lps = eq_refl_info.lparams();
    if (refl_lps.length() != 1ULL) {
      return expected<void, KernelErr>::err(LK_ERR_OTHER);
    }
    u64 exp_refl_raw = lk_quot_mk_expected_eq_refl_type(
        __lk_rt, nm_eq.raw(), refl_lps.head_raw());
    if (exp_refl_raw == 0ULL) {
      return expected<void, KernelErr>::err(LK_ERR_OOM);
    }
    expr exp_refl = expr::adopt(exp_refl_raw);
    u32 eq2 = lk_expr_eqv(__lk_rt, pool, eq_refl_info.type().raw(), exp_refl.raw());
    if (eq2 == LK_RES_OOM) {
      return expected<void, KernelErr>::err(LK_ERR_OOM);
    }
    if (eq2 != 1u) {
      return expected<void, KernelErr>::err(LK_ERR_OTHER);
    }
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/quot.cpp:47-105 @ 6cb9bf8b09 (environment::add_quot) [DIV-EXN][DIV-ALLOC] */
expected<void, KernelErr> env_add_quot(BiPool *pool, LkEnv *env) {
  if ((u64)__lk_rt == 0ULL || (u64)env == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OTHER);
  }
  if (lk_env_is_quot_init(env) != 0u) {
    return expected<void, KernelErr>::ok();
  }
  TRY_VOID(check_eq_type(pool, env));
  TRY(name nm_q, quot_mk_name_exp(bname(LK_NAME_ANON), LK_QNM_QUOT));
  TRY(name nm_mk, quot_mk_name_exp(nm_q.ref(), LK_QNM_MK));
  TRY(name nm_lift, quot_mk_name_exp(nm_q.ref(), LK_QNM_LIFT));
  TRY(name nm_ind, quot_mk_name_exp(nm_q.ref(), LK_QNM_IND));
  TRY_VOID(quot_check_fresh(pool, env, nm_q.ref()));
  TRY_VOID(quot_check_fresh(pool, env, nm_mk.ref()));
  TRY_VOID(quot_check_fresh(pool, env, nm_lift.ref()));
  TRY_VOID(quot_check_fresh(pool, env, nm_ind.ref()));
  TRY(name nm_eq, quot_mk_name_exp(bname(LK_NAME_ANON), LK_QNM_EQ));
  TRY(name nm_u, quot_mk_name_exp(bname(LK_NAME_ANON), LK_QNM_U));
  TRY(name nm_v, quot_mk_name_exp(bname(LK_NAME_ANON), LK_QNM_V));
  u64 lvl_u_raw = lk_level_mk_param(__lk_rt, nm_u.inc_raw());
  if (lvl_u_raw == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OOM);
  }
  level lvl_u = level::adopt(lvl_u_raw);
  u64 lvl_v_raw = lk_level_mk_param(__lk_rt, nm_v.inc_raw());
  if (lvl_v_raw == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OOM);
  }
  level lvl_v = level::adopt(lvl_v_raw);
  u64 lps_u_raw = lk_list_cons(__lk_rt, nm_u.inc_raw(), LK_LIST_NIL);
  if (lps_u_raw == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OOM);
  }
  obj_list lps_u = obj_list::adopt(lps_u_raw);
  u64 lps_uv_raw = lk_quot_mk_lps_uv(__lk_rt, nm_u.raw(), nm_v.raw());
  if (lps_uv_raw == 0ULL) {
    return expected<void, KernelErr>::err(LK_ERR_OOM);
  }
  obj_list lps_uv = obj_list::adopt(lps_uv_raw);
  TRY(constant_info ci_q, quot_mk_cinfo_exp(
      nm_q.ref(), lps_u.ref(), lk_quot_mk_type(__lk_rt, lvl_u.raw()), LK_QUOT_TYPE));
  TRY(constant_info ci_mk, quot_mk_cinfo_exp(
      nm_mk.ref(), lps_u.ref(), lk_quot_mk_mk_type(__lk_rt, nm_q.raw(), lvl_u.raw()),
      LK_QUOT_CTOR));
  TRY(constant_info ci_lift, quot_mk_cinfo_exp(
      nm_lift.ref(), lps_uv.ref(),
      lk_quot_mk_lift_type(__lk_rt, nm_eq.raw(), nm_q.raw(), lvl_u.raw(), lvl_v.raw()),
      LK_QUOT_LIFT));
  TRY(constant_info ci_ind, quot_mk_cinfo_exp(
      nm_ind.ref(), lps_u.ref(),
      lk_quot_mk_ind_type(__lk_rt, nm_q.raw(), nm_mk.raw(), lvl_u.raw()), LK_QUOT_IND));
  QuotRollback rb(pool, env);
  TRY_VOID(quot_add_const(pool, env, ci_q.ref()));
  rb.m_n0 = nm_q.raw();
  TRY_VOID(quot_add_const(pool, env, ci_mk.ref()));
  rb.m_n1 = nm_mk.raw();
  TRY_VOID(quot_add_const(pool, env, ci_lift.ref()));
  rb.m_n2 = nm_lift.raw();
  TRY_VOID(quot_add_const(pool, env, ci_ind.ref()));
  lk_env_mark_quot_init(env);
  rb.commit();
  /* [STD3-CLEAN-CACHE] Atomic O(1) 4-const Quot block clean update. */
  if (lk_env_is_entry_clean(pool, env, nm_eq.raw()) != 0u) {
    lk_env_mark_quot_clean4(pool, env, nm_q.raw(), nm_mk.raw(), nm_lift.raw(), nm_ind.raw());
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean

extern \"C\" u32 lk_quot_check_eq_type(LkRuntime *rt, void *pool, LkEnv *env) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res =
      lean::check_eq_type(static_cast<BiPool *>(pool), env);
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}

extern \"C\" u32 lk_env_add_quot(LkRuntime *rt, void *pool, LkEnv *env) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res =
      lean::env_add_quot(static_cast<BiPool *>(pool), env);
  return res.has_value() ? LK_ERR_OK : res.error_unchecked();
}
"

/-- All `Env/Quot` `c0++1` functions (`17` builders + `8` core = `25` functions). -/
@[expose] def lkQuot_fns : List Fn :=
  lkQuotBuild_fns ++ lkQuotCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkEnvMod`, `lkExprEq_fns`, and `lkQuot_fns`. -/
@[expose] def lkQuotMod : LeanQbe.T.Module :=
  { fns := lkEnvMod.fns ++ lkExprEq_fns ++ lkStd3CleanCache_fns ++ lkQuot_fns
    externs := [], exits := [] }

end

#guard lkQuotBuild_fns.length == 17
#guard lkQuotCore_fns.length == 8
#guard lkQuot_fns.length == 25
#guard lkQuot_fns.all Fn.noStackAlloc
#guard lkQuot_fns.all (fun f => f.as.length <= 5)
#guard lkQuot_fns.all (fun f => f.checkCallsOk (lkQuotMod.fns.map Fn.sig) [])
#guard (lkQuotMod.fns.map Fn.name).eraseDups.length == lkQuotMod.fns.length
#guard lkQuotMod.checkAcyclicTrie == true

public section

theorem lkQuotMod_checkAcyclic : lkQuotMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkQuot_fns_wf : ∀ f ∈ lkQuot_fns, f.Wf := by
  intro f hf
  simp only [lkQuot_fns, List.mem_append] at hf
  rcases hf with hb | hc
  · exact lkQuotBuild_fns_wf f hb
  · exact lkQuotCore_fns_wf f hc

end

end LeanQbe.T.Examples.LeanKernel.Env.Quot
