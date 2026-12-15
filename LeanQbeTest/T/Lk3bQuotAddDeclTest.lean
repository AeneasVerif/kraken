/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
import LeanQbe.T.Examples.LeanKernel.Env.Decl
import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.Examples.LeanKernel.Env.Quot
import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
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
meta import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs

/-!
# `LK-3b.1` Quotient & Declaration Admission 4-Way Parity + Live `libleanshared.so` Oracle

Arch- & `Accel`-isolated (`0` ISA imports, `0` `Accel/` imports, `<= std3`):
1. **Structural guards**: `noStackAlloc`, acyclicity, `<= 6` args, `PrintC` emission.
2. **4-way C0 differential parity** (`FlatInterp` `interpModuleRoFullAuto`, unfused & fused
   `FastInterp.RB64.compileModuleRoOpt`, `PrintC` C99 `-fsanitize=address,undefined`):
   - `lk3b_test_quot`: missing/bad `Eq`, non-inductive `Eq`, wrong lparams/ctors/type, missing/bad
     `Eq.refl`, pre-existing `Quot*` conflict, valid `Eq` -> installs all 4 `Quot*` constants with
     exact `QuotKind` `0..3` & binder infos (`r` implicit on `lift`/`ind`), idempotence, zero leaks.
   - `lk3b_test_add_decl`: `check_name`, `check_dup_univ_params`, `check_no_mvar_no_fvar` (`mvar`
     strictly before `fvar`), `check_no_loose_bvars`, `add_axiom` (`safe`/`unsafe`), `add_defn`
     (`safe`, `partial` checked as `safe`, `unsafe` 2-stage pre-add + atomic rollback on body fail),
     `add_thm` (`THM_TYPE_IS_NOT_PROP`), `add_opaque`, `inductDecl` callback delegation, zero leaks.
   - `lk3b_test_mutual_and_trust`: `add_mutual` (empty & `safe` ALWAYS rejected even with
     `check == 0` and `trust_level > 1024`, mismatched safety/lparams, intra-block dup name, valid
     mutual recursive pre-add, full transactional rollback on body fail),
      `P0-A1`/`P1-13` (`check` is always obeyed unconditionally even at `trust_level > 1024`,
      while `check == 0` overwrites existing constants via `lk_env_set_const`), zero leaks.
3. **Live `libleanshared.so` (`v4.38.0`) differential oracle**:
   - Loads real `Init.Prelude` + `Init.Data.Nat.Basic` via `l_Lean_initSearchPath` +
     `l_Lean_importModules`,
   - Runs `lk_env_add_quot` on real `Init.Prelude` `Eq`/`Eq.refl` and verifies bit-exact equality
     of all 4 `Quot*` constants (incl. `P0-B3` `Quot : ... → Sort (max 1 u)`) against live
     `Init.Prelude` using BOTH `lean_expr_eqv` AND `lean_expr_equal`,
   - Wires `LkAddDeclTcOps` directly to live `lean_kernel_check`, `lean_kernel_whnf`, and
     `lean_kernel_is_def_eq` to replay real `Init.Prelude` + `Init.Data.Nat.Basic` declarations
     (`ax`, `defn`, `thm`, `opaque`, `mutual`, `quot`) + `P1-13` `check == 0` overwrite + hostile
     negative tests against live `l_Lean_Environment_addDeclCore`, asserting `live_objs == 0ULL`.
4. **`#assert_std3` axiom audit** on all `Env/QuotProofs` & `Env/AddDeclProofs` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3bQuotAddDeclTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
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
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs

/-! ## 1. Architecture-Isolation & Structural Guards -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Lk3bQuotAddDeclTest leaked forbidden imports: {bad.toList}"

#guard lkQuot_fns.all Fn.noStackAlloc
#guard lkAddDecl_fns.all Fn.noStackAlloc
#guard lkQuotMod.checkAcyclicTrie == true
#guard lkAddDeclMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lkQuotMod).isOk
#guard (PrintC.ppTModule lkAddDeclMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 16000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveLeanSysroot : IO System.FilePath := do
  if let some p ← IO.getEnv "LEAN_SYSROOT" then
    if !p.isEmpty then return ⟨p⟩
  try
    return ← Lean.findSysroot
  catch _ =>
    let out ← runCmdChecked "lean" #["--print-prefix"]
    return ⟨out.trimAscii.toString⟩

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

/-! ## 2. C0 Test Drivers (`Quot`, `AddDecl`, `Mutual`, & `LK_BELIEVER_TRUST_LEVEL`) -/

c0_decl! (wf := true) lk3bDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_quot.h\"
#include \"lk_add_decl.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u32 lk_obj_tag(u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_list_length(u64 xs);
extern u64 lk_level_mk_one(LkRuntime *rt);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 nm);
extern u64 lk_level_mk_mvar(LkRuntime *rt, u64 nm);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_fvar(LkRuntime *rt, u64 nm);
extern u64 lk_expr_mk_mvar(LkRuntime *rt, u64 nm);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 nm, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 nm, u64 ty, u64 val, u64 body, u32 nd);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);
extern u32 lk_expr_binder_info(u64 e);
extern u64 lk_cval_mk(LkRuntime *rt, u64 nm, u64 lps, u64 ty);
extern u64 lk_ax_val_mk(LkRuntime *rt, u64 cv, u32 iu);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 h, u32 saf, u64 all);
extern u64 lk_thm_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 all);
extern u64 lk_opaque_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 all, u32 iu);
extern u64 lk_induct_val_mk(LkRuntime *rt, u64 cv, u64 np, u64 ni, u64 all, u64 ctors);
extern u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nn, u32 fl);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cv, u64 ind, u64 ci, u64 np, u64 nf);
extern u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_val(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_cinfo_type(u64 ci);
extern u32 lk_quot_val_kind(u64 v);
extern u64 lk_decl_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_thm(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_opaque(LkRuntime *rt, u64 v);
extern u64 lk_decl_mk_mutual_defn(LkRuntime *rt, u64 vs);
extern u64 lk_decl_mk_induct(LkRuntime *rt, u64 lps, u64 np, u64 tys, u32 iu);
extern void lk_env_init(LkEnv *env, u32 trust_level);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 nm);
extern u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 nm);
extern u32 lk_env_is_quot_init(LkEnv *env);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 ci);
extern u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 nm);
extern u64 lk_quot_mk_name(LkRuntime *rt, u64 pre, u64 spec);
extern u64 lk_quot_mk_expected_eq_type(LkRuntime *rt, u64 u_name);
extern u64 lk_quot_mk_expected_eq_refl_type(LkRuntime *rt, u64 nm_eq, u64 u_name);
extern u32 lk_quot_check_eq_type(LkRuntime *rt, void *pool, LkEnv *env);
extern u32 lk_env_add_quot(LkRuntime *rt, void *pool, LkEnv *env);
extern u32 lk_check_name(void *pool, LkEnv *env, u64 nm);
extern u32 lk_check_dup_univ_params(void *pool, u64 lps);
extern u32 lk_check_no_mvar_no_fvar(u64 e);
extern u32 lk_check_no_loose_bvars(u64 e);
extern u64 lk_level_check_with_vis(LkRuntime *rt, BiPool *pool, LkHashMap *vis, u64 l, u64 lps);
extern u64 lk_level_check_structural(LkRuntime *rt, BiPool *pool, u64 l, u64 lparams);
extern u32 lk_expr_check_structural(LkRuntime *rt, u64 e);
extern u32 lk_env_add_decl(LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 check,
                           LkAddDeclTcOps *ops);

typedef struct {
  LkRuntime *rt;
  u32        check_calls;
  u32        last_safety;
  u32        fail_check;
  u32        fail_ensure_sort;
  u32        prop_ret;
  u32        defeq_ret;
  u32        ind_calls;
  u32        ind_ret;
  u64        expect_present_nm;
  u32        saw_present;
  u32        fail_defeq_on_call;
  u32        defeq_calls;
  u32        _pad;
} Lk3bMockCtx;

u64 lk3b_mock_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  Lk3bMockCtx *mc = (Lk3bMockCtx *)tc_ctx;
  (void)e;
  (void)lparams;
  mc->check_calls = mc->check_calls + 1u;
  mc->last_safety = safety;
  if (mc->expect_present_nm != 0ULL &&
      lk_env_contains((BiPool *)0, env, mc->expect_present_nm) != 0u) {
    mc->saw_present = mc->saw_present + 1u;
  }
  if (mc->fail_check != 0u) {
    *out_err = mc->fail_check;
    return 0ULL;
  }
  *out_err = LK_ERR_OK;
  return lk_expr_mk_sort(mc->rt, LK_LEVEL_ZERO);
}

u64 lk3b_mock_ensure_sort(void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e,
                          u32 *out_err) {
  Lk3bMockCtx *mc = (Lk3bMockCtx *)tc_ctx;
  (void)env;
  (void)safety;
  (void)orig_e;
  if (mc->fail_ensure_sort != 0u) {
    *out_err = mc->fail_ensure_sort;
    return 0ULL;
  }
  *out_err = LK_ERR_OK;
  lk_inc(sort_e);
  return sort_e;
}

u32 lk3b_mock_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  Lk3bMockCtx *mc = (Lk3bMockCtx *)tc_ctx;
  (void)env;
  (void)safety;
  (void)ty;
  *out_err = LK_ERR_OK;
  return mc->prop_ret;
}

u32 lk3b_mock_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  Lk3bMockCtx *mc = (Lk3bMockCtx *)tc_ctx;
  (void)env;
  (void)safety;
  (void)t;
  (void)s;
  mc->defeq_calls = mc->defeq_calls + 1u;
  *out_err = LK_ERR_OK;
  if (mc->fail_defeq_on_call != 0u && mc->defeq_calls == mc->fail_defeq_on_call) {
    return 0u;
  }
  return mc->defeq_ret;
}

u32 lk3b_mock_add_induct(void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl,
                         u32 *out_err) {
  Lk3bMockCtx *mc = (Lk3bMockCtx *)tc_ctx;
  (void)rt;
  (void)pool;
  (void)env;
  (void)decl;
  mc->ind_calls = mc->ind_calls + 1u;
  *out_err = mc->ind_ret;
  return mc->ind_ret;
}

void lk3b_init_ops(LkAddDeclTcOps *ops, Lk3bMockCtx *mc, LkRuntime *rt) {
  mc->rt = rt;
  mc->check_calls = 0u;
  mc->last_safety = 99u;
  mc->fail_check = 0u;
  mc->fail_ensure_sort = 0u;
  mc->prop_ret = 1u;
  mc->defeq_ret = 1u;
  mc->ind_calls = 0u;
  mc->ind_ret = 0u;
  mc->expect_present_nm = 0ULL;
  mc->saw_present = 0u;
  mc->fail_defeq_on_call = 0u;
  mc->defeq_calls = 0u;
  ops->check_fn = lk3b_mock_check;
  ops->ensure_sort_fn = lk3b_mock_ensure_sort;
  ops->is_prop_fn = lk3b_mock_is_prop;
  ops->is_def_eq_fn = lk3b_mock_is_def_eq;
  ops->add_inductive_fn = lk3b_mock_add_induct;
  ops->tc_ctx = (void *)mc;
  ops->err_buf = 0u;
  ops->_pad = 0u;
}

/* Helper: install valid `Eq` + `Eq.refl` into `env`. */
u32 lk3b_install_valid_eq(LkRuntime *rt, LkEnv *env) {
  u64 nm_eq = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_EQ);
  u64 nm_refl = lk_quot_mk_name(rt, nm_eq, 0x000400046C666572ULL); /* \"refl\" */
  u64 nm_u = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_U);
  lk_inc(nm_u);
  u64 lps = lk_list_cons(rt, nm_u, LK_LIST_NIL);
  u64 eq_ty = lk_quot_mk_expected_eq_type(rt, nm_u);
  u64 refl_ty = lk_quot_mk_expected_eq_refl_type(rt, nm_eq, nm_u);
  lk_inc(nm_eq); lk_inc(lps);
  u64 eq_cv = lk_cval_mk(rt, nm_eq, lps, eq_ty);
  lk_inc(nm_eq);
  u64 eq_all = lk_list_cons(rt, nm_eq, LK_LIST_NIL);
  lk_inc(nm_refl);
  u64 eq_ctors = lk_list_cons(rt, nm_refl, LK_LIST_NIL);
  u64 iv = lk_induct_val_mk(rt, eq_cv, lk_box(2ULL), lk_box(1ULL), eq_all, eq_ctors);
  iv = lk_induct_val_finish(rt, iv, lk_box(0ULL), 0u);
  u64 ci_eq = lk_cinfo_mk_induct(rt, iv);
  lk_inc(nm_refl); lk_inc(lps);
  u64 r_cv = lk_cval_mk(rt, nm_refl, lps, refl_ty);
  lk_inc(nm_eq);
  u64 r_val = lk_ctor_val_mk(rt, r_cv, nm_eq, lk_box(0ULL), lk_box(2ULL), lk_box(0ULL));
  u64 ci_refl = lk_cinfo_mk_ctor(rt, r_val);
  u32 r0 = lk_env_add_const(rt, (BiPool *)0, env, ci_eq);
  u32 r1 = lk_env_add_const(rt, (BiPool *)0, env, ci_refl);
  (void)lk_dec(rt, ci_refl); (void)lk_dec(rt, ci_eq);
  (void)lk_dec(rt, lps); (void)lk_dec(rt, nm_u);
  (void)lk_dec(rt, nm_refl); (void)lk_dec(rt, nm_eq);
  return (r0 == 0u && r1 == 0u) ? 0u : 1u;
}

u64 lk3b_test_quot(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  LkAddDeclTcOps *ops = (LkAddDeclTcOps *)(arena + 2304ULL);
  Lk3bMockCtx *mc = (Lk3bMockCtx *)(arena + 2432ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) { return 101ULL; }
  lk_env_init(env, 0u);
  lk3b_init_ops(ops, mc, rt);
  /* 1. Missing Eq -> UNKNOWN_CONSTANT (1) */
  if (lk_env_add_quot(rt, (void *)0, env) != LK_ERR_UNKNOWN_CONSTANT) { return 102ULL; }
  if (lk_env_is_quot_init(env) != 0u) { return 103ULL; }
  /* 2. Non-inductive Eq (ax) -> OTHER (13) */
  u64 nm_eq = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_EQ);
  u64 prop = lk_expr_mk_sort(rt, LK_LEVEL_ZERO);
  lk_inc(nm_eq); lk_inc(prop);
  u64 bad_eq = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nm_eq, LK_LIST_NIL, prop), 0u));
  (void)lk_env_add_const(rt, (BiPool *)0, env, bad_eq);
  (void)lk_dec(rt, bad_eq);
  if (lk_env_add_quot(rt, (void *)0, env) != LK_ERR_OTHER) { return 104ULL; }
  (void)lk_env_erase(rt, (BiPool *)0, env, nm_eq);
  /* 3. Install valid Eq + Eq.refl, test pre-existing Quot conflict -> ALREADY_DECLARED (2) */
  if (lk3b_install_valid_eq(rt, env) != 0u) { return 105ULL; }
  u64 nm_q = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_QUOT);
  lk_inc(nm_q); lk_inc(prop);
  u64 clash = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nm_q, LK_LIST_NIL, prop), 0u));
  (void)lk_env_add_const(rt, (BiPool *)0, env, clash);
  (void)lk_dec(rt, clash);
  if (lk_env_add_quot(rt, (void *)0, env) != LK_ERR_ALREADY_DECLARED) { return 106ULL; }
  if (lk_env_is_quot_init(env) != 0u) { return 107ULL; }
  (void)lk_env_erase(rt, (BiPool *)0, env, nm_q);
  /* 4. Valid add_quot via lk_env_add_decl(LK_DECL_QUOT) + exact kind & binder-info checks */
  if (lk_env_add_decl(rt, (void *)0, env, LK_DECL_QUOT, 1u, ops) != LK_ERR_OK) { return 108ULL; }
  if (lk_env_is_quot_init(env) != 1u) { return 109ULL; }
  /* 5. Idempotence: second call returns OK immediately */
  if (lk_env_add_quot(rt, (void *)0, env) != LK_ERR_OK) { return 110ULL; }
  /* 6. Verify all 4 Quot constants exist with exact QuotKind 0..3, lparam counts, binder infos */
  u64 nm_mk = lk_quot_mk_name(rt, nm_q, LK_QNM_MK);
  u64 nm_l = lk_quot_mk_name(rt, nm_q, LK_QNM_LIFT);
  u64 nm_i = lk_quot_mk_name(rt, nm_q, LK_QNM_IND);
  u64 ci_q = lk_env_find((BiPool *)0, env, nm_q);
  u64 ci_mk = lk_env_find((BiPool *)0, env, nm_mk);
  u64 ci_l = lk_env_find((BiPool *)0, env, nm_l);
  u64 ci_i = lk_env_find((BiPool *)0, env, nm_i);
  if (ci_q == 0ULL || ci_mk == 0ULL || ci_l == 0ULL || ci_i == 0ULL) { return 111ULL; }
  if (lk_cinfo_kind(ci_q) != LK_CINFO_QUOT || lk_quot_val_kind(lk_cinfo_val(ci_q)) != 0u) {
    return 112ULL;
  }
  if (lk_cinfo_kind(ci_mk) != LK_CINFO_QUOT || lk_quot_val_kind(lk_cinfo_val(ci_mk)) != 1u) {
    return 113ULL;
  }
  if (lk_cinfo_kind(ci_l) != LK_CINFO_QUOT || lk_quot_val_kind(lk_cinfo_val(ci_l)) != 2u) {
    return 114ULL;
  }
  if (lk_cinfo_kind(ci_i) != LK_CINFO_QUOT || lk_quot_val_kind(lk_cinfo_val(ci_i)) != 3u) {
    return 115ULL;
  }
  if (lk_list_length(lk_cinfo_lparams(ci_q)) != 1ULL ||
      lk_list_length(lk_cinfo_lparams(ci_mk)) != 1ULL ||
      lk_list_length(lk_cinfo_lparams(ci_l)) != 2ULL ||
      lk_list_length(lk_cinfo_lparams(ci_i)) != 1ULL) { return 116ULL; }
  /* Binder infos: α implicit (1) on all 4; r default (0) on Quot/mk, implicit (1) on lift/ind */
  u64 ty_q = lk_cinfo_type(ci_q);
  u64 ty_l = lk_cinfo_type(ci_l);
  u64 ty_i = lk_cinfo_type(ci_i);
  if (lk_expr_binder_info(ty_q) != LK_BI_IMPLICIT ||
      lk_expr_binder_info(lk_ctor_get(ty_q, 2u)) != LK_BI_DEFAULT) { return 117ULL; }
  if (lk_expr_binder_info(ty_l) != LK_BI_IMPLICIT ||
      lk_expr_binder_info(lk_ctor_get(ty_l, 2u)) != LK_BI_IMPLICIT) { return 118ULL; }
  if (lk_expr_binder_info(ty_i) != LK_BI_IMPLICIT ||
      lk_expr_binder_info(lk_ctor_get(ty_i, 2u)) != LK_BI_IMPLICIT) { return 119ULL; }
  /* P0-B3 (Lean 4.38.0): Quot result sort MUST be `Sort (max 1 u)`! */
  u64 q_res = lk_ctor_get(lk_ctor_get(ty_q, 2u), 2u);
  if (lk_obj_tag(q_res) != 3u) { return 120ULL; }
  u64 q_lvl = lk_ctor_get(q_res, 0u);
  if (lk_obj_tag(q_lvl) != LK_LEVEL_TAG_MAX) { return 121ULL; }
  u64 q_lhs = lk_ctor_get(q_lvl, 0u);
  u64 q_rhs = lk_ctor_get(q_lvl, 1u);
  if (lk_obj_tag(q_lhs) != LK_LEVEL_TAG_SUCC || lk_ctor_get(q_lhs, 0u) != LK_LEVEL_ZERO ||
      lk_obj_tag(q_rhs) != LK_LEVEL_TAG_PARAM) { return 122ULL; }
  (void)lk_dec(rt, nm_i); (void)lk_dec(rt, nm_l); (void)lk_dec(rt, nm_mk);
  (void)lk_dec(rt, nm_q); (void)lk_dec(rt, prop); (void)lk_dec(rt, nm_eq);
  lk_env_destroy(rt, env);
  if (rt->live_objs != 0ULL) { return 199ULL; }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk3b_test_add_decl(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  LkAddDeclTcOps *ops = (LkAddDeclTcOps *)(arena + 2304ULL);
  Lk3bMockCtx *mc = (Lk3bMockCtx *)(arena + 2432ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) { return 201ULL; }
  lk_env_init(env, 0u);
  lk3b_init_ops(ops, mc, rt);
  u64 nm_u = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_U);
  u64 nm_v = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_V);
  u64 nm_a = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_A);
  u64 nm_b = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_B);
  u64 nm_f = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_F);
  u64 nm_q = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_Q);
  u64 prop = lk_expr_mk_sort(rt, LK_LEVEL_ZERO);
  /* 1. Validation helpers: dup lparams, mvar before fvar, loose bvar */
  lk_inc(nm_u); lk_inc(nm_v);
  u64 lps_ok = lk_list_cons(rt, nm_u, lk_list_cons(rt, nm_v, LK_LIST_NIL));
  lk_inc(nm_u); lk_inc(nm_u);
  u64 lps_dup = lk_list_cons(rt, nm_u, lk_list_cons(rt, nm_u, LK_LIST_NIL));
  if (lk_check_dup_univ_params((void *)0, lps_ok) != LK_ERR_OK) { return 202ULL; }
  if (lk_check_dup_univ_params((void *)0, lps_dup) != LK_ERR_OTHER) { return 203ULL; }
  lk_inc(nm_a); u64 e_fv = lk_expr_mk_fvar(rt, nm_a);
  lk_inc(nm_a); u64 e_mv = lk_expr_mk_mvar(rt, nm_a);
  lk_inc(e_mv); lk_inc(e_fv); u64 e_both = lk_expr_mk_app(rt, e_mv, e_fv);
  lk_inc(nm_u); u64 e_lmv = lk_expr_mk_sort(rt, lk_level_mk_mvar(rt, nm_u));
  u64 e_bv0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  if (lk_check_no_mvar_no_fvar(prop) != LK_ERR_OK) { return 204ULL; }
  if (lk_check_no_mvar_no_fvar(e_fv) != LK_ERR_DECL_HAS_FVARS) { return 205ULL; }
  if (lk_check_no_mvar_no_fvar(e_mv) != LK_ERR_DECL_HAS_MVARS) { return 206ULL; }
  if (lk_check_no_mvar_no_fvar(e_both) != LK_ERR_DECL_HAS_MVARS) { return 207ULL; }
  if (lk_check_no_mvar_no_fvar(e_lmv) != LK_ERR_DECL_HAS_MVARS) { return 208ULL; }
  if (lk_check_no_loose_bvars(prop) != LK_ERR_OK) { return 209ULL; }
  if (lk_check_no_loose_bvars(e_bv0) != LK_ERR_DECL_HAS_LOOSE_BVARS) { return 210ULL; }
  /* 1b. TCB-P0-2 negative regressions: forged `.olean` `Expr.Data = 0` / `Level.Data = 0`! */
  lk_inc(nm_a);
  u64 f_fv = lk_expr_mk_fvar(rt, nm_a);
  lk_ctor_set_uint64(f_fv, 8u, 0ULL); /* forge `hasFVar = 0`! */
  if (lk_check_no_mvar_no_fvar(f_fv) != LK_ERR_DECL_HAS_FVARS) { return 260ULL; }
  if (lk_expr_check_structural(rt, f_fv) != LK_ERR_DECL_HAS_FVARS) { return 261ULL; }
  /* Nested Panelist-3 exploit: `let x : Prop := Prop; Prop (fvar a [Data=0])` -> Data=0! */
  lk_inc(prop);
  u64 f_app = lk_expr_mk_app(rt, prop, f_fv);
  lk_inc(nm_a); lk_inc(prop); lk_inc(prop);
  u64 f_let = lk_expr_mk_let(rt, nm_a, prop, prop, f_app, 0u);
  if (lk_expr_check_structural(rt, f_let) != LK_ERR_DECL_HAS_FVARS) { return 262ULL; }
  lk_inc(nm_a); lk_inc(prop);
  u64 d_forged = lk_decl_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, prop),
    f_let, LK_RH_OPAQUE, LK_SAFETY_SAFE, LK_LIST_NIL));
  if (lk_env_add_decl(rt, (void *)0, env, d_forged, 1u, ops) != LK_ERR_DECL_HAS_FVARS) {
    return 263ULL;
  }
  (void)lk_dec(rt, d_forged);
  /* Forged nested `Level.mvar` with `Level.Data = 0` inside `Sort` (`Expr.Data = 0`) */
  lk_inc(nm_u);
  u64 lmv_f = lk_level_mk_mvar(rt, nm_u);
  lk_ctor_set_uint64(lmv_f, 8u, 0ULL);
  u64 s_lmv_f = lk_expr_mk_sort(rt, lmv_f);
  if (lk_expr_check_structural(rt, s_lmv_f) != LK_ERR_DECL_HAS_MVARS) { return 264ULL; }
  (void)lk_dec(rt, s_lmv_f);
  /* Forged loose `Expr.bvar 1` under 1 `lam` with `Expr.Data = 0` (`looseBVarRange = 0`) */
  u64 f_bv1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  lk_ctor_set_uint64(f_bv1, 8u, 0ULL);
  if (lk_check_no_loose_bvars(f_bv1) != LK_ERR_DECL_HAS_LOOSE_BVARS) { return 265ULL; }
  lk_inc(nm_a); lk_inc(prop);
  u64 f_lam = lk_expr_mk_lam(rt, nm_a, prop, f_bv1, 0u);
  if (lk_expr_check_structural(rt, f_lam) != LK_ERR_OTHER) { return 266ULL; }
  (void)lk_dec(rt, f_lam);
  /* Forged `Level.param` with `Level.Data = 0` (`has_param = 0`) inside `Sort` */
  lk_inc(nm_u);
  u64 lp_f = lk_level_mk_param(rt, nm_u);
  lk_ctor_set_uint64(lp_f, 8u, 0ULL);
  u64 s_lp_f = lk_expr_mk_sort(rt, lp_f);
  if (lk_expr_check_structural(rt, s_lp_f) != LK_ERR_OTHER) { return 267ULL; }
  (void)lk_dec(rt, s_lp_f);
  /* 1c. P1-2/P1-3/P2-2: truncated Expr, cyclic lists, bad Lit, null Const, null rt */
  u64 trunc_e = lk_alloc_ctor(rt, LK_EXPR_SORT, 1u, 0u);
  lk_ctor_set(trunc_e, 0u, LK_LEVEL_ZERO);
  if (lk_check_no_mvar_no_fvar(trunc_e) != LK_ERR_OTHER) { return 268ULL; }
  if (lk_check_no_loose_bvars(trunc_e) != LK_ERR_OTHER) { return 269ULL; }
  if (lk_expr_check_structural(rt, trunc_e) != LK_ERR_OTHER) { return 270ULL; }
  lk_inc(nm_a);
  u64 d_trunc = lk_decl_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, trunc_e), 0u));
  if (lk_env_add_decl(rt, (void *)0, env, d_trunc, 1u, ops) != LK_ERR_OTHER) { return 271ULL; }
  (void)lk_dec(rt, d_trunc);
  /* Forged Expr.lit: bad tag=2, scalar String payload, non-MPZ Nat payload */
  u64 bad_lit1 = lk_alloc_ctor(rt, 2u, 1u, 0u);
  lk_ctor_set(bad_lit1, 0u, lk_box(0ULL));
  u64 e_blit1 = lk_alloc_ctor(rt, LK_EXPR_LIT, 1u, 8u);
  lk_ctor_set(e_blit1, 0u, bad_lit1);
  lk_ctor_set_uint64(e_blit1, 8u, 0ULL);
  if (lk_expr_check_structural(rt, e_blit1) != LK_ERR_OTHER) { return 272ULL; }
  (void)lk_dec(rt, e_blit1);
  u64 bad_lit2 = lk_alloc_ctor(rt, 1u, 1u, 0u);
  lk_ctor_set(bad_lit2, 0u, lk_box(0ULL));
  u64 e_blit2 = lk_alloc_ctor(rt, LK_EXPR_LIT, 1u, 8u);
  lk_ctor_set(e_blit2, 0u, bad_lit2);
  lk_ctor_set_uint64(e_blit2, 8u, 0ULL);
  if (lk_expr_check_structural(rt, e_blit2) != LK_ERR_OTHER) { return 273ULL; }
  (void)lk_dec(rt, e_blit2);
  lk_inc(prop);
  u64 bad_lit3 = lk_alloc_ctor(rt, 0u, 1u, 0u);
  lk_ctor_set(bad_lit3, 0u, prop);
  u64 e_blit3 = lk_alloc_ctor(rt, LK_EXPR_LIT, 1u, 8u);
  lk_ctor_set(e_blit3, 0u, bad_lit3);
  lk_ctor_set_uint64(e_blit3, 8u, 0ULL);
  if (lk_expr_check_structural(rt, e_blit3) != LK_ERR_OTHER) { return 274ULL; }
  (void)lk_dec(rt, e_blit3);
  /* Forged Expr.const with null Name (0ULL) */
  u64 bad_cnull = lk_alloc_ctor(rt, LK_EXPR_CONST, 2u, 8u);
  lk_ctor_set(bad_cnull, 0u, 0ULL);
  lk_ctor_set(bad_cnull, 1u, LK_LIST_NIL);
  lk_ctor_set_uint64(bad_cnull, 16u, 0ULL);
  if (lk_expr_check_structural(rt, bad_cnull) != LK_ERR_OTHER) { return 275ULL; }
  lk_ctor_set(bad_cnull, 0u, LK_NAME_ANON);
  (void)lk_dec(rt, bad_cnull);
  /* Forged cyclic `us` list (1-cycle & 2-cycle) in Expr.const */
  u64 cyc1 = lk_list_cons(rt, LK_LEVEL_ZERO, LK_LIST_NIL);
  lk_ctor_set(cyc1, 1u, cyc1);
  lk_inc(nm_a);
  u64 e_cyc1 = lk_alloc_ctor(rt, LK_EXPR_CONST, 2u, 8u);
  lk_ctor_set(e_cyc1, 0u, nm_a);
  lk_ctor_set(e_cyc1, 1u, cyc1);
  lk_ctor_set_uint64(e_cyc1, 16u, 0ULL);
  if (lk_expr_check_structural(rt, e_cyc1) != LK_ERR_OTHER) { return 276ULL; }
  u64 cyc2 = lk_list_cons(rt, LK_LEVEL_ZERO, cyc1);
  lk_ctor_set(cyc1, 1u, cyc2);
  lk_ctor_set(e_cyc1, 1u, cyc2);
  if (lk_expr_check_structural(rt, e_cyc1) != LK_ERR_OTHER) { return 277ULL; }
  lk_ctor_set(cyc1, 1u, LK_LIST_NIL);
  (void)lk_dec(rt, e_cyc1);
  /* Forged cyclic `lparams` list & non-nil scalar tail (3ULL) in lk_level_check_structural */
  lk_inc(nm_u);
  u64 lp_u = lk_level_mk_param(rt, nm_u);
  lk_inc(nm_v);
  u64 cyc_lp = lk_list_cons(rt, nm_v, LK_LIST_NIL);
  lk_ctor_set(cyc_lp, 1u, cyc_lp);
  if (lk_level_check_structural(rt, (BiPool *)0, lp_u, cyc_lp) != LK_LEVEL_STRUCT_BAD) {
    return 278ULL;
  }
  lk_ctor_set(cyc_lp, 1u, 3ULL);
  if (lk_level_check_structural(rt, (BiPool *)0, lp_u, cyc_lp) != LK_LEVEL_STRUCT_BAD) {
    return 279ULL;
  }
  lk_ctor_set(cyc_lp, 1u, LK_LIST_NIL);
  (void)lk_dec(rt, cyc_lp);
  (void)lk_dec(rt, lp_u);
  if (lk_level_check_with_vis((LkRuntime *)0, (BiPool *)0, (LkHashMap *)0, LK_LEVEL_ZERO, 0ULL) !=
      LK_LEVEL_STRUCT_OOM) { return 280ULL; }
  /* 1d. R169-P1-1: non-canonical 1-limb Literal.natVal MPZs rejected; large MPZ accepted! */
  u64 mpz_nc1 = lk_alloc_mpz_u64(rt, 1ULL);
  u64 e_lit_nc1 = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, mpz_nc1));
  if (lk_expr_check_structural(rt, e_lit_nc1) != LK_ERR_OTHER) { return 281ULL; }
  (void)lk_dec(rt, e_lit_nc1);
  u64 mpz_ncmax = lk_alloc_mpz_u64(rt, LK_MAX_SMALL_NAT);
  u64 e_lit_ncmax = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, mpz_ncmax));
  if (lk_expr_check_structural(rt, e_lit_ncmax) != LK_ERR_OTHER) { return 282ULL; }
  (void)lk_dec(rt, e_lit_ncmax);
  u64 mpz_big = lk_alloc_mpz_u64(rt, 0x8000000000000000ULL);
  u64 e_lit_big = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, mpz_big));
  if (lk_expr_check_structural(rt, e_lit_big) != LK_ERR_OK) { return 283ULL; }
  (void)lk_dec(rt, e_lit_big);
  /* 1e. R169-P1-2: forged Expr.proj idx (non-MPZ / non-canonical MPZ / null) rejected; valid ok! */
  u64 bad_pidx = lk_alloc_ctor(rt, 0u, 1u, 0u);
  lk_ctor_set(bad_pidx, 0u, lk_box(0ULL));
  lk_inc(nm_a); lk_inc(e_bv0);
  u64 e_bproj1 = lk_alloc_ctor(rt, LK_EXPR_PROJ, 3u, 8u);
  lk_ctor_set(e_bproj1, 0u, nm_a);
  lk_ctor_set(e_bproj1, 1u, bad_pidx);
  lk_ctor_set(e_bproj1, 2u, e_bv0);
  lk_ctor_set_uint64(e_bproj1, 24u, 1ULL << 44ULL);
  if (lk_expr_check_structural(rt, e_bproj1) != LK_ERR_OTHER) { return 284ULL; }
  (void)lk_dec(rt, e_bproj1);
  u64 mpz_p0 = lk_alloc_mpz_u64(rt, 0ULL);
  lk_inc(nm_a); lk_inc(e_bv0);
  u64 e_bproj2 = lk_expr_mk_proj(rt, nm_a, mpz_p0, e_bv0);
  if (lk_expr_check_structural(rt, e_bproj2) != LK_ERR_OTHER) { return 285ULL; }
  (void)lk_dec(rt, e_bproj2);
  u64 mpz_p1 = lk_alloc_mpz_u64(rt, 1ULL);
  lk_inc(nm_a); lk_inc(e_bv0);
  u64 e_bproj3 = lk_expr_mk_proj(rt, nm_a, mpz_p1, e_bv0);
  if (lk_expr_check_structural(rt, e_bproj3) != LK_ERR_OTHER) { return 286ULL; }
  (void)lk_dec(rt, e_bproj3);
  lk_inc(nm_a); lk_inc(e_bv0);
  u64 e_bproj4 = lk_alloc_ctor(rt, LK_EXPR_PROJ, 3u, 8u);
  lk_ctor_set(e_bproj4, 0u, nm_a);
  lk_ctor_set(e_bproj4, 1u, 0ULL);
  lk_ctor_set(e_bproj4, 2u, e_bv0);
  lk_ctor_set_uint64(e_bproj4, 24u, 1ULL << 44ULL);
  if (lk_expr_check_structural(rt, e_bproj4) != LK_ERR_OTHER) { return 287ULL; }
  lk_ctor_set(e_bproj4, 1u, lk_box(0ULL));
  (void)lk_dec(rt, e_bproj4);
  lk_inc(nm_a); lk_inc(e_bv0);
  u64 e_proj_ok = lk_expr_mk_proj(rt, nm_a, lk_box(0ULL), e_bv0);
  if (lk_expr_check_structural(rt, e_proj_ok) != LK_ERR_OK) { return 288ULL; }
  (void)lk_dec(rt, e_proj_ok);
  u64 mpz_pbig = lk_alloc_mpz_u64(rt, 0x8000000000000000ULL);
  lk_inc(nm_a); lk_inc(e_bv0);
  u64 e_proj_big = lk_expr_mk_proj(rt, nm_a, mpz_pbig, e_bv0);
  if (lk_expr_check_structural(rt, e_proj_big) != LK_ERR_OK) { return 289ULL; }
  (void)lk_dec(rt, e_proj_big);
  /* 2. add_axiom (safe -> safety=1, dup rejected) */
  lk_inc(nm_a); lk_inc(prop);
  u64 d_ax = lk_decl_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, prop), 0u));
  if (lk_env_add_decl(rt, (void *)0, env, d_ax, 1u, ops) != LK_ERR_OK) { return 211ULL; }
  if (mc->last_safety != LK_SAFETY_SAFE || lk_env_contains((BiPool *)0, env, nm_a) != 1u) {
    return 212ULL;
  }
  if (lk_env_add_decl(rt, (void *)0, env, d_ax, 1u, ops) != LK_ERR_ALREADY_DECLARED) {
    return 213ULL;
  }
  (void)lk_dec(rt, d_ax);
  /* 3. add_defn: partial checked under LK_SAFETY_SAFE; unsafe 2-stage pre-add + rollback! */
  lk_inc(nm_b); lk_inc(prop); lk_inc(prop);
  u64 d_part = lk_decl_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nm_b, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_PARTIAL, LK_LIST_NIL));
  if (lk_env_add_decl(rt, (void *)0, env, d_part, 1u, ops) != LK_ERR_OK) { return 214ULL; }
  if (mc->last_safety != LK_SAFETY_SAFE) { return 215ULL; }
  (void)lk_dec(rt, d_part);
  /* Unsafe recursive defn: body failure rolls back env atomically! */
  lk_inc(nm_f); lk_inc(prop); lk_inc(prop);
  u64 d_uns = lk_decl_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nm_f, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_UNSAFE, LK_LIST_NIL));
  mc->expect_present_nm = nm_f;
  mc->saw_present = 0u;
  mc->defeq_ret = 0u;
  if (lk_env_add_decl(rt, (void *)0, env, d_uns, 1u, ops) != LK_ERR_DECL_TYPE_MISMATCH) {
    return 216ULL;
  }
  /* Must have been visible DURING body check AND erased on rollback! */
  if (mc->saw_present == 0u || lk_env_contains((BiPool *)0, env, nm_f) != 0u) { return 217ULL; }
  mc->defeq_ret = 1u;
  if (lk_env_add_decl(rt, (void *)0, env, d_uns, 1u, ops) != LK_ERR_OK) { return 218ULL; }
  if (mc->last_safety != LK_SAFETY_UNSAFE || lk_env_contains((BiPool *)0, env, nm_f) != 1u) {
    return 219ULL;
  }
  mc->expect_present_nm = 0ULL;
  (void)lk_dec(rt, d_uns);
  /* 4. add_thm: non-Prop rejected -> THM_TYPE_IS_NOT_PROP (6), Prop ok */
  lk_inc(nm_q); lk_inc(prop); lk_inc(prop);
  u64 d_thm = lk_decl_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nm_q, LK_LIST_NIL, prop),
    prop, LK_LIST_NIL));
  mc->prop_ret = 0u;
  if (lk_env_add_decl(rt, (void *)0, env, d_thm, 1u, ops) != LK_ERR_THM_TYPE_IS_NOT_PROP) {
    return 220ULL;
  }
  if (lk_env_contains((BiPool *)0, env, nm_q) != 0u) { return 221ULL; }
  mc->prop_ret = 1u;
  if (lk_env_add_decl(rt, (void *)0, env, d_thm, 1u, ops) != LK_ERR_OK) { return 222ULL; }
  (void)lk_dec(rt, d_thm);
  /* 5. add_opaque + inductDecl hook */
  u64 nm_op = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_R);
  lk_inc(nm_op); lk_inc(prop); lk_inc(prop);
  u64 d_op = lk_decl_mk_opaque(rt, lk_opaque_val_mk(rt, lk_cval_mk(rt, nm_op, LK_LIST_NIL, prop),
    prop, LK_LIST_NIL, 0u));
  if (lk_env_add_decl(rt, (void *)0, env, d_op, 1u, ops) != LK_ERR_OK) { return 223ULL; }
  (void)lk_dec(rt, d_op);
  u64 d_ind = lk_decl_mk_induct(rt, LK_LIST_NIL, lk_box(0ULL), LK_LIST_NIL, 0u);
  if (lk_env_add_decl(rt, (void *)0, env, d_ind, 1u, ops) != LK_ERR_OK || mc->ind_calls != 1u) {
    return 224ULL;
  }
  (void)lk_dec(rt, d_ind);
  (void)lk_dec(rt, nm_op); (void)lk_dec(rt, e_bv0); (void)lk_dec(rt, e_lmv);
  (void)lk_dec(rt, e_both); (void)lk_dec(rt, e_mv); (void)lk_dec(rt, e_fv);
  (void)lk_dec(rt, lps_dup); (void)lk_dec(rt, lps_ok); (void)lk_dec(rt, prop);
  (void)lk_dec(rt, nm_q); (void)lk_dec(rt, nm_f); (void)lk_dec(rt, nm_b);
  (void)lk_dec(rt, nm_a); (void)lk_dec(rt, nm_v); (void)lk_dec(rt, nm_u);
  lk_env_destroy(rt, env);
  if (rt->live_objs != 0ULL) { return 299ULL; }
  lk_rt_destroy(rt);
  return 0ULL;
}

u64 lk3b_test_mutual_and_trust(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  LkEnv *env_hi = (LkEnv *)(arena + 2176ULL);
  LkAddDeclTcOps *ops = (LkAddDeclTcOps *)(arena + 2304ULL);
  Lk3bMockCtx *mc = (Lk3bMockCtx *)(arena + 2432ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 8192ULL, arena_len - 8192ULL) == 0ULL) { return 301ULL; }
  lk_env_init(env, LK_BELIEVER_TRUST_LEVEL);       /* 1024: obeys check unconditionally! */
  lk_env_init(env_hi, LK_BELIEVER_TRUST_LEVEL + 1u); /* 1025: P0-A1 still obeys check! */
  lk3b_init_ops(ops, mc, rt);
  u64 nm_a = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_A);
  u64 nm_b = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_B);
  u64 nm_u = lk_quot_mk_name(rt, LK_NAME_ANON, LK_QNM_U);
  u64 prop = lk_expr_mk_sort(rt, LK_LEVEL_ZERO);
  /* 1. Mutual empty & safe ALWAYS rejected even when check=0 and trust_level=1025! */
  u64 d_empty = lk_decl_mk_mutual_defn(rt, LK_LIST_NIL);
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_empty, 0u, ops) != LK_ERR_OTHER) { return 302ULL; }
  (void)lk_dec(rt, d_empty);
  lk_inc(nm_a); lk_inc(prop); lk_inc(prop);
  u64 dv_safe = lk_defn_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_SAFE, LK_LIST_NIL);
  u64 d_msafe = lk_decl_mk_mutual_defn(rt, lk_list_cons(rt, dv_safe, LK_LIST_NIL));
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_msafe, 0u, ops) != LK_ERR_OTHER) { return 303ULL; }
  (void)lk_dec(rt, d_msafe);
  /* 2. Mutual intra-block duplicate name rejected */
  lk_inc(nm_a); lk_inc(prop); lk_inc(prop);
  u64 du1 = lk_defn_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_UNSAFE, LK_LIST_NIL);
  lk_inc(nm_a); lk_inc(prop); lk_inc(prop);
  u64 du2 = lk_defn_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_UNSAFE, LK_LIST_NIL);
  u64 d_mdup = lk_decl_mk_mutual_defn(rt,
    lk_list_cons(rt, du1, lk_list_cons(rt, du2, LK_LIST_NIL)));
  if (lk_env_add_decl(rt, (void *)0, env, d_mdup, 1u, ops) != LK_ERR_OTHER) { return 304ULL; }
  (void)lk_dec(rt, d_mdup);
  /* 3. Mutual 2-member block: body failure on 2nd member rolls back BOTH members atomically! */
  lk_inc(nm_a); lk_inc(prop); lk_inc(prop);
  u64 dv1 = lk_defn_val_mk(rt, lk_cval_mk(rt, nm_a, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_UNSAFE, LK_LIST_NIL);
  lk_inc(nm_b); lk_inc(prop); lk_inc(prop);
  u64 dv2 = lk_defn_val_mk(rt, lk_cval_mk(rt, nm_b, LK_LIST_NIL, prop),
    prop, LK_RH_OPAQUE, LK_SAFETY_UNSAFE, LK_LIST_NIL);
  u64 d_mut = lk_decl_mk_mutual_defn(rt, lk_list_cons(rt, dv1, lk_list_cons(rt, dv2, LK_LIST_NIL)));
  mc->fail_defeq_on_call = 2u;
  mc->defeq_calls = 0u;
  if (lk_env_add_decl(rt, (void *)0, env, d_mut, 1u, ops) != LK_ERR_DECL_TYPE_MISMATCH) {
    return 305ULL;
  }
  if (lk_env_contains((BiPool *)0, env, nm_a) != 0u ||
      lk_env_contains((BiPool *)0, env, nm_b) != 0u) { return 306ULL; }
  /* 4. Valid 2-member mutual succeeds; P1-13 check==0 overwrites existing mutual! */
  mc->fail_defeq_on_call = 0u;
  if (lk_env_add_decl(rt, (void *)0, env, d_mut, 1u, ops) != LK_ERR_OK) { return 307ULL; }
  if (lk_env_contains((BiPool *)0, env, nm_a) != 1u ||
      lk_env_contains((BiPool *)0, env, nm_b) != 1u) { return 308ULL; }
  if (lk_env_add_decl(rt, (void *)0, env, d_mut, 1u, ops) != LK_ERR_ALREADY_DECLARED) {
    return 316ULL;
  }
  if (lk_env_add_decl(rt, (void *)0, env, d_mut, 0u, ops) != LK_ERR_OK) { return 317ULL; }
  (void)lk_dec(rt, d_mut);
  /* 5. P0-A1 soundness + P1-13 overwrite: `check` is always obeyed unconditionally;
   * `check == 0u` overwrites existing constants via `lk_env_set_const`! */
  mc->fail_check = LK_ERR_TYPE_EXPECTED;
  mc->check_calls = 0u;
  lk_inc(nm_u); lk_inc(prop);
  u64 d_ax = lk_decl_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nm_u, LK_LIST_NIL, prop), 0u));
  if (lk_env_add_decl(rt, (void *)0, env, d_ax, 1u, ops) != LK_ERR_TYPE_EXPECTED) { return 309ULL; }
  if (mc->check_calls != 1u) { return 310ULL; }
  mc->check_calls = 0u;
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_ax, 1u, ops) != LK_ERR_TYPE_EXPECTED) {
    return 311ULL;
  }
  if (mc->check_calls != 1u || lk_env_contains((BiPool *)0, env_hi, nm_u) != 0u) { return 312ULL; }
  mc->check_calls = 0u;
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_ax, 0u, ops) != LK_ERR_OK) { return 314ULL; }
  if (mc->check_calls != 0u || lk_env_contains((BiPool *)0, env_hi, nm_u) != 1u) { return 315ULL; }
  /* P1-13: re-add same name `nm_u` with Type 0 under check=1 (rejected) vs check=0 (overwrites) */
  u64 type0 = lk_expr_mk_sort(rt, lk_level_mk_one(rt));
  lk_inc(nm_u); lk_inc(type0);
  u64 d_ax2 = lk_decl_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nm_u, LK_LIST_NIL, type0), 0u));
  mc->fail_check = 0u;
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_ax2, 1u, ops) != LK_ERR_ALREADY_DECLARED) {
    return 318ULL;
  }
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_ax2, 0u, ops) != LK_ERR_OK) { return 319ULL; }
  if (lk_env_find((BiPool *)0, env_hi, nm_u) != d_ax2) { return 320ULL; }
  /* Also verify check=0 overwrite for defn, thm, opaque! */
  lk_inc(nm_u); lk_inc(type0); lk_inc(prop);
  u64 d_def2 = lk_decl_mk_defn(rt, lk_defn_val_mk(rt, lk_cval_mk(rt, nm_u, LK_LIST_NIL, type0),
    prop, LK_RH_OPAQUE, LK_SAFETY_SAFE, LK_LIST_NIL));
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_def2, 0u, ops) != LK_ERR_OK ||
      lk_env_find((BiPool *)0, env_hi, nm_u) != d_def2) { return 321ULL; }
  lk_inc(nm_u); lk_inc(prop); lk_inc(prop);
  u64 d_thm2 = lk_decl_mk_thm(rt, lk_thm_val_mk(rt, lk_cval_mk(rt, nm_u, LK_LIST_NIL, prop),
    prop, LK_LIST_NIL));
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_thm2, 0u, ops) != LK_ERR_OK ||
      lk_env_find((BiPool *)0, env_hi, nm_u) != d_thm2) { return 322ULL; }
  lk_inc(nm_u); lk_inc(prop); lk_inc(prop);
  u64 d_op2 = lk_decl_mk_opaque(rt, lk_opaque_val_mk(rt, lk_cval_mk(rt, nm_u, LK_LIST_NIL, prop),
    prop, LK_LIST_NIL, 0u));
  if (lk_env_add_decl(rt, (void *)0, env_hi, d_op2, 0u, ops) != LK_ERR_OK ||
      lk_env_find((BiPool *)0, env_hi, nm_u) != d_op2) { return 323ULL; }
  (void)lk_dec(rt, d_op2); (void)lk_dec(rt, d_thm2); (void)lk_dec(rt, d_def2);
  (void)lk_dec(rt, d_ax2); (void)lk_dec(rt, type0);
  /* Even at trust_level=1025, LK_DECL_QUOT STILL enforces Eq validation! */
  if (lk_env_add_decl(rt, (void *)0, env_hi, LK_DECL_QUOT, 1u, ops) != LK_ERR_UNKNOWN_CONSTANT) {
    return 313ULL;
  }
  (void)lk_dec(rt, d_ax);
  (void)lk_dec(rt, prop); (void)lk_dec(rt, nm_u);
  (void)lk_dec(rt, nm_b); (void)lk_dec(rt, nm_a);
  lk_env_destroy(rt, env_hi);
  lk_env_destroy(rt, env);
  if (rt->live_objs != 0ULL) { return 399ULL; }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk3bTestMod : LeanQbe.T.Module :=
  { fns := lkAddDeclMod.fns ++ lk3bDrv_fns, externs := [], exits := [] }

#guard lk3bTestMod.fns.all Fn.noStackAlloc
#guard lk3bTestMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk3bTestMod).isOk
#guard (PrintC.ppTHeader lk3bTestMod).isOk

/-! ## 3. 4-Way C0 Parity + Live `libleanshared.so` (`v4.37.0`) Differential Oracle -/

private def lk3bEntryNames : List Sym :=
  [ "lk3b_test_quot", "lk3b_test_add_decl", "lk3b_test_mutual_and_trust" ]

private def lk3bAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk3b_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[65536];\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words)); CHECK(lk3b_test_quot(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words)); CHECK(lk3b_test_add_decl(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3b_test_mutual_and_trust(base, len));\n" ++
  "  /* R169-P1-2 exact-16B ASan check: forged Expr.proj idx must not OOB-read mp_d */\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  lk_rt_init(base);\n" ++
  "  if (lk_rt_add_region(base, base + 8192ULL, len - 8192ULL) == 0ULL) return 2;\n" ++
  "  uint64_t *forged_non_mpz = (uint64_t *)malloc(16);\n" ++
  "  if (!forged_non_mpz) return 3;\n" ++
  "  forged_non_mpz[0] = (16ULL << 32ULL) | (1ULL << 48ULL);\n" ++
  "  forged_non_mpz[1] = 1ULL;\n" ++
  "  uint64_t bv0 = lk_expr_mk_bvar(base, 1ULL);\n" ++
  "  uint64_t e_proj = lk_alloc_ctor(base, 11u, 3u, 8u);\n" ++
  "  lk_ctor_set(e_proj, 0u, 1ULL);\n" ++
  "  lk_ctor_set(e_proj, 1u, (uint64_t)(uintptr_t)forged_non_mpz);\n" ++
  "  lk_ctor_set(e_proj, 2u, bv0);\n" ++
  "  lk_ctor_set_uint64(e_proj, 24u, 1ULL << 44ULL);\n" ++
  "  if (lk_expr_check_structural(base, e_proj) != 13u) return 4;\n" ++
  "  lk_ctor_set(e_proj, 1u, 1ULL);\n" ++
  "  (void)lk_dec(base, e_proj);\n" ++
  "  free(forged_non_mpz);\n" ++
  "  lk_rt_destroy(base);\n" ++
  "  printf(\"LK3B_C0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

private def lk3bLiveOracleDriver (sysroot : String) : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n" ++
  "#include \"lk3b_test.h\"\n\n" ++
  "extern void lean_initialize(void);\n" ++
  "extern lean_object *l_Lean_initSearchPath(lean_object *sysroot, lean_object *sp);\n" ++
  "extern lean_object *l_Lean_importModules(lean_object *imps, lean_object *opts,\n" ++
  "  uint32_t tl, lean_object *plugs, uint8_t leak, uint8_t exts, uint8_t lvl,\n" ++
  "  lean_object *arts);\n" ++
  "extern lean_object *l_Lean_LocalContext_mkEmpty___redArg(void);\n" ++
  "extern lean_object *l_Lean_mkEmptyEnvironment(uint32_t trust_level);\n" ++
  "extern lean_object *l_Lean_Environment_addDeclCore(lean_object *env, size_t max_hb,\n" ++
  "  size_t max_rd, lean_object *decl, lean_object *cancel_tk, uint8_t do_check);\n" ++
  "extern lean_object *lean_environment_find(lean_object *kenv, lean_object *nm);\n" ++
  "extern lean_object *lean_kernel_check(lean_object *env, lean_object *lctx, lean_object *a);\n" ++
  "extern lean_object *lean_kernel_whnf(lean_object *env, lean_object *lctx, lean_object *a);\n" ++
  "extern lean_object *lean_kernel_is_def_eq(lean_object *env, lean_object *lctx,\n" ++
  "  lean_object *a, lean_object *b);\n" ++
  "extern lean_object *lean_name_mk_string(lean_object *pre, lean_object *s);\n" ++
  "extern lean_object *lean_expr_mk_bvar(lean_object *idx);\n" ++
  "extern lean_object *lean_expr_mk_fvar(lean_object *nm);\n" ++
  "extern lean_object *l_Lean_Expr_mvar___override(lean_object *nm);\n" ++
  "extern lean_object *lean_expr_mk_sort(lean_object *u);\n" ++
  "extern lean_object *lean_expr_mk_const(lean_object *n, lean_object *us);\n" ++
  "extern lean_object *lean_expr_mk_lambda(lean_object *n, lean_object *t,\n" ++
  "  lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_forall(lean_object *n, lean_object *t,\n" ++
  "  lean_object *b, uint8_t bi);\n" ++
  "extern uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);\n" ++
  "extern uint8_t lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b);\n\n" ++
  "static inline uint64_t p2u(void *p) { return (uint64_t)(uintptr_t)p; }\n" ++
  "static inline lean_object *u2p(uint64_t u) { return (lean_object *)(uintptr_t)u; }\n\n" ++
  "static lean_object *mk_n1(const char *a) {\n" ++
  "  lean_object *n = lean_name_mk_string(lean_box(0), lean_mk_string(a));\n" ++
  "  lean_mark_persistent(n); return n;\n" ++
  "}\n" ++
  "static lean_object *mk_n2(const char *a, const char *b) {\n" ++
  "  lean_object *n = lean_name_mk_string(mk_n1(a), lean_mk_string(b));\n" ++
  "  lean_mark_persistent(n); return n;\n" ++
  "}\n" ++
  "static lean_object *mk_n3(const char *a, const char *b, const char *c) {\n" ++
  "  lean_object *n = lean_name_mk_string(mk_n2(a, b), lean_mk_string(c));\n" ++
  "  lean_mark_persistent(n); return n;\n" ++
  "}\n" ++
  "static lean_object *mk_n4(const char *a, const char *b, const char *c, const char *d) {\n" ++
  "  lean_object *n = lean_name_mk_string(mk_n3(a, b, c), lean_mk_string(d));\n" ++
  "  lean_mark_persistent(n); return n;\n" ++
  "}\n\n" ++
  "typedef struct { uint64_t rt; lean_object *lenv; lean_object *lctx; } LiveTcCtx;\n\n" ++
  "static uint64_t live_check_cb(void *ctx, void *env, uint32_t saf, uint64_t e,\n" ++
  "                              uint64_t lps, uint32_t *out_err) {\n" ++
  "  LiveTcCtx *c = (LiveTcCtx *)ctx; (void)env; (void)saf; (void)lps;\n" ++
  "  lean_inc(c->lenv); lean_inc(c->lctx); lean_inc(u2p(e));\n" ++
  "  lean_object *r = lean_kernel_check(c->lenv, c->lctx, u2p(e));\n" ++
  "  if (lean_obj_tag(r) != 1) { lean_dec(r); *out_err = 13u; return 0ULL; }\n" ++
  "  lean_object *ty = lean_ctor_get(r, 0); lean_mark_persistent(ty); lean_dec(r);\n" ++
  "  *out_err = 0u; return p2u(ty);\n" ++
  "}\n" ++
  "static uint64_t live_ensure_sort_cb(void *ctx, void *env, uint32_t saf, uint64_t se,\n" ++
  "                                    uint64_t oe, uint32_t *out_err) {\n" ++
  "  LiveTcCtx *c = (LiveTcCtx *)ctx; (void)env; (void)saf; (void)oe;\n" ++
  "  lean_inc(c->lenv); lean_inc(c->lctx); lean_inc(u2p(se));\n" ++
  "  lean_object *r = lean_kernel_whnf(c->lenv, c->lctx, u2p(se));\n" ++
  "  if (lean_obj_tag(r) != 1) { lean_dec(r); *out_err = 7u; return 0ULL; }\n" ++
  "  lean_object *w = lean_ctor_get(r, 0); lean_mark_persistent(w); lean_dec(r);\n" ++
  "  if (lean_obj_tag(w) != 3) { *out_err = 7u; return 0ULL; }\n" ++
  "  *out_err = 0u; return p2u(w);\n" ++
  "}\n" ++
  "static uint32_t live_is_prop_cb(void *ctx, void *env, uint32_t saf, uint64_t ty,\n" ++
  "                                uint32_t *out_err) {\n" ++
  "  LiveTcCtx *c = (LiveTcCtx *)ctx; (void)env; (void)saf;\n" ++
  "  lean_inc(c->lenv); lean_inc(c->lctx); lean_inc(u2p(ty));\n" ++
  "  lean_object *r = lean_kernel_check(c->lenv, c->lctx, u2p(ty));\n" ++
  "  if (lean_obj_tag(r) != 1) { lean_dec(r); *out_err = 13u; return 0u; }\n" ++
  "  lean_object *s = lean_ctor_get(r, 0); lean_inc(s); lean_dec(r);\n" ++
  "  lean_inc(c->lenv); lean_inc(c->lctx);\n" ++
  "  lean_object *w = lean_kernel_whnf(c->lenv, c->lctx, s);\n" ++
  "  if (lean_obj_tag(w) != 1) { lean_dec(w); *out_err = 13u; return 0u; }\n" ++
  "  lean_object *ws = lean_ctor_get(w, 0);\n" ++
  "  uint32_t is_p = (lean_obj_tag(ws) == 3 &&\n" ++
  "                   lean_is_scalar(lean_ctor_get(ws, 0))) ? 1u : 0u;\n" ++
  "  lean_dec(w); *out_err = 0u; return is_p;\n" ++
  "}\n" ++
  "static uint32_t live_is_def_eq_cb(void *ctx, void *env, uint32_t saf, uint64_t t,\n" ++
  "                                  uint64_t s, uint32_t *out_err) {\n" ++
  "  LiveTcCtx *c = (LiveTcCtx *)ctx; (void)env; (void)saf;\n" ++
  "  lean_inc(c->lenv); lean_inc(c->lctx); lean_inc(u2p(t)); lean_inc(u2p(s));\n" ++
  "  lean_object *r = lean_kernel_is_def_eq(c->lenv, c->lctx, u2p(t), u2p(s));\n" ++
  "  if (lean_obj_tag(r) != 1) { lean_dec(r); *out_err = 13u; return 0u; }\n" ++
  "  uint32_t ok = (lean_unbox(lean_ctor_get(r, 0)) != 0) ? 1u : 0u;\n" ++
  "  lean_dec(r); *out_err = 0u; return ok;\n" ++
  "}\n\n" ++
  "static uint64_t arena_words[131072];\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize();\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  lean_object *sp_r = l_Lean_initSearchPath(\n" ++
  "    lean_mk_string(\"" ++ sysroot ++ "\"), lean_box(0));\n" ++
  "  if (lean_obj_tag(sp_r) != 0) return 1;\n" ++
  "  lean_dec(sp_r);\n" ++
  "  /* Import REAL Init.Data.Nat.Basic (includes Init.Prelude) */\n" ++
  "  lean_object *imp = lean_alloc_ctor(0, 1, 3);\n" ++
  "  lean_ctor_set(imp, 0, mk_n4(\"Init\", \"Data\", \"Nat\", \"Basic\"));\n" ++
  "  lean_ctor_set_uint8(imp, 8, 0); lean_ctor_set_uint8(imp, 9, 1);\n" ++
  "  lean_ctor_set_uint8(imp, 10, 0);\n" ++
  "  lean_object *imps = lean_array_push(lean_mk_empty_array(), imp);\n" ++
  "  lean_object *opts = lean_alloc_ctor(0, 1, 1);\n" ++
  "  lean_ctor_set(opts, 0, lean_box(1)); lean_ctor_set_uint8(opts, 8, 0);\n" ++
  "  lean_object *eio = l_Lean_importModules(imps, opts, 0u,\n" ++
  "    lean_mk_empty_array(), 0, 0, 2, lean_box(1));\n" ++
  "  if (lean_obj_tag(eio) != 0) return 2;\n" ++
  "  lean_object *std_env = lean_ctor_get(eio, 0); lean_mark_persistent(std_env);\n" ++
  "  lean_object *std_kenv = lean_task_get(lean_ctor_get(std_env, 2));\n" ++
  "  lean_mark_persistent(std_kenv);\n" ++
  "  uint64_t arena = p2u(arena_words);\n" ++
  "  uint64_t rt = arena, pool = 0ULL, env = arena + 2048ULL;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, arena + 16384ULL,\n" ++
  "        (uint64_t)sizeof(arena_words) - 16384ULL) == 0ULL) return 3;\n" ++
  "  lk_env_init(env, 0u);\n" ++
  "  /* 1. Extract Init.Prelude Eq & Eq.refl, run lk_env_add_quot, compare bit-exactly */\n" ++
  "  lean_object *nEq = mk_n1(\"Eq\"), *nEqR = mk_n2(\"Eq\", \"refl\");\n" ++
  "  lean_object *oEq = lean_environment_find(std_kenv, nEq);\n" ++
  "  lean_object *oEqR = lean_environment_find(std_kenv, nEqR);\n" ++
  "  if (lean_obj_tag(oEq) != 1 || lean_obj_tag(oEqR) != 1) return 4;\n" ++
  "  lean_object *ciEq = lean_ctor_get(oEq, 0); lean_mark_persistent(ciEq);\n" ++
  "  lean_object *ciEqR = lean_ctor_get(oEqR, 0); lean_mark_persistent(ciEqR);\n" ++
  "  if (lk_env_add_const(rt, pool, env, p2u(ciEq)) != 0u) return 5;\n" ++
  "  if (lk_env_add_const(rt, pool, env, p2u(ciEqR)) != 0u) return 6;\n" ++
  "  if (lk_env_add_quot(rt, pool, env) != 0u) return 7;\n" ++
  "  if (lk_env_is_quot_init(env) != 1u) return 8;\n" ++
  "  if (lk_env_add_quot(rt, pool, env) != 0u) return 9;\n" ++
  "  lean_object *qnames[4] = { mk_n1(\"Quot\"), mk_n2(\"Quot\", \"mk\"),\n" ++
  "                             mk_n2(\"Quot\", \"lift\"), mk_n2(\"Quot\", \"ind\") };\n" ++
  "  for (unsigned i = 0u; i < 4u; i++) {\n" ++
  "    lean_object *oq = lean_environment_find(std_kenv, qnames[i]);\n" ++
  "    if (lean_obj_tag(oq) != 1) return 10 + (int)i;\n" ++
  "    lean_object *ref_ci = lean_ctor_get(oq, 0);\n" ++
  "    uint64_t got_ci = lk_env_find(pool, env, p2u(qnames[i]));\n" ++
  "    if (got_ci == 0ULL || lk_cinfo_kind(got_ci) != 4u) return 20 + (int)i;\n" ++
  "    if (lk_quot_val_kind(lk_cinfo_val(got_ci)) != i) return 30 + (int)i;\n" ++
  "    lean_object *ref_ty = lean_ctor_get(lean_ctor_get(lean_ctor_get(ref_ci, 0), 0), 2);\n" ++
  "    lean_object *got_ty = u2p(lk_cinfo_type(got_ci));\n" ++
  "    if (lean_expr_eqv(got_ty, ref_ty) != 1) return 40 + (int)i;\n" ++
  "    if (lean_expr_equal(got_ty, ref_ty) != 1) return 50 + (int)i;\n" ++
  "  }\n" ++
  "  /* 2. Replay real Init.Prelude & Init.Data.Nat.Basic decls via live type_checker */\n" ++
  "  lean_object *lctx = l_Lean_LocalContext_mkEmpty___redArg(); lean_mark_persistent(lctx);\n" ++
  "  LiveTcCtx ltc = { rt, std_env, lctx };\n" ++
  "  uint64_t ops_buf[7] = { p2u((void *)live_check_cb), p2u((void *)live_ensure_sort_cb),\n" ++
  "    p2u((void *)live_is_prop_cb), p2u((void *)live_is_def_eq_cb), 0ULL, p2u(&ltc), 0ULL };\n" ++
  "  uint64_t ops = p2u(ops_buf);\n" ++
  "  /* Replay real mono-universe defs/thms/axioms from Init.Prelude & Init.Data.Nat.Basic */\n" ++
  "  lean_object *replays[5] = { mk_n1(\"propext\"), mk_n2(\"Nat\", \"add\"),\n" ++
  "    mk_n2(\"Nat\", \"mul\"), mk_n2(\"Nat\", \"zero_add\"), mk_n2(\"Nat\", \"add_zero\") };\n" ++
  "  for (unsigned i = 0u; i < 5u; i++) {\n" ++
  "    lean_object *oc = lean_environment_find(std_kenv, replays[i]);\n" ++
  "    if (lean_obj_tag(oc) != 1) return 60 + (int)i;\n" ++
  "    lean_object *ci = lean_ctor_get(oc, 0); lean_mark_persistent(ci);\n" ++
  "    if (lk_env_add_decl(rt, pool, env, p2u(ci), 1u, ops) != 0u) return 70 + (int)i;\n" ++
  "    if (lk_env_contains(pool, env, p2u(replays[i])) != 1u) return 80 + (int)i;\n" ++
  "  }\n" ++
  "  /* 3. Differential check vs live addDeclCore (positive + hostile negative cases) */\n" ++
  "  lean_object *e0io = l_Lean_mkEmptyEnvironment(0u);\n" ++
  "  if (lean_obj_tag(e0io) != 0) return 90;\n" ++
  "  lean_object *lenv0 = lean_ctor_get(e0io, 0); lean_mark_persistent(lenv0);\n" ++
  "  ltc.lenv = lenv0;\n" ++
  "  lean_object *s0 = lean_expr_mk_sort(lean_box(0)); lean_mark_persistent(s0);\n" ++
  "  lean_object *b0 = lean_expr_mk_bvar(lean_box(0)); lean_mark_persistent(b0);\n" ++
  "  lean_object *b1 = lean_expr_mk_bvar(lean_box(1)); lean_mark_persistent(b1);\n" ++
  "  lean_object *nId = mk_n1(\"liveId\"), *nBadThm = mk_n1(\"liveBadThm\");\n" ++
  "  lean_object *nBadDef = mk_n1(\"liveBadDef\"), *nMv = mk_n1(\"liveMv\");\n" ++
  "  lean_object *nFv = mk_n1(\"liveFv\"), *nLb = mk_n1(\"liveLb\");\n" ++
  "  lean_object *nRec = mk_n1(\"liveRec\");\n" ++
  "  lean_object *tyId = lean_expr_mk_forall(nId, s0, lean_expr_mk_forall(nId, b0, b1, 0), 0);\n" ++
  "  lean_object *bdId = lean_expr_mk_lambda(nId, s0, lean_expr_mk_lambda(nId, b0, b0, 0), 0);\n" ++
  "  lean_mark_persistent(tyId); lean_mark_persistent(bdId);\n" ++
  "  /* Positive thmDecl: live Lean accepts AND lk_env_add_decl accepts */\n" ++
  "  lean_object *cv0 = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cv0, 0, nId); lean_ctor_set(cv0, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cv0, 2, tyId);\n" ++
  "  lean_object *tv0 = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(tv0, 0, cv0); lean_ctor_set(tv0, 1, bdId);\n" ++
  "  lean_ctor_set(tv0, 2, lean_box(0));\n" ++
  "  lean_object *dThmOk = lean_alloc_ctor(2, 1, 0); lean_ctor_set(dThmOk, 0, tv0);\n" ++
  "  lean_mark_persistent(dThmOk);\n" ++
  "  lean_inc(lenv0); lean_inc(dThmOk);\n" ++
  "  lean_object *lr0 = l_Lean_Environment_addDeclCore(lenv0, 0, 0, dThmOk, lean_box(0), 1);\n" ++
  "  if (lean_obj_tag(lr0) != 1) return 91;\n" ++
  "  lean_dec(lr0);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dThmOk), 1u, ops) != 0u) return 92;\n" ++
  "  /* Duplicate rejected (check=1), overwritten (check=0, P1-13) */\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dThmOk), 1u, ops) != 2u) return 93;\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dThmOk), 0u, ops) != 0u) return 104;\n" ++
  "  /* Non-Prop theorem rejected by BOTH live Lean AND lk_env_add_decl (12) */\n" ++
  "  lean_object *cv1 = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cv1, 0, nBadThm); lean_ctor_set(cv1, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cv1, 2, s0);\n" ++
  "  lean_object *tv1 = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(tv1, 0, cv1); lean_ctor_set(tv1, 1, s0);\n" ++
  "  lean_ctor_set(tv1, 2, lean_box(0));\n" ++
  "  lean_object *dBadThm = lean_alloc_ctor(2, 1, 0); lean_ctor_set(dBadThm, 0, tv1);\n" ++
  "  lean_mark_persistent(dBadThm);\n" ++
  "  lean_inc(lenv0); lean_inc(dBadThm);\n" ++
  "  lean_object *lr1 = l_Lean_Environment_addDeclCore(lenv0, 0, 0, dBadThm, lean_box(0), 1);\n" ++
  "  if (lean_obj_tag(lr1) != 0) return 94;\n" ++
  "  lean_dec(lr1);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dBadThm), 1u, ops) != 12u) return 95;\n" ++
  "  /* Ill-typed defn (`Prop : Prop`) rejected by BOTH (3) */\n" ++
  "  lean_object *cv2 = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cv2, 0, nBadDef); lean_ctor_set(cv2, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cv2, 2, s0);\n" ++
  "  lean_object *dv2 = lean_alloc_ctor(0, 4, 1);\n" ++
  "  lean_ctor_set(dv2, 0, cv2); lean_ctor_set(dv2, 1, s0);\n" ++
  "  lean_ctor_set(dv2, 2, lean_box(0));\n" ++
  "  lean_ctor_set(dv2, 3, lean_box(0)); lean_ctor_set_uint8(dv2, 32, 1);\n" ++
  "  lean_object *dBadDef = lean_alloc_ctor(1, 1, 0); lean_ctor_set(dBadDef, 0, dv2);\n" ++
  "  lean_mark_persistent(dBadDef);\n" ++
  "  lean_inc(lenv0); lean_inc(dBadDef);\n" ++
  "  lean_object *lr2 = l_Lean_Environment_addDeclCore(lenv0, 0, 0, dBadDef, lean_box(0), 1);\n" ++
  "  if (lean_obj_tag(lr2) != 0) return 96;\n" ++
  "  lean_dec(lr2);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dBadDef), 1u, ops) != 3u) return 97;\n" ++
  "  /* Hostile mvar (4), fvar (5), loose bvar (13), and unsafe defn rollback (3) */\n" ++
  "  lean_object *eMv = l_Lean_Expr_mvar___override(nMv); lean_mark_persistent(eMv);\n" ++
  "  lean_object *eFv = lean_expr_mk_fvar(nFv); lean_mark_persistent(eFv);\n" ++
  "  lean_object *cvMv = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cvMv, 0, nMv); lean_ctor_set(cvMv, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cvMv, 2, eMv);\n" ++
  "  lean_object *avMv = lean_alloc_ctor(0, 1, 1); lean_ctor_set(avMv, 0, cvMv);\n" ++
  "  lean_ctor_set_uint8(avMv, 8, 0);\n" ++
  "  lean_object *dMv = lean_alloc_ctor(0, 1, 0); lean_ctor_set(dMv, 0, avMv);\n" ++
  "  lean_mark_persistent(dMv);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dMv), 1u, ops) != 4u) return 98;\n" ++
  "  lean_object *cvFv = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cvFv, 0, nFv); lean_ctor_set(cvFv, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cvFv, 2, eFv);\n" ++
  "  lean_object *avFv = lean_alloc_ctor(0, 1, 1); lean_ctor_set(avFv, 0, cvFv);\n" ++
  "  lean_ctor_set_uint8(avFv, 8, 0);\n" ++
  "  lean_object *dFv = lean_alloc_ctor(0, 1, 0); lean_ctor_set(dFv, 0, avFv);\n" ++
  "  lean_mark_persistent(dFv);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dFv), 1u, ops) != 5u) return 99;\n" ++
  "  lean_object *cvLb = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cvLb, 0, nLb); lean_ctor_set(cvLb, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cvLb, 2, b0);\n" ++
  "  lean_object *avLb = lean_alloc_ctor(0, 1, 1); lean_ctor_set(avLb, 0, cvLb);\n" ++
  "  lean_ctor_set_uint8(avLb, 8, 0);\n" ++
  "  lean_object *dLb = lean_alloc_ctor(0, 1, 0); lean_ctor_set(dLb, 0, avLb);\n" ++
  "  lean_mark_persistent(dLb);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dLb), 1u, ops) != 13u) return 100;\n" ++
  "  /* Unsafe defn rollback on ill-typed body -> env untouched! */\n" ++
  "  lean_object *cvR = lean_alloc_ctor(0, 3, 0);\n" ++
  "  lean_ctor_set(cvR, 0, nRec); lean_ctor_set(cvR, 1, lean_box(0));\n" ++
  "  lean_ctor_set(cvR, 2, s0);\n" ++
  "  lean_object *dvR = lean_alloc_ctor(0, 4, 1);\n" ++
  "  lean_ctor_set(dvR, 0, cvR); lean_ctor_set(dvR, 1, s0);\n" ++
  "  lean_ctor_set(dvR, 2, lean_box(0));\n" ++
  "  lean_ctor_set(dvR, 3, lean_box(0)); lean_ctor_set_uint8(dvR, 32, 0);\n" ++
  "  lean_object *dRec = lean_alloc_ctor(1, 1, 0); lean_ctor_set(dRec, 0, dvR);\n" ++
  "  lean_mark_persistent(dRec);\n" ++
  "  if (lk_env_add_decl(rt, pool, env, p2u(dRec), 1u, ops) != 3u) return 101;\n" ++
  "  if (lk_env_contains(pool, env, p2u(nRec)) != 0u) return 102;\n" ++
  "  lk_env_destroy(rt, env);\n" ++
  "  if (*(uint64_t *)(uintptr_t)(rt + 1576ULL) != 0ULL) return 103;\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"LK3B_LIVE_LIBLEANSHARED_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let leanLibDir := (sysroot / "lib" / "lean").toString
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk3bTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk3bTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk3b_c0_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk3b_test.h") hSrc
    IO.FS.writeFile (dir / "lk3b_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk3bAsanDriver
    IO.FS.writeFile (dir / "live_oracle.c") (lk3bLiveOracleDriver sysroot.toString)
    let bin := dir / "lk3b_c0_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk3b_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK3B_C0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C0 ASan/UBSan output: {out}")
    let liveBin := dir / "lk3b_live_oracle"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime", "-I", leanIncDir
       , (dir / "lk3b_test.c").toString, (dir / "live_oracle.c").toString
       , "-L", leanLibDir, s!"-Wl,-rpath,{leanLibDir}", "-lleanshared"
       , "-o", liveBin.toString ]
    let liveOut ← runCmdChecked liveBin.toString #[]
    if !liveOut.trimAscii.toString.endsWith "LK3B_LIVE_LIBLEANSHARED_OK" then
      throw (IO.userError s!"unexpected live libleanshared output: {liveOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runLk3bFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lk3bTestMod
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused}): {repr e}")
  let m0 := zeroMemRegion 4096#64 262144
  for fn in lk3bEntryNames do
    match FastInterp.AVM.run prog 16000000 (FastInterp.AVM.init prog fn [4096, 262144] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterpRo(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterpRo(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterpRo(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterpRo(fused={fused}) {fn}: trap")

#eval runLk3bFastSuite false
#eval runLk3bFastSuite true

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 262144
  for fn in lk3bEntryNames do
    let ((rc, ()), _) ← runFlatOn lk3bTestMod fn [i64, i64] [i64] (4096#64, 262144#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterpRo {fn}"

/-! ## 4. `<= std3` Axiom Hygiene Audit -/

#assert_std3 lkQuotMod_checkAcyclic
#assert_std3 lkQuotBuildCertMod_moduleOk
#assert_std3 lkEnvAddQuotPure_sound_trEnv
#assert_std3 lean__env_add_quot_wp
#assert_std3 lk_env_add_quot_wp
#assert_std3 lkAddDeclMod_checkAcyclic
#assert_std3 lkAddDeclChecksCertMod_moduleOk
#assert_std3 lkEnvAddAxiomPure_sound
#assert_std3 lkEnvAddDefnPure_safe_sound
#assert_std3 lkEnvAddThmPure_sound
#assert_std3 lkEnvAddOpaquePure_sound
#assert_std3 lkEnvAddMutualPure_rejects_empty_and_safe
#assert_std3 lean__env_store_const_wp
#assert_std3 lk_env_add_decl_wp

end LeanQbeTest.T.Lk3bQuotAddDeclTest
