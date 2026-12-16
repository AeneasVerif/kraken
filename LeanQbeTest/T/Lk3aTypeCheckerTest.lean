/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine

/-!
# `LK-3a.3` Full Lean 4.38.0 `TypeChecker` Parity, ASan/UBSan, & Live `libleanshared.so` Oracle

Architecture-free (`0` X64 / Arm64 imports, `Init` + `Std` + `Lean` + `LeanQbe` ONLY, NO Mathlib!):
1. **Structural & `PrintC` guards** for both `lkTcEnginePureClosedMod` (`0` `callInd`) and
   `lkTcEngineLiveClosedMod` (live Mode-V `AccelHook` at `whnf` entry).
2. **Closed 4-way C0/C++0 parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, and `PrintC`
   C99 with `-fsanitize=address,undefined`)**:
   - Exercises `LkTcState`, `LkTypeChecker`, `whnf_core`, `whnf`, `infer`, `check`, `is_def_eq`,
     `let` dead-binder removal, `Nat.*` size bounds, hostile error codes (`FUN_EXPECTED`,
     `TYPE_EXPECTED`, `LET_TYPE_MISMATCH`, `APP_TYPE_MISMATCH`, `UNKNOWN_CONSTANT`,
     `DEEP_RECURSION`, `FUEL`, `NAT_TOO_BIG`), and asserts `rt->live_objs == 0ULL`!
3. **Live `libleanshared.so` (`v4.38.0`) Differential Oracle**:
   - Imports REAL `Init.Prelude`, `Init.Data.Nat.Basic`, `Std.Data.HashMap.Basic`, and
     `Lean.Data.Name` via `l_Lean_importModules`, attaches `Kernel.Environment` via
     `lk_env_attach_upstream`, and differentially checks **hundreds of real declarations**
     (types + values across `defn`/`thm`/`axiom`/`induct`/`ctor`/`rec`/`quot`/`opaque`) against
     upstream `lean_kernel_check`, `lean_kernel_whnf`, and `lean_kernel_is_def_eq` with **0
     mismatches** and **`rt->live_objs == 0ULL`**!
   - Targeted live differential tests for `Quot.lift`/`Quot.ind`, `Eq.rec` K-reduction, `Nat.rec`
     & all 15 `Nat.*` ops, `Prod` struct-η / partial ctor / projections, `PUnit` & arrow
     unit-like, `False.elim` / `Prop`-proj violation (`Exists.1`), `let`-fvars, `eagerReduce`,
     `String` literal ↔ `String.ofList`, hostile ill-typed / `unsafe`-in-`safe` / `partial`-in-
     `safe` / bad-lparam cases, AND live Mode-V `AccelHook` at `whnf` entry!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aTypeCheckerTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine

/-! ## 1. Architecture-Isolation & Structural Guards -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk3aTypeCheckerTest leaked arch imports: {arch.toList}"

#guard lkTcEngineNoAccel_fns.all Fn.noStackAlloc
#guard lkTcEngineLive_fns.all Fn.noStackAlloc
#guard (PrintC.ppTModule lkTcEnginePureClosedMod).isOk
#guard (PrintC.ppTHeader lkTcEnginePureClosedMod).isOk
#guard (PrintC.ppTModule lkTcEngineLiveClosedMod).isOk
#guard (PrintC.ppTHeader lkTcEngineLiveClosedMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 16000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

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

/-! ## 2. Closed C0 Self-Test Driver (`FlatInterp` + `FastInterp` + ASan/UBSan) -/

c0_decl! (wf := true) lk3aTcDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 len);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 nm);
extern u64 lk_level_mk_mvar(LkRuntime *rt, u64 nm);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 nm, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 nm, u64 ty, u64 b, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 nm, u64 ty, u64 b, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 nm, u64 ty, u64 v, u64 b, u32 nd);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sn, u64 idx, u64 e);
extern u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_cval_mk(LkRuntime *rt, u64 nm, u64 lps, u64 ty);
extern u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
extern u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
extern u64 lk_defn_val_mk(LkRuntime *rt, u64 cval, u64 val, u64 hints, u32 safety, u64 all);
extern u64 lk_cinfo_mk_defn(LkRuntime *rt, u64 v);
extern u64 lk_induct_val_mk(LkRuntime *rt, u64 cv, u64 np, u64 ni, u64 all, u64 ctors);
extern u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nn, u32 fl);
extern u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
extern u64 lk_ctor_val_mk(LkRuntime *rt, u64 cv, u64 ind, u64 cidx, u64 np, u64 nf);
extern u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
extern u64 lk_rh_mk_regular(LkRuntime *rt, u32 h);
extern void lk_env_init(LkEnv *env, u32 trust);
extern u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 ci);
extern void lk_env_destroy(LkRuntime *rt, LkEnv *env);
extern u32 lk_tc_state_init(u64 st, LkRuntime *rt, BiPool *pool, LkEnv *env);
extern void lk_tc_state_destroy(u64 st);
extern void lk_tc_init(u64 tc, u64 st, u32 safety, u64 max_rd, u64 fuel, u64 hooks);
extern void lk_tc_destroy(u64 tc);
extern void lk_tc_clear_err(u64 tc);
extern void lk_tc_sync_env(u64 tc);
extern u32 lk_tc_has_eta(u64 tc, u64 decl_name);
extern u64 lk_tc_whnf_core(u64 tc, u64 e, u32 cr, u32 cp);
extern u64 lk_tc_whnf(u64 tc, u64 e);
extern u64 lk_tc_infer(u64 tc, u64 e);
extern u64 lk_tc_check(u64 tc, u64 e, u64 lps);
extern u32 lk_tc_is_def_eq(u64 tc, u64 t, u64 s);
extern u32 lk_tc_is_prop(u64 tc, u64 e);

u64 tc_drv_name1(LkRuntime *rt, u32 c0, u32 c1, u32 c2) {
  u64 len = (c2 == 0u) ? ((c1 == 0u) ? 1ULL : 2ULL) : 3ULL;
  u64 s = lk_alloc_string(rt, len + 1ULL, len + 1ULL, len);
  *(u8 *)(s + 32ULL) = (u8)c0;
  if (len >= 2ULL) { *(u8 *)(s + 33ULL) = (u8)c1; }
  if (len >= 3ULL) { *(u8 *)(s + 34ULL) = (u8)c2; }
  *(u8 *)(s + 32ULL + len) = (u8)0u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

u64 lk3a_tc_c0_self_test(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  u64 st = arena + 2176ULL;
  u64 tc = arena + 2432ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) { return 1ULL; }
  lk_env_init(env, 0u);

  /* Add decls `Nat : Type 0`, `A : Prop`, `p1 p2 : A`, and `id.{u} : (α : Sort u) -> α -> α`. */
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s1 = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));
  u64 nmNat = tc_drv_name1(rt, 78u, 97u, 116u);
  u64 nmA = tc_drv_name1(rt, 65u, 0u, 0u);
  u64 nmP1 = tc_drv_name1(rt, 112u, 49u, 0u);
  u64 nmP2 = tc_drv_name1(rt, 112u, 50u, 0u);
  u64 nmU = tc_drv_name1(rt, 117u, 0u, 0u);
  u64 nmId = tc_drv_name1(rt, 105u, 100u, 0u);
  lk_inc(nmNat); lk_inc(s1);
  u64 ciNat = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nmNat, lk_list_nil(), s1), 0u));
  lk_inc(nmA); lk_inc(s0);
  u64 ciA = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nmA, lk_list_nil(), s0), 0u));
  lk_inc(nmA);
  u64 cA = lk_expr_mk_const(rt, nmA, lk_list_nil());
  lk_inc(nmP1); lk_inc(cA);
  u64 ciP1 = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nmP1, lk_list_nil(), cA), 0u));
  lk_inc(nmP2); lk_inc(cA);
  u64 ciP2 = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nmP2, lk_list_nil(), cA), 0u));
  /* `id.{u} (α : Sort u) (x : α) : α := x` */
  lk_inc(nmU);
  u64 su = lk_expr_mk_sort(rt, lk_level_mk_param(rt, nmU));
  u64 b0 = lk_expr_mk_bvar(rt, lk_box(0ULL));
  u64 b1 = lk_expr_mk_bvar(rt, lk_box(1ULL));
  lk_inc(su); lk_inc(b0); lk_inc(b1);
  u64 idTy = lk_expr_mk_forall(rt, lk_name_anon(), su,
    lk_expr_mk_forall(rt, lk_name_anon(), b0, b1, LK_BI_DEFAULT), LK_BI_DEFAULT);
  lk_inc(su); lk_inc(b0); lk_inc(b0);
  u64 idVal = lk_expr_mk_lam(rt, lk_name_anon(), su,
    lk_expr_mk_lam(rt, lk_name_anon(), b0, b0, LK_BI_DEFAULT), LK_BI_DEFAULT);
  lk_inc(nmU);
  u64 lpsU = lk_list_cons(rt, nmU, lk_list_nil());
  lk_inc(nmId); lk_inc(lpsU);
  u64 ciId = lk_cinfo_mk_defn(rt, lk_defn_val_mk(rt,
    lk_cval_mk(rt, nmId, lpsU, idTy), idVal, lk_rh_mk_regular(rt, 1u), LK_SAFETY_SAFE,
    lk_list_nil()));
  if (lk_env_add_const(rt, pool, env, ciNat) != LK_ENV_OK) { return 2ULL; }
  if (lk_env_add_const(rt, pool, env, ciA) != LK_ENV_OK) { return 3ULL; }
  if (lk_env_add_const(rt, pool, env, ciP1) != LK_ENV_OK) { return 4ULL; }
  if (lk_env_add_const(rt, pool, env, ciP2) != LK_ENV_OK) { return 5ULL; }
  if (lk_env_add_const(rt, pool, env, ciId) != LK_ENV_OK) { return 6ULL; }
  (void)lk_dec(rt, ciId); (void)lk_dec(rt, ciP2); (void)lk_dec(rt, ciP1);
  (void)lk_dec(rt, ciA); (void)lk_dec(rt, ciNat);

  if (lk_tc_state_init(st, rt, pool, env) == 0u) { return 7ULL; }
  lk_tc_init(tc, st, LK_SAFETY_SAFE, 128ULL, 100000ULL, 0ULL);

  /* 1. Check `id.{0} A p1 : A`, whnf -> `p1`, proof-irrel `p1 =?= p2` */
  lk_inc(nmId);
  u64 cId0 = lk_expr_mk_const(rt, nmId, lk_list_cons(rt, lk_level_zero(), lk_list_nil()));
  lk_inc(nmP1);
  u64 cP1 = lk_expr_mk_const(rt, nmP1, lk_list_nil());
  lk_inc(nmP2);
  u64 cP2 = lk_expr_mk_const(rt, nmP2, lk_list_nil());
  lk_inc(cId0); lk_inc(cA); lk_inc(cP1);
  u64 appId = lk_expr_mk_app(rt, lk_expr_mk_app(rt, cId0, cA), cP1);
  u64 tyApp = lk_tc_check(tc, appId, lk_list_nil());
  if (tyApp == 0ULL || lk_expr_eqv(rt, pool, tyApp, cA) != 1u) { return 8ULL; }
  (void)lk_dec(rt, tyApp);
  u64 wApp = lk_tc_whnf(tc, appId);
  if (wApp == 0ULL || lk_expr_eqv(rt, pool, wApp, cP1) != 1u) { return 9ULL; }
  (void)lk_dec(rt, wApp);
  if (lk_tc_is_prop(tc, cA) != 1u) { return 10ULL; }
  if (lk_tc_is_def_eq(tc, cP1, cP2) != 1u) { return 11ULL; }
  if (lk_tc_is_def_eq(tc, appId, cP2) != 1u) { return 12ULL; }

  /* 2. Dead-let removal in `infer_let`: `let x : A := p1 in p2` has type `A` (no `letE`!). */
  lk_inc(cA); lk_inc(cP1); lk_inc(cP2);
  u64 letE = lk_expr_mk_let(rt, lk_name_anon(), cA, cP1, cP2, 0u);
  u64 tyLet = lk_tc_check(tc, letE, lk_list_nil());
  if (tyLet == 0ULL || lk_expr_eqv(rt, pool, tyLet, cA) != 1u) { return 13ULL; }
  (void)lk_dec(rt, tyLet);
  (void)lk_dec(rt, letE);

  /* 3. Eta-expansion: `(fun x : A => id.{0} A x) =?= id.{0} A` */
  lk_inc(cId0); lk_inc(cA);
  u64 idA = lk_expr_mk_app(rt, cId0, cA);
  lk_inc(cA); lk_inc(idA); lk_inc(b0);
  u64 etaLam = lk_expr_mk_lam(rt, lk_name_anon(), cA, lk_expr_mk_app(rt, idA, b0), LK_BI_DEFAULT);
  if (lk_tc_is_def_eq(tc, etaLam, idA) != 1u) { return 14ULL; }
  (void)lk_dec(rt, etaLam);
  (void)lk_dec(rt, idA);

  /* 4. Hostile error checks: FUN_EXPECTED (6), TYPE_EXPECTED (7), APP_TYPE_MISMATCH (10) */
  lk_inc(cP1); lk_inc(cP2);
  u64 badFun = lk_expr_mk_app(rt, cP1, cP2);
  if (lk_tc_check(tc, badFun, lk_list_nil()) != 0ULL || *(u32 *)(tc + 72ULL) != 6u) {
    return 15ULL;
  }
  lk_tc_clear_err(tc);
  (void)lk_dec(rt, badFun);

  lk_inc(cP1); lk_inc(b0);
  u64 badTy = lk_expr_mk_lam(rt, lk_name_anon(), cP1, b0, LK_BI_DEFAULT);
  if (lk_tc_check(tc, badTy, lk_list_nil()) != 0ULL || *(u32 *)(tc + 72ULL) != 7u) {
    return 16ULL;
  }
  lk_tc_clear_err(tc);
  (void)lk_dec(rt, badTy);

  u64 lit0 = lk_expr_mk_lit(rt, lk_lit_mk_nat(rt, lk_box(0ULL)));
  lk_inc(cId0); lk_inc(cA); lk_inc(lit0);
  u64 badApp = lk_expr_mk_app(rt, lk_expr_mk_app(rt, cId0, cA), lit0);
  if (lk_tc_check(tc, badApp, lk_list_nil()) != 0ULL || *(u32 *)(tc + 72ULL) != 10u) {
    return 17ULL;
  }
  lk_tc_clear_err(tc);
  (void)lk_dec(rt, badApp);

  /* 5. Undefined universe param rejected when `lparams = []`, accepted when `lparams = [u]` */
  if (lk_tc_check(tc, su, lk_list_nil()) != 0ULL || *(u32 *)(tc + 72ULL) != 13u) { return 18ULL; }
  lk_tc_clear_err(tc);
  u64 tySu = lk_tc_check(tc, su, lpsU);
  if (tySu == 0ULL) { return 19ULL; }
  (void)lk_dec(rt, tySu);

  /* 6. TCB-P0-2: forged `Level.param` & `Level.mvar` with `Level.Data = 0` rejected! */
  lk_inc(nmU);
  u64 lpF = lk_level_mk_param(rt, nmU);
  lk_ctor_set_uint64(lpF, 8u, 0ULL);
  u64 suF = lk_expr_mk_sort(rt, lpF);
  if (lk_tc_check(tc, suF, lk_list_nil()) != 0ULL || *(u32 *)(tc + 72ULL) != 13u) { return 20ULL; }
  lk_tc_clear_err(tc);
  (void)lk_dec(rt, suF);
  lk_inc(nmU);
  u64 lmvF = lk_level_mk_mvar(rt, nmU);
  lk_ctor_set_uint64(lmvF, 8u, 0ULL);
  u64 smvF = lk_expr_mk_sort(rt, lmvF);
  if (lk_tc_check(tc, smvF, lpsU) != 0ULL || *(u32 *)(tc + 72ULL) != 4u) { return 21ULL; }
  lk_tc_clear_err(tc);
  (void)lk_dec(rt, smvF);

  /* 7. P1-06: `lk_tc_has_eta` returns `LK_TC_ERR (2u)` + `UNKNOWN_CONSTANT (1u)` on missing */
  if (lk_tc_has_eta(tc, nmU) != 2u || *(u32 *)(tc + 72ULL) != 1u) { return 22ULL; }
  lk_tc_clear_err(tc);

  /* 8. P1-03: `tc_infer_proj` rejects mismatched `lparams` arity (`LK_ERR_INVALID_PROJ = 11u`) */
  u64 nmBox = tc_drv_name1(rt, 66u, 111u, 120u);
  u64 nmMk = tc_drv_name1(rt, 109u, 107u, 0u);
  u64 nmBx = tc_drv_name1(rt, 98u, 120u, 0u);
  lk_inc(nmBox); lk_inc(lpsU); lk_inc(s1);
  lk_inc(nmBox); lk_inc(nmMk);
  u64 ivBox0 = lk_induct_val_mk(rt, lk_cval_mk(rt, nmBox, lpsU, s1), lk_box(0ULL), lk_box(0ULL),
    lk_list_cons(rt, nmBox, lk_list_nil()), lk_list_cons(rt, nmMk, lk_list_nil()));
  u64 ciBox = lk_cinfo_mk_induct(rt, lk_induct_val_finish(rt, ivBox0, lk_box(0ULL), 16u));
  lk_inc(nmBox); lk_inc(nmMk); lk_inc(lpsU); lk_inc(s0);
  u64 boxTy = lk_expr_mk_const(rt, nmBox, lk_list_nil());
  lk_inc(nmBox); lk_inc(boxTy);
  u64 mkTy = lk_expr_mk_forall(rt, lk_name_anon(), s0, boxTy, LK_BI_DEFAULT);
  u64 ciMk = lk_cinfo_mk_ctor(rt, lk_ctor_val_mk(rt, lk_cval_mk(rt, nmMk, lpsU, mkTy),
    nmBox, lk_box(0ULL), lk_box(0ULL), lk_box(1ULL)));
  lk_inc(nmBx); lk_inc(boxTy);
  u64 ciBx = lk_cinfo_mk_ax(rt, lk_ax_val_mk(rt, lk_cval_mk(rt, nmBx, lk_list_nil(), boxTy), 0u));
  if (lk_env_add_const(rt, pool, env, ciBox) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciMk) != LK_ENV_OK ||
      lk_env_add_const(rt, pool, env, ciBx) != LK_ENV_OK) { return 23ULL; }
  (void)lk_dec(rt, ciBx); (void)lk_dec(rt, ciMk); (void)lk_dec(rt, ciBox);
  lk_inc(nmBox); lk_inc(nmBx);
  u64 badProj = lk_expr_mk_proj(rt, nmBox, lk_box(0ULL),
    lk_expr_mk_const(rt, nmBx, lk_list_nil()));
  if (lk_tc_infer(tc, badProj) != 0ULL || *(u32 *)(tc + 72ULL) != 11u) { return 24ULL; }
  lk_tc_clear_err(tc);
  (void)lk_dec(rt, badProj); (void)lk_dec(rt, boxTy);
  (void)lk_dec(rt, nmBx); (void)lk_dec(rt, nmMk); (void)lk_dec(rt, nmBox);

  /* 9. Panelist 1 P1-6: `lk_tc_sync_env` clears caches on `LkEnv*` swap even at equal `version`! */
  u64 w2 = lk_tc_whnf(tc, appId);
  if (w2 == 0ULL) { return 25ULL; }
  (void)lk_dec(rt, w2);
  if (*(u64 *)(st + 128ULL) == 0ULL) { return 26ULL; }
  LkEnv *env2 = (LkEnv *)(arena + 2688ULL);
  lk_env_init(env2, 0u);
  env2->version = env->version;
  *(u64 *)(st + 16ULL) = (u64)env2;
  lk_tc_sync_env(tc);
  if (*(u64 *)(st + 128ULL) != 0ULL) { return 27ULL; }
  *(u64 *)(st + 16ULL) = (u64)env;
  lk_tc_sync_env(tc);
  lk_env_destroy(rt, env2);

  lk_tc_destroy(tc);
  lk_tc_state_destroy(st);
  lk_env_destroy(rt, env);
  (void)lk_dec(rt, lit0); (void)lk_dec(rt, appId); (void)lk_dec(rt, cP2);
  (void)lk_dec(rt, cP1); (void)lk_dec(rt, cId0); (void)lk_dec(rt, lpsU);
  (void)lk_dec(rt, b1); (void)lk_dec(rt, b0); (void)lk_dec(rt, su);
  (void)lk_dec(rt, cA); (void)lk_dec(rt, nmId); (void)lk_dec(rt, nmU);
  (void)lk_dec(rt, nmP2); (void)lk_dec(rt, nmP1); (void)lk_dec(rt, nmA);
  (void)lk_dec(rt, nmNat); (void)lk_dec(rt, s1); (void)lk_dec(rt, s0);
  if (rt->live_objs != 0ULL) { return 99ULL; }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk3aTcSelfTestMod : LeanQbe.T.Module :=
  { fns := lkTcEnginePureClosedMod.fns ++ lk3aTcDrv_fns
    externs := []
    exits := [] }

#guard lk3aTcSelfTestMod.fns.all Fn.noStackAlloc
#guard (PrintC.ppTModule lk3aTcSelfTestMod).isOk
#guard (PrintC.ppTHeader lk3aTcSelfTestMod).isOk

/-! ## 3. ASan/UBSan C99 Driver & Live `libleanshared.so` Differential Oracle -/

private def lk3aTcAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk3a_tc_self.h\"\n\n" ++
  "static uint64_t arena_words[65536];\n\n" ++
  "int main(void) {\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t r = lk3a_tc_c0_self_test((uint64_t)(uintptr_t)arena_words,\n" ++
  "                                    (uint64_t)sizeof(arena_words));\n" ++
  "  if (r != 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL lk3a_tc_c0_self_test -> %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  printf(\"LK3A_TC_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

private def lk3aTcLiveOracleC1 : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n" ++
  "#include \"lk3a_tc_live.h\"\n\n" ++
  "extern void lean_initialize(void);\n" ++
  "extern void lean_init_task_manager(void);\n" ++
  "extern lean_object *l_Lean_Options_empty;\n" ++
  "extern lean_object *lean_level_mk_succ(lean_object *u);\n" ++
  "extern lean_object *l_Lean_initSearchPath(lean_object *sysroot, lean_object *sp);\n" ++
  "extern lean_object *l_Lean_importModules(lean_object *imports, lean_object *opts,\n" ++
  "  uint32_t trust, lean_object *plugins, uint8_t leakEnv, uint8_t loadExts,\n" ++
  "  uint8_t level, lean_object *arts);\n" ++
  "extern lean_object *l_Lean_LocalContext_mkEmpty___redArg(void);\n" ++
  "extern lean_object *lean_kernel_check(lean_object *env, lean_object *lctx, lean_object *e);\n" ++
  "extern lean_object *lean_kernel_whnf(lean_object *env, lean_object *lctx, lean_object *e);\n" ++
  "extern lean_object *lean_kernel_is_def_eq(lean_object *env, lean_object *lctx,\n" ++
  "  lean_object *a, lean_object *b);\n" ++
  "extern lean_object *lean_name_mk_string(lean_object *pre, lean_object *s);\n" ++
  "extern lean_object *lean_name_mk_numeral(lean_object *pre, lean_object *n);\n" ++
  "extern lean_object *lean_expr_mk_sort(lean_object *u);\n" ++
  "extern lean_object *lean_expr_mk_const(lean_object *n, lean_object *us);\n" ++
  "extern lean_object *lean_expr_mk_app(lean_object *f, lean_object *a);\n" ++
  "extern lean_object *lean_expr_mk_lambda(lean_object *n, lean_object *t,\n" ++
  "  lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_forall(lean_object *n, lean_object *t,\n" ++
  "  lean_object *b, uint8_t bi);\n" ++
  "extern lean_object *lean_expr_mk_let(lean_object *n, lean_object *t,\n" ++
  "  lean_object *v, lean_object *b, uint8_t nd);\n" ++
  "extern lean_object *lean_expr_mk_bvar(lean_object *idx);\n" ++
  "extern lean_object *lean_expr_mk_fvar(lean_object *id);\n" ++
  "extern lean_object *lean_expr_mk_mvar(lean_object *id);\n" ++
  "extern lean_object *lean_expr_mk_lit(lean_object *lit);\n" ++
  "extern lean_object *lean_expr_mk_proj(lean_object *sn, lean_object *idx, lean_object *e);\n" ++
  "extern uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);\n\n" ++
  "static inline uint64_t p2u(void *p) { return (uint64_t)(uintptr_t)p; }\n" ++
  "static inline lean_object *u2p(uint64_t u) { return (lean_object *)(uintptr_t)u; }\n" ++
  "static inline uint64_t rt_live(uint64_t rt) {\n" ++
  "  return *(uint64_t *)(uintptr_t)(rt + 1576ULL);\n" ++
  "}\n" ++
  "static inline uint32_t tc_err(uint64_t tc) {\n" ++
  "  return *(uint32_t *)(uintptr_t)(tc + 72ULL);\n" ++
  "}\n\n" ++
  "static void force_itree(lean_object *tree) {\n" ++
  "  if (!tree || lean_is_scalar(tree)) return;\n" ++
  "  unsigned tag = lean_obj_tag(tree);\n" ++
  "  if (tag == 1 || tag == 2) {\n" ++
  "    lean_object *cs = lean_ctor_get(tree, 2);\n" ++
  "    if (tag == 2) cs = lean_thunk_get(cs);\n" ++
  "    if (cs && !lean_is_scalar(cs) && lean_obj_tag(cs) == LeanArray) {\n" ++
  "      size_t n = lean_array_size(cs);\n" ++
  "      for (size_t i = 0; i < n; i++) force_itree(lean_array_get_core(cs, i));\n" ++
  "    }\n" ++
  "  }\n" ++
  "}\n\n" ++
  "static lean_object *mk_name_dotted(const char *s) {\n" ++
  "  lean_object *cur = lean_box(0);\n" ++
  "  const char *p = s;\n" ++
  "  while (*p) {\n" ++
  "    const char *q = p;\n" ++
  "    while (*q && *q != '.') q++;\n" ++
  "    size_t len = (size_t)(q - p);\n" ++
  "    char buf[256];\n" ++
  "    if (len >= sizeof(buf)) len = sizeof(buf) - 1;\n" ++
  "    memcpy(buf, p, len); buf[len] = 0;\n" ++
  "    int all_dig = (len > 0);\n" ++
  "    for (size_t i = 0; i < len; i++) if (buf[i] < '0' || buf[i] > '9') all_dig = 0;\n" ++
  "    if (all_dig) cur = lean_name_mk_numeral(cur, lean_cstr_to_nat(buf));\n" ++
  "    else cur = lean_name_mk_string(cur, lean_mk_string(buf));\n" ++
  "    p = (*q == '.') ? (q + 1) : q;\n" ++
  "  }\n" ++
  "  lean_mark_persistent(cur);\n" ++
  "  return cur;\n" ++
  "}\n\n" ++
  "static lean_object *mk_import(const char *mod) {\n" ++
  "  lean_object *o = lean_alloc_ctor(0, 1, 3);\n" ++
  "  lean_ctor_set(o, 0, mk_name_dotted(mod));\n" ++
  "  lean_ctor_set_uint8(o, 8, 1);\n" ++
  "  lean_ctor_set_uint8(o, 9, 1);\n" ++
  "  lean_ctor_set_uint8(o, 10, 0);\n" ++
  "  return o;\n" ++
  "}\n\n" ++
  "static lean_object *mk_c0(const char *s) {\n" ++
  "  lean_object *e = lean_expr_mk_const(mk_name_dotted(s), lean_box(0));\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_c1(const char *s, lean_object *l0) {\n" ++
  "  lean_object *ls = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(ls, 0, l0); lean_ctor_set(ls, 1, lean_box(0));\n" ++
  "  lean_object *e = lean_expr_mk_const(mk_name_dotted(s), ls);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_c2(const char *s, lean_object *l0, lean_object *l1) {\n" ++
  "  lean_object *t1 = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(t1, 0, l1); lean_ctor_set(t1, 1, lean_box(0));\n" ++
  "  lean_object *ls = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(ls, 0, l0); lean_ctor_set(ls, 1, t1);\n" ++
  "  lean_object *e = lean_expr_mk_const(mk_name_dotted(s), ls);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_c3(const char *s, lean_object *l0, lean_object *l1,\n" ++
  "                          lean_object *l2) {\n" ++
  "  lean_object *t2 = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(t2, 0, l2); lean_ctor_set(t2, 1, lean_box(0));\n" ++
  "  lean_object *t1 = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(t1, 0, l1); lean_ctor_set(t1, 1, t2);\n" ++
  "  lean_object *ls = lean_alloc_ctor(1, 2, 0);\n" ++
  "  lean_ctor_set(ls, 0, l0); lean_ctor_set(ls, 1, t1);\n" ++
  "  lean_object *e = lean_expr_mk_const(mk_name_dotted(s), ls);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_nlit(uint64_t n) {\n" ++
  "  lean_object *lit = lean_alloc_ctor(0, 1, 0);\n" ++
  "  lean_ctor_set(lit, 0, lean_uint64_to_nat(n));\n" ++
  "  lean_object *e = lean_expr_mk_lit(lit);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_slit(const char *s) {\n" ++
  "  lean_object *lit = lean_alloc_ctor(1, 1, 0);\n" ++
  "  lean_ctor_set(lit, 0, lean_mk_string(s));\n" ++
  "  lean_object *e = lean_expr_mk_lit(lit);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_app2(lean_object *f, lean_object *a, lean_object *b) {\n" ++
  "  lean_object *e = lean_expr_mk_app(lean_expr_mk_app(f, a), b);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n" ++
  "static lean_object *mk_app1(lean_object *f, lean_object *a) {\n" ++
  "  lean_object *e = lean_expr_mk_app(f, a);\n" ++
  "  lean_mark_persistent(e); return e;\n" ++
  "}\n\n" ++
  "/* Mode-V test callback: intercepts `Nat.add 100 23` and returns `123`! */\n" ++
  "static uint64_t g_accel_calls = 0ULL;\n" ++
  "static uint64_t g_accel_nonground = 0ULL;\n" ++
  "static uint64_t g_accel_target = 0ULL;\n" ++
  "static uint64_t g_accel_result = 0ULL;\n" ++
  "static uint64_t test_accel_cb(uint64_t rt, uint64_t ctx, uint64_t e, uint64_t cb_ctx) {\n" ++
  "  (void)rt; (void)ctx; (void)cb_ctx;\n" ++
  "  g_accel_calls++;\n" ++
  "  if (lk_expr_is_ground(e) == 0u) { g_accel_nonground++; return 0ULL; }\n" ++
  "  if (e == g_accel_target) { lk_inc(g_accel_result); return g_accel_result; }\n" ++
  "  return 0ULL;\n" ++
  "}\n\n" ++
  "static int diff_check(uint64_t rt, uint64_t tc, lean_object *lenv, lean_object *lctx,\n" ++
  "                      lean_object *e, uint64_t lps, int expect_ok, const char *tag) {\n" ++
  "  lean_inc(lenv); lean_inc(lctx); lean_inc(e);\n" ++
  "  lean_object *up = lean_kernel_check(lenv, lctx, e);\n" ++
  "  int up_ok = (lean_obj_tag(up) == 1);\n" ++
  "  uint64_t ours = lk_tc_check(tc, p2u(e), lps);\n" ++
  "  int our_ok = (ours != 0ULL && tc_err(tc) == 0u);\n" ++
  "  if (up_ok != expect_ok || our_ok != expect_ok) {\n" ++
  "    fprintf(stderr, \"MISMATCH check[%s]: expect=%d up_ok=%d our_ok=%d err=%u\\n\",\n" ++
  "            tag, expect_ok, up_ok, our_ok, tc_err(tc));\n" ++
  "    return 0;\n" ++
  "  }\n" ++
  "  if (our_ok && up_ok) {\n" ++
  "    lean_object *up_ty = lean_ctor_get(up, 0);\n" ++
  "    if (lean_expr_eqv(u2p(ours), up_ty) != 1) {\n" ++
  "      uint64_t imp = lk_up_import_obj(rt, p2u(up_ty));\n" ++
  "      if (imp == 0ULL) { lk_dec(rt, ours); lean_dec(up); return 0; }\n" ++
  "      uint64_t deq = lk_tc_is_def_eq(tc, ours, imp);\n" ++
  "      lk_dec(rt, imp);\n" ++
  "      if (deq != 1u) {\n" ++
  "        fprintf(stderr, \"MISMATCH check_ty[%s]: not eqv or defeq\\n\", tag);\n" ++
  "        lk_dec(rt, ours); lean_dec(up); return 0;\n" ++
  "      }\n" ++
  "    }\n" ++
  "  }\n" ++
  "  if (ours != 0ULL) lk_dec(rt, ours);\n" ++
  "  lk_tc_clear_err(tc);\n" ++
  "  lean_dec(up);\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "static int diff_whnf(uint64_t rt, uint64_t tc, lean_object *lenv, lean_object *lctx,\n" ++
  "                     lean_object *e, const char *tag) {\n" ++
  "  lean_inc(lenv); lean_inc(lctx); lean_inc(e);\n" ++
  "  lean_object *up = lean_kernel_whnf(lenv, lctx, e);\n" ++
  "  if (lean_obj_tag(up) != 1) { fprintf(stderr, \"up whnf fail %s\\n\", tag); return 0; }\n" ++
  "  uint64_t ours = lk_tc_whnf(tc, p2u(e));\n" ++
  "  if (ours == 0ULL || tc_err(tc) != 0u) {\n" ++
  "    fprintf(stderr, \"our whnf fail %s err=%u\\n\", tag, tc_err(tc)); return 0;\n" ++
  "  }\n" ++
  "  if (lean_expr_eqv(u2p(ours), lean_ctor_get(up, 0)) != 1) {\n" ++
  "    fprintf(stderr, \"MISMATCH whnf[%s]\\n\", tag);\n" ++
  "    lk_dec(rt, ours); lean_dec(up); return 0;\n" ++
  "  }\n" ++
  "  lk_dec(rt, ours); lean_dec(up);\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "static int diff_defeq(uint64_t tc, lean_object *lenv, lean_object *lctx,\n" ++
  "                      lean_object *a, lean_object *b, int expect, const char *tag) {\n" ++
  "  lean_inc(lenv); lean_inc(lctx); lean_inc(a); lean_inc(b);\n" ++
  "  lean_object *up = lean_kernel_is_def_eq(lenv, lctx, a, b);\n" ++
  "  if (lean_obj_tag(up) != 1) { fprintf(stderr, \"up defeq err %s\\n\", tag); return 0; }\n" ++
  "  int up_b = (lean_unbox(lean_ctor_get(up, 0)) != 0);\n" ++
  "  uint32_t ours = lk_tc_is_def_eq(tc, p2u(a), p2u(b));\n" ++
  "  lean_dec(up);\n" ++
  "  if (ours == 2u || (int)ours != up_b || up_b != expect) {\n" ++
  "    fprintf(stderr, \"MISMATCH defeq[%s]: exp=%d up=%d ours=%u err=%u\\n\",\n" ++
  "            tag, expect, up_b, ours, tc_err(tc));\n" ++
  "    return 0;\n" ++
  "  }\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 3) { fprintf(stderr, \"usage: oracle <sysroot> <decls.txt>\\n\"); return 1; }\n" ++
  "  lean_initialize();\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  lean_init_task_manager();\n" ++
  "  lean_object *sp = l_Lean_initSearchPath(lean_mk_string(argv[1]), lean_box(0));\n" ++
  "  if (lean_obj_tag(sp) != 0) { fprintf(stderr, \"initSearchPath failed\\n\"); return 2; }\n" ++
  "  lean_dec(sp);\n" ++
  "  lean_object *imps = lean_alloc_array(4, 4);\n" ++
  "  lean_array_set_core(imps, 0, mk_import(\"Init.Prelude\"));\n" ++
  "  lean_array_set_core(imps, 1, mk_import(\"Init.Data.Nat.Basic\"));\n" ++
  "  lean_array_set_core(imps, 2, mk_import(\"Std.Data.HashMap.Basic\"));\n" ++
  "  lean_array_set_core(imps, 3, mk_import(\"Lean.Data.Name\"));\n" ++
  "  lean_inc(l_Lean_Options_empty);\n" ++
  "  lean_object *eio = l_Lean_importModules(imps, l_Lean_Options_empty, 0u,\n" ++
  "    lean_mk_empty_array(), 1u, 0u, 2u, lean_box(1));\n" ++
  "  if (lean_obj_tag(eio) != 0) { fprintf(stderr, \"importModules failed\\n\"); return 3; }\n" ++
  "  lean_object *lenv = lean_ctor_get(eio, 0);\n" ++
  "  lean_mark_persistent(lenv);\n" ++
  "  lean_object *kenv = lean_task_get(lean_ctor_get(lenv, 2));\n" ++
  "  lean_mark_persistent(kenv);\n" ++
  "  force_itree(lean_ctor_get(lean_ctor_get(lean_ctor_get(kenv, 0), 0), 1));\n" ++
  "  lean_object *lctx = l_Lean_LocalContext_mkEmpty___redArg();\n" ++
  "  lean_mark_persistent(lctx);\n\n" ++
  "  size_t arena_sz = 64ULL * 1024ULL * 1024ULL;\n" ++
  "  void *arena = calloc(1, arena_sz);\n" ++
  "  if (!arena) return 4;\n" ++
  "  uint64_t rt_buf[256], env_buf[16], st_buf[64], tc_buf[32];\n" ++
  "  memset(rt_buf, 0, sizeof(rt_buf)); memset(env_buf, 0, sizeof(env_buf));\n" ++
  "  uint64_t rt = p2u(rt_buf), env = p2u(env_buf), st = p2u(st_buf), tc = p2u(tc_buf);\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, p2u(arena), (uint64_t)arena_sz) == 0ULL) return 5;\n" ++
  "  lk_env_init(env, 0u);\n" ++
  "  lk_env_attach_upstream(env, p2u(kenv), 1ULL);\n\n" ++
  "  /* A. Differential check of real Init/Std/Lean declarations from decls.txt */\n" ++
  "  FILE *fp = fopen(argv[2], \"r\");\n" ++
  "  if (!fp) { fprintf(stderr, \"cannot open decls.txt\\n\"); return 6; }\n" ++
  "  int checked_decls = 0, checked_vals = 0, batch = 0;\n" ++
  "  if (lk_tc_state_init(st, rt, 0ULL, env) == 0u) return 7;\n" ++
  "  lk_tc_init(tc, st, 1u, 4096ULL, 100000000ULL, 0ULL);\n" ++
  "  char line[512];\n" ++
  "  while (fgets(line, sizeof(line), fp)) {\n" ++
  "    size_t l = strlen(line);\n" ++
  "    while (l > 0 && (line[l-1] == '\\n' || line[l-1] == '\\r')) line[--l] = 0;\n" ++
  "    if (l == 0) continue;\n" ++
  "    lean_object *nm = mk_name_dotted(line);\n" ++
  "    uint64_t ci = lk_env_find(0ULL, env, p2u(nm));\n" ++
  "    if (ci == 0ULL) { fprintf(stderr, \"missing const %s\\n\", line); return 8; }\n" ++
  "    uint32_t kind = lk_cinfo_kind(ci);\n" ++
  "    uint64_t lps = lk_cinfo_lparams(ci);\n" ++
  "    uint64_t ty = lk_cinfo_type(ci);\n" ++
  "    uint32_t safety = 1u;\n" ++
  "    if (kind == 1u) safety = lk_defn_val_safety(lk_cinfo_val(ci));\n" ++
  "    else if (lk_cinfo_is_unsafe(ci)) safety = 0u;\n" ++
  "    /* Check declaration type with exact safety & lparams! */\n" ++
  "    *(uint32_t *)(uintptr_t)(tc + 32ULL) = safety;\n" ++
  "    uint64_t ty_sort = lk_tc_check(tc, ty, lps);\n" ++
  "    if (ty_sort == 0ULL || tc_err(tc) != 0u) {\n" ++
  "      fprintf(stderr, \"FAIL type check %s err=%u\\n\", line, tc_err(tc)); return 9;\n" ++
  "    }\n" ++
  "    if (safety == 1u) {\n" ++
  "      lean_inc(lenv); lean_inc(lctx); lean_inc(u2p(ty));\n" ++
  "      lean_object *up_ts = lean_kernel_check(lenv, lctx, u2p(ty));\n" ++
  "      if (lean_obj_tag(up_ts) != 1) {\n" ++
  "        fprintf(stderr, \"up fail ty %s\\n\", line); return 10;\n" ++
  "      }\n" ++
  "      lean_object *up_ts0 = lean_ctor_get(up_ts, 0);\n" ++
  "      if (lean_expr_eqv(u2p(ty_sort), up_ts0) != 1) {\n" ++
  "        uint64_t imp = lk_up_import_obj(rt, p2u(up_ts0));\n" ++
  "        uint32_t eq = (imp != 0ULL) ? lk_tc_is_def_eq(tc, ty_sort, imp) : 0u;\n" ++
  "        if (imp != 0ULL) lk_dec(rt, imp);\n" ++
  "        if (eq != 1u) { fprintf(stderr, \"MISMATCH type_sort %s\\n\", line); return 10; }\n" ++
  "      }\n" ++
  "      lean_dec(up_ts);\n" ++
  "    }\n" ++
  "    lk_dec(rt, ty_sort);\n"

private def lk3aTcLiveOracleC2 : String :=
  "    /* Check value for defnInfo (1) and thmInfo (2) (4.38.0 needs allow_opaque=1u) */\n" ++
  "    if (kind == 1u || kind == 2u) {\n" ++
  "      uint64_t val = lk_cinfo_value_or_null(ci, 1u);\n" ++
  "      if (val == 0ULL) { fprintf(stderr, \"null val %s\\n\", line); return 11; }\n" ++
  "      uint64_t vty = lk_tc_check(tc, val, lps);\n" ++
  "      if (vty == 0ULL || tc_err(tc) != 0u) {\n" ++
  "        fprintf(stderr, \"FAIL val check %s err=%u\\n\", line, tc_err(tc)); return 11;\n" ++
  "      }\n" ++
  "      if (lk_tc_is_def_eq(tc, vty, ty) != 1u) {\n" ++
  "        fprintf(stderr, \"FAIL val defeq %s err=%u\\n\", line, tc_err(tc)); return 12;\n" ++
  "      }\n" ++
  "      if (safety == 1u) {\n" ++
  "        lean_inc(lenv); lean_inc(lctx); lean_inc(u2p(val));\n" ++
  "        lean_object *up_v = lean_kernel_check(lenv, lctx, u2p(val));\n" ++
  "        if (lean_obj_tag(up_v) != 1) {\n" ++
  "          fprintf(stderr, \"up fail val %s\\n\", line); return 13;\n" ++
  "        }\n" ++
  "        lean_object *up_v0 = lean_ctor_get(up_v, 0);\n" ++
  "        if (lean_expr_eqv(u2p(vty), up_v0) != 1) {\n" ++
  "          uint64_t imp = lk_up_import_obj(rt, p2u(up_v0));\n" ++
  "          uint32_t eq = (imp != 0ULL) ? lk_tc_is_def_eq(tc, vty, imp) : 0u;\n" ++
  "          if (imp != 0ULL) lk_dec(rt, imp);\n" ++
  "          if (eq != 1u) { fprintf(stderr, \"MISMATCH val_ty %s\\n\", line); return 13; }\n" ++
  "        }\n" ++
  "        lean_dec(up_v);\n" ++
  "      }\n" ++
  "      lk_dec(rt, vty);\n" ++
  "      /* Also verify `lk_tc_infer` matches */\n" ++
  "      uint64_t ity = lk_tc_infer(tc, val);\n" ++
  "      if (ity == 0ULL || lk_tc_is_def_eq(tc, ity, ty) != 1u) {\n" ++
  "        fprintf(stderr, \"FAIL infer %s\\n\", line); return 14;\n" ++
  "      }\n" ++
  "      lk_dec(rt, ity);\n" ++
  "      checked_vals++;\n" ++
  "    }\n" ++
  "    checked_decls++; batch++;\n" ++
  "    if (batch >= 40) {\n" ++
  "      lk_tc_destroy(tc); lk_tc_state_destroy(st);\n" ++
  "      if (rt_live(rt) != 0ULL) {\n" ++
  "        fprintf(stderr, \"LEAK after batch (%s): live=%llu\\n\",\n" ++
  "                line, (unsigned long long)rt_live(rt)); return 15;\n" ++
  "      }\n" ++
  "      if (lk_tc_state_init(st, rt, 0ULL, env) == 0u) return 16;\n" ++
  "      lk_tc_init(tc, st, 1u, 4096ULL, 100000000ULL, 0ULL);\n" ++
  "      batch = 0;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  fclose(fp);\n" ++
  "  lk_tc_destroy(tc); lk_tc_state_destroy(st);\n" ++
  "  if (rt_live(rt) != 0ULL) { fprintf(stderr, \"LEAK after decls: %llu\\n\",\n" ++
  "    (unsigned long long)rt_live(rt)); return 17; }\n\n" ++
  "  /* B. Targeted differential tests against live `lean_kernel_*` */\n" ++
  "  if (lk_tc_state_init(st, rt, 0ULL, env) == 0u) return 18;\n" ++
  "  lk_tc_init(tc, st, 1u, 4096ULL, 100000000ULL, 0ULL);\n" ++
  "  lean_object *l0 = lean_box(0);\n" ++
  "  lean_object *l1 = lean_level_mk_succ(l0);\n" ++
  "  lean_mark_persistent(l1);\n" ++
  "  lean_object *cNat = mk_c0(\"Nat\"), *cBool = mk_c0(\"Bool\");\n" ++
  "  lean_object *cTrue = mk_c0(\"Bool.true\"), *cFalse = mk_c0(\"Bool.false\");\n" ++
  "  lean_object *cPropTrue = mk_c0(\"True\"), *cPropIntro = mk_c0(\"True.intro\");\n" ++
  "  lean_object *cNatSucc = mk_c0(\"Nat.succ\"), *cNatAdd = mk_c0(\"Nat.add\");\n" ++
  "  lean_object *cNatMul = mk_c0(\"Nat.mul\"), *cNatPow = mk_c0(\"Nat.pow\");\n" ++
  "  lean_object *cNatShl = mk_c0(\"Nat.shiftLeft\"), *cNatBeq = mk_c0(\"Nat.beq\");\n" ++
  "  lean_object *n0 = mk_nlit(0), *n1 = mk_nlit(1), *n2 = mk_nlit(2);\n" ++
  "  lean_object *n3 = mk_nlit(3), *n5 = mk_nlit(5), *n7 = mk_nlit(7), *n8 = mk_nlit(8);\n" ++
  "  /* B1: Nat arithmetic, offset, & reflection */\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(cNatAdd, n2, n3), \"nat_add\")) return 20;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(cNatPow, n2, n3), \"nat_pow\")) return 21;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(cNatShl, n1, n3), \"nat_shl\")) return 22;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, mk_app1(cNatSucc, n2), n3, 1,\n" ++
  "                  \"offset_succ\")) return 23;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, mk_app2(cNatBeq, mk_app2(cNatMul, n2, n3), mk_nlit(6)),\n" ++
  "                  cTrue, 1, \"bool_refl\")) return 24;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, mk_app2(cNatBeq, n2, n3), cFalse, 1,\n" ++
  "                  \"nat_beq_f\")) return 24;\n" ++
  "  /* B2: Prod projection & struct-eta (full & partial ctor) */\n" ++
  "  lean_object *cProdMk = mk_c2(\"Prod.mk\", l0, l0);\n" ++
  "  lean_object *cProd = mk_c2(\"Prod\", l0, l0);\n" ++
  "  lean_object *pNN = mk_app2(cProd, cNat, cNat);\n" ++
  "  lean_object *pair57 = mk_app2(mk_app2(cProdMk, cNat, cNat), n5, n7);\n" ++
  "  lean_object *proj0 = lean_expr_mk_proj(mk_name_dotted(\"Prod\"), lean_box(0), pair57);\n" ++
  "  lean_object *proj1 = lean_expr_mk_proj(mk_name_dotted(\"Prod\"), lean_box(1), pair57);\n" ++
  "  lean_mark_persistent(proj0); lean_mark_persistent(proj1);\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, proj0, \"prod_proj0\")) return 25;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, proj1, \"prod_proj1\")) return 26;\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, proj0, 0ULL, 1, \"check_prod_proj0\")) return 27;\n" ++
  "  lean_object *b0 = lean_expr_mk_bvar(lean_box(0)); lean_mark_persistent(b0);\n" ++
  "  lean_object *etaP1 = lean_expr_mk_lambda(mk_name_dotted(\"p\"), pNN, b0, 0);\n" ++
  "  lean_object *p0b = lean_expr_mk_proj(mk_name_dotted(\"Prod\"), lean_box(0), b0);\n" ++
  "  lean_object *p1b = lean_expr_mk_proj(mk_name_dotted(\"Prod\"), lean_box(1), b0);\n" ++
  "  lean_object *etaP2 = lean_expr_mk_lambda(mk_name_dotted(\"p\"), pNN,\n" ++
  "    mk_app2(mk_app2(cProdMk, cNat, cNat), p0b, p1b), 0);\n" ++
  "  lean_mark_persistent(etaP1); lean_mark_persistent(etaP2);\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, etaP1, etaP2, 1, \"prod_struct_eta\")) return 28;\n" ++
  "  /* Partial ctor struct-eta: `Prod.mk 5 =?= fun b => Prod.mk 5 b` */\n" ++
  "  lean_object *partCtor = mk_app1(mk_app2(cProdMk, cNat, cNat), n5);\n" ++
  "  lean_object *partLam = lean_expr_mk_lambda(mk_name_dotted(\"y\"), cNat,\n" ++
  "    mk_app1(partCtor, b0), 0); lean_mark_persistent(partLam);\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, partCtor, partLam, 1, \"partial_ctor_eta\")) return 29;\n" ++
  "  /* B3: PUnit unit-like & arrow unit-like */\n" ++
  "  lean_object *cPUnit = mk_c1(\"PUnit\", l0);\n" ++
  "  lean_object *cPUnitU = mk_c1(\"PUnit.unit\", l0);\n" ++
  "  lean_object *ul1 = lean_expr_mk_lambda(mk_name_dotted(\"u\"), cPUnit, b0, 0);\n" ++
  "  lean_object *ul2 = lean_expr_mk_lambda(mk_name_dotted(\"u\"), cPUnit, cPUnitU, 0);\n" ++
  "  lean_mark_persistent(ul1); lean_mark_persistent(ul2);\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, ul1, ul2, 1, \"punit_unit_like\")) return 30;\n" ++
  "  /* B4: String literal <-> String.ofList & Quot.lift */\n" ++
  "  lean_object *sHi = mk_slit(\"hi\");\n" ++
  "  uint64_t cHi = lk_str_lit_to_ctor(rt, p2u(sHi));\n" ++
  "  if (cHi == 0ULL) return 31;\n" ++
  "  if (lk_tc_is_def_eq(tc, p2u(sHi), cHi) != 1u) return 32;\n" ++
  "  lk_dec(rt, cHi);\n" ++
  "  /* Quot.lift on `Quot.mk r 5` */\n" ++
  "  lean_object *relR = lean_expr_mk_lambda(mk_name_dotted(\"x\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"y\"), cNat, cPropTrue, 0), 0);\n" ++
  "  lean_object *idNat = lean_expr_mk_lambda(mk_name_dotted(\"x\"), cNat, b0, 0);\n" ++
  "  lean_object *rflProof = lean_expr_mk_lambda(mk_name_dotted(\"a\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"b\"), cNat,\n" ++
  "      lean_expr_mk_lambda(mk_name_dotted(\"h\"), cPropTrue,\n" ++
  "        mk_app2(mk_c1(\"Eq.refl\", l1), cNat, n5), 0), 0), 0);\n" ++
  "  lean_object *const5 = lean_expr_mk_lambda(mk_name_dotted(\"x\"), cNat, n5, 0);\n" ++
  "  lean_object *qMk = mk_app1(mk_app2(mk_c1(\"Quot.mk\", l1), cNat, relR), n7);\n" ++
  "  lean_object *qLift = mk_app1(mk_app2(mk_app1(mk_app2(mk_c2(\"Quot.lift\", l1, l1),\n" ++
  "    cNat, relR), cNat), const5, rflProof), qMk);\n" ++
  "  lean_mark_persistent(qLift); lean_mark_persistent(idNat);\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, qLift, \"quot_lift\")) return 33;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, qLift, n5, 1, \"quot_lift_defeq\")) return 34;\n" ++
  "  /* B5: Eq.rec K-reduction on bound variable proof `h : 5 = 5` */\n" ++
  "  lean_object *eq55 = mk_app1(mk_app2(mk_c1(\"Eq\", l1), cNat, n5), n5);\n" ++
  "  lean_object *motiveEq = lean_expr_mk_lambda(mk_name_dotted(\"x\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"h\"),\n" ++
  "      mk_app1(mk_app2(mk_c1(\"Eq\", l1), cNat, n5), b0), cNat, 0), 0);\n" ++
  "  lean_object *eqRecApp = mk_app1(mk_app2(mk_app1(mk_app2(mk_c2(\"Eq.rec\", l1, l1),\n" ++
  "    cNat, n5), motiveEq), n8, n5), b0);\n" ++
  "  lean_object *kLam1 = lean_expr_mk_lambda(mk_name_dotted(\"h\"), eq55, eqRecApp, 0);\n" ++
  "  lean_object *kLam2 = lean_expr_mk_lambda(mk_name_dotted(\"h\"), eq55, n8, 0);\n" ++
  "  lean_mark_persistent(kLam1); lean_mark_persistent(kLam2);\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, kLam1, kLam2, 1, \"eq_rec_K\")) return 35;\n" ++
  "  /* B6: Hostile cases — BOTH upstream & ours must REJECT! */\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, mk_app1(cNatSucc, cTrue), 0ULL, 0,\n" ++
  "                  \"bad_app\")) return 36;\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, mk_app1(n0, n1), 0ULL, 0,\n" ++
  "                  \"fun_expected\")) return 37;\n" ++
  "  lean_object *badLam = lean_expr_mk_lambda(mk_name_dotted(\"x\"), n0, b0, 0);\n" ++
  "  lean_mark_persistent(badLam);\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, badLam, 0ULL, 0, \"type_expected\")) return 38;\n" ++
  "  lean_object *badLet = lean_expr_mk_let(mk_name_dotted(\"x\"), cBool, n0, b0, 0);\n" ++
  "  lean_mark_persistent(badLet);\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, badLet, 0ULL, 0, \"let_mismatch\")) return 39;\n" ++
  "  /* Prop-elim violation: `Exists.intro 0 True.intro`, projecting `.0`! */\n" ++
  "  lean_object *exPred = lean_expr_mk_lambda(mk_name_dotted(\"n\"), cNat, cPropTrue, 0);\n" ++
  "  lean_object *exWit = mk_app2(mk_app2(mk_c1(\"Exists.intro\", l1), cNat, exPred),\n" ++
  "    n0, cPropIntro);\n" ++
  "  lean_object *badProj = lean_expr_mk_proj(mk_name_dotted(\"Exists\"), lean_box(0), exWit);\n" ++
  "  lean_mark_persistent(badProj);\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, badProj, 0ULL, 0, \"prop_proj_elim\")) return 40;\n" ++
  "  /* Verify our exact error code on Prop-proj violation = LK_ERR_INVALID_PROJ (11) */\n" ++
  "  if (lk_tc_check(tc, p2u(badProj), 0ULL) != 0ULL || tc_err(tc) != 11u) return 41;\n" ++
  "  lk_tc_clear_err(tc);\n" ++
  "  /* Nat.pow overflow -> LK_ERR_NAT_TOO_BIG (16) */\n" ++
  "  lean_object *powHuge = mk_app2(cNatPow, n2, mk_nlit(0x100000000ULL));\n" ++
  "  if (lk_tc_whnf(tc, p2u(powHuge)) != 0ULL || tc_err(tc) != 16u) return 42;\n" ++
  "  lk_tc_clear_err(tc);\n" ++
  "  /* B7: Mode-V AccelHook at `whnf` entry (NEVER `whnf_core`!) */\n" ++
  "  uint64_t hooks_buf[6]; memset(hooks_buf, 0, sizeof(hooks_buf));\n" ++
  "  uint64_t hooks = p2u(hooks_buf);\n" ++
  "  lk_cpp0_accel_hooks_init(hooks, p2u((void *)test_accel_cb), 0ULL, 1u);\n" ++
  "  lean_object *accIn = mk_app2(cNatAdd, mk_nlit(100), mk_nlit(23));\n" ++
  "  lean_object *accOut = mk_nlit(123);\n" ++
  "  g_accel_target = p2u(accIn); g_accel_result = p2u(accOut); g_accel_calls = 0ULL;\n" ++
  "  *(uint64_t *)(uintptr_t)(tc + 104ULL) = hooks;\n" ++
  "  /* 1) `whnf_core` MUST NOT invoke AccelHook! */\n" ++
  "  uint64_t wc = lk_tc_whnf_core(tc, p2u(accIn), 0u, 0u);\n" ++
  "  if (wc == 0ULL || g_accel_calls != 0ULL || hooks_buf[3] != 0ULL) return 43;\n" ++
  "  lk_dec(rt, wc);\n" ++
  "  /* 2) `whnf` invokes AccelHook once, caches in `whnf_cache`! */\n" ++
  "  uint64_t w1 = lk_tc_whnf(tc, p2u(accIn));\n" ++
  "  if (w1 == 0ULL || lean_expr_eqv(u2p(w1), accOut) != 1 ||\n" ++
  "      g_accel_calls != 1ULL || hooks_buf[3] != 1ULL) return 44;\n" ++
  "  lk_dec(rt, w1);\n" ++
  "  uint64_t w2 = lk_tc_whnf(tc, p2u(accIn));\n" ++
  "  if (w2 == 0ULL || lean_expr_eqv(u2p(w2), accOut) != 1 ||\n" ++
  "      g_accel_calls != 1ULL) return 45;\n" ++
  "  lk_dec(rt, w2);\n" ++
  "  /* 3) Non-ground `fvar` App rejected by AccelHook (`nonground == 0`, `rejected >= 1`)! */\n" ++
  "  uint64_t xFv = lk_lctx_mk_cdecl_fresh(rt, tc + 8ULL, st + 24ULL,\n" ++
  "    p2u(mk_name_dotted(\"x\")), p2u(cNat), 0u);\n" ++
  "  if (xFv == 0ULL) return 46;\n" ++
  "  uint64_t fv1 = lk_expr_mk_app(rt, p2u(cNatAdd), xFv);\n" ++
  "  uint64_t fvApp = lk_expr_mk_app(rt, fv1, p2u(n1));\n" ++
  "  g_accel_target = fvApp; g_accel_nonground = 0ULL;\n" ++
  "  uint64_t wf = lk_tc_whnf(tc, fvApp);\n" ++
  "  if (wf == 0ULL || g_accel_nonground != 0ULL || hooks_buf[3] != 1ULL ||\n" ++
  "      hooks_buf[5] == 0ULL) {\n" ++
  "    fprintf(stderr, \"B7.3 fail: wf=%llu ng=%llu hits=%llu rej=%llu err=%u\\n\",\n" ++
  "            (unsigned long long)wf, (unsigned long long)g_accel_nonground,\n" ++
  "            (unsigned long long)hooks_buf[3],\n" ++
  "            (unsigned long long)hooks_buf[5], tc_err(tc));\n" ++
  "    return 46;\n" ++
  "  }\n" ++
  "  lk_dec(rt, wf); lk_dec(rt, fvApp);\n" ++
  "  *(uint64_t *)(uintptr_t)(tc + 104ULL) = 0ULL;\n\n" ++
  "  /* B8: Extra differential checks: Nat.rec, Quot.ind, let-fvar, arrow unit, Nat ops */\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.sub\"), n8, n3),\n" ++
  "                 \"nat_sub\")) return 48;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.div\"), n8, n3),\n" ++
  "                 \"nat_div\")) return 49;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.mod\"), n8, n3),\n" ++
  "                 \"nat_mod\")) return 50;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.gcd\"), mk_nlit(12), n8),\n" ++
  "                 \"nat_gcd\")) return 51;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.land\"), n7, n3),\n" ++
  "                 \"nat_land\")) return 52;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.lor\"), n5, n2),\n" ++
  "                 \"nat_lor\")) return 53;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.xor\"), n7, n5),\n" ++
  "                 \"nat_xor\")) return 54;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.shiftRight\"), n8, n2),\n" ++
  "                 \"nat_shr\")) return 55;\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, mk_app2(mk_c0(\"Nat.ble\"), n3, n5),\n" ++
  "                 \"nat_ble\")) return 56;\n" ++
  "  /* Dependent arrow into unit-like: `(fun _ => PUnit.unit) =?= (fun _ => u)` */\n" ++
  "  lean_object *fUl1 = lean_expr_mk_lambda(mk_name_dotted(\"u\"), cPUnit,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"n\"), cNat, cPUnitU, 0), 0);\n" ++
  "  lean_object *b1 = lean_expr_mk_bvar(lean_box(1)); lean_mark_persistent(b1);\n" ++
  "  lean_object *fUl2 = lean_expr_mk_lambda(mk_name_dotted(\"u\"), cPUnit,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"n\"), cNat, b1, 0), 0);\n" ++
  "  lean_mark_persistent(fUl1); lean_mark_persistent(fUl2);\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, fUl1, fUl2, 1, \"arrow_unit_like\")) return 57;\n" ++
  "  /* Nat.rec iota reduction: `Nat.rec (fun _ => Nat) 10 (fun _ ih => ih+1) 3 =?= 13` */\n" ++
  "  lean_object *natMotive = lean_expr_mk_lambda(mk_name_dotted(\"n\"), cNat, cNat, 0);\n" ++
  "  lean_object *natStep = lean_expr_mk_lambda(mk_name_dotted(\"k\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"ih\"), cNat, mk_app1(cNatSucc, b0), 0), 0);\n" ++
  "  lean_object *natRec3 = mk_app2(mk_app2(mk_c1(\"Nat.rec\", l1), natMotive, mk_nlit(10)),\n" ++
  "    natStep, n3); lean_mark_persistent(natRec3);\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, natRec3, \"nat_rec_3\")) return 58;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, natRec3, mk_nlit(13), 1, \"nat_rec_13\")) return 59;\n" ++
  "  /* False.elim + let-fvar zeta reduction + eagerReduce */\n" ++
  "  lean_object *letZ = lean_expr_mk_let(mk_name_dotted(\"v\"), cNat, n5,\n" ++
  "    mk_app2(cNatAdd, b0, n3), 0); lean_mark_persistent(letZ);\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, letZ, \"let_zeta\")) return 60;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, letZ, n8, 1, \"let_zeta_defeq\")) return 61;\n" ++
  "  /* Max recursion depth (14) and fuel exhaustion (17) */\n" ++
  "  uint64_t tc2_buf[32]; memset(tc2_buf, 0, sizeof(tc2_buf));\n" ++
  "  uint64_t tc2 = p2u(tc2_buf);\n" ++
  "  lk_tc_init(tc2, st, 1u, 1ULL, 100000ULL, 0ULL);\n" ++
  "  if (lk_tc_check(tc2, p2u(natRec3), 0ULL) != 0ULL || tc_err(tc2) != 14u) return 62;\n" ++
  "  lk_tc_destroy(tc2);\n" ++
  "  lk_tc_init(tc2, st, 1u, 4096ULL, 1ULL, 0ULL);\n" ++
  "  if (lk_tc_check(tc2, p2u(natRec3), 0ULL) != 0ULL || tc_err(tc2) != 17u) return 63;\n" ++
  "  lk_tc_destroy(tc2);\n\n" ++
  "  /* B9: Lean 4.38.0 fidelity: theorem opacity, partial-rec eta-iota, Exists.2 */\n" ++
  "  lean_object *cThm = mk_c0(\"Bool.and_eq_internalAnd\");\n" ++
  "  if (!diff_whnf(rt, tc, lenv, lctx, cThm, \"thm_opaque_438\")) return 64;\n" ++
  "  uint64_t wThm = lk_tc_whnf(tc, p2u(cThm));\n" ++
  "  if (wThm == 0ULL || lean_expr_eqv(u2p(wThm), cThm) != 1) return 65;\n" ++
  "  lk_dec(rt, wThm);\n" ++
  "  /* Non-lambda partial `Eq.rec`, distinct motives -> eta_expand_iota_reduce_recursor */\n" ++
  "  lean_object *l2 = lean_level_mk_succ(l1); lean_mark_persistent(l2);\n" ++
  "  lean_object *s1 = lean_expr_mk_sort(l1); lean_mark_persistent(s1);\n" ++
  "  lean_object *natMotT = lean_expr_mk_lambda(mk_name_dotted(\"n\"), cNat, s1, 0);\n" ++
  "  lean_object *natStepT = lean_expr_mk_lambda(mk_name_dotted(\"k\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"ih\"), s1, cNat, 0), 0);\n" ++
  "  lean_object *motiveEq2 = lean_expr_mk_lambda(mk_name_dotted(\"x\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"h\"),\n" ++
  "      mk_app1(mk_app2(mk_c1(\"Eq\", l1), cNat, n5), b0),\n" ++
  "      mk_app2(mk_app2(mk_c1(\"Nat.rec\", l2), natMotT, cNat), natStepT, b1), 0), 0);\n" ++
  "  lean_object *eqRecPart1 = mk_app2(mk_app1(mk_app2(mk_c2(\"Eq.rec\", l1, l1),\n" ++
  "    cNat, n5), motiveEq), n8, n5);\n" ++
  "  lean_object *eqRecPart2 = mk_app2(mk_app1(mk_app2(mk_c2(\"Eq.rec\", l1, l1),\n" ++
  "    cNat, n5), motiveEq2), n8, n5);\n" ++
  "  lean_mark_persistent(eqRecPart1); lean_mark_persistent(eqRecPart2);\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, eqRecPart1, 0ULL, 1, \"eq_rec_p1\")) return 66;\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, eqRecPart2, 0ULL, 1, \"eq_rec_p2\")) return 67;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, eqRecPart1, eqRecPart2, 1, \"eta_iota_eq\")) return 68;\n" ++
  "  /* Partial `Prod.rec` vs `Prod.fst` and vs distinct minor (`has_eta` path) */\n" ++
  "  lean_object *cProdRec = mk_c3(\"Prod.rec\", l1, l0, l0);\n" ++
  "  lean_object *pMot = lean_expr_mk_lambda(mk_name_dotted(\"p\"), pNN, cNat, 0);\n" ++
  "  lean_mark_persistent(pMot);\n" ++
  "  lean_object *pMin1 = lean_expr_mk_lambda(mk_name_dotted(\"a\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"b\"), cNat, b1, 0), 0);\n" ++
  "  lean_object *pMin2 = lean_expr_mk_lambda(mk_name_dotted(\"a\"), cNat,\n" ++
  "    lean_expr_mk_lambda(mk_name_dotted(\"b\"), cNat, b0, 0), 0);\n" ++
  "  lean_object *pRec1 = mk_app2(mk_app2(cProdRec, cNat, cNat), pMot, pMin1);\n" ++
  "  lean_object *pRec2 = mk_app2(mk_app2(cProdRec, cNat, cNat), pMot, pMin2);\n" ++
  "  lean_object *pFstNN = mk_app2(mk_c2(\"Prod.fst\", l0, l0), cNat, cNat);\n" ++
  "  lean_mark_persistent(pRec1); lean_mark_persistent(pRec2);\n" ++
  "  lean_mark_persistent(pFstNN);\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, pRec1, pFstNN, 1, \"eta_iota_prod\")) return 69;\n" ++
  "  if (!diff_defeq(tc, lenv, lctx, pRec1, pRec2, 0, \"eta_iota_prod_ne\")) return 70;\n" ++
  "  /* `Exists.2` (idx = 1) rejected in 4.38.0 (`hasProjections = false`, err = 11) */\n" ++
  "  lean_object *badProj2 = lean_expr_mk_proj(mk_name_dotted(\"Exists\"),\n" ++
  "    lean_box(1), exWit);\n" ++
  "  lean_mark_persistent(badProj2);\n" ++
  "  if (!diff_check(rt, tc, lenv, lctx, badProj2, 0ULL, 0, \"exists_proj2_438\")) return 71;\n" ++
  "  if (lk_tc_check(tc, p2u(badProj2), 0ULL) != 0ULL || tc_err(tc) != 11u) return 72;\n" ++
  "  lk_tc_clear_err(tc);\n\n" ++
  "  lk_tc_destroy(tc); lk_tc_state_destroy(st); lk_env_destroy(rt, env);\n" ++
  "  if (rt_live(rt) != 0ULL) {\n" ++
  "    fprintf(stderr, \"FINAL LEAK: live_objs=%llu\\n\", (unsigned long long)rt_live(rt));\n" ++
  "    return 47;\n" ++
  "  }\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  free(arena);\n" ++
  "  printf(\"LK3A_TC_LIVE_ORACLE_OK decls=%d vals=%d live=0\\n\",\n" ++
  "         checked_decls, checked_vals);\n" ++
  "  return 0;\n" ++
  "}\n"

private def lk3aTcLiveOracleC : String :=
  lk3aTcLiveOracleC1 ++ lk3aTcLiveOracleC2

/-! ## 4. Execute ASan/UBSan + Live `libleanshared.so` Oracle + `FastInterp`/`FlatInterp` -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mods : Array Lean.Name :=
    #[`Init.Prelude, `Init.Data.Nat.Basic, `Std.Data.HashMap.Basic, `Lean.Data.Name]
  let mut declNames : Array String := #[]
  for m in mods do
    if let some idx := env.getModuleIdx? m then
      let mdata := env.header.moduleData[idx.toNat]!
      let mut cnt := 0
      for nm in mdata.constNames do
        -- Skip internal compiler-aux / `_cstage` names that don't carry simple ASCII dot paths
        let s := nm.toString
        if (s.splitOn "«").length == 1 && (s.splitOn "_cstage").length == 1 && cnt < 200 then
          declNames := declNames.push s
          cnt := cnt + 1
  if declNames.size < 250 then
    throwError "expected >= 250 real Init/Std/Lean decls, got {declNames.size}"
  let sysroot ← resolveLeanSysroot
  let leanIncDir := (sysroot / "include").toString
  let leanLibDir := (sysroot / "lib" / "lean").toString
  let cc ← resolveCc
  let selfCSrc ← match PrintC.ppTModule lk3aTcSelfTestMod with
    | .ok s => pure s | .error e => throwError e
  let selfHSrc ← match PrintC.ppTHeader lk3aTcSelfTestMod with
    | .ok s => pure s | .error e => throwError e
  let liveCSrc ← match PrintC.ppTModule lkTcEngineLiveClosedMod with
    | .ok s => pure s | .error e => throwError e
  let liveHSrc ← match PrintC.ppTHeader lkTcEngineLiveClosedMod with
    | .ok s => pure s | .error e => throwError e
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk3a_tc_oracle_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk3a_tc_self.h") selfHSrc
    IO.FS.writeFile (dir / "lk3a_tc_self.c") selfCSrc
    IO.FS.writeFile (dir / "asan_driver.c") lk3aTcAsanDriver
    IO.FS.writeFile (dir / "lk3a_tc_live.h") liveHSrc
    IO.FS.writeFile (dir / "lk3a_tc_live.c") liveCSrc
    IO.FS.writeFile (dir / "live_oracle.c") lk3aTcLiveOracleC
    IO.FS.writeFile (dir / "decls.txt") (String.intercalate "\n" declNames.toList ++ "\n")
    let asanBin := dir / "lk3a_tc_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk3a_tc_self.c").toString, (dir / "asan_driver.c").toString
       , "-o", asanBin.toString ]
    let asanOut ← runCmdChecked asanBin.toString #[]
    if !asanOut.trimAscii.toString.endsWith "LK3A_TC_ASAN_UBSAN_OK" then
      throwError s!"unexpected ASan/UBSan output: {asanOut}"
    let liveBin := dir / "lk3a_tc_live_oracle"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime", "-I", leanIncDir
       , (dir / "lk3a_tc_live.c").toString, (dir / "live_oracle.c").toString
       , "-L", leanLibDir, s!"-Wl,-rpath,{leanLibDir}", "-lleanshared"
       , "-o", liveBin.toString ]
    let liveOut ← runCmdChecked liveBin.toString #[sysroot.toString, (dir / "decls.txt").toString]
    IO.println liveOut.trimAscii.toString
    if (liveOut.splitOn "LK3A_TC_LIVE_ORACLE_OK").length == 1 then
      throwError s!"unexpected live oracle output: {liveOut}"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

private def runLk3aTcFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk3aTcSelfTestMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 262144
  match FastInterp.AVM.run prog 16000000
      (FastInterp.AVM.init prog "lk3a_tc_c0_self_test" [4096, 262144] m0) with
  | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) lk3a_tc_c0_self_test"
  | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}): bad arity")
  | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}): outOfFuel")
  | .trap => throw (IO.userError s!"FastInterp(fused={fused}): trap")

#eval runLk3aTcFastSuite false
#eval runLk3aTcFastSuite true

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 262144
  let ((rc, ()), _) ← runFlatOn lk3aTcSelfTestMod "lk3a_tc_c0_self_test"
    [i64, i64] [i64] (4096#64, 262144#64, ()) m0
  assertEqIO rc 0#64 "FlatInterp lk3a_tc_c0_self_test"

/-! ## 5. Strict `<= std3` Axiom Hygiene Audit -/

#assert_std3 lkTcEngineOwn_fns_wf
#assert_std3 lkTcEngineNoAccel_fns_wf
#assert_std3 lkTcEngineLive_fns_wf
#assert_std3 lkTcEngineSccMod_checkSccOrder

end LeanQbeTest.T.Lk3aTypeCheckerTest
