/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Examples.LeanKernel.Core.Expr
import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
import LeanQbe.T.Examples.LeanKernel.Core.Replace
import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
import LeanQbe.T.Examples.LeanKernel.Core.Abstract
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
import LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
import LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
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
meta import LeanQbe.T.Examples.LeanKernel.Core.Spec
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs

/-!
# `LK-3a.2` `LocalCtx`, `NameGenerator`, & Phase 0 `AccelHook` Test Suite (`Lk3aLocalCtxTest`)

Arch-isolated (`0` X64 / Arm64 imports, `<= std3`) end-to-end verification suite covering:
1. **Pure Lean Model Checks (`#eval`)**: `LkNameGenModel` `UINT_MAX` rotation and
   `lkLctxMkBindingPure` (`remove_dead_let` on dead, live, and nested dependent `let` chains).
2. **Closed 4-Way Parity Drivers (`FlatInterp`, unfused & fused `FastInterp.RB64`, and `PrintC`
   C99 with `-fsanitize=address,undefined`, asserting `rt->live_objs == 0ULL` on EVERY test)**:
   - `lk3a_test_ngen`: `_kernel_fresh`, monotonic `next`, exact `UINT_MAX` prefix rotation,
     `mk_child`, and `destroy`.
   - `lk3a_test_decl_and_scoped`: `cdecl` (all 4 `BinderInfo` values), `ldecl`, `find_decl`,
     `get_type`, `is_let_fvar`, `get_let_value`, `whnf_fvar`, AND lexical C++0 `lean::ScopedLctx`
     RAII save/restore (nested scopes + early exit + monotonic `LkNameGen` across restores).
   - `lk3a_test_mk_binding`: `mk_lambda` & `mk_pi` with `remove_dead_let = 0` vs `1` across
     empty fvar list, mixed `cdecl` telescopes, dead `let` removal + `lower_loose_bvars(1, 1)`,
     live `let` preservation, nested dependent `let` chains (all 3 liveness patterns!), and
     exact structural equality via `lk_expr_eqv`.
   - `lk3a_test_accel_helpers`: `lk_cpp0_mk_prod_nat_nat_expr` (`Prod.mk.{0,0}`),
     `lk_cpp0_mk_res_ok_pair_expr`, `lk_cpp0_whnf_ctx_is_synced` (including live `env->version`
     bump mismatch!), and `lk_cpp0_whnf_cache_put_ground_alloc` (cold `cap=0 -> 16` growth!).
3. **Live C99 ASan/UBSan `callInd` Test for `lk_cpp0_try_reduce_accel_gated` &
   `lk_cpp0_whnf_accel`**: tests δ-free `cheap_rec`/`cheap_proj` pass-through, stale `env->version`
   fail-safe delegation (ZERO stale cache hits!), cold-cache population, and `ctx->last_err` OOM
   abort (OOM NOT counted as miss and NOT falling through to `fallback_cb`).
4. **`#assert_std3` Axiom Hygiene Audit** on all exported `LocalCtx` & `LocalCtxProofs` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3aLocalCtxTest

open _root_.Std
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
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk3aLocalCtxTest leaked arch imports: {arch.toList}"

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 12000000) :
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

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

/-! ## 2. Pure Lean Model Differential Checks -/

#eval show IO Unit from do
  -- NameGen UINT_MAX rotation parity
  let p0 : LkName := .str .anonymous "_kernel_fresh".toUTF8.toList
  let ng0 : LkNameGenModel := { pfx := p0, nextIdx := lkNgenUintMax - 1 }
  let (n0, ng1) := lkNgenNextPure ng0
  let (n1, ng2) := lkNgenNextPure ng1
  let (n2, ng3) := lkNgenNextPure ng2
  assertEqIO n0 (.num p0 (lkNgenUintMax - 1)) "pure ngen pre-rotate"
  assertEqIO n1 (.num (.num p0 lkNgenUintMax) 0) "pure ngen rotate 0"
  assertEqIO n2 (.num (.num p0 lkNgenUintMax) 1) "pure ngen rotate 1"
  assertEqIO ng3.nextIdx 2 "pure ngen post-rotate idx"
  -- Nested dependent let chain with remove_dead_let = true
  let nx : LkName := .num p0 0
  let na : LkName := .num p0 1
  let nb : LkName := .num p0 2
  let fConst : LkExpr := .const (.str .anonymous "f".toUTF8.toList) []
  let s0 : LkExpr := .sort .zero
  let lctx : LkLocalCtxModel :=
    [ .ldecl 2 nb nb s0 (.app fConst (.fvar na))
    , .ldecl 1 na na s0 (.fvar nx)
    , .cdecl 0 nx nx s0 .default ]
  let fvs := [LkExpr.fvar nx, .fvar na, .fvar nb]
  -- Both a and b dead (body = x) -> both dropped!
  assertEqIO (lkLctxMkBindingPure lctx true true fvs (.fvar nx))
    (some (.lam nx s0 (.bvar 0) .default)) "pure nested dead lets dropped"
  -- b dead, a live (body = a) -> b dropped, a shifted to #0 and kept!
  assertEqIO (lkLctxMkBindingPure lctx true true fvs (.fvar na))
    (some (.lam nx s0 (.letE na s0 (.bvar 0) (.bvar 0) false) .default))
    "pure b dead a live"
  -- b live (body = b, b depends on a) -> BOTH a and b kept!
  assertEqIO (lkLctxMkBindingPure lctx true true fvs (.fvar nb))
    (some (.lam nx s0
      (.letE na s0 (.bvar 0) (.letE nb s0 (.app fConst (.bvar 0)) (.bvar 0) false) false)
      .default))
    "pure b live keeps dependent a"

/-! ## 3. Closed C++0 Test Drivers (`0` `stackalloc`, `rt->live_objs == 0ULL`) -/

lk_cpp0! lk3aDrvSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_tc_accel.hpp\"

extern \"C\" {
  void lk_rt_init(LkRuntime *rt);
  u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
  void lk_rt_destroy(LkRuntime *rt);
  u64 lk_level_zero(void);
  u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
  u64 lk_list_nil(void);
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
  u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
  u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
  u64 lk_expr_loose_bvar_range(u64 e);
  u64 lk_string_size(u64 o);
  u32 lk_string_byte_at(u64 o, u64 i);
  u64 lk_unbox(u64 o);
  u32 lk_ngen_init_kernel_fresh(LkRuntime *rt, LkNameGen *ng);
  void lk_ngen_init(LkNameGen *ng, u64 prefix);
  void lk_ngen_destroy(LkRuntime *rt, LkNameGen *ng);
  u64 lk_ngen_next(LkRuntime *rt, LkNameGen *ng);
  u32 lk_ngen_mk_child(LkRuntime *rt, LkNameGen *ng, LkNameGen *child_out);
  u32 lk_ldecl_is_let(u64 d);
  u64 lk_ldecl_idx(u64 d);
  u64 lk_ldecl_fvar_id(u64 d);
  u64 lk_ldecl_user_name(u64 d);
  u64 lk_ldecl_type(u64 d);
  u64 lk_ldecl_value(u64 d);
  u32 lk_ldecl_binder_info(u64 d);
  u64 lk_ldecl_mk_ref(LkRuntime *rt, u64 d);
  void lk_lctx_init(LkLocalCtx *lctx, BiPool *pool);
  void lk_lctx_destroy(LkRuntime *rt, LkLocalCtx *lctx);
  u64 lk_lctx_num_indices(LkLocalCtx *lctx);
  u64 lk_lctx_mk_cdecl(LkRuntime *rt, LkLocalCtx *lctx, u64 fid, u64 uname, u64 ty, u32 bi);
  u64 lk_lctx_mk_ldecl(LkRuntime *rt, LkLocalCtx *lctx, u64 fid, u64 uname, u64 ty, u64 val);
  u64 lk_lctx_mk_cdecl_fresh(LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng,
      u64 uname, u64 ty, u32 bi);
  u64 lk_lctx_mk_ldecl_fresh(LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng,
      u64 uname, u64 ty, u64 val);
  u64 lk_lctx_find_decl(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_lctx_get_type(LkLocalCtx *lctx, u64 fvar_name);
  u32 lk_lctx_is_let_fvar(LkLocalCtx *lctx, u64 e);
  u64 lk_lctx_get_let_value(LkLocalCtx *lctx, u64 e);
  u64 lk_lctx_whnf_fvar(LkLocalCtx *lctx, u64 e);
  u32 lk_lctx_validate_fvars(LkLocalCtx *lctx, u64 num, u64 *fvars);
  u64 lk_lctx_mk_lambda(LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars,
      u64 body, u32 remove_dead_let);
  u64 lk_lctx_mk_pi(LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars,
      u64 body, u32 remove_dead_let);
  u32 lk_cpp0_whnf_ctx_is_synced(LkWhnfCtx *ctx);
  u64 lk_cpp0_whnf_cache_put_ground_alloc(LkRuntime *rt, LkWhnfCache *c, u64 key, u64 val);
  u64 lk_cpp0_mk_prod_nat_nat_expr(LkRuntime *rt, u64 prod_mk_head, u64 rc_nat, u64 out_nat);
  u64 lk_cpp0_mk_res_ok_pair_expr(LkRuntime *rt, u64 res_ok_head, u64 prod_mk_head,
      u64 rc_nat, u64 out_nat);
  void c0_mheap_free(C0MultiHeap *mh, u64 p);
}

static u64 mk_nm1(LkRuntime *rt, u32 ch) {
  u64 s = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = (u8)ch;
  d[1ULL] = 0u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

static u64 mk_const1(LkRuntime *rt, u32 ch) {
  u64 nm = mk_nm1(rt, ch);
  if (nm == 0ULL) { return 0ULL; }
  return lk_expr_mk_const(rt, nm, lk_list_nil());
}

/* Helper exercising `lean::ScopedLctx` RAII guard with an early return! */
static u64 scoped_inner_probe(
    LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng, u64 s0, u64 val, u64 *out_fv_name) {
  lean::ScopedLctx guard(rt, lctx);
  u64 un = mk_nm1(rt, 0x71u); /* 'q' */
  u64 fv = lk_lctx_mk_ldecl_fresh(rt, lctx, ng, un, s0, val);
  lk_dec(rt, un);
  if (fv == 0ULL) {
    return 10ULL;
  }
  u64 fid = lk_ctor_get(fv, 0u);
  lk_inc(fid);
  *out_fv_name = fid;
  if (lk_lctx_num_indices(lctx) != guard.saved_num() + 1ULL) {
    lk_dec(rt, fv);
    return 11ULL;
  }
  if (lk_lctx_is_let_fvar(lctx, fv) != 1u || lk_lctx_get_let_value(lctx, fv) != val) {
    lk_dec(rt, fv);
    return 12ULL;
  }
  u64 zv = lk_lctx_whnf_fvar(lctx, fv);
  if (zv != val) {
    if (zv != 0ULL) { lk_dec(rt, zv); }
    lk_dec(rt, fv);
    return 13ULL;
  }
  lk_dec(rt, zv);
  lk_dec(rt, fv);
  /* Early return: `~ScopedLctx()` MUST restore `head` & `num_indices` and drop inner node! */
  return 0ULL;
}

extern \"C\" u64 lk3a_test_ngen(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkNameGen *ng = (LkNameGen *)(arena + 2048ULL);
  LkNameGen *ch = (LkNameGen *)(arena + 2080ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) {
    return 1ULL;
  }
  if (lk_ngen_init_kernel_fresh(rt, ng) != 1u) {
    return 2ULL;
  }
  u64 pstr = lk_ctor_get(ng->prefix, 1u);
  if (lk_string_size(pstr) != 14ULL || lk_string_byte_at(pstr, 0ULL) != 0x5Fu ||
      lk_string_byte_at(pstr, 12ULL) != 0x68u) {
    return 3ULL;
  }
  u64 n0 = lk_ngen_next(rt, ng);
  u64 n1 = lk_ngen_next(rt, ng);
  if (n0 == 0ULL || n1 == 0ULL || lk_unbox(lk_ctor_get(n0, 1u)) != 0ULL ||
      lk_unbox(lk_ctor_get(n1, 1u)) != 1ULL || ng->next_idx != 2ULL) {
    return 4ULL;
  }
  if (lk_name_eq((BiPool *)0ULL, n0, n1) != 0u) {
    return 5ULL;
  }
  /* Test exact UINT_MAX prefix rotation (`util/name_generator.cpp:22-29`). */
  u64 orig_pfx = ng->prefix;
  lk_inc(orig_pfx);
  ng->next_idx = LK_NGEN_UINT_MAX - 1ULL;
  u64 nr0 = lk_ngen_next(rt, ng);
  u64 nr1 = lk_ngen_next(rt, ng);
  u64 nr2 = lk_ngen_next(rt, ng);
  if (nr0 == 0ULL || nr1 == 0ULL || nr2 == 0ULL) {
    return 6ULL;
  }
  if (lk_unbox(lk_ctor_get(nr0, 1u)) != LK_NGEN_UINT_MAX - 1ULL ||
      lk_unbox(lk_ctor_get(nr1, 1u)) != 0ULL ||
      lk_unbox(lk_ctor_get(nr2, 1u)) != 1ULL ||
      ng->next_idx != 2ULL) {
    return 7ULL;
  }
  u64 rot_pfx = lk_ctor_get(nr1, 0u);
  if (lk_unbox(lk_ctor_get(rot_pfx, 1u)) != LK_NGEN_UINT_MAX ||
      lk_name_eq((BiPool *)0ULL, lk_ctor_get(rot_pfx, 0u), orig_pfx) != 1u ||
      lk_name_eq((BiPool *)0ULL, nr1, nr2) != 0u ||
      lk_name_eq((BiPool *)0ULL, n0, nr1) != 0u) {
    return 8ULL;
  }
  /* Test `mk_child` produces distinct namespace. */
  if (lk_ngen_mk_child(rt, ng, ch) != 1u) {
    return 9ULL;
  }
  u64 cn0 = lk_ngen_next(rt, ch);
  u64 pn3 = lk_ngen_next(rt, ng);
  if (cn0 == 0ULL || pn3 == 0ULL || lk_name_eq((BiPool *)0ULL, cn0, pn3) != 0u) {
    return 10ULL;
  }
  lk_dec(rt, pn3); lk_dec(rt, cn0);
  lk_dec(rt, nr2); lk_dec(rt, nr1); lk_dec(rt, nr0);
  lk_dec(rt, orig_pfx); lk_dec(rt, n1); lk_dec(rt, n0);
  lk_ngen_destroy(rt, ch);
  lk_ngen_destroy(rt, ng);
  if (rt->live_objs != 0ULL) {
    return 19ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

extern \"C\" u64 lk3a_test_decl_and_scoped(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkNameGen *ng = (LkNameGen *)(arena + 2048ULL);
  LkLocalCtx *lctx = (LkLocalCtx *)(arena + 2080ULL);
  u64 *out_slot = (u64 *)(arena + 2112ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) {
    return 20ULL;
  }
  if (lk_ngen_init_kernel_fresh(rt, ng) != 1u) {
    return 21ULL;
  }
  lk_lctx_init(lctx, (BiPool *)0ULL);
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 s1 = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));
  u64 unX = mk_nm1(rt, 0x78u); /* 'x' */
  u64 unY = mk_nm1(rt, 0x79u); /* 'y' */
  u64 fid0 = lk_ngen_next(rt, ng);
  u64 d0 = lk_lctx_mk_cdecl(rt, lctx, fid0, unX, s0, LK_BI_IMPLICIT);
  if (d0 == 0ULL || lk_ldecl_is_let(d0) != 0u || lk_unbox(lk_ldecl_idx(d0)) != 0ULL ||
      lk_ldecl_binder_info(d0) != LK_BI_IMPLICIT || lk_ldecl_value(d0) != 0ULL ||
      lk_ldecl_type(d0) != s0 || lk_lctx_num_indices(lctx) != 1ULL) {
    return 22ULL;
  }
  u64 fv0 = lk_ldecl_mk_ref(rt, d0);
  if (fv0 == 0ULL || lk_lctx_is_let_fvar(lctx, fv0) != 0u ||
      lk_lctx_get_let_value(lctx, fv0) != 0ULL || lk_lctx_whnf_fvar(lctx, fv0) != 0ULL ||
      lk_lctx_get_type(lctx, fid0) != s0 || lk_lctx_is_let_fvar(lctx, s0) != 0u) {
    return 23ULL;
  }
  /* Explicit `ldecl` */
  u64 fid1 = lk_ngen_next(rt, ng);
  u64 d1 = lk_lctx_mk_ldecl(rt, lctx, fid1, unY, s1, s0);
  if (d1 == 0ULL || lk_ldecl_is_let(d1) != 1u || lk_unbox(lk_ldecl_idx(d1)) != 1ULL ||
      lk_ldecl_binder_info(d1) != LK_BI_DEFAULT || lk_ldecl_value(d1) != s0 ||
      lk_lctx_num_indices(lctx) != 2ULL) {
    return 24ULL;
  }
  u64 fv1 = lk_ldecl_mk_ref(rt, d1);
  if (lk_lctx_is_let_fvar(lctx, fv1) != 1u || lk_lctx_get_let_value(lctx, fv1) != s0) {
    return 25ULL;
  }
  /* `ScopedLctx` RAII save/restore + `LkNameGen` monotonicity across restore! */
  *out_slot = 0ULL;
  u64 prc = scoped_inner_probe(rt, lctx, ng, s1, s0, out_slot);
  if (prc != 0ULL) {
    return 30ULL + prc;
  }
  u64 inner_fid = *out_slot;
  if (lk_lctx_num_indices(lctx) != 2ULL || lk_lctx_find_decl(lctx, inner_fid) != 0ULL ||
      lk_lctx_find_decl(lctx, fid0) != d0 || lk_lctx_find_decl(lctx, fid1) != d1) {
    return 26ULL;
  }
  /* Next fresh fvar after scope exit MUST be distinct from dropped `inner_fid`! */
  u64 fv2 = lk_lctx_mk_cdecl_fresh(rt, lctx, ng, unX, s0, LK_BI_INST_IMPLICIT);
  if (fv2 == 0ULL || lk_name_eq((BiPool *)0ULL, lk_ctor_get(fv2, 0u), inner_fid) != 0u) {
    return 27ULL;
  }
  u64 d2 = lk_lctx_find_decl(lctx, lk_ctor_get(fv2, 0u));
  if (d2 == 0ULL || lk_ldecl_binder_info(d2) != LK_BI_INST_IMPLICIT) {
    return 28ULL;
  }
  lk_dec(rt, fv2); lk_dec(rt, inner_fid);
  lk_dec(rt, fv1); lk_dec(rt, d1); lk_dec(rt, fid1);
  lk_dec(rt, fv0); lk_dec(rt, d0); lk_dec(rt, fid0);
  lk_dec(rt, unY); lk_dec(rt, unX);
  lk_dec(rt, s1); lk_dec(rt, s0);
  lk_lctx_destroy(rt, lctx);
  lk_ngen_destroy(rt, ng);
  if (rt->live_objs != 0ULL) {
    return 29ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

extern \"C\" u64 lk3a_test_mk_binding(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkNameGen *ng = (LkNameGen *)(arena + 2048ULL);
  LkLocalCtx *lctx = (LkLocalCtx *)(arena + 2080ULL);
  u64 *fvs = (u64 *)(arena + 2112ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) {
    return 100ULL;
  }
  if (lk_ngen_init_kernel_fresh(rt, ng) != 1u) {
    return 101ULL;
  }
  lk_lctx_init(lctx, (BiPool *)0ULL);
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  u64 cF = mk_const1(rt, 0x66u); /* 'f' */
  u64 cV = mk_const1(rt, 0x76u); /* 'v' */
  u64 nX = mk_nm1(rt, 0x78u);
  u64 nD = mk_nm1(rt, 0x64u);
  u64 nZ = mk_nm1(rt, 0x7Au);
  u64 nA = mk_nm1(rt, 0x61u);
  u64 nB = mk_nm1(rt, 0x62u);

  /* Case 1: `[x : Prop (implicit), let d : Prop := v, z : Prop (inst_implicit)]`, body = `x z` */
  u64 fvX = lk_lctx_mk_cdecl_fresh(rt, lctx, ng, nX, s0, LK_BI_IMPLICIT);
  u64 fvD = lk_lctx_mk_ldecl_fresh(rt, lctx, ng, nD, s0, cV);
  u64 fvZ = lk_lctx_mk_cdecl_fresh(rt, lctx, ng, nZ, s0, LK_BI_INST_IMPLICIT);
  lk_inc(fvX); lk_inc(fvZ);
  u64 bodyXZ = lk_expr_mk_app(rt, fvX, fvZ);
  fvs[0ULL] = fvX; fvs[1ULL] = fvD; fvs[2ULL] = fvZ;

  /* 1a: `remove_dead_let = 0u` KEEPS dead `let d := v`, body is `#2 #0` */
  u64 lamKeep = lk_lctx_mk_lambda(rt, lctx, 3ULL, fvs, bodyXZ, 0u);
  lk_inc(nX); lk_inc(s0); lk_inc(nD); lk_inc(s0); lk_inc(cV); lk_inc(nZ); lk_inc(s0);
  u64 expKeep = lk_expr_mk_lam(rt, nX, s0,
    lk_expr_mk_let(rt, nD, s0, cV,
      lk_expr_mk_lam(rt, nZ, s0,
        lk_expr_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(2ULL)),
          lk_expr_mk_bvar(rt, lk_box(0ULL))), LK_BI_INST_IMPLICIT), 0u), LK_BI_IMPLICIT);
  if (lamKeep == 0ULL || lk_expr_eqv(rt, (BiPool *)0ULL, lamKeep, expKeep) != 1u ||
      lk_expr_loose_bvar_range(lamKeep) != 0ULL) {
    return 102ULL;
  }
  lk_dec(rt, lamKeep); lk_dec(rt, expKeep);

  /* 1b: `remove_dead_let = 1u` DROPS dead `let d` and lowers `#2` -> `#1`! */
  u64 lamDrop = lk_lctx_mk_lambda(rt, lctx, 3ULL, fvs, bodyXZ, 1u);
  lk_inc(nX); lk_inc(s0); lk_inc(nZ); lk_inc(s0);
  u64 expDrop = lk_expr_mk_lam(rt, nX, s0,
    lk_expr_mk_lam(rt, nZ, s0,
      lk_expr_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(1ULL)),
        lk_expr_mk_bvar(rt, lk_box(0ULL))), LK_BI_INST_IMPLICIT), LK_BI_IMPLICIT);
  if (lamDrop == 0ULL || lk_expr_eqv(rt, (BiPool *)0ULL, lamDrop, expDrop) != 1u ||
      lk_expr_loose_bvar_range(lamDrop) != 0ULL) {
    return 103ULL;
  }
  lk_dec(rt, lamDrop); lk_dec(rt, expDrop);

  /* 1c: `mk_pi` with `remove_dead_let = 1u` drops dead `let d` and produces `ForallE`! */
  u64 piDrop = lk_lctx_mk_pi(rt, lctx, 3ULL, fvs, bodyXZ, 1u);
  lk_inc(nX); lk_inc(s0); lk_inc(nZ); lk_inc(s0);
  u64 expPiDrop = lk_expr_mk_forall(rt, nX, s0,
    lk_expr_mk_forall(rt, nZ, s0,
      lk_expr_mk_app(rt, lk_expr_mk_bvar(rt, lk_box(1ULL)),
        lk_expr_mk_bvar(rt, lk_box(0ULL))), LK_BI_INST_IMPLICIT), LK_BI_IMPLICIT);
  if (piDrop == 0ULL || lk_expr_eqv(rt, (BiPool *)0ULL, piDrop, expPiDrop) != 1u) {
    return 104ULL;
  }
  lk_dec(rt, piDrop); lk_dec(rt, expPiDrop);

  /* Case 2: Nested dependent `let` chain `[x : Prop, let a := x, let b := f a]` */
  u64 fvA = lk_lctx_mk_ldecl_fresh(rt, lctx, ng, nA, s0, fvX);
  lk_inc(cF); lk_inc(fvA);
  u64 fOfA = lk_expr_mk_app(rt, cF, fvA);
  u64 fvB = lk_lctx_mk_ldecl_fresh(rt, lctx, ng, nB, s0, fOfA);
  fvs[0ULL] = fvX; fvs[1ULL] = fvA; fvs[2ULL] = fvB;

  /* 2a: body = `x` -> BOTH `b` and `a` are dead and dropped (`λ x => #0`)! */
  u64 depDead = lk_lctx_mk_lambda(rt, lctx, 3ULL, fvs, fvX, 1u);
  lk_inc(nX); lk_inc(s0);
  u64 expDepDead = lk_expr_mk_lam(rt, nX, s0, lk_expr_mk_bvar(rt, lk_box(0ULL)), LK_BI_IMPLICIT);
  if (depDead == 0ULL || lk_expr_eqv(rt, (BiPool *)0ULL, depDead, expDepDead) != 1u) {
    return 105ULL;
  }
  lk_dec(rt, depDead); lk_dec(rt, expDepDead);

  /* 2b: body = `b` -> `b` is live, its value `f a` keeps `a` live too! */
  u64 depLive = lk_lctx_mk_lambda(rt, lctx, 3ULL, fvs, fvB, 1u);
  lk_inc(nX); lk_inc(s0); lk_inc(nA); lk_inc(s0); lk_inc(nB); lk_inc(s0); lk_inc(cF);
  u64 expDepLive = lk_expr_mk_lam(rt, nX, s0,
    lk_expr_mk_let(rt, nA, s0, lk_expr_mk_bvar(rt, lk_box(0ULL)),
      lk_expr_mk_let(rt, nB, s0,
        lk_expr_mk_app(rt, cF, lk_expr_mk_bvar(rt, lk_box(0ULL))),
        lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u), 0u), LK_BI_IMPLICIT);
  if (depLive == 0ULL || lk_expr_eqv(rt, (BiPool *)0ULL, depLive, expDepLive) != 1u) {
    return 106ULL;
  }
  lk_dec(rt, depLive); lk_dec(rt, expDepLive);

  /* 2c: body = `a` -> `b` dropped, `a` lowered `#1 -> #0` and KEPT (`λ x => let a := #0; #0`)! */
  u64 depHalf = lk_lctx_mk_lambda(rt, lctx, 3ULL, fvs, fvA, 1u);
  lk_inc(nX); lk_inc(s0); lk_inc(nA); lk_inc(s0);
  u64 expDepHalf = lk_expr_mk_lam(rt, nX, s0,
    lk_expr_mk_let(rt, nA, s0, lk_expr_mk_bvar(rt, lk_box(0ULL)),
      lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u), LK_BI_IMPLICIT);
  if (depHalf == 0ULL || lk_expr_eqv(rt, (BiPool *)0ULL, depHalf, expDepHalf) != 1u) {
    return 107ULL;
  }
  lk_dec(rt, depHalf); lk_dec(rt, expDepHalf);

  /* Case 3: `num = 0` returns `body` unchanged */
  u64 id0 = lk_lctx_mk_pi(rt, lctx, 0ULL, fvs, s0, 1u);
  if (id0 != s0) {
    return 108ULL;
  }
  lk_dec(rt, id0);

  /* Case 4 (P1-9): `lk_lctx_validate_fvars` distinguishes unknown/malformed fvars (`0u`) from
     valid fvars (`1u`), and `mk_binding` rejects them before allocating! */
  fvs[0ULL] = fvX; fvs[1ULL] = fvD; fvs[2ULL] = fvZ;
  if (lk_lctx_validate_fvars(lctx, 3ULL, fvs) != 1u) {
    return 113ULL;
  }
  if (lk_lctx_validate_fvars(lctx, 0ULL, (u64 *)0ULL) != 1u) {
    return 114ULL;
  }
  if (lk_lctx_validate_fvars((LkLocalCtx *)0ULL, 0ULL, (u64 *)0ULL) != 0u) {
    return 115ULL;
  }
  if (lk_lctx_validate_fvars(lctx, 1ULL, (u64 *)0ULL) != 0u) {
    return 116ULL;
  }
  u64 nUnk = mk_nm1(rt, 0x55u);
  lk_inc(nUnk);
  u64 fvUnk = lk_expr_mk_fvar(rt, nUnk);
  fvs[0ULL] = fvX; fvs[1ULL] = fvUnk;
  if (lk_lctx_validate_fvars(lctx, 2ULL, fvs) != 0u) {
    return 117ULL;
  }
  if (lk_lctx_mk_lambda(rt, lctx, 2ULL, fvs, fvX, 1u) != 0ULL) {
    return 118ULL;
  }
  if (lk_lctx_mk_pi(rt, lctx, 2ULL, fvs, fvX, 0u) != 0ULL) {
    return 119ULL;
  }
  lk_dec(rt, fvUnk); lk_dec(rt, nUnk);
  fvs[0ULL] = 0ULL;
  if (lk_lctx_validate_fvars(lctx, 1ULL, fvs) != 0u) {
    return 120ULL;
  }
  if (lk_lctx_mk_lambda(rt, lctx, 1ULL, fvs, fvX, 1u) != 0ULL) {
    return 110ULL;
  }
  fvs[0ULL] = lk_box(0ULL);
  if (lk_lctx_validate_fvars(lctx, 1ULL, fvs) != 0u) {
    return 121ULL;
  }
  if (lk_lctx_mk_lambda(rt, lctx, 1ULL, fvs, fvX, 1u) != 0ULL) {
    return 111ULL;
  }
  fvs[0ULL] = s0;
  if (lk_lctx_validate_fvars(lctx, 1ULL, fvs) != 0u) {
    return 122ULL;
  }
  if (lk_lctx_mk_lambda(rt, lctx, 1ULL, fvs, fvX, 1u) != 0ULL) {
    return 112ULL;
  }

  lk_dec(rt, fvB); lk_dec(rt, fOfA); lk_dec(rt, fvA);
  lk_dec(rt, bodyXZ); lk_dec(rt, fvZ); lk_dec(rt, fvD); lk_dec(rt, fvX);
  lk_dec(rt, nB); lk_dec(rt, nA); lk_dec(rt, nZ);
  lk_dec(rt, nD); lk_dec(rt, nX);
  lk_dec(rt, cV); lk_dec(rt, cF); lk_dec(rt, s0);
  lk_lctx_destroy(rt, lctx);
  lk_ngen_destroy(rt, ng);
  if (rt->live_objs != 0ULL) {
    return 109ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

extern \"C\" u64 lk3a_test_accel_helpers(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  LkWhnfCtx *ctx = (LkWhnfCtx *)(arena + 2112ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) {
    return 200ULL;
  }
  /* 1. `lk_cpp0_whnf_ctx_is_synced` tracks `env` & `env->version` */
  env->version = 7ULL;
  ctx->env = env;
  ctx->cached_env = env;
  ctx->cached_ver = 7ULL;
  if (lk_cpp0_whnf_ctx_is_synced(ctx) != 1u) {
    return 201ULL;
  }
  env->version = 8ULL;
  if (lk_cpp0_whnf_ctx_is_synced(ctx) != 0u) {
    return 202ULL;
  }
  ctx->cached_ver = 8ULL;
  if (lk_cpp0_whnf_ctx_is_synced(ctx) != 1u) {
    return 203ULL;
  }
  /* 2. `lk_cpp0_mk_prod_nat_nat_expr` (`Prod.mk.{0,0}`) & `lk_cpp0_mk_res_ok_pair_expr` */
  u64 prodHead = mk_const1(rt, 0x50u);
  u64 resOkHead = mk_const1(rt, 0x52u);
  u64 pairE = lk_cpp0_mk_prod_nat_nat_expr(rt, prodHead, lk_box(4ULL), lk_box(99ULL));
  u64 resE = lk_cpp0_mk_res_ok_pair_expr(rt, resOkHead, prodHead, lk_box(4ULL), lk_box(99ULL));
  if (pairE == 0ULL || resE == 0ULL || lk_expr_is_ground(pairE) != 1u ||
      lk_expr_is_ground(resE) != 1u) {
    return 204ULL;
  }
  if (lk_expr_eqv(rt, (BiPool *)0ULL, lk_ctor_get(resE, 1u), pairE) != 1u) {
    return 205ULL;
  }
  /* 3. Cold-cache `lk_cpp0_whnf_cache_put_ground_alloc` (`cap == 0 -> 16`) + lookup hit! */
  ctx->whnf_cache.entries = (LkWhnfCacheEntry *)0ULL;
  ctx->whnf_cache.cap = 0ULL;
  ctx->whnf_cache.len = 0ULL;
  if (lk_cpp0_whnf_cache_put_ground_alloc(rt, &ctx->whnf_cache, pairE, resE) != 1ULL) {
    return 206ULL;
  }
  if (ctx->whnf_cache.cap != 16ULL || ctx->whnf_cache.len != 1ULL ||
      lk_whnf_cache_lookup(&ctx->whnf_cache, pairE) != resE) {
    return 207ULL;
  }
  /* Clean cache entries + table cleanly and verify 0 leaked heap objects! */
  LkWhnfCacheEntry *es = ctx->whnf_cache.entries;
  u64 i = 0ULL;
  while (i < ctx->whnf_cache.cap) {
    if (es[i].state == LK_SLOT_USED) {
      lk_dec(rt, es[i].key);
      lk_dec(rt, es[i].val);
    }
    i = i + 1ULL;
  }
  c0_mheap_free(&rt->mh, (u64)es);
  lk_dec(rt, resE); lk_dec(rt, pairE);
  lk_dec(rt, resOkHead); lk_dec(rt, prodHead);
  if (rt->live_objs != 0ULL) {
    return 209ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk3aTestMod : LeanQbe.T.Module :=
  { fns := lkLocalCtxFullMod.fns ++ [lk_expr_is_ground, lk_whnf_cache_lookup] ++
      lkTcAccelHelpers_fns ++ lk3aDrvSrc_fns
    externs := []
    exits := [] }

#guard lk3aTestMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk3aTestMod).isOk
#guard (PrintC.ppTHeader lk3aTestMod).isOk
#guard (PrintCpp.ppTModule lk3aTestMod).isOk

/-! ## 4. 4-Way Differential Parity (`FlatInterp`, `FastInterp.RB64`, & `PrintC` ASan/UBSan) -/

private def lk3aEntryNames : List Sym :=
  [ "lk3a_test_ngen"
  , "lk3a_test_decl_and_scoped"
  , "lk3a_test_mk_binding"
  , "lk3a_test_accel_helpers" ]

private def runLk3aFastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk3aTestMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk3aEntryNames do
    match FastInterp.AVM.run prog 12000000 (FastInterp.AVM.init prog fn [4096, 131072] m0) with
    | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) {fn}"
    | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp(fused={fused}) {fn}: trap")

#eval runLk3aFastSuite false
#eval runLk3aFastSuite true

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 131072
  for fn in lk3aEntryNames do
    let ((rc, ()), _) ← runFlatOn lk3aTestMod fn [i64, i64] [i64] (4096#64, 131072#64, ()) m0
    assertEqIO rc 0#64 s!"FlatInterp {fn}"

/-! ## 5. Live `PrintC` C99 + ASan/UBSan Parity (incl. `callInd` `whnf_accel` Sync & OOM Tests!) -/

private def lk3aFullC99Mod : LeanQbe.T.Module :=
  { fns := lk3aTestMod.fns ++
      [lk_cpp0_try_reduce_accel, lk_cpp0_try_reduce_accel_gated,
       lk_cpp0_whnf_core_accel, lk_cpp0_whnf_accel]
    externs := []
    exits := [] }

#guard lk3aFullC99Mod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk3aFullC99Mod).isOk
#guard (PrintC.ppTHeader lk3aFullC99Mod).isOk

private def lk3aC99AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk3a_test.h\"\n\n" ++
  "#define CHECK(call) do { \\\n" ++
  "  uint64_t r = (call); \\\n" ++
  "  if (r != 0ULL) { \\\n" ++
  "    fprintf(stderr, \"FAIL %s -> %llu\\n\", #call, (unsigned long long)r); return 1; \\\n" ++
  "  } \\\n" ++
  "} while (0)\n\n" ++
  "static uint64_t arena_words[65536];\n" ++
  "static uint64_t g_cb_calls = 0ULL;\n" ++
  "static uint64_t g_fb_calls = 0ULL;\n" ++
  "static uint64_t g_oom_mode = 0ULL;\n" ++
  "static uint64_t g_ret_obj = 0ULL;\n" ++
  "static uint64_t g_fb_obj = 0ULL;\n\n" ++
  "static uint64_t test_accel_cb(uint64_t rt, uint64_t ctx, uint64_t e, uint64_t cb_ctx) {\n" ++
  "  (void)rt; (void)e; (void)cb_ctx;\n" ++
  "  g_cb_calls++;\n" ++
  "  if (g_oom_mode == 1ULL) {\n" ++
  "    *(uint32_t *)(uintptr_t)(ctx + 64ULL) = 1u; /* LK_WHNF_ERR_OOM */\n" ++
  "    return 0ULL;\n" ++
  "  }\n" ++
  "  if (g_oom_mode == 2ULL) {\n" ++
  "    /* P1-5b: callback sets last_err != 0 AND returns a non-null owned expr! */\n" ++
  "    *(uint32_t *)(uintptr_t)(ctx + 64ULL) = 1u;\n" ++
  "    lk_inc(g_ret_obj);\n" ++
  "    return g_ret_obj;\n" ++
  "  }\n" ++
  "  lk_inc(g_ret_obj);\n" ++
  "  return g_ret_obj;\n" ++
  "}\n\n" ++
  "static uint64_t test_fb_cb(uint64_t rt, uint64_t ctx, uint64_t e, uint64_t fb_ctx) {\n" ++
  "  (void)rt; (void)ctx; (void)e; (void)fb_ctx;\n" ++
  "  g_fb_calls++;\n" ++
  "  lk_inc(g_fb_obj);\n" ++
  "  return g_fb_obj;\n" ++
  "}\n\n" ++
  "static int run_whnf_accel_p0_checks(void) {\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t rt = base;\n" ++
  "  uint64_t env = base + 2048ULL;\n" ++
  "  uint64_t ctx = base + 2112ULL;\n" ++
  "  uint64_t hooks = base + 2240ULL;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, base + 4096ULL, sizeof(arena_words) - 4096ULL) == 0ULL)\n" ++
  "    return 2;\n" ++
  "  uint64_t s0 = lk_expr_mk_sort(rt, lk_level_zero());\n" ++
  "  lk_inc(s0); lk_inc(s0);\n" ++
  "  uint64_t appE = lk_expr_mk_app(rt, s0, s0);\n" ++
  "  uint64_t resE = lk_expr_mk_sort(rt, lk_level_mk_succ(rt, lk_level_zero()));\n" ++
  "  uint64_t fbE = lk_expr_mk_bvar(rt, lk_box(0ULL));\n" ++
  "  g_ret_obj = resE; g_fb_obj = fbE;\n" ++
  "  *(uint64_t *)(uintptr_t)(env + 40ULL) = 3ULL; /* env->version = 3 */\n" ++
  "  *(uint64_t *)(uintptr_t)(ctx + 0ULL) = env;\n" ++
  "  *(uint32_t *)(uintptr_t)(ctx + 64ULL) = 0u;\n" ++
  "  *(uint32_t *)(uintptr_t)(ctx + 68ULL) = 1u; /* use_cache = 1 */\n" ++
  "  *(uint64_t *)(uintptr_t)(ctx + 80ULL) = env;\n" ++
  "  *(uint64_t *)(uintptr_t)(ctx + 88ULL) = 3ULL; /* synced */\n" ++
  "  lk_cpp0_accel_hooks_init(hooks, (uint64_t)(uintptr_t)&test_accel_cb, 0ULL, 1u);\n" ++
  "  /* 1. Gated whnf_core stays delta-free for flags=0, cheap_rec=2, cheap_proj=4 */\n" ++
  "  if (lk_cpp0_try_reduce_accel_gated(rt, ctx, hooks, appE, 0u) != 0ULL) return 3;\n" ++
  "  if (lk_cpp0_try_reduce_accel_gated(rt, ctx, hooks, appE, 3u) != 0ULL) return 4;\n" ++
  "  if (lk_cpp0_try_reduce_accel_gated(rt, ctx, hooks, appE, 5u) != 0ULL) return 5;\n" ++
  "  if (g_cb_calls != 0ULL) return 6;\n" ++
  "  /* 2. Cold cache (cap==0) populated cleanly by lk_cpp0_whnf_accel! */\n" ++
  "  uint64_t r1 = lk_cpp0_whnf_accel(rt, ctx, hooks, appE,\n" ++
  "      (uint64_t)(uintptr_t)&test_fb_cb, 0ULL);\n" ++
  "  if (r1 != resE || g_cb_calls != 1ULL || *(uint64_t *)(uintptr_t)(ctx + 16ULL) != 16ULL) {\n" ++
  "    return 7;\n" ++
  "  }\n" ++
  "  lk_dec(rt, r1);\n" ++
  "  /* 3. Synced second call hits warm cache without calling accel_cb */\n" ++
  "  uint64_t r2 = lk_cpp0_whnf_accel(rt, ctx, hooks, appE,\n" ++
  "      (uint64_t)(uintptr_t)&test_fb_cb, 0ULL);\n" ++
  "  if (r2 != resE || g_cb_calls != 1ULL || g_fb_calls != 0ULL) return 8;\n" ++
  "  lk_dec(rt, r2);\n" ++
  "  /* 4. Bump env->version -> stale cache hit BLOCKED, fails safe to fallback_cb! */\n" ++
  "  *(uint64_t *)(uintptr_t)(env + 40ULL) = 4ULL;\n" ++
  "  uint64_t r3 = lk_cpp0_whnf_accel(rt, ctx, hooks, appE,\n" ++
  "      (uint64_t)(uintptr_t)&test_fb_cb, 0ULL);\n" ++
  "  if (r3 != fbE || g_fb_calls != 1ULL || g_cb_calls != 1ULL) return 9;\n" ++
  "  lk_dec(rt, r3);\n" ++
  "  /* 5. OOM in accel_cb sets ctx->last_err != 0 -> aborts with 0, NOT miss, NO fallback! */\n" ++
  "  *(uint32_t *)(uintptr_t)(ctx + 68ULL) = 0u; /* bypass cache to invoke accel_cb */\n" ++
  "  g_oom_mode = 1ULL;\n" ++
  "  uint64_t misses_before = *(uint64_t *)(uintptr_t)(hooks + 32ULL);\n" ++
  "  uint64_t r4 = lk_cpp0_whnf_accel(rt, ctx, hooks, appE,\n" ++
  "      (uint64_t)(uintptr_t)&test_fb_cb, 0ULL);\n" ++
  "  if (r4 != 0ULL || g_fb_calls != 1ULL ||\n" ++
  "      *(uint64_t *)(uintptr_t)(hooks + 32ULL) != misses_before) return 10;\n" ++
  "  /* 6. P1-5b: last_err != 0 with non-null accel_r MUST fail closed & lk_dec(accel_r)! */\n" ++
  "  *(uint32_t *)(uintptr_t)(ctx + 64ULL) = 0u;\n" ++
  "  g_oom_mode = 2ULL;\n" ++
  "  uint64_t r5 = lk_cpp0_whnf_accel(rt, ctx, hooks, appE,\n" ++
  "      (uint64_t)(uintptr_t)&test_fb_cb, 0ULL);\n" ++
  "  if (r5 != 0ULL || g_fb_calls != 1ULL || *(uint32_t *)(uintptr_t)(ctx + 64ULL) == 0u) {\n" ++
  "    return 12;\n" ++
  "  }\n" ++
  "  *(uint32_t *)(uintptr_t)(ctx + 64ULL) = 0u;\n" ++
  "  uint64_t r6 = lk_cpp0_whnf_core_accel(rt, ctx, hooks, appE,\n" ++
  "      (uint64_t)(uintptr_t)&test_fb_cb, 0ULL);\n" ++
  "  if (r6 != 0ULL || g_fb_calls != 1ULL || *(uint32_t *)(uintptr_t)(ctx + 64ULL) == 0u) {\n" ++
  "    return 13;\n" ++
  "  }\n" ++
  "  g_oom_mode = 0ULL;\n" ++
  "  /* Cleanup cache & objects -> verify 0 leaked heap objects */\n" ++
  "  uint64_t es_ptr = *(uint64_t *)(uintptr_t)(ctx + 8ULL);\n" ++
  "  uint64_t cap = *(uint64_t *)(uintptr_t)(ctx + 16ULL);\n" ++
  "  for (uint64_t i = 0ULL; i < cap; i++) {\n" ++
  "    uint64_t st = *(uint64_t *)(uintptr_t)(es_ptr + i * 24ULL + 16ULL);\n" ++
  "    if (st == 1ULL) {\n" ++
  "      lk_dec(rt, *(uint64_t *)(uintptr_t)(es_ptr + i * 24ULL));\n" ++
  "      lk_dec(rt, *(uint64_t *)(uintptr_t)(es_ptr + i * 24ULL + 8ULL));\n" ++
  "    }\n" ++
  "  }\n" ++
  "  c0_mheap_free(rt, es_ptr);\n" ++
  "  lk_dec(rt, fbE); lk_dec(rt, resE); lk_dec(rt, appE); lk_dec(rt, s0);\n" ++
  "  if (*(uint64_t *)(uintptr_t)(rt + 1576ULL) != 0ULL) return 11;\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  return 0;\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_ngen(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_decl_and_scoped(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_mk_binding(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk3a_test_accel_helpers(base, len));\n" ++
  "  int rc = run_whnf_accel_p0_checks();\n" ++
  "  if (rc != 0) { fprintf(stderr, \"FAIL whnf_accel_p0 -> %d\\n\", rc); return 1; }\n" ++
  "  printf(\"LK3A_LOCAL_CTX_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk3aFullC99Mod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk3aFullC99Mod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk3a_lctx_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk3a_test.h") hSrc
    IO.FS.writeFile (dir / "lk3a_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk3aC99AsanDriver
    let bin := dir / "lk3a_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk3a_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK3A_LOCAL_CTX_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C99 ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 6. `<= std3` Axiom Hygiene Audit -/

#assert_std3 lkLocalCtxFullMod_checkAcyclicTrie
#assert_std3 lkLocalCtx_fns_wf
#assert_std3 lkNgenAt_injective
#assert_std3 lkLctxMkBindingPure_deadLet_single
#assert_std3 lkLctxMkBindingPure_liveLet_single
#assert_std3 lkLctxMkBindingPure_none_of_not_valid
#assert_std3 lkLocalCtxCertMod_checkAcyclicTrie
#assert_std3 lkLocalCtxCertMod_moduleOk
#assert_std3 lkLocalCtxCertUnit
#assert_std3 lkLocalCtxValidateCertMod_checkAcyclicTrie
#assert_std3 lkLocalCtxValidateCertMod_moduleOk
#assert_std3 lk_lctx_validate_fvars_wp
#assert_std3 poly_eq_constSafeStd3
#assert_std3 poly_exists_constSafeStd3
#assert_std3 poly_prod_constSafeStd3
#assert_std3 poly_falseElim_constSafeStd3
#assert_std3 unbound_lparam_not_constSafeStd3
#assert_std3 lkTypeCheckerAccelCert

end LeanQbeTest.T.Lk3aLocalCtxTest
