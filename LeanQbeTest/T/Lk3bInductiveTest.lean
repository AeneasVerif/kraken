/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Module
import LeanQbe.T.Scc
import LeanQbe.T.PrintC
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
import LeanQbe.T.Examples.LeanKernel.Core.ForEach
import LeanQbe.T.Examples.LeanKernel.Env.Decl
import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
import LeanQbe.T.Examples.LeanKernel.Env.Inductive
import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Scc
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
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
meta import LeanQbe.T.Examples.LeanKernel.Core.ForEach
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.Env.Inductive
meta import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx

/-!
# `LK-3b.2` + `LK-3b.3` Inductive Types Live Differential & ASan/UBSan Test Suite

Arch-isolated (`0` ISA / `Accel/` imports, `Init`+`Std`+`Lean` only, `<= std3`) test suite:
1. **Structural Guards**: `noStackAlloc`, `<= 6` args, `checkAcyclicTrie`, `PrintC` emission.
2. **4-Way C0 Parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, `PrintC` ASan+UBSan)**:
   - `lk3b_test_helpers`: `lk_name_replace_prefix`, `lk_ind_check_dup_lparams`,
     `lk_ind_check_no_nested_aux` (`Const` & `Proj`), `lk_ind_check_uniform_ind_occs`,
     and `rt->live_objs == 0ULL`.
   - Pure C99 ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`) execution of
     `lk_env_add_inductive` on both positive & failing (transactional rollback) inductives!
3. **Live `libleanshared.so` (`v4.38.0`) Differential Oracle (with `-fsanitize=undefined`)**:
   - Wires `LkIndTcOps` directly to live `libleanshared.so` `lean_kernel_{whnf,check,is_def_eq}`
     and compares every `InductiveVal` (all 7 4.38.0 flags), `ConstructorVal`, `RecursorVal`,
     and `RecursorRule` (exact flags, arities, level params, and strict `lk_expr_equal` on types
     & RHSs!) against upstream `lean_add_decl` (`lean::environment::add_inductive`) across 20
     positive inductives (incl. mutual `Even`/`Odd`, `Acc`, `WideTree`, nested `RoseTree`,
     `PRose`, double-nested `Tree2 (Array Tree2)`, and `UnsafeBad`) and 13 hostile negative cases
     (incl. 4.38.0 flag-validation, soundness, and loose-bvar checks).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3bInductiveTest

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
open LeanQbe.T.Examples.LeanKernel.Core.ForEach
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx

/-! ## 1. Architecture & Accel Isolation + Structural Guards -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Lk3bInductiveTest leaked forbidden imports: {bad.toList}"

#guard lkInd_fns.all Fn.noStackAlloc
#guard lkIndNested_fns.all Fn.noStackAlloc
#guard lkIndFullMod.fns.all Fn.noStackAlloc
#guard lkInd_fns.all (fun f => f.as.length <= 6)
#guard lkIndNested_fns.all (fun f => f.as.length <= 6)
#guard lkInd_fns.all (fun f => f.checkCallsOk f.callees [])
#guard lkIndNested_fns.all (fun f => f.checkCallsOk f.callees [])
#guard lkIndMod.checkAcyclicTrie == true
#guard lkIndFullMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lkIndFullMod).isOk
#guard (PrintC.ppTHeader lkIndFullMod).isOk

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

/-! ## 2. Closed 4-Way Parity Driver (Pre-Checks & Helpers) -/

lk_c0pp1! lk3bDrvSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive_nested.hpp\"

extern \"C\" {
  void lk_rt_init(LkRuntime *rt);
  u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
  void lk_rt_destroy(LkRuntime *rt);
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_fvar(LkRuntime *rt, u64 id);
  u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
  u64 lk_expr_mk_proj(LkRuntime *rt, u64 sn, u64 idx, u64 e);
  void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
}

static u64 mk_nm1(LkRuntime *rt, u32 ch) {
  u64 s = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = (u8)ch; d[1ULL] = 0u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

static u64 mk_nm2(LkRuntime *rt, u64 pre, u32 ch) {
  u64 s = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = (u8)ch; d[1ULL] = 0u;
  lk_inc(pre);
  return lk_name_mk_str(rt, pre, s);
}

extern \"C\" u64 lk3b_test_helpers(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkRuntime *__lk_rt = rt;
  BiPool *pool = (BiPool *)0ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) {
    return 1ULL;
  }
  u64 nA = mk_nm1(rt, 0x41u);
  u64 nB = mk_nm1(rt, 0x42u);
  u64 nAB = mk_nm2(rt, nA, 0x42u);
  u64 nX = mk_nm1(rt, 0x58u);
  u64 nXB = mk_nm2(rt, nX, 0x42u);
  /* 1. `lk_name_replace_prefix`: A.B[A -> X] = X.B, A.B[A -> anon] = B */
  u64 r1 = lk_name_replace_prefix(rt, pool, nAB, nA, nX);
  u64 r2 = lk_name_replace_prefix(rt, pool, nAB, nA, lk_name_anon());
  u64 r3 = lk_name_replace_prefix(rt, pool, nAB, nB, nX);
  if (lk_name_eq(pool, r1, nXB) != 1u || lk_name_eq(pool, r2, nB) != 1u ||
      lk_name_eq(pool, r3, nAB) != 1u) {
    return 2ULL;
  }
  lk_dec(rt, r3); lk_dec(rt, r2); lk_dec(rt, r1);
  /* 2. `lk_ind_check_dup_lparams` */
  lk_inc(nA); lk_inc(nB);
  u64 lpsOk = lk_list_cons(rt, nA, lk_list_cons(rt, nB, lk_list_nil()));
  lk_inc(nA); lk_inc(nA);
  u64 lpsDup = lk_list_cons(rt, nA, lk_list_cons(rt, nA, lk_list_nil()));
  if (lk_ind_check_dup_lparams(pool, lpsOk) != LK_IND_OK ||
      lk_ind_check_dup_lparams(pool, lpsDup) != LK_IND_ERR_DUP_UNIV_PARAM) {
    return 3ULL;
  }
  lk_dec(rt, lpsDup); lk_dec(rt, lpsOk);
  /* 3. `lk_ind_check_no_nested_aux` (`Const` AND `Proj`) */
  u64 gNest = lk_ind_mk_nested_name(rt);
  u64 nNestA = lk_name_append(rt, gNest, nA);
  lk_inc(nNestA);
  u64 cNest = lk_expr_mk_const(rt, nNestA, lk_list_nil());
  u64 s0 = lk_expr_mk_sort(rt, lk_level_zero());
  lk_inc(nNestA); lk_inc(s0);
  u64 pNest = lk_expr_mk_proj(rt, nNestA, lk_box(0ULL), s0);
  if (lk_ind_check_no_nested_aux(rt, pool, s0) != LK_IND_OK ||
      lk_ind_check_no_nested_aux(rt, pool, cNest) != LK_IND_ERR_RESERVED_NESTED ||
      lk_ind_check_no_nested_aux(rt, pool, pNest) != LK_IND_ERR_RESERVED_NESTED) {
    return 4ULL;
  }
  lk_dec(rt, pNest); lk_dec(rt, cNest); lk_dec(rt, nNestA); lk_dec(rt, gNest);
  /* 4. `lk_ind_check_uniform_ind_occs`: uniform ok vs non-uniform rejected */
  lk_inc(nA);
  u64 cA = lk_expr_mk_const(rt, nA, lk_list_nil());
  lk_inc(cA); lk_inc(nB); lk_inc(s0);
  u64 okCty = lk_expr_mk_forall(rt, nB, s0,
    lk_expr_mk_app(rt, cA, lk_expr_mk_bvar(rt, lk_box(0ULL))), LK_BI_DEFAULT);
  lk_inc(nAB); lk_inc(nA); lk_inc(s0);
  u64 okDecl = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(1ULL),
    lk_list_cons(rt, lk_indtype_mk(rt, nA, s0,
      lk_list_cons(rt, lk_ctor_decl_mk(rt, nAB, okCty), lk_list_nil())), lk_list_nil()), 0u);
  if (lk_ind_check_uniform_ind_occs(rt, pool, okDecl) != LK_IND_OK) {
    return 5ULL;
  }
  lk_dec(rt, okDecl);
  lk_inc(nB); lk_inc(s0); lk_inc(s0);
  u64 badCty = lk_expr_mk_forall(rt, nB, s0, lk_expr_mk_app(rt, cA, s0), LK_BI_DEFAULT);
  lk_inc(nAB); lk_inc(nA); lk_inc(s0);
  u64 badDecl = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(1ULL),
    lk_list_cons(rt, lk_indtype_mk(rt, nA, s0,
      lk_list_cons(rt, lk_ctor_decl_mk(rt, nAB, badCty), lk_list_nil())), lk_list_nil()), 0u);
  if (lk_ind_check_uniform_ind_occs(rt, pool, badDecl) != LK_IND_ERR_NON_UNIFORM_OCC) {
    return 6ULL;
  }
  lk_dec(rt, badDecl);
  /* 5. TCB-P0-2: forged `Expr.fvar` with `Expr.Data = 0` inside inductive type rejected! */
  lk_inc(nA);
  u64 fFv = lk_expr_mk_fvar(rt, nA);
  lk_ctor_set_uint64(fFv, 8u, 0ULL);
  lk_inc(s0);
  u64 fItTy = lk_expr_mk_app(rt, s0, fFv);
  lk_inc(nA);
  u64 fDecl = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL),
    lk_list_cons(rt, lk_indtype_mk(rt, nA, fItTy, lk_list_nil()), lk_list_nil()), 0u);
  if (lk_ind_precheck_decl(rt, pool, fDecl) != LK_IND_ERR_HAS_FVAR) {
    return 7ULL;
  }
  lk_dec(rt, fDecl);
  lk_dec(rt, s0); lk_dec(rt, nXB); lk_dec(rt, nX);
  lk_dec(rt, nAB); lk_dec(rt, nB); lk_dec(rt, nA);
  if (rt->live_objs != 0ULL) {
    return 9ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk3bHelpersMod : LeanQbe.T.Module :=
  { fns := lkLocalCtxFullMod.fns ++ lkDecl_fns ++ lkUpstreamEnv_fns ++ lkEnv_fns ++ lkEnvRt_fns ++
      lkIndBase_fns ++ lkIndPreCheckSrc_fns ++ lk3bDrvSrc_fns
    externs := []
    exits := [] }

private def lk3bTestMod : LeanQbe.T.Module :=
  { fns := lkIndFullMod.fns ++ lk3bDrvSrc_fns
    externs := []
    exits := [] }

#guard lk3bHelpersMod.fns.all Fn.noStackAlloc
#guard lk3bHelpersMod.checkAcyclicTrie == true
#guard lk3bTestMod.fns.all Fn.noStackAlloc
#guard lk3bTestMod.checkAcyclicTrie == true
#guard (PrintC.ppTModule lk3bTestMod).isOk
#guard (PrintC.ppTHeader lk3bTestMod).isOk

private def runLk3bFast (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk3bHelpersMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let m0 := zeroMemRegion 4096#64 131072
  match FastInterp.AVM.run prog 12000000
      (FastInterp.AVM.init prog "lk3b_test_helpers" [4096, 131072] m0) with
  | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) lk3b_test_helpers"
  | .done _ _ => throw (IO.userError "FastInterp bad arity")
  | .outOfFuel => throw (IO.userError "FastInterp outOfFuel")
  | .trap => throw (IO.userError "FastInterp trap")

#eval runLk3bFast false
#eval runLk3bFast true

#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 131072
  let ((rc, ()), _) ← runFlatOn lk3bHelpersMod "lk3b_test_helpers" [i64, i64] [i64]
    (4096#64, 131072#64, ()) m0
  assertEqIO rc 0#64 "FlatInterp lk3b_test_helpers"

/-! ## 3. Pure C99 ASan+UBSan Driver (Standalone + Transactional Rollback Stress) -/

private def lk3bAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk3b_test.h\"\n\n" ++
  "static uint64_t arena_words[262144];\n" ++
  "static uint64_t g_rt = 0ULL;\n" ++
  "static inline uint64_t rt_live(uint64_t rt) {\n" ++
  "  return *(uint64_t *)(uintptr_t)(rt + 1576ULL);\n" ++
  "}\n\n" ++
  "static uint64_t mk_str(uint64_t rt, const char *s) {\n" ++
  "  size_t n = strlen(s);\n" ++
  "  uint64_t o = lk_alloc_string(rt, (uint64_t)(n + 1), (uint64_t)(n + 1), (uint64_t)n);\n" ++
  "  memcpy((void *)(uintptr_t)(o + 32ULL), s, n + 1);\n" ++
  "  return o;\n" ++
  "}\n" ++
  "static uint64_t mk_n1(uint64_t rt, const char *a) {\n" ++
  "  return lk_name_mk_str(rt, lk_name_anon(), mk_str(rt, a));\n" ++
  "}\n" ++
  "static uint64_t mk_n2(uint64_t rt, const char *a, const char *b) {\n" ++
  "  return lk_name_mk_str(rt, mk_n1(rt, a), mk_str(rt, b));\n" ++
  "}\n\n" ++
  "/* Minimal mock TC callbacks for pure-C99 ASan+UBSan rollback test. */\n" ++
  "static uint64_t mock_whnf(uint64_t tc, uint64_t env, uint64_t lc,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  (void)tc; (void)env; (void)lc; (void)sf;\n" ++
  "  lk_inc(e); return e;\n" ++
  "}\n" ++
  "static uint64_t mock_infer(uint64_t tc, uint64_t env, uint64_t lc,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  (void)tc; (void)env; (void)sf;\n" ++
  "  uint32_t t = lk_obj_tag(e);\n" ++
  "  if (t == 1u) {\n" ++
  "    uint64_t ty = lk_lctx_get_type(lc, lk_ctor_get(e, 0u));\n" ++
  "    if (ty == 0ULL) return 0ULL;\n" ++
  "    lk_inc(ty); return ty;\n" ++
  "  }\n" ++
  "  return lk_expr_mk_sort(g_rt, lk_level_mk_succ(g_rt, lk_level_zero()));\n" ++
  "}\n" ++
  "static uint64_t mock_check(uint64_t tc, uint64_t env, uint64_t lc, uint32_t sf,\n" ++
  "    uint64_t e, uint64_t lps) {\n" ++
  "  (void)lps;\n" ++
  "  return mock_infer(tc, env, lc, sf, e);\n" ++
  "}\n" ++
  "static uint64_t mock_ensure_sort(uint64_t tc, uint64_t env, uint64_t lc,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  (void)tc; (void)env; (void)lc; (void)sf;\n" ++
  "  if (lk_obj_tag(e) != 3u) return 0ULL;\n" ++
  "  lk_inc(e); return e;\n" ++
  "}\n" ++
  "static uint64_t mock_ensure_type(uint64_t tc, uint64_t env, uint64_t lc,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  return mock_infer(tc, env, lc, sf, e);\n" ++
  "}\n" ++
  "static uint32_t mock_defeq(uint64_t tc, uint64_t env, uint64_t lc, uint32_t sf,\n" ++
  "    uint64_t a, uint64_t b) {\n" ++
  "  (void)tc; (void)env; (void)lc; (void)sf;\n" ++
  "  return lk_expr_eqv(g_rt, 0ULL, a, b);\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)arena_words;\n" ++
  "  uint64_t len = (uint64_t)sizeof(arena_words);\n" ++
  "  if (lk3b_test_helpers(base, len) != 0ULL) {\n" ++
  "    fprintf(stderr, \"helpers fail\\n\"); return 1;\n" ++
  "  }\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t rt = base;\n" ++
  "  uint64_t env = base + 2048ULL;\n" ++
  "  uint64_t ops = base + 2176ULL;\n" ++
  "  g_rt = rt;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, base + 4096ULL, len - 4096ULL) == 0ULL) return 2;\n" ++
  "  lk_env_init(env, 0u);\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 0ULL)  = (uint64_t)(uintptr_t)&mock_whnf;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 8ULL)  = (uint64_t)(uintptr_t)&mock_infer;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 16ULL) = (uint64_t)(uintptr_t)&mock_check;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 24ULL) = (uint64_t)(uintptr_t)&mock_ensure_sort;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 32ULL) = (uint64_t)(uintptr_t)&mock_ensure_type;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 40ULL) = (uint64_t)(uintptr_t)&mock_defeq;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 48ULL) = 0ULL;\n" ++
  "  uint64_t nFalse = mk_n1(rt, \"False\");\n" ++
  "  uint64_t s0 = lk_expr_mk_sort(rt, lk_level_zero());\n" ++
  "  lk_inc(nFalse); lk_inc(s0);\n" ++
  "  uint64_t dFalse = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(rt, lk_indtype_mk_flags(rt, nFalse, s0, lk_list_nil(), 0x10u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  uint32_t rc = lk_env_add_inductive(rt, 0ULL, env, dFalse, ops);\n" ++
  "  if (rc != 0u || lk_env_len(env) != 2ULL) {\n" ++
  "    fprintf(stderr, \"False rc=%u\\n\", rc); return 3;\n" ++
  "  }\n" ++
  "  lk_dec(rt, dFalse);\n" ++
  "  uint64_t live_before = rt_live(rt);\n" ++
  "  uint64_t nBad = mk_n1(rt, \"Bad\");\n" ++
  "  uint64_t nBadMk = mk_n2(rt, \"Bad\", \"mk\");\n" ++
  "  lk_inc(nBad); lk_inc(nFalse);\n" ++
  "  uint64_t cBad = lk_expr_mk_const(rt, nBad, lk_list_nil());\n" ++
  "  uint64_t cFalse = lk_expr_mk_const(rt, nFalse, lk_list_nil());\n" ++
  "  lk_inc(cBad); lk_inc(cBad);\n" ++
  "  uint64_t negArg = lk_expr_mk_forall(rt, lk_name_anon(), cBad, cFalse, 0u);\n" ++
  "  uint64_t badCty = lk_expr_mk_forall(rt, lk_name_anon(), negArg, cBad, 0u);\n" ++
  "  lk_inc(nBad); lk_inc(s0);\n" ++
  "  uint64_t dBad = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(rt, lk_indtype_mk_flags(rt, nBad, s0,\n" ++
  "      lk_list_cons(rt, lk_ctor_decl_mk(rt, nBadMk, badCty), lk_list_nil()), 0x01u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  uint32_t rc2 = lk_env_add_inductive(rt, 0ULL, env, dBad, ops);\n" ++
  "  if (rc2 != 12u || lk_env_len(env) != 2ULL || lk_env_contains(0ULL, env, nBad) != 0u) {\n" ++
  "    fprintf(stderr, \"Bad rollback fail rc=%u len=%llu\\n\", rc2,\n" ++
  "      (unsigned long long)lk_env_len(env)); return 4;\n" ++
  "  }\n" ++
  "  lk_dec(rt, dBad); lk_dec(rt, cBad); lk_dec(rt, nBad);\n" ++
  "  if (rt_live(rt) != live_before) {\n" ++
  "    fprintf(stderr, \"leak on rollback\\n\"); return 5;\n" ++
  "  }\n" ++
  "  /* P1-2 / P2-1 ASan regressions: scalar decl + truncated Expr before Expr.Data */\n" ++
  "  if (lk_env_add_inductive(rt, 0ULL, env, 1ULL, ops) != 2u) return 14;\n" ++
  "  if (lk_ind_check_no_mvar_fvar(0ULL) != 2u || lk_ind_check_no_mvar_fvar(1ULL) != 2u)\n" ++
  "    return 15;\n" ++
  "  uint64_t trunc_e = lk_alloc_ctor(rt, 3u, 1u, 0u);\n" ++
  "  lk_ctor_set(trunc_e, 0u, lk_level_zero());\n" ++
  "  if (lk_ind_check_no_mvar_fvar(trunc_e) != 2u) return 16;\n" ++
  "  uint64_t nTr = mk_n1(rt, \"TruncInd\");\n" ++
  "  uint64_t dTr = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(rt, lk_indtype_mk_flags(rt, nTr, trunc_e, lk_list_nil(), 0x10u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  if (lk_env_add_inductive(rt, 0ULL, env, dTr, ops) != 2u) return 17;\n" ++
  "  lk_dec(rt, dTr);\n" ++
  "  if (rt_live(rt) != live_before) return 18;\n" ++
  "  lk_dec(rt, s0); lk_dec(rt, nFalse);\n" ++
  "  lk_env_destroy(rt, env);\n" ++
  "  if (rt_live(rt) != 0ULL) {\n" ++
  "    fprintf(stderr, \"leak at end: %llu\\n\", (unsigned long long)rt_live(rt)); return 6;\n" ++
  "  }\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  /* P1-14 / P1-15: partial-OOM sweep verifying LK_IND_ERR_OOM + 0 live leaks under ASan */\n" ++
  "  for (uint64_t fill = 0ULL; fill <= 420ULL; fill += 15ULL) {\n" ++
  "    memset(arena_words, 0, sizeof(arena_words));\n" ++
  "    g_rt = rt;\n" ++
  "    lk_rt_init(rt);\n" ++
  "    if (lk_rt_add_region(rt, base + 4096ULL, 40960ULL) == 0ULL) return 7;\n" ++
  "    lk_env_init(env, 0u);\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 0ULL)  = (uint64_t)(uintptr_t)&mock_whnf;\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 8ULL)  = (uint64_t)(uintptr_t)&mock_infer;\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 16ULL) = (uint64_t)(uintptr_t)&mock_check;\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 24ULL) = (uint64_t)(uintptr_t)&mock_ensure_sort;\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 32ULL) = (uint64_t)(uintptr_t)&mock_ensure_type;\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 40ULL) = (uint64_t)(uintptr_t)&mock_defeq;\n" ++
  "    *(uint64_t *)(uintptr_t)(ops + 48ULL) = 0ULL;\n" ++
  "    uint64_t nE = mk_n1(rt, \"OomEmpty\");\n" ++
  "    uint64_t sE = lk_expr_mk_sort(rt, lk_level_zero());\n" ++
  "    uint64_t dE = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "      lk_list_cons(rt, lk_indtype_mk_flags(rt, nE, sE, lk_list_nil(), 0x10u),\n" ++
  "        lk_list_nil()), 0u);\n" ++
  "    uint64_t junk[420];\n" ++
  "    uint64_t nj = 0ULL;\n" ++
  "    while (nj < fill) {\n" ++
  "      uint64_t j = lk_alloc_string(rt, 16ULL, 16ULL, 15ULL);\n" ++
  "      if (j == 0ULL) break;\n" ++
  "      junk[nj++] = j;\n" ++
  "    }\n" ++
  "    uint32_t orc = lk_env_add_inductive(rt, 0ULL, env, dE, ops);\n" ++
  "    if (orc != 0u && orc != 1u) {\n" ++
  "      fprintf(stderr, \"OOM sweep bad rc=%u fill=%llu\\n\", orc,\n" ++
  "        (unsigned long long)fill); return 8;\n" ++
  "    }\n" ++
  "    if (orc == 1u && lk_env_len(env) != 0ULL) {\n" ++
  "      fprintf(stderr, \"OOM sweep dirty env fill=%llu\\n\", (unsigned long long)fill);\n" ++
  "      return 9;\n" ++
  "    }\n" ++
  "    while (nj > 0ULL) { lk_dec(rt, junk[--nj]); }\n" ++
  "    lk_dec(rt, dE);\n" ++
  "    lk_env_destroy(rt, env);\n" ++
  "    if (rt_live(rt) != 0ULL) {\n" ++
  "      fprintf(stderr, \"OOM sweep leak=%llu fill=%llu\\n\",\n" ++
  "        (unsigned long long)rt_live(rt), (unsigned long long)fill); return 10;\n" ++
  "    }\n" ++
  "    lk_rt_destroy(rt);\n" ++
  "  }\n" ++
  "  printf(\"LK3B_C0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

/-! ## 4. Live `libleanshared.so` (`v4.38.0`) Differential Oracle Driver -/

private def lk3bLiveOraclePart1 : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include <lean/lean.h>\n" ++
  "#include \"lk3b_test.h\"\n\n" ++
  "extern void lean_initialize(void);\n" ++
  "extern lean_object *l_Lean_LocalContext_mkEmpty___redArg(void);\n" ++
  "extern lean_object *l_Lean_mkEmptyEnvironment(uint32_t trust_level);\n" ++
  "extern lean_object *lean_elab_environment_to_kernel_env(lean_object *env);\n" ++
  "extern lean_object *lean_elab_environment_update_base_after_kernel_add(\n" ++
  "  lean_object *env, lean_object *kenv);\n" ++
  "extern lean_object *lean_environment_add(lean_object *kenv, lean_object *cinfo);\n" ++
  "extern lean_object *lean_environment_find(lean_object *kenv, lean_object *name);\n" ++
  "extern lean_object *lean_add_decl(lean_object *kenv, size_t max_hb, size_t max_rd,\n" ++
  "  lean_object *decl, lean_object *cancel_tk);\n" ++
  "extern lean_object *lean_local_ctx_mk_local_decl(lean_object *lctx, lean_object *fid,\n" ++
  "  lean_object *uname, lean_object *ty, uint8_t bi);\n" ++
  "extern lean_object *lean_local_ctx_mk_let_decl(lean_object *lctx, lean_object *fid,\n" ++
  "  lean_object *uname, lean_object *ty, lean_object *val, uint8_t nondep);\n" ++
  "extern lean_object *lean_kernel_whnf(lean_object *env, lean_object *lctx, lean_object *e);\n" ++
  "extern lean_object *lean_kernel_check(lean_object *env, lean_object *lctx, lean_object *e);\n" ++
  "extern lean_object *lean_kernel_is_def_eq(lean_object *env, lean_object *lctx,\n" ++
  "  lean_object *a, lean_object *b);\n\n" ++
  "static inline uint64_t p2u(void *p) { return (uint64_t)(uintptr_t)p; }\n" ++
  "static inline uint64_t rt_live(uint64_t rt) {\n" ++
  "  return *(uint64_t *)(uintptr_t)(rt + 1576ULL);\n" ++
  "}\n" ++
  "static uint64_t arena_words[2097152]; /* 16 MB C0MultiHeap arena */\n" ++
  "static lean_object *g_empty_elab_env = NULL;\n" ++
  "static uint64_t g_rt = 0ULL;\n\n" ++
  "/* Deep-copy C0MultiHeap object to mimalloc lean_object (shares scalars/persistent). */\n" ++
  "static lean_object *c0_to_lean(uint64_t o) {\n" ++
  "  if (o == 0ULL) return lean_box(0);\n" ++
  "  if ((o & 1ULL) != 0ULL) return (lean_object *)(uintptr_t)o;\n" ++
  "  if (lk_is_persistent(o) != 0u) return (lean_object *)(uintptr_t)o;\n" ++
  "  uint32_t tag = lk_obj_tag(o);\n" ++
  "  if (tag <= 243u) {\n" ++
  "    uint64_t hdr = *(uint64_t *)(uintptr_t)o;\n" ++
  "    uint32_t cs_sz = (uint32_t)((hdr >> 32ULL) & 0xFFFFULL);\n" ++
  "    uint32_t nobjs = (uint32_t)((hdr >> 48ULL) & 255ULL);\n" ++
  "    uint32_t base_sz = 8u + nobjs * 8u;\n" ++
  "    uint32_t sc_sz = cs_sz - base_sz;\n" ++
  "    lean_object *r = lean_alloc_ctor(tag, nobjs, sc_sz);\n" ++
  "    for (uint32_t i = 0; i < nobjs; i++) {\n" ++
  "      lean_ctor_set(r, i, c0_to_lean(lk_ctor_get(o, i)));\n" ++
  "    }\n" ++
  "    if (sc_sz > 0u) {\n" ++
  "      memcpy((uint8_t *)r + base_sz, (const uint8_t *)(uintptr_t)(o + base_sz), sc_sz);\n" ++
  "    }\n" ++
  "    return r;\n" ++
  "  }\n" ++
  "  if (tag == 249u) {\n" ++
  "    uint64_t sz = lk_string_size(o);\n" ++
  "    const char *bytes = (const char *)(uintptr_t)(o + 32ULL);\n" ++
  "    return lean_mk_string_from_bytes(bytes, sz > 0ULL ? (size_t)(sz - 1ULL) : 0);\n" ++
  "  }\n" ++
  "  if (tag == 246u) {\n" ++
  "    uint64_t sz = lk_array_size(o);\n" ++
  "    lean_object *a = lean_alloc_array((size_t)sz, (size_t)sz);\n" ++
  "    for (uint64_t i = 0; i < sz; i++) {\n" ++
  "      lean_array_set_core(a, (size_t)i, c0_to_lean(lk_array_get(o, i)));\n" ++
  "    }\n" ++
  "    return a;\n" ++
  "  }\n" ++
  "  fprintf(stderr, \"unsupported c0_to_lean tag=%u\\n\", tag); abort();\n" ++
  "}\n\n" ++
  "/* Sync C0 LkEnv into a fresh live elab_environment (clear isUnsafe when safety==0). */\n" ++
  "static lean_object *sync_env_to_lean(uint64_t env_ptr, uint32_t safety) {\n" ++
  "  lean_inc(g_empty_elab_env);\n" ++
  "  lean_object *kenv = lean_elab_environment_to_kernel_env(g_empty_elab_env);\n" ++
  "  uint64_t entries = *(uint64_t *)(uintptr_t)(env_ptr + 0ULL);\n" ++
  "  uint64_t cap     = *(uint64_t *)(uintptr_t)(env_ptr + 8ULL);\n" ++
  "  for (uint64_t i = 0ULL; i < cap; i++) {\n" ++
  "    uint64_t slot = entries + i * 32ULL;\n" ++
  "    if ((*(uint64_t *)(uintptr_t)(slot + 24ULL) & 3ULL) == 1ULL) {\n" ++
  "      uint64_t ci = *(uint64_t *)(uintptr_t)(slot + 16ULL);\n" ++
  "      lean_object *lci = c0_to_lean(ci);\n" ++
  "      if (safety == 0u) {\n" ++
  "        unsigned k = lean_obj_tag(lci);\n" ++
  "        lean_object *v = lean_ctor_get(lci, 0);\n" ++
  "        if (k == 0u) lean_ctor_set_uint8(v, 8u, 0u);\n" ++
  "        else if (k == 5u) lean_ctor_set_uint8(v, 49u, 0u);\n" ++
  "        else if (k == 6u) lean_ctor_set_uint8(v, 40u, 0u);\n" ++
  "        else if (k == 7u) lean_ctor_set_uint8(v, 57u, 0u);\n" ++
  "      }\n" ++
  "      kenv = lean_environment_add(kenv, lci);\n" ++
  "    }\n" ++
  "  }\n" ++
  "  lean_inc(g_empty_elab_env);\n" ++
  "  return lean_elab_environment_update_base_after_kernel_add(g_empty_elab_env, kenv);\n" ++
  "}\n\n" ++
  "static lean_object *sync_lctx_to_lean(uint64_t lctx_ptr) {\n" ++
  "  lean_object *lc = l_Lean_LocalContext_mkEmpty___redArg();\n" ++
  "  if (lctx_ptr == 0ULL) return lc;\n" ++
  "  uint64_t cur = *(uint64_t *)(uintptr_t)(lctx_ptr + 0ULL);\n" ++
  "  uint64_t decls[256];\n" ++
  "  size_t n = 0;\n" ++
  "  while (cur != 0ULL && (cur & 1ULL) == 0ULL) {\n" ++
  "    if (n >= 256) { fprintf(stderr, \"lctx overflow\\n\"); abort(); }\n" ++
  "    decls[n++] = lk_ctor_get(cur, 0u);\n" ++
  "    cur = lk_ctor_get(cur, 1u);\n" ++
  "  }\n" ++
  "  while (n > 0) {\n" ++
  "    uint64_t d = decls[--n];\n" ++
  "    lean_object *fid = c0_to_lean(lk_ctor_get(d, 1u));\n" ++
  "    lean_object *un  = c0_to_lean(lk_ctor_get(d, 2u));\n" ++
  "    lean_object *ty  = c0_to_lean(lk_ctor_get(d, 3u));\n" ++
  "    if (lk_obj_tag(d) == 0u) {\n" ++
  "      uint8_t bi = (uint8_t)lk_ctor_get_uint8(d, 32u);\n" ++
  "      lc = lean_local_ctx_mk_local_decl(lc, fid, un, ty, bi);\n" ++
  "    } else {\n" ++
  "      lean_object *val = c0_to_lean(lk_ctor_get(d, 4u));\n" ++
  "      lc = lean_local_ctx_mk_let_decl(lc, fid, un, ty, val, 0);\n" ++
  "    }\n" ++
  "  }\n" ++
  "  return lc;\n" ++
  "}\n\n" ++
  "/* Verify all universe params in e occur in lparams (lean_kernel_check ignores). */\n" ++
  "static int check_expr_lparams(uint64_t rt, uint64_t e, uint64_t lparams) {\n" ++
  "  if (lk_expr_has_level_param(e) == 0u) return 1;\n" ++
  "  uint32_t tag = lk_obj_tag(e);\n" ++
  "  if (tag == 3u) {\n" ++
  "    return lk_level_get_undef_param(rt, 0ULL, lk_ctor_get(e, 0u), lparams) == 0ULL;\n" ++
  "  }\n" ++
  "  if (tag == 4u) {\n" ++
  "    uint64_t us = lk_ctor_get(e, 1u);\n" ++
  "    while ((us & 1ULL) == 0ULL) {\n" ++
  "      uint64_t u = lk_ctor_get(us, 0u);\n" ++
  "      if (lk_level_get_undef_param(rt, 0ULL, u, lparams) != 0ULL) return 0;\n" ++
  "      us = lk_ctor_get(us, 1u);\n" ++
  "    }\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  if (tag == 5u) return check_expr_lparams(rt, lk_ctor_get(e, 0u), lparams) &&\n" ++
  "                        check_expr_lparams(rt, lk_ctor_get(e, 1u), lparams);\n" ++
  "  if (tag == 6u || tag == 7u) return check_expr_lparams(rt, lk_ctor_get(e, 1u), lparams) &&\n" ++
  "                                     check_expr_lparams(rt, lk_ctor_get(e, 2u), lparams);\n" ++
  "  if (tag == 8u) return check_expr_lparams(rt, lk_ctor_get(e, 1u), lparams) &&\n" ++
  "                        check_expr_lparams(rt, lk_ctor_get(e, 2u), lparams) &&\n" ++
  "                        check_expr_lparams(rt, lk_ctor_get(e, 3u), lparams);\n" ++
  "  if (tag == 10u) return check_expr_lparams(rt, lk_ctor_get(e, 1u), lparams);\n" ++
  "  if (tag == 11u) return check_expr_lparams(rt, lk_ctor_get(e, 2u), lparams);\n" ++
  "  return 1;\n" ++
  "}\n"

private def lk3bLiveOraclePart2 : String :=
  "/* 6 live `LkIndTcOps` callbacks backed by `libleanshared.so` `lean::type_checker`. */\n" ++
  "static uint64_t live_whnf(uint64_t tc, uint64_t env, uint64_t lctx,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  (void)tc;\n" ++
  "  lean_object *le = sync_env_to_lean(env, sf);\n" ++
  "  lean_object *lc = sync_lctx_to_lean(lctx);\n" ++
  "  lean_object *res = lean_kernel_whnf(le, lc, c0_to_lean(e));\n" ++
  "  if (lean_obj_tag(res) != 1u) { lean_dec(res); return 0ULL; }\n" ++
  "  uint64_t out = lk_up_import_obj(g_rt, p2u(lean_ctor_get(res, 0)));\n" ++
  "  lean_dec(res);\n" ++
  "  return out;\n" ++
  "}\n" ++
  "static uint64_t live_infer(uint64_t tc, uint64_t env, uint64_t lctx,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  (void)tc;\n" ++
  "  lean_object *le = sync_env_to_lean(env, sf);\n" ++
  "  lean_object *lc = sync_lctx_to_lean(lctx);\n" ++
  "  lean_object *res = lean_kernel_check(le, lc, c0_to_lean(e));\n" ++
  "  if (lean_obj_tag(res) != 1u) { lean_dec(res); return 0ULL; }\n" ++
  "  uint64_t out = lk_up_import_obj(g_rt, p2u(lean_ctor_get(res, 0)));\n" ++
  "  lean_dec(res);\n" ++
  "  return out;\n" ++
  "}\n" ++
  "static uint64_t live_check(uint64_t tc, uint64_t env, uint64_t lctx, uint32_t sf,\n" ++
  "    uint64_t e, uint64_t lparams) {\n" ++
  "  if (!check_expr_lparams(g_rt, e, lparams)) return 0ULL;\n" ++
  "  return live_infer(tc, env, lctx, sf, e);\n" ++
  "}\n" ++
  "static uint64_t live_ensure_sort(uint64_t tc, uint64_t env, uint64_t lctx,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  uint64_t w = live_whnf(tc, env, lctx, sf, e);\n" ++
  "  if (w == 0ULL) return 0ULL;\n" ++
  "  if (lk_obj_tag(w) != 3u) { lk_dec(g_rt, w); return 0ULL; }\n" ++
  "  return w;\n" ++
  "}\n" ++
  "static uint64_t live_ensure_type(uint64_t tc, uint64_t env, uint64_t lctx,\n" ++
  "    uint32_t sf, uint64_t e) {\n" ++
  "  uint64_t ty = live_infer(tc, env, lctx, sf, e);\n" ++
  "  if (ty == 0ULL) return 0ULL;\n" ++
  "  uint64_t s = live_ensure_sort(tc, env, lctx, sf, ty);\n" ++
  "  lk_dec(g_rt, ty);\n" ++
  "  return s;\n" ++
  "}\n" ++
  "static uint32_t live_is_def_eq(uint64_t tc, uint64_t env, uint64_t lctx, uint32_t sf,\n" ++
  "    uint64_t a, uint64_t b) {\n" ++
  "  (void)tc;\n" ++
  "  lean_object *le = sync_env_to_lean(env, sf);\n" ++
  "  lean_object *lc = sync_lctx_to_lean(lctx);\n" ++
  "  lean_object *res = lean_kernel_is_def_eq(le, lc, c0_to_lean(a), c0_to_lean(b));\n" ++
  "  if (lean_obj_tag(res) != 1u) { lean_dec(res); return 2u; }\n" ++
  "  uint32_t r = lean_unbox(lean_ctor_get(res, 0)) ? 1u : 0u;\n" ++
  "  lean_dec(res);\n" ++
  "  return r;\n" ++
  "}\n\n" ++
  "/* Builders on C0MultiHeap (all consume owned args and return owned refs). */\n" ++
  "static uint64_t s_mk(const char *s) {\n" ++
  "  size_t n = strlen(s);\n" ++
  "  uint64_t o = lk_alloc_string(g_rt, (uint64_t)(n + 1), (uint64_t)(n + 1), (uint64_t)n);\n" ++
  "  memcpy((void *)(uintptr_t)(o + 32ULL), s, n + 1);\n" ++
  "  return o;\n" ++
  "}\n" ++
  "static uint64_t n1(const char *a) { return lk_name_mk_str(g_rt, lk_name_anon(), s_mk(a)); }\n" ++
  "static uint64_t n2(const char *a, const char *b) {\n" ++
  "  return lk_name_mk_str(g_rt, n1(a), s_mk(b));\n" ++
  "}\n" ++
  "static uint64_t l0(void) { return lk_level_zero(); }\n" ++
  "static uint64_t l1(void) { return lk_level_mk_succ(g_rt, lk_level_zero()); }\n" ++
  "static uint64_t lp(const char *u) { return lk_level_mk_param(g_rt, n1(u)); }\n" ++
  "static uint64_t lmax(uint64_t u, uint64_t v) {\n" ++
  "  uint64_t r = lk_level_mk_max(g_rt, 0ULL, u, v);\n" ++
  "  lk_dec(g_rt, u); lk_dec(g_rt, v);\n" ++
  "  return r;\n" ++
  "}\n" ++
  "static uint64_t eSort(uint64_t u) { return lk_expr_mk_sort(g_rt, u); }\n" ++
  "static uint64_t eBVar(uint64_t i) { return lk_expr_mk_bvar(g_rt, lk_box(i)); }\n" ++
  "static uint64_t eConst0(const char *a) {\n" ++
  "  return lk_expr_mk_const(g_rt, n1(a), lk_list_nil());\n" ++
  "}\n" ++
  "static uint64_t eConst1(const char *a, uint64_t u) {\n" ++
  "  return lk_expr_mk_const(g_rt, n1(a), lk_list_cons(g_rt, u, lk_list_nil()));\n" ++
  "}\n" ++
  "static uint64_t eConst2(const char *a, uint64_t u, uint64_t v) {\n" ++
  "  return lk_expr_mk_const(g_rt, n1(a),\n" ++
  "    lk_list_cons(g_rt, u, lk_list_cons(g_rt, v, lk_list_nil())));\n" ++
  "}\n" ++
  "static uint64_t eApp(uint64_t f, uint64_t a) { return lk_expr_mk_app(g_rt, f, a); }\n" ++
  "static uint64_t ePi(const char *nm, uint64_t d, uint64_t b, uint32_t bi) {\n" ++
  "  return lk_expr_mk_forall(g_rt, n1(nm), d, b, bi);\n" ++
  "}\n" ++
  "static uint64_t eArr(uint64_t d, uint64_t b) {\n" ++
  "  return lk_expr_mk_forall(g_rt, n1(\"a\"), d, b, 0u);\n" ++
  "}\n\n" ++
  "/* Strict byte-for-byte / `lk_expr_equal` comparison of two ConstantInfo objects! */\n" ++
  "static int cmp_name_list(uint64_t a, uint64_t b) {\n" ++
  "  while ((a & 1ULL) == 0ULL && (b & 1ULL) == 0ULL) {\n" ++
  "    if (lk_name_eq(0ULL, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 1u) return 0;\n" ++
  "    a = lk_ctor_get(a, 1u); b = lk_ctor_get(b, 1u);\n" ++
  "  }\n" ++
  "  return ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL);\n" ++
  "}\n" ++
  "static int cmp_cinfo_exact(const char *label, uint64_t ours, uint64_t up) {\n" ++
  "  if (ours == 0ULL || up == 0ULL) {\n" ++
  "    fprintf(stderr, \"[%s] missing cinfo ours=%llu up=%llu\\n\", label,\n" ++
  "      (unsigned long long)ours, (unsigned long long)up); return 0;\n" ++
  "  }\n" ++
  "  uint32_t k = lk_cinfo_kind(ours);\n" ++
  "  if (k != lk_cinfo_kind(up)) {\n" ++
  "    fprintf(stderr, \"[%s] kind %u vs %u\\n\", label, k, lk_cinfo_kind(up)); return 0;\n" ++
  "  }\n" ++
  "  if (!cmp_name_list(lk_cinfo_lparams(ours), lk_cinfo_lparams(up))) {\n" ++
  "    fprintf(stderr, \"[%s] lparams mismatch\\n\", label); return 0;\n" ++
  "  }\n" ++
  "  if (lk_expr_equal(g_rt, 0ULL, lk_cinfo_type(ours), lk_cinfo_type(up)) != 1u) {\n" ++
  "    fprintf(stderr, \"[%s] type mismatch (strict lk_expr_equal)\\n\", label); return 0;\n" ++
  "  }\n" ++
  "  uint64_t ov = lk_cinfo_val(ours), uv = lk_cinfo_val(up);\n" ++
  "  if (k == 5u) {\n" ++
  "    if (lk_unbox(lk_induct_val_nparams(ov)) != lk_unbox(lk_induct_val_nparams(uv)) ||\n" ++
  "        lk_unbox(lk_induct_val_nindices(ov)) != lk_unbox(lk_induct_val_nindices(uv)) ||\n" ++
  "        lk_unbox(lk_induct_val_nnested(ov)) != lk_unbox(lk_induct_val_nnested(uv)) ||\n" ++
  "        lk_induct_val_is_rec(ov) != lk_induct_val_is_rec(uv) ||\n" ++
  "        lk_induct_val_is_unsafe(ov) != lk_induct_val_is_unsafe(uv) ||\n" ++
  "        lk_induct_val_is_impredicative(ov) != lk_induct_val_is_impredicative(uv) ||\n" ++
  "        lk_induct_val_is_k(ov) != lk_induct_val_is_k(uv) ||\n" ++
  "        lk_induct_val_has_projections(ov) != lk_induct_val_has_projections(uv) ||\n" ++
  "        lk_induct_val_has_eta(ov) != lk_induct_val_has_eta(uv) ||\n" ++
  "        lk_induct_val_has_large_elim(ov) != lk_induct_val_has_large_elim(uv) ||\n" ++
  "        !cmp_name_list(lk_induct_val_all(ov), lk_induct_val_all(uv)) ||\n" ++
  "        !cmp_name_list(lk_induct_val_ctors(ov), lk_induct_val_ctors(uv))) {\n" ++
  "      fprintf(stderr, \"[%s] InductiveVal field/flag mismatch\\n\", label); return 0;\n" ++
  "    }\n" ++
  "  } else if (k == 6u) {\n" ++
  "    if (lk_name_eq(0ULL, lk_ctor_val_induct(ov), lk_ctor_val_induct(uv)) != 1u ||\n" ++
  "        lk_unbox(lk_ctor_val_cidx(ov)) != lk_unbox(lk_ctor_val_cidx(uv)) ||\n" ++
  "        lk_unbox(lk_ctor_val_nparams(ov)) != lk_unbox(lk_ctor_val_nparams(uv)) ||\n" ++
  "        lk_unbox(lk_ctor_val_nfields(ov)) != lk_unbox(lk_ctor_val_nfields(uv)) ||\n" ++
  "        lk_ctor_val_is_unsafe(ov) != lk_ctor_val_is_unsafe(uv)) {\n" ++
  "      fprintf(stderr, \"[%s] ConstructorVal field/flag mismatch\\n\", label); return 0;\n" ++
  "    }\n" ++
  "  } else if (k == 7u) {\n" ++
  "    if (lk_unbox(lk_rec_val_nparams(ov)) != lk_unbox(lk_rec_val_nparams(uv)) ||\n" ++
  "        lk_unbox(lk_rec_val_nindices(ov)) != lk_unbox(lk_rec_val_nindices(uv)) ||\n" ++
  "        lk_unbox(lk_rec_val_nmotives(ov)) != lk_unbox(lk_rec_val_nmotives(uv)) ||\n" ++
  "        lk_unbox(lk_rec_val_nminors(ov)) != lk_unbox(lk_rec_val_nminors(uv)) ||\n" ++
  "        lk_rec_val_k(ov) != lk_rec_val_k(uv) ||\n" ++
  "        lk_rec_val_is_unsafe(ov) != lk_rec_val_is_unsafe(uv) ||\n" ++
  "        !cmp_name_list(lk_rec_val_all(ov), lk_rec_val_all(uv))) {\n" ++
  "      fprintf(stderr, \"[%s] RecursorVal field/flag mismatch\\n\", label); return 0;\n" ++
  "    }\n" ++
  "    uint64_t r1 = lk_rec_val_rules(ov), r2 = lk_rec_val_rules(uv);\n" ++
  "    while ((r1 & 1ULL) == 0ULL && (r2 & 1ULL) == 0ULL) {\n" ++
  "      uint64_t x1 = lk_ctor_get(r1, 0u), x2 = lk_ctor_get(r2, 0u);\n" ++
  "      if (lk_name_eq(0ULL, lk_rec_rule_ctor(x1), lk_rec_rule_ctor(x2)) != 1u ||\n" ++
  "          lk_unbox(lk_rec_rule_nfields(x1)) != lk_unbox(lk_rec_rule_nfields(x2)) ||\n" ++
  "          lk_expr_equal(g_rt, 0ULL, lk_rec_rule_rhs(x1), lk_rec_rule_rhs(x2)) != 1u) {\n" ++
  "        fprintf(stderr, \"[%s] RecursorRule mismatch\\n\", label); return 0;\n" ++
  "      }\n" ++
  "      r1 = lk_ctor_get(r1, 1u); r2 = lk_ctor_get(r2, 1u);\n" ++
  "    }\n" ++
  "    if ((r1 & 1ULL) == 0ULL || (r2 & 1ULL) == 0ULL) {\n" ++
  "      fprintf(stderr, \"[%s] RecursorRule count mismatch\\n\", label); return 0;\n" ++
  "    }\n" ++
  "  }\n" ++
  "  return 1;\n" ++
  "}\n"

private def lk3bLiveOraclePart3 : String :=
  "/* Differential runner: runs BOTH `lk_env_add_inductive` AND upstream `lean_add_decl`! */\n" ++
  "static int check_positive(const char *label, uint64_t env, lean_object **kenv_p,\n" ++
  "    uint64_t ops, uint64_t decl, const char **names, size_t nnames) {\n" ++
  "  lean_object *ldecl = c0_to_lean(decl);\n" ++
  "  lean_inc(*kenv_p);\n" ++
  "  lean_object *up_res = lean_add_decl(*kenv_p, 0, 0, ldecl, lean_box(0));\n" ++
  "  lean_dec(ldecl);\n" ++
  "  if (lean_obj_tag(up_res) != 1u) {\n" ++
  "    fprintf(stderr, \"[%s] upstream rejected positive test!\\n\", label);\n" ++
  "    lean_dec(up_res); return 0;\n" ++
  "  }\n" ++
  "  lean_object *next_kenv = lean_ctor_get(up_res, 0);\n" ++
  "  lean_inc(next_kenv);\n" ++
  "  lean_dec(up_res);\n" ++
  "  uint32_t rc = lk_env_add_inductive(g_rt, 0ULL, env, decl, ops);\n" ++
  "  if (rc != 0u) {\n" ++
  "    fprintf(stderr, \"[%s] ours rejected positive test with rc=%u\\n\", label, rc);\n" ++
  "    lean_dec(next_kenv); return 0;\n" ++
  "  }\n" ++
  "  for (size_t i = 0; i < nnames; i++) {\n" ++
  "    const char *dot = strchr(names[i], '.');\n" ++
  "    uint64_t nm = 0ULL;\n" ++
  "    if (!dot) {\n" ++
  "      nm = n1(names[i]);\n" ++
  "    } else {\n" ++
  "      char buf[64]; size_t k = (size_t)(dot - names[i]);\n" ++
  "      memcpy(buf, names[i], k); buf[k] = 0;\n" ++
  "      nm = n2(buf, dot + 1);\n" ++
  "    }\n" ++
  "    uint64_t ours = lk_env_find(0ULL, env, nm);\n" ++
  "    lean_inc(next_kenv);\n" ++
  "    lean_object *opt = lean_environment_find(next_kenv, c0_to_lean(nm));\n" ++
  "    if (lean_is_scalar(opt)) {\n" ++
  "      fprintf(stderr, \"[%s] upstream missing %s\\n\", label, names[i]);\n" ++
  "      lk_dec(g_rt, nm); lean_dec(next_kenv); return 0;\n" ++
  "    }\n" ++
  "    uint64_t up_ci = lk_up_import_obj(g_rt, p2u(lean_ctor_get(opt, 0)));\n" ++
  "    lean_dec(opt);\n" ++
  "    int ok = cmp_cinfo_exact(names[i], ours, up_ci);\n" ++
  "    lk_dec(g_rt, up_ci); lk_dec(g_rt, nm);\n" ++
  "    if (!ok) { lean_dec(next_kenv); return 0; }\n" ++
  "  }\n" ++
  "  lean_dec(*kenv_p);\n" ++
  "  *kenv_p = next_kenv;\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "static int check_negative(const char *label, uint64_t env, lean_object *kenv,\n" ++
  "    uint64_t ops, uint64_t decl, uint32_t expected_rc) {\n" ++
  "  uint64_t len0 = lk_env_len(env);\n" ++
  "  uint64_t live0 = rt_live(g_rt);\n" ++
  "  lean_object *ldecl = c0_to_lean(decl);\n" ++
  "  lean_inc(kenv);\n" ++
  "  lean_object *up_res = lean_add_decl(kenv, 0, 0, ldecl, lean_box(0));\n" ++
  "  lean_dec(ldecl);\n" ++
  "  if (lean_obj_tag(up_res) != 0u) {\n" ++
  "    fprintf(stderr, \"[%s] upstream ACCEPTED hostile test!\\n\", label);\n" ++
  "    lean_dec(up_res); return 0;\n" ++
  "  }\n" ++
  "  lean_dec(up_res);\n" ++
  "  uint32_t rc = lk_env_add_inductive(g_rt, 0ULL, env, decl, ops);\n" ++
  "  if (rc == 0u || (expected_rc != 0u && rc != expected_rc)) {\n" ++
  "    fprintf(stderr, \"[%s] bad rc=%u expected=%u\\n\", label, rc, expected_rc);\n" ++
  "    return 0;\n" ++
  "  }\n" ++
  "  if (lk_env_len(env) != len0) {\n" ++
  "    fprintf(stderr, \"[%s] env mutated! len=%llu vs %llu\\n\", label,\n" ++
  "      (unsigned long long)lk_env_len(env), (unsigned long long)len0); return 0;\n" ++
  "  }\n" ++
  "  if (rt_live(g_rt) != live0) {\n" ++
  "    fprintf(stderr, \"[%s] leaked objs on reject: %llu vs %llu\\n\", label,\n" ++
  "      (unsigned long long)rt_live(g_rt), (unsigned long long)live0); return 0;\n" ++
  "  }\n" ++
  "  return 1;\n" ++
  "}\n"

private def lk3bLiveOraclePart4 : String :=
  "/* Positive suite A: False..Or (12 core prelude inductives, 4.38.0 flags) */\n" ++
  "static int run_positive_suite_a(uint64_t env, lean_object **kp, uint64_t ops) {\n" ++
  "  uint64_t d;\n" ++
  "  /* 1. False : Prop (hasLargeElim=1 => 0x10u) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"False\"), eSort(l0()),\n" ++
  "      lk_list_nil(), 0x10u), lk_list_nil()), 0u);\n" ++
  "  const char *ns1[] = {\"False\", \"False.rec\"};\n" ++
  "  if (!check_positive(\"False\", env, kp, ops, d, ns1, 2)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 2. True : Prop (isK|hasProjs|hasEta|hasLargeElim => 0x1eu) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"True\"), eSort(l0()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"True\", \"intro\"), eConst0(\"True\")),\n" ++
  "        lk_list_nil()), 0x1eu), lk_list_nil()), 0u);\n" ++
  "  const char *ns2[] = {\"True\", \"True.intro\", \"True.rec\"};\n" ++
  "  if (!check_positive(\"True\", env, kp, ops, d, ns2, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 3. Eq.{u} {α : Sort u} (a : α) : α -> Prop (isK|hasLargeElim => 0x12u) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(2ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Eq\"),\n" ++
  "      ePi(\"a\", eSort(lp(\"u\")), ePi(\"x\", eBVar(0),\n" ++
  "        eArr(eBVar(1), eSort(l0())), 0u), 1u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Eq\", \"refl\"),\n" ++
  "        ePi(\"a\", eSort(lp(\"u\")), ePi(\"x\", eBVar(0),\n" ++
  "          eApp(eApp(eApp(eConst1(\"Eq\", lp(\"u\")), eBVar(1)),\n" ++
  "            eBVar(0)), eBVar(0)), 0u), 1u)),\n" ++
  "        lk_list_nil()), 0x12u), lk_list_nil()), 0u);\n" ++
  "  const char *ns3[] = {\"Eq\", \"Eq.refl\", \"Eq.rec\"};\n" ++
  "  if (!check_positive(\"Eq\", env, kp, ops, d, ns3, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 4. PUnit.{u} : Sort u (hasProjs|hasEta|hasLargeElim => 0x1cu) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"PUnit\"), eSort(lp(\"u\")),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"PUnit\", \"unit\"),\n" ++
  "        eConst1(\"PUnit\", lp(\"u\"))), lk_list_nil()), 0x1cu), lk_list_nil()), 0u);\n" ++
  "  const char *ns4[] = {\"PUnit\", \"PUnit.unit\", \"PUnit.rec\"};\n" ++
  "  if (!check_positive(\"PUnit\", env, kp, ops, d, ns4, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 5. Bool : Type (hasLargeElim => 0x10u) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Bool\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Bool\", \"false\"), eConst0(\"Bool\")),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Bool\", \"true\"), eConst0(\"Bool\")),\n" ++
  "        lk_list_nil())), 0x10u), lk_list_nil()), 0u);\n" ++
  "  const char *ns5[] = {\"Bool\", \"Bool.false\", \"Bool.true\", \"Bool.rec\"};\n" ++
  "  if (!check_positive(\"Bool\", env, kp, ops, d, ns5, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 6. Nat : Type (hasLargeElim => 0x10u) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Nat\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Nat\", \"zero\"), eConst0(\"Nat\")),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Nat\", \"succ\"),\n" ++
  "        ePi(\"n\", eConst0(\"Nat\"), eConst0(\"Nat\"), 0u)), lk_list_nil())), 0x10u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  const char *ns6[] = {\"Nat\", \"Nat.zero\", \"Nat.succ\", \"Nat.rec\"};\n" ++
  "  if (!check_positive(\"Nat\", env, kp, ops, d, ns6, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 7. Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v) (0x1cu) */\n" ++
  "  uint64_t luv1 = lk_level_mk_succ(g_rt, lmax(lp(\"u\"), lp(\"v\")));\n" ++
  "  uint64_t lu1 = lk_level_mk_succ(g_rt, lp(\"u\"));\n" ++
  "  uint64_t lv1 = lk_level_mk_succ(g_rt, lp(\"v\"));\n" ++
  "  lk_inc(lu1); lk_inc(lv1);\n" ++
  "  uint64_t lps_uv = lk_list_cons(g_rt, n1(\"u\"),\n" ++
  "    lk_list_cons(g_rt, n1(\"v\"), lk_list_nil()));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lps_uv, lk_box(2ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Prod\"),\n" ++
  "      ePi(\"a\", eSort(lu1), ePi(\"b\", eSort(lv1), eSort(luv1), 0u), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Prod\", \"mk\"),\n" ++
  "        ePi(\"a\", eSort(lu1), ePi(\"b\", eSort(lv1), ePi(\"fst\", eBVar(1),\n" ++
  "          ePi(\"snd\", eBVar(1), eApp(eApp(eConst2(\"Prod\", lp(\"u\"), lp(\"v\")),\n" ++
  "            eBVar(3)), eBVar(2)), 0u), 0u), 0u), 0u)),\n" ++
  "        lk_list_nil()), 0x1cu), lk_list_nil()), 0u);\n" ++
  "  const char *ns7[] = {\"Prod\", \"Prod.mk\", \"Prod.rec\"};\n" ++
  "  if (!check_positive(\"Prod\", env, kp, ops, d, ns7, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 8. List.{u} (α : Type u) : Type u (hasLargeElim => 0x10u) */\n" ++
  "  uint64_t tu = lk_level_mk_succ(g_rt, lp(\"u\"));\n" ++
  "  lk_inc(tu); lk_inc(tu); lk_inc(tu); lk_inc(tu);\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(1ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"List\"),\n" ++
  "      ePi(\"a\", eSort(tu), eSort(tu), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"List\", \"nil\"),\n" ++
  "        ePi(\"a\", eSort(tu), eApp(eConst1(\"List\", lp(\"u\")), eBVar(0)), 0u)),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"List\", \"cons\"),\n" ++
  "        ePi(\"a\", eSort(tu), ePi(\"head\", eBVar(0),\n" ++
  "          ePi(\"tail\", eApp(eConst1(\"List\", lp(\"u\")), eBVar(1)),\n" ++
  "            eApp(eConst1(\"List\", lp(\"u\")), eBVar(2)), 0u), 0u), 0u)),\n" ++
  "        lk_list_nil())), 0x10u), lk_list_nil()), 0u);\n" ++
  "  lk_dec(g_rt, tu);\n" ++
  "  const char *ns8[] = {\"List\", \"List.nil\", \"List.cons\", \"List.rec\"};\n" ++
  "  if (!check_positive(\"List\", env, kp, ops, d, ns8, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 9. Option.{u} (α : Type u) : Type u (hasLargeElim => 0x10u) */\n" ++
  "  tu = lk_level_mk_succ(g_rt, lp(\"u\"));\n" ++
  "  lk_inc(tu); lk_inc(tu); lk_inc(tu); lk_inc(tu);\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(1ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Option\"),\n" ++
  "      ePi(\"a\", eSort(tu), eSort(tu), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Option\", \"none\"),\n" ++
  "        ePi(\"a\", eSort(tu), eApp(eConst1(\"Option\", lp(\"u\")), eBVar(0)), 0u)),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Option\", \"some\"),\n" ++
  "        ePi(\"a\", eSort(tu), ePi(\"val\", eBVar(0),\n" ++
  "          eApp(eConst1(\"Option\", lp(\"u\")), eBVar(1)), 0u), 0u)),\n" ++
  "        lk_list_nil())), 0x10u), lk_list_nil()), 0u);\n" ++
  "  lk_dec(g_rt, tu);\n" ++
  "  const char *ns9[] = {\"Option\", \"Option.none\", \"Option.some\", \"Option.rec\"};\n" ++
  "  if (!check_positive(\"Option\", env, kp, ops, d, ns9, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 10. Sigma.{u, v} {α : Type u} (β : α -> Type v) : Type (max u v) (0x1cu) */\n" ++
  "  uint64_t su1 = lk_level_mk_succ(g_rt, lp(\"u\"));\n" ++
  "  uint64_t sv1 = lk_level_mk_succ(g_rt, lp(\"v\"));\n" ++
  "  uint64_t suv = lk_level_mk_succ(g_rt, lmax(lp(\"u\"), lp(\"v\")));\n" ++
  "  lk_inc(su1); lk_inc(sv1);\n" ++
  "  lps_uv = lk_list_cons(g_rt, n1(\"u\"), lk_list_cons(g_rt, n1(\"v\"), lk_list_nil()));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lps_uv, lk_box(2ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Sigma\"),\n" ++
  "      ePi(\"a\", eSort(su1), ePi(\"b\", eArr(eBVar(0), eSort(sv1)), eSort(suv), 0u), 1u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Sigma\", \"mk\"),\n" ++
  "        ePi(\"a\", eSort(su1), ePi(\"b\", eArr(eBVar(0), eSort(sv1)),\n" ++
  "          ePi(\"fst\", eBVar(1), ePi(\"snd\", eApp(eBVar(1), eBVar(0)),\n" ++
  "            eApp(eApp(eConst2(\"Sigma\", lp(\"u\"), lp(\"v\")), eBVar(3)), eBVar(2)),\n" ++
  "            0u), 0u), 0u), 1u)), lk_list_nil()), 0x1cu), lk_list_nil()), 0u);\n" ++
  "  const char *ns10[] = {\"Sigma\", \"Sigma.mk\", \"Sigma.rec\"};\n" ++
  "  if (!check_positive(\"Sigma\", env, kp, ops, d, ns10, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 11. Exists.{u} {α : Sort u} (p : α -> Prop) : Prop (isImpredicative => 0x01u) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(2ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Exists\"),\n" ++
  "      ePi(\"a\", eSort(lp(\"u\")),\n" ++
  "        ePi(\"p\", eArr(eBVar(0), eSort(l0())), eSort(l0()), 0u), 1u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Exists\", \"intro\"),\n" ++
  "        ePi(\"a\", eSort(lp(\"u\")), ePi(\"p\", eArr(eBVar(0), eSort(l0())),\n" ++
  "          ePi(\"w\", eBVar(1), ePi(\"h\", eApp(eBVar(1), eBVar(0)),\n" ++
  "            eApp(eApp(eConst1(\"Exists\", lp(\"u\")), eBVar(3)), eBVar(2)),\n" ++
  "            0u), 0u), 0u), 1u)), lk_list_nil()), 0x01u), lk_list_nil()), 0u);\n" ++
  "  const char *ns11[] = {\"Exists\", \"Exists.intro\", \"Exists.rec\"};\n" ++
  "  if (!check_positive(\"Exists\", env, kp, ops, d, ns11, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 12. Or (a b : Prop) : Prop (all 5 flags 0u => Prop-only elim, empty rules) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(2ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Or\"),\n" ++
  "      ePi(\"a\", eSort(l0()), ePi(\"b\", eSort(l0()), eSort(l0()), 0u), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Or\", \"inl\"),\n" ++
  "        ePi(\"a\", eSort(l0()), ePi(\"b\", eSort(l0()), ePi(\"h\", eBVar(1),\n" ++
  "          eApp(eApp(eConst0(\"Or\"), eBVar(2)), eBVar(1)), 0u), 0u), 0u)),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Or\", \"inr\"),\n" ++
  "        ePi(\"a\", eSort(l0()), ePi(\"b\", eSort(l0()), ePi(\"h\", eBVar(0),\n" ++
  "          eApp(eApp(eConst0(\"Or\"), eBVar(2)), eBVar(1)), 0u), 0u), 0u)),\n" ++
  "        lk_list_nil())), 0x00u), lk_list_nil()), 0u);\n" ++
  "  const char *ns12[] = {\"Or\", \"Or.inl\", \"Or.inr\", \"Or.rec\"};\n" ++
  "  if (!check_positive(\"Or\", env, kp, ops, d, ns12, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  return 1;\n" ++
  "}\n"

private def lk3bLiveOraclePart5 : String :=
  "/* Positive suite B: Acc, mutual Even/Odd, WideTree, RoseTree, PRose, Array+Tree2 */\n" ++
  "static int run_positive_suite_b(uint64_t env, lean_object **kp, uint64_t ops) {\n" ++
  "  uint64_t d;\n" ++
  "  /* 13. Acc.{u} {α : Sort u} (r : α -> α -> Prop) : α -> Prop (0x01u in 4.38.0!) */\n" ++
  "  uint64_t acc_ret_y = eApp(eApp(eApp(eConst1(\"Acc\", lp(\"u\")), eBVar(4)),\n" ++
  "    eBVar(3)), eBVar(1));\n" ++
  "  uint64_t acc_ret_x = eApp(eApp(eApp(eConst1(\"Acc\", lp(\"u\")), eBVar(3)),\n" ++
  "    eBVar(2)), eBVar(1));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(2ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Acc\"),\n" ++
  "      ePi(\"a\", eSort(lp(\"u\")), ePi(\"r\", eArr(eBVar(0), eArr(eBVar(1), eSort(l0()))),\n" ++
  "        eArr(eBVar(1), eSort(l0())), 0u), 1u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Acc\", \"intro\"),\n" ++
  "        ePi(\"a\", eSort(lp(\"u\")),\n" ++
  "          ePi(\"r\", eArr(eBVar(0), eArr(eBVar(1), eSort(l0()))),\n" ++
  "          ePi(\"x\", eBVar(1),\n" ++
  "            ePi(\"h\", ePi(\"y\", eBVar(2),\n" ++
  "              eArr(eApp(eApp(eBVar(2), eBVar(0)), eBVar(1)), acc_ret_y), 0u),\n" ++
  "              acc_ret_x, 0u), 0u), 0u), 1u)), lk_list_nil()), 0x01u), lk_list_nil()), 0u);\n" ++
  "  const char *ns13[] = {\"Acc\", \"Acc.intro\", \"Acc.rec\"};\n" ++
  "  if (!check_positive(\"Acc\", env, kp, ops, d, ns13, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 14. Mutual Even / Odd : Nat -> Prop (n : Nat field => isImpredicative 0x01u!) */\n" ++
  "  uint64_t natZero = lk_expr_mk_const(g_rt, n2(\"Nat\", \"zero\"), lk_list_nil());\n" ++
  "  uint64_t natSucc = lk_expr_mk_const(g_rt, n2(\"Nat\", \"succ\"), lk_list_nil());\n" ++
  "  lk_inc(natSucc);\n" ++
  "  uint64_t itEven = lk_indtype_mk_flags(g_rt, n1(\"Even\"),\n" ++
  "    eArr(eConst0(\"Nat\"), eSort(l0())),\n" ++
  "    lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Even\", \"zero\"),\n" ++
  "      eApp(eConst0(\"Even\"), natZero)),\n" ++
  "    lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Even\", \"succ\"),\n" ++
  "      ePi(\"n\", eConst0(\"Nat\"), eArr(eApp(eConst0(\"Odd\"), eBVar(0)),\n" ++
  "        eApp(eConst0(\"Even\"), eApp(natSucc, eBVar(1)))), 0u)), lk_list_nil())), 0x01u);\n" ++
  "  uint64_t itOdd = lk_indtype_mk_flags(g_rt, n1(\"Odd\"),\n" ++
  "    eArr(eConst0(\"Nat\"), eSort(l0())),\n" ++
  "    lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Odd\", \"succ\"),\n" ++
  "      ePi(\"n\", eConst0(\"Nat\"), eArr(eApp(eConst0(\"Even\"), eBVar(0)),\n" ++
  "        eApp(eConst0(\"Odd\"), eApp(natSucc, eBVar(1)))), 0u)), lk_list_nil()), 0x01u);\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, itEven, lk_list_cons(g_rt, itOdd, lk_list_nil())), 0u);\n" ++
  "  const char *ns14[] = {\"Even\", \"Even.zero\", \"Even.succ\", \"Even.rec\",\n" ++
  "                        \"Odd\", \"Odd.succ\", \"Odd.rec\"};\n" ++
  "  if (!check_positive(\"EvenOdd\", env, kp, ops, d, ns14, 7)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 15. WideTree : Type (hasLargeElim => 0x10u) */\n" ++
  "  uint64_t wtLeaf = lk_ctor_decl_mk(g_rt, n2(\"WideTree\", \"leaf\"),\n" ++
  "    eConst0(\"WideTree\"));\n" ++
  "  uint64_t wtNode = lk_ctor_decl_mk(g_rt, n2(\"WideTree\", \"node\"),\n" ++
  "    ePi(\"f\", eArr(eConst0(\"Nat\"), eConst0(\"WideTree\")), eConst0(\"WideTree\"), 0u));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"WideTree\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, wtLeaf, lk_list_cons(g_rt, wtNode, lk_list_nil())), 0x10u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  const char *ns15[] = {\"WideTree\", \"WideTree.leaf\",\n" ++
  "                        \"WideTree.node\", \"WideTree.rec\"};\n" ++
  "  if (!check_positive(\"WideTree\", env, kp, ops, d, ns15, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 16. Nested RoseTree : Type (hasProjs|hasLargeElim => 0x14u, hasEta=0 rec!) */\n" ++
  "  uint64_t rtArg = eApp(eConst1(\"List\", l0()), eConst0(\"RoseTree\"));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"RoseTree\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"RoseTree\", \"mk\"),\n" ++
  "        ePi(\"cs\", rtArg, eConst0(\"RoseTree\"), 0u)),\n" ++
  "      lk_list_nil()), 0x14u), lk_list_nil()), 0u);\n" ++
  "  const char *ns16[] = {\"RoseTree\", \"RoseTree.mk\",\n" ++
  "                        \"RoseTree.rec\", \"RoseTree.rec_1\"};\n" ++
  "  if (!check_positive(\"RoseTree\", env, kp, ops, d, ns16, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 16b. Parameterized Nested PRose (α : Type) : Type (0x14u) */\n" ++
  "  uint64_t prList = eApp(eConst1(\"List\", l0()), eApp(eConst0(\"PRose\"), eBVar(1)));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(1ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"PRose\"),\n" ++
  "      ePi(\"a\", eSort(l1()), eSort(l1()), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"PRose\", \"mk\"),\n" ++
  "        ePi(\"a\", eSort(l1()), ePi(\"v\", eBVar(0),\n" ++
  "          ePi(\"cs\", prList, eApp(eConst0(\"PRose\"), eBVar(2)), 0u), 0u), 0u)),\n" ++
  "        lk_list_nil()), 0x14u), lk_list_nil()), 0u);\n" ++
  "  const char *ns16b[] = {\"PRose\", \"PRose.mk\", \"PRose.rec\", \"PRose.rec_1\"};\n" ++
  "  if (!check_positive(\"PRose\", env, kp, ops, d, ns16b, 4)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* 17. Array.{u} (0x1cu) + Double-Nested Tree2 (0x14u, nnested = 2!) */\n" ++
  "  uint64_t tu = lk_level_mk_succ(g_rt, lp(\"u\"));\n" ++
  "  lk_inc(tu); lk_inc(tu); lk_inc(tu);\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_cons(g_rt, n1(\"u\"), lk_list_nil()), lk_box(1ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Array\"),\n" ++
  "      ePi(\"a\", eSort(tu), eSort(tu), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Array\", \"mk\"),\n" ++
  "        ePi(\"a\", eSort(tu), ePi(\"toList\", eApp(eConst1(\"List\", lp(\"u\")), eBVar(0)),\n" ++
  "          eApp(eConst1(\"Array\", lp(\"u\")), eBVar(1)), 0u), 0u)), lk_list_nil()), 0x1cu),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  lk_dec(g_rt, tu);\n" ++
  "  const char *nsArr[] = {\"Array\", \"Array.mk\", \"Array.rec\"};\n" ++
  "  if (!check_positive(\"Array\", env, kp, ops, d, nsArr, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"Tree2\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"Tree2\", \"mk\"),\n" ++
  "        ePi(\"cs\", eApp(eConst1(\"Array\", l0()), eConst0(\"Tree2\")),\n" ++
  "          eConst0(\"Tree2\"), 0u)), lk_list_nil()), 0x14u), lk_list_nil()), 0u);\n" ++
  "  const char *ns17[] = {\"Tree2\", \"Tree2.mk\", \"Tree2.rec\",\n" ++
  "                        \"Tree2.rec_1\", \"Tree2.rec_2\"};\n" ++
  "  if (!check_positive(\"Tree2\", env, kp, ops, d, ns17, 5)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  return 1;\n" ++
  "}\n"

private def lk3bLiveOraclePart6 : String :=
  "/* All 13 hostile negative cases + unsafe positivity bypass parity! */\n" ++
  "static int run_negative_and_unsafe_suite(uint64_t env, lean_object **kp, uint64_t ops) {\n" ++
  "  uint64_t d;\n" ++
  "  /* N1. Non-positive safe: (BadNeg -> False) -> BadNeg */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadNeg\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadNeg\", \"mk\"),\n" ++
  "        eArr(eArr(eConst0(\"BadNeg\"), eConst0(\"False\")), eConst0(\"BadNeg\"))),\n" ++
  "        lk_list_nil()), 0x10u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadNeg_safe\", env, *kp, ops, d, 12u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N2. Index occurrence (Lean4 issue 2125): BadIdx : Prop -> Prop */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadIdx\"),\n" ++
  "      eArr(eSort(l0()), eSort(l0())),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadIdx\", \"mk\"),\n" ++
  "        eApp(eConst0(\"BadIdx\"), eApp(eConst0(\"BadIdx\"), eConst0(\"True\")))),\n" ++
  "        lk_list_nil()), 0x00u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadIdx_2125\", env, *kp, ops, d, 13u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N3. Non-uniform param: BadUnif (α : Type) : Type, mk : ∀ α, BadUnif Nat */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(1ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadUnif\"),\n" ++
  "      ePi(\"a\", eSort(l1()), eSort(l1()), 0u),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadUnif\", \"mk\"),\n" ++
  "        ePi(\"a\", eSort(l1()), eApp(eConst0(\"BadUnif\"), eConst0(\"Nat\")), 0u)),\n" ++
  "        lk_list_nil()), 0x10u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadUnif\", env, *kp, ops, d, 7u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N4a. Universe too big: BadUniv : Type 0, mk : Type 0 -> BadUniv */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadUniv\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadUniv\", \"mk\"),\n" ++
  "        eArr(eSort(l1()), eConst0(\"BadUniv\"))), lk_list_nil()), 0x10u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadUnivTooBig\", env, *kp, ops, d, 11u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N4b. Undefined universe param: BadUndef : Sort v with lparams=[] */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadUndef\"), eSort(lp(\"v\")),\n" ++
  "      lk_list_nil(), 0x10u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadUndefUniv\", env, *kp, ops, d, 14u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N5. `_nested` prefix injection (`Const` AND `Proj`) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadNest\"), eSort(l0()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadNest\", \"mk\"),\n" ++
  "        eArr(lk_expr_mk_const(g_rt, n2(\"_nested\", \"List_1\"), lk_list_nil()),\n" ++
  "          eConst0(\"BadNest\"))), lk_list_nil()), 0x00u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadNestConst\", env, *kp, ops, d, 6u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  uint64_t npProj = lk_expr_mk_proj(g_rt, n2(\"_nested\", \"P_1\"),\n" ++
  "    lk_box(0ULL), eConst0(\"True\"));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadNestP\"), eSort(l0()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadNestP\", \"mk\"),\n" ++
  "        eArr(npProj, eConst0(\"BadNestP\"))), lk_list_nil()), 0x00u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadNestProj\", env, *kp, ops, d, 6u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N6. Nested inductive with loose bvars in Ds */\n" ++
  "  uint64_t lamConst = lk_expr_mk_lam(g_rt, n1(\"_\"), eConst0(\"Nat\"),\n" ++
  "    eConst0(\"BadLoose\"), 0u);\n" ++
  "  uint64_t badLooseArg = eApp(eConst1(\"List\", l0()), eApp(lamConst, eBVar(0)));\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadLoose\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadLoose\", \"mk\"),\n" ++
  "        ePi(\"n\", eConst0(\"Nat\"), eArr(badLooseArg, eConst0(\"BadLoose\")), 0u)),\n" ++
  "        lk_list_nil()), 0x10u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadLooseNested\", env, *kp, ops, d, 16u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N8. 4.38.0 soundness: Prop struct (impred=0, hasLargeElim=1) with Nat field! */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadPropStruct\"), eSort(l0()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadPropStruct\", \"mk\"),\n" ++
  "        eArr(eConst0(\"Nat\"), eConst0(\"BadPropStruct\"))), lk_list_nil()), 0x1cu),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadPropStructNat\", env, *kp, ops, d, 11u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N9. 4.38.0 flag check: recursive type cannot have hasEta=1 */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadRecEta\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadRecEta\", \"mk\"),\n" ++
  "        eArr(eConst0(\"BadRecEta\"), eConst0(\"BadRecEta\"))), lk_list_nil()), 0x1cu),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadRecEta\", env, *kp, ops, d, 18u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N10. 4.38.0 flag check: isK=1 rejected when ctor has non-param arg */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadKArg\"), eSort(l0()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"BadKArg\", \"mk\"),\n" ++
  "        eArr(eConst0(\"True\"), eConst0(\"BadKArg\"))), lk_list_nil()), 0x12u),\n" ++
  "      lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadKWithArg\", env, *kp, ops, d, 18u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N11. 4.38.0 flag check: isImpredicative=1 rejected for Type */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadImpred\"), eSort(l1()),\n" ++
  "      lk_list_nil(), 0x01u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadImpredType\", env, *kp, ops, d, 18u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N12. 4.38.0 precheck: loose bvar in inductive type */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"BadLooseTop\"), eBVar(0),\n" ++
  "      lk_list_nil(), 0x00u), lk_list_nil()), 0u);\n" ++
  "  if (!check_negative(\"BadLooseBVar\", env, *kp, ops, d, 19u)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  /* N7. Unsafe inductive SKIPS positivity (must succeed identically to upstream!) */\n" ++
  "  d = lk_decl_mk_induct(g_rt, lk_list_nil(), lk_box(0ULL),\n" ++
  "    lk_list_cons(g_rt, lk_indtype_mk_flags(g_rt, n1(\"UnsafeBad\"), eSort(l1()),\n" ++
  "      lk_list_cons(g_rt, lk_ctor_decl_mk(g_rt, n2(\"UnsafeBad\", \"mk\"),\n" ++
  "        eArr(eArr(eConst0(\"UnsafeBad\"), eConst0(\"False\")), eConst0(\"UnsafeBad\"))),\n" ++
  "        lk_list_nil()), 0x14u), lk_list_nil()), 1u);\n" ++
  "  const char *nsU[] = {\"UnsafeBad\", \"UnsafeBad.mk\", \"UnsafeBad.rec\"};\n" ++
  "  if (!check_positive(\"UnsafeBad\", env, kp, ops, d, nsU, 3)) return 0;\n" ++
  "  lk_dec(g_rt, d);\n" ++
  "  return 1;\n" ++
  "}\n\n" ++
  "int main(void) {\n" ++
  "  lean_initialize();\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  lean_object *eio = l_Lean_mkEmptyEnvironment(0u);\n" ++
  "  if (lean_obj_tag(eio) != 0) return 1;\n" ++
  "  g_empty_elab_env = lean_ctor_get(eio, 0);\n" ++
  "  lean_mark_persistent(g_empty_elab_env);\n" ++
  "  lean_inc(g_empty_elab_env);\n" ++
  "  lean_object *kenv = lean_elab_environment_to_kernel_env(g_empty_elab_env);\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  uint64_t arena = p2u(arena_words);\n" ++
  "  uint64_t rt = arena;\n" ++
  "  uint64_t env = arena + 2048ULL;\n" ++
  "  uint64_t ops = arena + 2176ULL;\n" ++
  "  g_rt = rt;\n" ++
  "  lk_rt_init(rt);\n" ++
  "  if (lk_rt_add_region(rt, arena + 8192ULL,\n" ++
  "        sizeof(arena_words) - 8192ULL) == 0ULL) return 2;\n" ++
  "  lk_env_init(env, 0u);\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 0ULL)  = (uint64_t)(uintptr_t)&live_whnf;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 8ULL)  = (uint64_t)(uintptr_t)&live_infer;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 16ULL) = (uint64_t)(uintptr_t)&live_check;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 24ULL) = (uint64_t)(uintptr_t)&live_ensure_sort;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 32ULL) = (uint64_t)(uintptr_t)&live_ensure_type;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 40ULL) = (uint64_t)(uintptr_t)&live_is_def_eq;\n" ++
  "  *(uint64_t *)(uintptr_t)(ops + 48ULL) = 0ULL;\n" ++
  "  if (!run_positive_suite_a(env, &kenv, ops)) return 10;\n" ++
  "  if (!run_positive_suite_b(env, &kenv, ops)) return 11;\n" ++
  "  if (!run_negative_and_unsafe_suite(env, &kenv, ops)) return 12;\n" ++
  "  /* Explicit 4.38.0 semantic flag sanity checks on our LkEnv results */\n" ++
  "  uint64_t qn, iv;\n" ++
  "  qn = n1(\"Eq\");\n" ++
  "  iv = lk_cinfo_val(lk_env_find(0ULL, env, qn));\n" ++
  "  if (lk_induct_val_is_k(iv) != 1u || lk_induct_val_has_large_elim(iv) != 1u ||\n" ++
  "      lk_induct_val_has_projections(iv) != 0u) return 19;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n2(\"Eq\", \"rec\");\n" ++
  "  if (lk_rec_val_k(lk_cinfo_val(lk_env_find(0ULL, env, qn))) != 1u ||\n" ++
  "      lk_list_len(lk_cinfo_lparams(lk_env_find(0ULL, env, qn))) != 2ULL) return 20;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n1(\"Prod\");\n" ++
  "  iv = lk_cinfo_val(lk_env_find(0ULL, env, qn));\n" ++
  "  if (lk_induct_val_has_projections(iv) != 1u || lk_induct_val_has_eta(iv) != 1u ||\n" ++
  "      lk_induct_val_has_large_elim(iv) != 1u) return 28;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n2(\"Exists\", \"rec\");\n" ++
  "  if (lk_list_len(lk_cinfo_lparams(lk_env_find(0ULL, env, qn))) != 1ULL ||\n" ++
  "      lk_list_len(lk_rec_val_rules(lk_cinfo_val(lk_env_find(0ULL, env, qn)))) != 0ULL)\n" ++
  "    return 21;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n2(\"Or\", \"rec\");\n" ++
  "  if (lk_list_len(lk_cinfo_lparams(lk_env_find(0ULL, env, qn))) != 0ULL ||\n" ++
  "      lk_list_len(lk_rec_val_rules(lk_cinfo_val(lk_env_find(0ULL, env, qn)))) != 0ULL)\n" ++
  "    return 22;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n1(\"Acc\");\n" ++
  "  iv = lk_cinfo_val(lk_env_find(0ULL, env, qn));\n" ++
  "  if (lk_induct_val_is_impredicative(iv) != 1u ||\n" ++
  "      lk_induct_val_has_large_elim(iv) != 0u) return 23;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n2(\"Acc\", \"rec\");\n" ++
  "  if (lk_list_len(lk_cinfo_lparams(lk_env_find(0ULL, env, qn))) != 1ULL ||\n" ++
  "      lk_list_len(lk_rec_val_rules(lk_cinfo_val(lk_env_find(0ULL, env, qn)))) != 0ULL)\n" ++
  "    return 24;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n2(\"Even\", \"rec\");\n" ++
  "  if (lk_list_len(lk_cinfo_lparams(lk_env_find(0ULL, env, qn))) != 0ULL) return 25;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n1(\"RoseTree\");\n" ++
  "  iv = lk_cinfo_val(lk_env_find(0ULL, env, qn));\n" ++
  "  if (lk_unbox(lk_induct_val_nnested(iv)) != 1ULL ||\n" ++
  "      lk_induct_val_has_projections(iv) != 1u || lk_induct_val_has_eta(iv) != 0u)\n" ++
  "    return 26;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  qn = n1(\"Tree2\");\n" ++
  "  iv = lk_cinfo_val(lk_env_find(0ULL, env, qn));\n" ++
  "  if (lk_unbox(lk_induct_val_nnested(iv)) != 2ULL ||\n" ++
  "      lk_induct_val_has_projections(iv) != 1u || lk_induct_val_has_eta(iv) != 0u)\n" ++
  "    return 27;\n" ++
  "  lk_dec(g_rt, qn);\n" ++
  "  lean_dec(kenv);\n" ++
  "  lk_env_destroy(rt, env);\n" ++
  "  uint64_t live_end = rt_live(rt);\n" ++
  "  if (live_end != 0ULL) {\n" ++
  "    fprintf(stderr, \"FAIL live_objs=%llu at teardown\\n\", (unsigned long long)live_end);\n" ++
  "    return 13;\n" ++
  "  }\n" ++
  "  lk_rt_destroy(rt);\n" ++
  "  printf(\"LK3B_LIVE_ORACLE_20_POS_13_NEG_LIVE_OBJS_0_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

private def lk3bLiveOracleDriver : String :=
  lk3bLiveOraclePart1 ++ "\n" ++ lk3bLiveOraclePart2 ++ "\n" ++
  lk3bLiveOraclePart3 ++ "\n" ++ lk3bLiveOraclePart4 ++ "\n" ++
  lk3bLiveOraclePart5 ++ "\n" ++ lk3bLiveOraclePart6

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
  let dir : System.FilePath := s!"/tmp/lk3b_ind_test_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk3b_test.h") hSrc
    IO.FS.writeFile (dir / "lk3b_test.c") cSrc
    IO.FS.writeFile (dir / "asan_driver.c") lk3bAsanDriver
    IO.FS.writeFile (dir / "live_oracle.c") lk3bLiveOracleDriver
    let asanBin := dir / "lk3b_c0_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk3b_test.c").toString, (dir / "asan_driver.c").toString
       , "-o", asanBin.toString ]
    let asanOut ← runCmdChecked asanBin.toString #[]
    if !asanOut.trimAscii.toString.endsWith "LK3B_C0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {asanOut}")
    let liveBin := dir / "lk3b_live_oracle"
    let _ ← runCmdChecked cc
      #[ "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime", "-I", leanIncDir
       , (dir / "lk3b_test.c").toString, (dir / "live_oracle.c").toString
       , "-L", leanLibDir, s!"-Wl,-rpath,{leanLibDir}", "-lleanshared"
       , "-o", liveBin.toString ]
    let liveOut ← runCmdChecked liveBin.toString #[]
    if !liveOut.trimAscii.toString.endsWith "LK3B_LIVE_ORACLE_20_POS_13_NEG_LIVE_OBJS_0_OK" then
      throw (IO.userError s!"unexpected live oracle output: {liveOut}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. `<= std3` Axiom Hygiene Audit -/

#assert_std3 lkIndMod_checkAcyclicTrie
#assert_std3 lkIndFullMod_checkAcyclicTrie
#assert_std3 lkInd_fns_wf
#assert_std3 lkIndNested_fns_wf

end LeanQbeTest.T.Lk3bInductiveTest
