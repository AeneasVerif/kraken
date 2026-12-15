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
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
meta import Lean
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

/-!
# Wave 4e Track E6 Single-File Native Kernel 4-Mode Test & Axiom Audit (`Lk4eSingleFileTest`)

Leaf verification suite (`0` `public import`, `0` hub imports, `0` ISA imports, `<= std3`):
1. **Structural & Zero-`UpstreamEnv` Guards**:
   - Confirms `lkSfFullMod` and `lkSfFullSwarMod` contain ZERO `lk_up_*` or
     `lk_env_{attach,detach}_upstream` functions, `0` `stackalloc`, `<= 6` param slots,
     `0` `.exit`, and clean `PrintC` C99 emission.
2. **4-Mode Live Execution** (`PrintC` C99 `-O2 -Wall -Wextra -Werror -fsanitize=address,undefined`,
   unfused `FastInterp.RB64`, fused `FastInterp.RB64`, AND `FlatInterpRo` `interpModuleRoFullAuto`):
   - `lk4e_sf_test_valid_and_forged`: checks a real 7-declaration single-file Lean program from
     empty `LkEnv` (`False`, `True`, `Bool`, `def idBool`, `def appIdBool`, `def idProp`,
     `thm idProp_true : idProp True := True.intro`) -> asserts `rc == 0`, then rejects forged
     `thm bad_false : False := True.intro` & ill-typed `def bad_bool : Bool := True.intro` ->
     asserts `rc != 0` AND `live_objs == 0`!
   - `lk4e_sf_test_upstream_and_arena`: tests local-only `LkEnv` ops, rejects non-null
     `env->upstream_env = 0x1234ULL` (`rc == 13u`), tests `lk_sf_check_arena_native` (`rc == 0`
     on valid slab, `rc == 15` on too-small slab), asserts `live_objs == 0`!
   - `lk4e_sf_test_mode_v_live_fire`: wires live `lean::AccelHooks` (`hooks != 0`, real 8-byte
     `callInd` callback) into `lk_sf_check_file_from_empty`, fires `lk_tc_unfold_definition` ->
     `lk_tc_accel_dispatch` -> `lk_cpp0_try_reduce_accel_gated` -> `callInd hooks->accel_cb`,
     accepts `thm idProp_true : idProp True := True.intro` with `rc == 0`, **`hooks->hits >= 1`**,
     AND `live_objs == 0`!
3. **Formal Soundness & Dual Non-Vacuity Witness Audit (`#assert_std3`)**:
   - Directly exercises `SingleFile.{Kernel,Wp,ByteSemBridge}` theorems and BOTH concrete
     non-vacuity witnesses (`nv_lkSingleFile_x64_both_witnesses_inhabited`,
     `nv_lkSingleFile_arm64_both_witnesses_inhabited`) under `#assert_std3`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4eSingleFileTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

/-! ## 1. Architecture-Isolation & Structural Zero-`UpstreamEnv` Guards -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4eSingleFileTest leaked arch imports: {arch.toList}"

#guard lkSfFullMod.fns.all Fn.noStackAlloc
#guard lkSfFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfFullMod.exits.isEmpty
#guard lkSfFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfFullSwarMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfFullSwarMod.exits.isEmpty
#guard lkSfFullMod.fns.all (fun f => !f.name.startsWith "lk_up_")
#guard lkSfFullMod.fns.all (fun f => f.name != "lk_env_attach_upstream")
#guard lkSfFullMod.fns.all (fun f => f.name != "lk_env_detach_upstream")
#guard (PrintC.ppTModule lkSfFullMod).isOk
#guard (PrintC.ppTHeader lkSfFullMod).isOk
#guard (PrintC.ppTModule lkSfFullSwarMod).isOk

/-! ## 2. Live Single-File Kernel Test Driver (`lk_cpp0!`, `0 stackalloc`, `<= 6` args) -/

lk_cpp0! lk4eSfTestDrv "
#include \"lk_single_file.hpp\"

extern \"C\" {
  u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 len);
  u64 lk_name_anon(void);
  u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_level_zero(void);
  u64 lk_level_mk_succ(LkRuntime *rt, u64 l);
  u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
  u64 lk_expr_mk_sort(LkRuntime *rt, u64 lv);
  u64 lk_expr_mk_const(LkRuntime *rt, u64 nm, u64 lvs);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 f, u64 a);
  u64 lk_expr_mk_lam(LkRuntime *rt, u64 nm, u64 ty, u64 b, u32 bi);
  u64 lk_expr_mk_forall(LkRuntime *rt, u64 nm, u64 ty, u64 b, u32 bi);
  u64 lk_rh_mk_regular(LkRuntime *rt, u32 height);
  u64 lk_cval_mk(LkRuntime *rt, u64 nm, u64 lps, u64 ty);
  u64 lk_defn_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 hints, u32 safety, u64 all);
  u64 lk_thm_val_mk(LkRuntime *rt, u64 cv, u64 val, u64 all);
  u64 lk_ctor_decl_mk(LkRuntime *rt, u64 nm, u64 ty);
  u64 lk_indtype_mk(LkRuntime *rt, u64 nm, u64 ty, u64 ctors);
  u64 lk_decl_mk_defn(LkRuntime *rt, u64 v);
  u64 lk_decl_mk_thm(LkRuntime *rt, u64 v);
  u64 lk_decl_mk_induct(LkRuntime *rt, u64 lps, u64 np, u64 tys, u32 is_unsafe);
  u32 lk_env_is_quot_init(LkEnv *env);
  u32 lk_env_trust_level(LkEnv *env);
  u64 lk_env_find(BiPool *pool, LkEnv *env, u64 nm);
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 nm);
  u32 lk_sf_check_decls(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls);
  u32 lk_sf_check_file_from_empty(
      LkRuntime *rt, BiPool *pool, u64 *decls, u64 n_decls, lean::AccelHooks *hooks);
  u64 lk_sf_check_arena_native(
      u64 slab_ptr, u64 slab_len, u64 decls_ptr, u64 n_decls, u64 hooks_ptr);
  void lk_cpp0_accel_hooks_init(
      lean::AccelHooks *hooks, lean::AccelReduceCb cb, void *cb_ctx, u32 wp_enabled);
}

static u64 sf_mk_name_pack(LkRuntime *rt, u64 pre, u64 packed, u64 len) {
  u64 s = lk_alloc_string(rt, len + 1ULL, len + 1ULL, len);
  if (s == 0ULL) { return 0ULL; }
  u8 *dst = (u8 *)(s + 32ULL);
  u64 i = 0ULL;
  while (i < len) {
    dst[i] = (u8)((packed >> (i * 8ULL)) & 255ULL);
    i = i + 1ULL;
  }
  dst[len] = (u8)0u;
  return lk_name_mk_str(rt, pre, s);
}

static u64 sf_mk_name2(LkRuntime *rt, u64 pre, u32 c0, u32 c1) {
  u64 len = (c1 == 0u) ? 1ULL : 2ULL;
  u64 pk = (u64)c0 | ((u64)c1 << 8ULL);
  return sf_mk_name_pack(rt, pre, pk, len);
}

static u64 sf_mk_name4(LkRuntime *rt, u64 pre, u32 c0, u32 c1, u32 c2, u32 c3) {
  u64 pk = (u64)c0 | ((u64)c1 << 8ULL) | ((u64)c2 << 16ULL) | ((u64)c3 << 24ULL);
  return sf_mk_name_pack(rt, pre, pk, 4ULL);
}

/* Live Mode-V test callback: reduces ground `idProp True` (`Expr.app`) directly to `True`! */
extern \"C\" u64 lk4e_test_mode_v_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  (void)wctx;
  u64 *target_true_c = (u64 *)cb_ctx;
  if ((u64)target_true_c == 0ULL || *target_true_c == 0ULL) {
    return 0ULL;
  }
  if (lk_obj_tag(e) != LK_EXPR_APP) {
    return 0ULL;
  }
  u64 out = *target_true_c;
  lk_inc(out);
  return out;
}

/* Test 1: Check real 7-decl single-file program from empty LkEnv + reject forged False/Bool! */
extern \"C\" u64 lk4e_sf_test_valid_and_forged(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) { return 1ULL; }

  u64 prop = lk_expr_mk_sort(rt, lk_level_zero());
  u64 lv1 = lk_level_mk_succ(rt, lk_level_zero());
  u64 type0 = lk_expr_mk_sort(rt, lv1);

  /* 1. inductive False : Prop */
  u64 nm_false = sf_mk_name_pack(rt, lk_name_anon(), 0x65736C6146ULL, 5ULL);
  lk_inc(nm_false); lk_inc(prop);
  u64 it_false = lk_indtype_mk(rt, nm_false, prop, lk_list_nil());
  u64 tys_false = lk_list_cons(rt, it_false, lk_list_nil());
  u64 d_false = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL), tys_false, 0u);

  /* 2. inductive True : Prop | intro : True */
  u64 nm_true = sf_mk_name4(rt, lk_name_anon(), 84u, 114u, 117u, 101u);
  lk_inc(nm_true);
  u64 c_true = lk_expr_mk_const(rt, nm_true, lk_list_nil());
  lk_inc(nm_true);
  u64 nm_intro = sf_mk_name_pack(rt, nm_true, 0x6F72746E69ULL, 5ULL);
  lk_inc(nm_intro); lk_inc(c_true);
  u64 ct_intro = lk_ctor_decl_mk(rt, nm_intro, c_true);
  u64 cts_true = lk_list_cons(rt, ct_intro, lk_list_nil());
  lk_inc(nm_true); lk_inc(prop);
  u64 it_true = lk_indtype_mk(rt, nm_true, prop, cts_true);
  u64 tys_true = lk_list_cons(rt, it_true, lk_list_nil());
  u64 d_true = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL), tys_true, 0u);

  /* 3. inductive Bool : Type | false : Bool | true : Bool */
  u64 nm_bool = sf_mk_name4(rt, lk_name_anon(), 66u, 111u, 111u, 108u);
  lk_inc(nm_bool);
  u64 c_bool = lk_expr_mk_const(rt, nm_bool, lk_list_nil());
  lk_inc(nm_bool);
  u64 nm_bf = sf_mk_name_pack(rt, nm_bool, 0x65736C6166ULL, 5ULL);
  lk_inc(nm_bool);
  u64 nm_bt = sf_mk_name4(rt, nm_bool, 116u, 114u, 117u, 101u);
  lk_inc(nm_bt); lk_inc(c_bool);
  u64 ct_bt = lk_ctor_decl_mk(rt, nm_bt, c_bool);
  lk_inc(nm_bf); lk_inc(c_bool);
  u64 ct_bf = lk_ctor_decl_mk(rt, nm_bf, c_bool);
  u64 cts_bool = lk_list_cons(rt, ct_bf, lk_list_cons(rt, ct_bt, lk_list_nil()));
  lk_inc(nm_bool); lk_inc(type0);
  u64 it_bool = lk_indtype_mk(rt, nm_bool, type0, cts_bool);
  u64 tys_bool = lk_list_cons(rt, it_bool, lk_list_nil());
  u64 d_bool = lk_decl_mk_induct(rt, lk_list_nil(), lk_box(0ULL), tys_bool, 0u);

  /* 4. def idBool : Bool -> Bool := fun b : Bool => b */
  u64 nm_idb = sf_mk_name2(rt, lk_name_anon(), 105u, 98u);
  u64 nm_b = sf_mk_name2(rt, lk_name_anon(), 98u, 0u);
  lk_inc(nm_b); lk_inc(c_bool); lk_inc(c_bool);
  u64 ty_idb = lk_expr_mk_forall(rt, nm_b, c_bool, c_bool, 0u);
  lk_inc(nm_b); lk_inc(c_bool);
  u64 val_idb = lk_expr_mk_lam(rt, nm_b, c_bool, lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u);
  lk_inc(nm_idb);
  u64 cv_idb = lk_cval_mk(rt, nm_idb, lk_list_nil(), ty_idb);
  u64 dv_idb = lk_defn_val_mk(rt, cv_idb, val_idb, lk_rh_mk_regular(rt, 1u), 1u, lk_list_nil());
  u64 d_idb = lk_decl_mk_defn(rt, dv_idb);

  /* 5. def appIdBool : Bool := idBool Bool.true */
  u64 nm_appb = sf_mk_name2(rt, lk_name_anon(), 97u, 98u);
  lk_inc(nm_idb);
  u64 c_idb = lk_expr_mk_const(rt, nm_idb, lk_list_nil());
  lk_inc(nm_bt);
  u64 c_bt = lk_expr_mk_const(rt, nm_bt, lk_list_nil());
  u64 e_appb = lk_expr_mk_app(rt, c_idb, c_bt);
  lk_inc(nm_appb); lk_inc(c_bool);
  u64 cv_appb = lk_cval_mk(rt, nm_appb, lk_list_nil(), c_bool);
  u64 dv_appb = lk_defn_val_mk(rt, cv_appb, e_appb, lk_rh_mk_regular(rt, 2u), 1u, lk_list_nil());
  u64 d_appb = lk_decl_mk_defn(rt, dv_appb);

  /* 6. def idProp : Prop -> Prop := fun P : Prop => P */
  u64 nm_idp = sf_mk_name2(rt, lk_name_anon(), 105u, 112u);
  u64 nm_p = sf_mk_name2(rt, lk_name_anon(), 80u, 0u);
  lk_inc(nm_p); lk_inc(prop); lk_inc(prop);
  u64 ty_idp = lk_expr_mk_forall(rt, nm_p, prop, prop, 0u);
  lk_inc(nm_p); lk_inc(prop);
  u64 val_idp = lk_expr_mk_lam(rt, nm_p, prop, lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u);
  lk_inc(nm_idp);
  u64 cv_idp = lk_cval_mk(rt, nm_idp, lk_list_nil(), ty_idp);
  u64 dv_idp = lk_defn_val_mk(rt, cv_idp, val_idp, lk_rh_mk_regular(rt, 1u), 1u, lk_list_nil());
  u64 d_idp = lk_decl_mk_defn(rt, dv_idp);

  /* 7. thm idProp_true : idProp True := True.intro */
  u64 nm_th = sf_mk_name2(rt, lk_name_anon(), 116u, 104u);
  lk_inc(nm_idp);
  u64 c_idp = lk_expr_mk_const(rt, nm_idp, lk_list_nil());
  lk_inc(c_true);
  u64 ty_th = lk_expr_mk_app(rt, c_idp, c_true);
  lk_inc(nm_intro);
  u64 c_intro = lk_expr_mk_const(rt, nm_intro, lk_list_nil());
  lk_inc(nm_th); lk_inc(c_intro);
  u64 cv_th = lk_cval_mk(rt, nm_th, lk_list_nil(), ty_th);
  u64 tv_th = lk_thm_val_mk(rt, cv_th, c_intro, lk_list_nil());
  u64 d_th = lk_decl_mk_thm(rt, tv_th);

  u64 *decls = (u64 *)(arena + 2048ULL);
  decls[0ULL] = d_false;
  decls[1ULL] = d_true;
  decls[2ULL] = d_bool;
  decls[3ULL] = d_idb;
  decls[4ULL] = d_appb;
  decls[5ULL] = d_idp;
  decls[6ULL] = d_th;

  u32 rc_ok = lk_sf_check_file_from_empty(
      rt, (BiPool *)0ULL, decls, 7ULL, (lean::AccelHooks *)0ULL);
  if (rc_ok != 0u) { return 100ULL + (u64)rc_ok; }

  /* Hostile test A: forged `thm bad_false : False := True.intro` MUST BE REJECTED! */
  u64 nm_badf = sf_mk_name2(rt, lk_name_anon(), 98u, 102u);
  lk_inc(nm_false);
  u64 c_false = lk_expr_mk_const(rt, nm_false, lk_list_nil());
  lk_inc(c_intro);
  u64 cv_badf = lk_cval_mk(rt, nm_badf, lk_list_nil(), c_false);
  u64 tv_badf = lk_thm_val_mk(rt, cv_badf, c_intro, lk_list_nil());
  u64 d_badf = lk_decl_mk_thm(rt, tv_badf);

  u64 *bad_decls = (u64 *)(arena + 2176ULL);
  bad_decls[0ULL] = d_false;
  bad_decls[1ULL] = d_true;
  bad_decls[2ULL] = d_badf;
  u32 rc_badf = lk_sf_check_file_from_empty(
      rt, (BiPool *)0ULL, bad_decls, 3ULL, (lean::AccelHooks *)0ULL);
  if (rc_badf == 0u) { return 201ULL; }

  /* Hostile test B: forged `def bad_bool : Bool := True.intro` MUST BE REJECTED! */
  u64 nm_badb = sf_mk_name2(rt, lk_name_anon(), 98u, 98u);
  lk_inc(c_bool); lk_inc(c_intro);
  u64 cv_badb = lk_cval_mk(rt, nm_badb, lk_list_nil(), c_bool);
  u64 dv_badb = lk_defn_val_mk(rt, cv_badb, c_intro, lk_rh_mk_regular(rt, 1u), 1u, lk_list_nil());
  u64 d_badb = lk_decl_mk_defn(rt, dv_badb);

  bad_decls[0ULL] = d_true;
  bad_decls[1ULL] = d_bool;
  bad_decls[2ULL] = d_badb;
  u32 rc_badb = lk_sf_check_file_from_empty(
      rt, (BiPool *)0ULL, bad_decls, 3ULL, (lean::AccelHooks *)0ULL);
  if (rc_badb == 0u) { return 202ULL; }

  /* Release all test-owned objects and verify ZERO leaked objects! */
  lk_dec(rt, d_badb); lk_dec(rt, d_badf);
  lk_dec(rt, d_th); lk_dec(rt, d_idp); lk_dec(rt, d_appb); lk_dec(rt, d_idb);
  lk_dec(rt, d_bool); lk_dec(rt, d_true); lk_dec(rt, d_false);
  lk_dec(rt, c_intro); lk_dec(rt, c_bool); lk_dec(rt, c_true);
  lk_dec(rt, nm_th); lk_dec(rt, nm_p); lk_dec(rt, nm_idp);
  lk_dec(rt, nm_appb); lk_dec(rt, nm_b); lk_dec(rt, nm_idb);
  lk_dec(rt, nm_bt); lk_dec(rt, nm_bf); lk_dec(rt, nm_bool);
  lk_dec(rt, nm_intro); lk_dec(rt, nm_true); lk_dec(rt, nm_false);
  lk_dec(rt, type0); lk_dec(rt, prop);

  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  return (leaked == 0ULL) ? 0ULL : (9000ULL + leaked);
}

/* Test 2: Local-only LkEnv, non-null upstream_env fail-closed, & all-i64 arena native entry! */
extern \"C\" u64 lk4e_sf_test_upstream_and_arena(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, 65536ULL) == 0ULL) { return 1ULL; }
  lk_env_init(env, 0u);
  if (lk_env_is_quot_init(env) != 0u) { return 2ULL; }
  if (lk_env_trust_level(env) != 0u) { return 3ULL; }
  u64 nm_x = sf_mk_name2(rt, lk_name_anon(), 120u, 0u);
  if (lk_env_find((BiPool *)0ULL, env, nm_x) != 0ULL) { return 4ULL; }
  if (lk_env_contains((BiPool *)0ULL, env, nm_x) != 0u) { return 5ULL; }
  lk_dec(rt, nm_x);

  /* Corrupt upstream_env != 0 -> lk_sf_check_decls MUST fail closed with 13u! */
  env->upstream_env = 0x1234ULL;
  u32 rc_up = lk_sf_check_decls(rt, (BiPool *)0ULL, env, (u64 *)0ULL, 0ULL);
  if (rc_up != 13u) { return 6ULL; }
  env->upstream_env = 0ULL;

  /* Valid empty decl sequence via lk_sf_check_decls -> 0u! */
  if (lk_sf_check_decls(rt, (BiPool *)0ULL, env, (u64 *)0ULL, 0ULL) != 0u) { return 7ULL; }
  lk_env_destroy(rt, env);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (leaked != 0ULL) { return 8000ULL + leaked; }

  /* Exercise all-i64 native ABI entrypoint `lk_sf_check_arena_native` on fresh sub-slab! */
  u64 sub_slab = arena + 73728ULL;
  u64 sub_len = arena_len - 73728ULL;
  if (lk_sf_check_arena_native(sub_slab, 1024ULL, 0ULL, 0ULL, 0ULL) != 15ULL) { return 8ULL; }
  if (lk_sf_check_arena_native(sub_slab, sub_len, 0ULL, 0ULL, 0ULL) != 0ULL) { return 9ULL; }
  return 0ULL;
}

/* Test 3: Live Mode-V `hooks != 0` firing `lk_tc_accel_dispatch` inside single-file checking! */
extern \"C\" u64 lk4e_sf_test_mode_v_live_fire(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) { return 1ULL; }

  u64 prop = lk_expr_mk_sort(rt, lk_level_zero());
  u64 nm_true = sf_mk_name4(rt, lk_name_anon(), 84u, 114u, 117u, 101u);
  lk_inc(nm_true);
  u64 c_true = lk_expr_mk_const(rt, nm_true, lk_list_nil());
  lk_inc(nm_true);
  u64 nm_intro = sf_mk_name_pack(rt, nm_true, 0x6F72746E69ULL, 5ULL);
  lk_inc(nm_intro); lk_inc(c_true);
  u64 ct_intro = lk_ctor_decl_mk(rt, nm_intro, c_true);
  u64 cts_true = lk_list_cons(rt, ct_intro, lk_list_nil());
  lk_inc(nm_true); lk_inc(prop);
  u64 it_true = lk_indtype_mk(rt, nm_true, prop, cts_true);
  u64 d_true = lk_decl_mk_induct(
      rt, lk_list_nil(), lk_box(0ULL), lk_list_cons(rt, it_true, lk_list_nil()), 0u);

  u64 nm_idp = sf_mk_name2(rt, lk_name_anon(), 105u, 112u);
  u64 nm_p = sf_mk_name2(rt, lk_name_anon(), 80u, 0u);
  lk_inc(nm_p); lk_inc(prop); lk_inc(prop);
  u64 ty_idp = lk_expr_mk_forall(rt, nm_p, prop, prop, 0u);
  lk_inc(nm_p); lk_inc(prop);
  u64 val_idp = lk_expr_mk_lam(rt, nm_p, prop, lk_expr_mk_bvar(rt, lk_box(0ULL)), 0u);
  lk_inc(nm_idp);
  u64 cv_idp = lk_cval_mk(rt, nm_idp, lk_list_nil(), ty_idp);
  u64 dv_idp = lk_defn_val_mk(rt, cv_idp, val_idp, lk_rh_mk_regular(rt, 1u), 1u, lk_list_nil());
  u64 d_idp = lk_decl_mk_defn(rt, dv_idp);

  u64 nm_th = sf_mk_name2(rt, lk_name_anon(), 116u, 104u);
  lk_inc(nm_idp);
  u64 c_idp = lk_expr_mk_const(rt, nm_idp, lk_list_nil());
  lk_inc(c_true);
  u64 ty_th = lk_expr_mk_app(rt, c_idp, c_true);
  lk_inc(nm_intro);
  u64 c_intro = lk_expr_mk_const(rt, nm_intro, lk_list_nil());
  lk_inc(nm_th);
  u64 cv_th = lk_cval_mk(rt, nm_th, lk_list_nil(), ty_th);
  u64 tv_th = lk_thm_val_mk(rt, cv_th, c_intro, lk_list_nil());
  u64 d_th = lk_decl_mk_thm(rt, tv_th);

  u64 *decls = (u64 *)(arena + 2048ULL);
  decls[0ULL] = d_true;
  decls[1ULL] = d_idp;
  decls[2ULL] = d_th;

  u64 *cb_slot = (u64 *)(arena + 2176ULL);
  *cb_slot = c_true;
  lean::AccelHooks *hooks = (lean::AccelHooks *)(arena + 2240ULL);
  lk_cpp0_accel_hooks_init(hooks, lk4e_test_mode_v_cb, (void *)cb_slot, 1u);

  u32 rc = lk_sf_check_file_from_empty(rt, (BiPool *)0ULL, decls, 3ULL, hooks);
  if (rc != 0u) { return 300ULL + (u64)rc; }
  if (hooks->hits == 0ULL) { return 399ULL; }

  lk_dec(rt, d_th); lk_dec(rt, d_idp); lk_dec(rt, d_true);
  lk_dec(rt, nm_th); lk_dec(rt, nm_p); lk_dec(rt, nm_idp);
  lk_dec(rt, nm_intro); lk_dec(rt, c_true); lk_dec(rt, nm_true); lk_dec(rt, prop);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  return (leaked == 0ULL) ? 0ULL : (9500ULL + leaked);
}
"

#guard lk4eSfTestDrv_fns.all Fn.noStackAlloc
#guard lk4eSfTestDrv_fns.all (fun f => f.as.length <= 6)

private def lk4eSfTestMod : LeanQbe.T.Module :=
  { fns := lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
      lkSfIndLayer_fns ++ lkSfAdLayer_fns ++ lk4eSfTestDrv_fns
    externs := []
    exits := [] }

#guard (lk4eSfTestMod.fns.map Fn.name).eraseDups.length == lk4eSfTestMod.fns.length
#guard lk4eSfTestMod.fns.all Fn.noStackAlloc
#guard (PrintC.ppTModule lk4eSfTestMod).isOk
#guard (PrintC.ppTHeader lk4eSfTestMod).isOk

/-! ## 3. 4-Mode Live Execution (`PrintC` ASan/UBSan + RB64 Unfused/Fused + `FlatInterpRo`) -/

private def lk4eSfEntries : List Sym :=
  [ "lk4e_sf_test_valid_and_forged"
  , "lk4e_sf_test_upstream_and_arena"
  , "lk4e_sf_test_mode_v_live_fire" ]

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

private def lk4eSfAsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"lk4e_sf_test.h\"\n\n" ++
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
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk4e_sf_test_valid_and_forged(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk4e_sf_test_upstream_and_arena(base, len));\n" ++
  "  memset(arena_words, 0, sizeof(arena_words));\n" ++
  "  CHECK(lk4e_sf_test_mode_v_live_fire(base, len));\n" ++
  "  printf(\"LK4E_SINGLEFILE_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

-- Mode 1: `PrintC` C99 + `-O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
#eval show IO Unit from do
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule lk4eSfTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk4eSfTestMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4e_sf_asan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk4e_sf_test.h") hSrc
    IO.FS.writeFile (dir / "lk4e_sf_test.c") cSrc
    IO.FS.writeFile (dir / "driver.c") lk4eSfAsanDriver
    let bin := dir / "lk4e_sf_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk4e_sf_test.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK4E_SINGLEFILE_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

-- Modes 2 & 3: `FastInterp.RB64` (`compileModuleRoOpt`, unfused & fused)
private def runLk4eSfRb64 (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lk4eSfTestMod
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64(fused={fused}) compile failed: {repr e}")
  let m0 := zeroMemRegion 4096#64 262144
  for fn in lk4eSfEntries do
    match FastInterp.AVM.run prog 32000000 (FastInterp.AVM.init prog fn [4096, 262144] m0) with
    | .done [0] _ => pure ()
    | .done rs _ => throw (IO.userError s!"RB64(fused={fused}) {fn} failed: {repr rs}")
    | .outOfFuel => throw (IO.userError s!"RB64(fused={fused}) {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"RB64(fused={fused}) {fn}: trap")

#eval do
  runLk4eSfRb64 false
  runLk4eSfRb64 true

-- Mode 4: `FlatInterpRo` (`interpModuleRoFullAuto`)
#eval show IO Unit from do
  let m0 := zeroMemRegion 4096#64 262144
  for fn in lk4eSfEntries do
    match interpModuleRoFullAuto lk4eSfTestMod 32000000 fn [i64, i64] [i64]
        (4096#64, 262144#64, ()) m0 (base := 0x1000_0000#64) with
    | .ok (0#64, ()) _ => pure ()
    | .ok (r, ()) _ => throw (IO.userError s!"FlatInterpRo {fn} failed: {r}")
    | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

/-! ## 4. Formal Soundness, Non-Vacuity Witnesses, & `#assert_std3` Audit -/

private theorem test_singlefile_all_certs_and_witnesses : True := by
  let _ := @lkSfFullMod_wf
  let _ := @lkSfFullSwarMod_wf
  let _ := @lkSfAccHookMod_checkAcyclic
  let _ := @lkSfRtLiveNames_nodup
  let _ := @lkSingleFile_seq_bounded_consistent
  let _ := @lkSingleFile_seq_unbounded_consistent.{0}
  let _ := @lk_sf_check_decl_hooks_wp
  let _ := @lk_sf_check_decls_hooks_wp
  let _ := @lk_sf_check_file_from_empty_wp
  let _ := @lk_sf_check_arena_native_wp
  let _ := @lkSfDeclLoopSpec_sound_bounded
  let _ := @lkSfDeclLoopSpec_sound_unbounded
  let _ := @nv_lk_sf_check_decls_empty
  let _ := @nv_lk_sf_check_decls_step
  let _ := @nv_lk_sf_mode_v_cb_live_fire
  let _ := @lkSingleFile_x64_byteSem_of_certs.{0}
  let _ := @lkSingleFile_arm64_byteSem_of_certs.{0}
  let _ := @lkSingleFile_x64_byteSemRo_of_certs
  let _ := @lkSingleFile_arm64_byteSemRo_of_certs
  let _ := @nv_lkSingleFile_x64_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_arm64_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_x64_byteSem_modeV_accepts_concrete
  let _ := @nv_lkSingleFile_arm64_byteSem_modeV_accepts_concrete
  let _ := @nv_lkSingleFile_x64_both_witnesses_inhabited
  let _ := @nv_lkSingleFile_arm64_both_witnesses_inhabited
  trivial

#assert_std3 test_singlefile_all_certs_and_witnesses

end LeanQbeTest.T.Lk4eSingleFileTest
