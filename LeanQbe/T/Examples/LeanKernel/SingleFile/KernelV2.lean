/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.Scc
public import LeanQbe.T.SccLemmas
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B Surgical Layer-3b Single-File C0 Kernel Driver (`SingleFile/KernelV2`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `0` `stackalloc`, `<= 6` args, `0` `.exit`, `0`
`maxHeartbeats`, `0` `sorry`, **ZERO Layer-3a `Env/Inductive*` / `Env/InductiveNested*`
dependency!**) Option-B Layer-3b driver implementing all five approved improvements:

1. **Explicit Finite Stack-Safe `fuel = 128` & `max_rec_depth = 64` (MR 118):**
   - Set explicitly in `lk_sf_v2_check_decl_hooks` (Pass-2 Mode-V / decl checking),
     `lk_sf_v2_check_file_mode_v_with_jit`, `lk_sf_v2_mode_v_check_proof` (Pass-1 Plain), and
     `lk_sf_v2_nb_check_proof` / `lk_sf_v2_nb5_check_proof` (Pass-1 Plain), and enforced inside
     `lk_sf_v2_alloc_tc`.
2. **Self-Contained Simple Non-Nested Phase-1 Inductive Handler (`SimpleInductV2`):**
   - Replaces the `108+`-fn Layer-3a `Env/Inductive*` + `Env/InductiveNested*` pipeline with
     `lk_sf_v2_ad_add_inductive` (`SimpleInductV2.lean`), leaving `lkSfV2AdLayerMod` and
     `lkSfV2FullMod` with **ZERO** extern calls or functions from `Env/Inductive*` /
     `Env/InductiveNested*`!
3. **Read-Only Runtime Guards (`lk_sf_v2_expr_depth_no_mdata`, `lk_sf_v2_decl_depth_no_mdata`):**
   - Verifies EVERY expression in every accepted declaration has `depth <= 64`, **zero `.mdata`
     wrappers (`M = 0` → `tcMemSafeDagConst 0 = 26`)**, and every referenced name has
     `depth <= 64` (unconditionally guaranteeing `sfEnvDepthOk` and `M = 0`), plus clean explicit
     null/bounds guards in `lk_sf_v2_mode_v_check_proof` and `lk_sf_v2_nb_check_proof` matching
     `MR 119`'s rooted contracts.
4. **Unified `.data.rel.ro` NativeBin + Parametric Mode-V/JIT Dispatch (`lk_sf_v2_accel_cb`):**
   - `lk_sf_v2_check_file_mode_v_with_jit` initializes both `LkSfNativeBinCtx` (pointing at
     `.data.rel.ro` `lk_sf_native_bin_table` + `.rodata` `lk_sf_native_bin_count`) and
     `LkSfModeVCtx` (with parametric `jit_exec_fn`) inside `LkSfV2AccelCtx`, registering
     `lk_sf_v2_accel_cb` (trying 4-arg `.data.rel.ro` `lk_sf_v2_native_bin_cb`, then 5-arg
     `.data.rel.ro` `lk_sf_v2_native_bin5_cb`, then `lk_sf_v2_mode_v_cb`) on `hooks`.
   - `lk_sf_v2_check_arena_native` routes straight to `lk_sf_v2_check_file_mode_v_with_jit`
     with `lk_sf_corevm_exec_cb`, so `#[bs_kissat, mv_kissat]`, 4-arg `nb4` streams, and
     Mode-V CoreVM/JIT streams all work directly with ZERO external hook wrapper!
5. **Runtime `std3`-Only Soundness/Safety Gate & 1-Input Baked-In `.rodata` Entrypoint:**
   - `lk_sf_v2_check_std3_decl` enforces inside `lk_sf_v2_check_decl_hooks` that: (a) every
     `LK_DECL_AXIOM` matches canonical `propext` / `Classical.choice` / `Quot.sound` via Layer-1
     `lk_sc_check_canon_std3_axiom` AND its `env` dependencies (`Eq`+`Eq.refl`, `Iff`+`Iff.intro`,
     `Nonempty`+`Nonempty.intro`, `Quot`+`Quot.mk`) are canonical; (b) `LK_DECL_QUOT` requires
     canonical `Eq`+`Eq.refl` in `env`; (c) `unsafe`/`partial` defs, `opaque`, `mutual def`,
     unsafe inductives, unknown decl tags, and `Quot*`-shadowing names are all rejected!
   - `lk_sf_v2_check_single_file_std3` takes **ONLY the single untrusted file `(file_ptr,
     file_len)`** (ZERO trusted metadata side-input!), reading the baked-in `.rodata` `mv_kissat`
     blob via PIC `lk_sf_v2_builtin_mv_ptr()` / `lk_sf_v2_builtin_mv_len()`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KernelV2 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Read-Only Runtime Depth & Zero-MData Guards (`depth <= 64`, `M = 0`) -/

lk_cpp0! lkSfV2GuardSrc "
#include \"lk_sf_v2_ind.hpp\"

#define LK_V2_GUARD_STK_CAP 256ULL

extern \"C\" {
  u64 lk_cval_name(u64 cv);
  u64 lk_cval_lparams(u64 cv);
  u64 lk_cval_type(u64 cv);
  u64 lk_decl_val(u64 d);
  u64 lk_defn_val_value(u64 v);
  u64 lk_thm_val_value(u64 v);
  u64 lk_opaque_val_value(u64 v);
}

/* Read-only iterative `Name` depth guard (`depth <= max_depth`). Returns `1u` ok, `0u` reject. */
extern \"C\" u32 lk_sf_v2_name_depth_ok(u64 nm, u64 max_depth) {
  u64 d = 0ULL;
  while (lk_is_scalar(nm) == 0u) {
    if (nm == 0ULL || d >= max_depth) {
      return 0u;
    }
    u32 tag = lk_obj_tag(nm);
    if (tag != 1u && tag != 2u) {
      return 0u;
    }
    nm = lk_ctor_get(nm, 0u);
    d = d + 1ULL;
  }
  return (nm == LK_NAME_ANON) ? 1u : 0u;
}

/* Read-only iterative DFS guard: verifies `e` has expression depth `<= max_depth`,
   ZERO `.mdata` wrappers (`M = 0`), valid expr tags (`<= LK_EXPR_PROJ`), and every
   referenced `Name` has depth `<= max_depth`. Returns `1u` ok, `0u` reject, `2u` OOM. */
extern \"C\" u32 lk_sf_v2_expr_depth_no_mdata(LkRuntime *rt, u64 e, u64 max_depth) {
  if ((u64)rt == 0ULL || e == 0ULL || lk_is_scalar(e) != 0u) {
    return 0u;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, LK_V2_GUARD_STK_CAP << 4ULL);
  if (raw == 0ULL) {
    return 2u;
  }
  u64 *stk = (u64 *)raw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 sp = 1ULL;
  u32 ok = 1u;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 cur = stk[sp << 1ULL];
    u64 dep = stk[(sp << 1ULL) + 1ULL];
    if (cur == 0ULL || lk_is_scalar(cur) != 0u || dep > max_depth) {
      ok = 0u;
      break;
    }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_MDATA || tag > LK_EXPR_PROJ) {
      ok = 0u;
      break;
    }
    if (tag == LK_EXPR_CONST || tag == LK_EXPR_FVAR || tag == LK_EXPR_MVAR) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) {
        ok = 0u;
        break;
      }
    } else if (tag == LK_EXPR_APP) {
      if (dep >= max_depth || sp + 2ULL > LK_V2_GUARD_STK_CAP) { ok = 0u; break; }
      u64 nd = dep + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(sp << 1ULL) + 1ULL] = nd;
      stk[(sp + 1ULL) << 1ULL] = lk_ctor_get(cur, 1u);
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = nd;
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) {
        ok = 0u;
        break;
      }
      if (dep >= max_depth || sp + 2ULL > LK_V2_GUARD_STK_CAP) { ok = 0u; break; }
      u64 nd = dep + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = nd;
      stk[(sp + 1ULL) << 1ULL] = lk_ctor_get(cur, 2u);
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = nd;
      sp = sp + 2ULL;
    } else if (tag == LK_EXPR_LETE) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) {
        ok = 0u;
        break;
      }
      if (dep >= max_depth || sp + 3ULL > LK_V2_GUARD_STK_CAP) { ok = 0u; break; }
      u64 nd = dep + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = nd;
      stk[(sp + 1ULL) << 1ULL] = lk_ctor_get(cur, 2u);
      stk[((sp + 1ULL) << 1ULL) + 1ULL] = nd;
      stk[(sp + 2ULL) << 1ULL] = lk_ctor_get(cur, 3u);
      stk[((sp + 2ULL) << 1ULL) + 1ULL] = nd;
      sp = sp + 3ULL;
    } else if (tag == LK_EXPR_PROJ) {
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(cur, 0u), max_depth) == 0u) {
        ok = 0u;
        break;
      }
      if (dep >= max_depth || sp + 1ULL > LK_V2_GUARD_STK_CAP) { ok = 0u; break; }
      stk[sp << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(sp << 1ULL) + 1ULL] = dep + 1ULL;
      sp = sp + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, raw);
  return ok;
}

/* Check `ConstantVal` (`name`, `lparams`, `type`) depth & zero-mdata hygiene. */
extern \"C\" u32 lk_sf_v2_cval_depth_no_mdata(LkRuntime *rt, u64 cval, u64 max_depth) {
  if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
  if (lk_sf_v2_name_depth_ok(lk_cval_name(cval), max_depth) == 0u) { return 0u; }
  u64 lps = lk_cval_lparams(cval);
  while (lk_is_scalar(lps) == 0u) {
    if (lps == 0ULL) { return 0u; }
    if (lk_sf_v2_name_depth_ok(lk_ctor_get(lps, 0u), max_depth) == 0u) { return 0u; }
    lps = lk_ctor_get(lps, 1u);
  }
  return lk_sf_v2_expr_depth_no_mdata(rt, lk_cval_type(cval), max_depth);
}

/* Check ALL expressions and declaration/ctor/ind names of `decl` across all 7 `LK_DECL_*`
   kinds (`depth <= max_depth`, `M = 0`, `ind.name` depth `<= max_depth - 1` for `ind.rec`).
   Returns `1u` ok, `0u` reject, `2u` OOM. */
extern \"C\" u32 lk_sf_v2_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth) {
  if ((u64)rt == 0ULL || decl == 0ULL || max_depth == 0ULL) { return 0u; }
  if (decl == LK_DECL_QUOT) { return 1u; }
  if (lk_is_scalar(decl) != 0u) { return 0u; }
  u32 k = lk_decl_kind(decl);
  if (k == LK_DECL_AXIOM) {
    u64 v = lk_decl_val(decl);
    if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
    return lk_sf_v2_cval_depth_no_mdata(rt, lk_ctor_get(v, 0u), max_depth);
  }
  if (k == LK_DECL_DEFN || k == LK_DECL_THM || k == LK_DECL_OPAQUE) {
    u64 v = lk_decl_val(decl);
    if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
    u32 r1 = lk_sf_v2_cval_depth_no_mdata(rt, lk_ctor_get(v, 0u), max_depth);
    if (r1 != 1u) { return r1; }
    u64 val_e = (k == LK_DECL_DEFN) ? lk_defn_val_value(v)
      : ((k == LK_DECL_THM) ? lk_thm_val_value(v) : lk_opaque_val_value(v));
    return lk_sf_v2_expr_depth_no_mdata(rt, val_e, max_depth);
  }
  if (k == LK_DECL_MUTUAL_DEFN) {
    u64 vs = lk_decl_val(decl);
    while (lk_is_scalar(vs) == 0u) {
      if (vs == 0ULL) { return 0u; }
      u64 v = lk_ctor_get(vs, 0u);
      if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
      u32 r1 = lk_sf_v2_cval_depth_no_mdata(rt, lk_ctor_get(v, 0u), max_depth);
      if (r1 != 1u) { return r1; }
      u32 r2 = lk_sf_v2_expr_depth_no_mdata(rt, lk_defn_val_value(v), max_depth);
      if (r2 != 1u) { return r2; }
      vs = lk_ctor_get(vs, 1u);
    }
    return 1u;
  }
  if (k == LK_DECL_INDUCT) {
    u64 lps = lk_decl_induct_lparams(decl);
    while (lk_is_scalar(lps) == 0u) {
      if (lps == 0ULL) { return 0u; }
      if (lk_sf_v2_name_depth_ok(lk_ctor_get(lps, 0u), max_depth) == 0u) { return 0u; }
      lps = lk_ctor_get(lps, 1u);
    }
    u64 ts = lk_decl_induct_types(decl);
    while (lk_is_scalar(ts) == 0u) {
      if (ts == 0ULL) { return 0u; }
      u64 it = lk_ctor_get(ts, 0u);
      if (it == 0ULL || lk_is_scalar(it) != 0u) { return 0u; }
      if (lk_sf_v2_name_depth_ok(lk_indtype_name(it), max_depth - 1ULL) == 0u) { return 0u; }
      u32 rt_ok = lk_sf_v2_expr_depth_no_mdata(rt, lk_indtype_type(it), max_depth);
      if (rt_ok != 1u) { return rt_ok; }
      u64 cs = lk_indtype_ctors(it);
      while (lk_is_scalar(cs) == 0u) {
        if (cs == 0ULL) { return 0u; }
        u64 cn = lk_ctor_get(cs, 0u);
        if (cn == 0ULL || lk_is_scalar(cn) != 0u) { return 0u; }
        if (lk_sf_v2_name_depth_ok(lk_ctor_decl_name(cn), max_depth) == 0u) { return 0u; }
        u32 ct_ok = lk_sf_v2_expr_depth_no_mdata(rt, lk_ctor_decl_type(cn), max_depth);
        if (ct_ok != 1u) { return ct_ok; }
        cs = lk_ctor_get(cs, 1u);
      }
      ts = lk_ctor_get(ts, 1u);
    }
    return 1u;
  }
  return 0u;
}
"

/-! ## 2. V2 `LkAddDeclTcOps` Adapters (`lk_sf_v2_ad_*`) -/

lk_cpp0! lkSfV2AdCbSrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" {
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  LkTypeChecker * lk_sf_v2_alloc_tc(LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
}

extern \"C\" u64 lk_sf_v2_ad_check(
    void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v2_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 13u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u64 lk_sf_v2_ad_ensure_sort(
    void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v2_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0ULL;
  }
  u64 r = lk_tc_ensure_sort(tc, sort_e, orig_e);
  u32 err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
  if (r == 0ULL && err == 0u) { err = 7u; }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return r;
}

extern \"C\" u32 lk_sf_v2_ad_is_prop(
    void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v2_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_prop(tc, ty);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return ret;
}

extern \"C\" u32 lk_sf_v2_ad_is_def_eq(
    void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err) {
  LkTypeChecker *tc = lk_sf_v2_alloc_tc((LkSfCtx *)tc_ctx, env, (LkLocalCtx *)0ULL, safety);
  if ((u64)tc == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = 15u; }
    return 0u;
  }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 err = 0u;
  u32 ret = 0u;
  if (r == LK_TC_ERR) {
    err = lk_sf_v2_tc_err_to_ad_err(tc->diag.err);
    if (err == 0u) { err = 13u; }
  } else {
    ret = (r == LK_TC_TRUE) ? 1u : 0u;
  }
  if ((u64)out_err != 0ULL) { *out_err = err; }
  lk_sf_v2_free_tc(tc);
  return ret;
}
"

/-! ## 3. V2 Mode-V Callback (`lk_sf_v2_mode_v_check_proof`, Explicit `(64, 128)` + Rooted Guards)
-/

lk_cpp0! lkSfV2ModeVSrc "
#include \"lk_sf_v2_ind.hpp\"

extern \"C\" {
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
}

extern \"C\" u64 lk_sf_v2_mk_cs_app3(LkRuntime *rt, u64 head, LkSfWpTrigger *trig) {
  lk_inc(trig->prog_nat);
  u64 e_prog = lk_cpp0_mk_nat_lit_expr(rt, trig->prog_nat);
  if (e_prog == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_p(rt, e_prog);
  lk_inc(trig->inbuf_nat);
  u64 e_in = lk_cpp0_mk_nat_lit_expr(rt, trig->inbuf_nat);
  if (e_in == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_i(rt, e_in);
  u64 scr_nat = lk_nat_from_u64(rt, trig->scr_len);
  if (scr_nat == 0ULL) { return 0ULL; }
  u64 e_scr = lk_cpp0_mk_nat_lit_expr(rt, scr_nat);
  if (e_scr == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_s(rt, e_scr);
  lk_inc(head);
  u64 a1 = lk_expr_mk_app(rt, head, own_p.steal());
  if (a1 == 0ULL) { return 0ULL; }
  u64 a2 = lk_expr_mk_app(rt, a1, own_i.steal());
  if (a2 == 0ULL) { return 0ULL; }
  return lk_expr_mk_app(rt, a2, own_s.steal());
}

extern \"C\" u64 lk_sf_v2_mk_expected_cs_type(
    LkRuntime *rt, LkSfModeVCtx *mctx, LkSfWpTrigger *trig) {
  u32 kind = trig->kind;
  u64 head = (kind == LK_SF_TRIG_RUN_SAFE_LQB0_WP) ? mctx->cs_within_head : mctx->cs_head;
  if (head == 0ULL) { return 0ULL; }
  u64 a3 = lk_sf_v2_mk_cs_app3(rt, head, trig);
  if (a3 == 0ULL) { return 0ULL; }
  if (kind == LK_SF_TRIG_EVAL_WP_LQB0) { return a3; }
  lean::scoped_obj_ref own_a3(rt, a3);
  u64 fuel_nat = lk_nat_from_u64(rt, trig->fuel);
  if (fuel_nat == 0ULL) { return 0ULL; }
  u64 e_fuel = lk_cpp0_mk_nat_lit_expr(rt, fuel_nat);
  if (e_fuel == 0ULL) { return 0ULL; }
  return lk_expr_mk_app(rt, own_a3.steal(), e_fuel);
}

/* Pass-1 Plain Mode-V proof checker with explicit `(64, 128)` stack-safe budgets and
   clean explicit null/bounds guards matching MR 119's rooted contracts. */
extern \"C\" u32 lk_sf_v2_mode_v_check_proof(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)mctx == 0ULL) {
    return 0u;
  }
  LkEnv *env = wctx->env;
  LkTcState *tc_st = mctx->tc_st;
  LkSfWpTrigger *trig = mctx->trig_buf;
  if ((u64)env == 0ULL || (u64)tc_st == 0ULL || (u64)trig == 0ULL ||
      trig->proof_expr == 0ULL || lk_is_scalar(trig->proof_expr) != 0u) {
    return 0u;
  }
  u64 exp_ty = lk_sf_v2_mk_expected_cs_type(rt, mctx, trig);
  if (exp_ty == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  lean::scoped_obj_ref own_exp(rt, exp_ty);
  if (lk_env_const_proof_fastpath(
        rt, (BiPool *)0ULL, env, trig->proof_expr, own_exp.raw()) != 0u) {
    return 1u;
  }
  lk_sf_v2_sync_ctx_env(tc_st, env);
  u64 tc_raw = c0_mheap_malloc(&rt->mh, 120ULL);
  if (tc_raw == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  LkTypeChecker *tc = (LkTypeChecker *)tc_raw;
  lk_tc_init(tc, tc_st, LK_SAFETY_SAFE, LK_SF_V2_MAX_REC_DEPTH, LK_SF_V2_FUEL,
             (lean::AccelHooks *)0ULL);
  u64 inf_ty = lk_tc_check(tc, trig->proof_expr, lk_list_nil());
  u32 chk_err = tc->diag.err;
  if (inf_ty == 0ULL || chk_err != LK_ERR_OK) {
    if (inf_ty != 0ULL) { lk_dec(rt, inf_ty); }
    lk_tc_destroy(tc);
    c0_mheap_free(&rt->mh, tc_raw);
    if (chk_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  u32 deq = lk_tc_is_def_eq(tc, inf_ty, own_exp.raw());
  u32 deq_err = tc->diag.err;
  lk_dec(rt, inf_ty);
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, tc_raw);
  if (deq != LK_TC_TRUE || deq_err != LK_ERR_OK) {
    if (deq_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  return 1u;
}

extern \"C\" u64 lk_sf_v2_mode_v_run_jit(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx, u32 kind) {
  LkSfWpTrigger *trig = mctx->trig_buf;
  mctx->out_rc_nat = 0ULL;
  mctx->out_buf_nat = 0ULL;
  u32 ok = mctx->jit_exec_fn(
      rt, trig->prog_nat, trig->inbuf_nat, trig->scr_len,
      &mctx->out_rc_nat, &mctx->out_buf_nat);
  u64 rc_nat = mctx->out_rc_nat;
  u64 buf_nat = mctx->out_buf_nat;
  mctx->out_rc_nat = 0ULL;
  mctx->out_buf_nat = 0ULL;
  if (ok == 0u || rc_nat == 0ULL || buf_nat == 0ULL) {
    if (rc_nat != 0ULL) { lk_dec(rt, rc_nat); }
    if (buf_nat != 0ULL) { lk_dec(rt, buf_nat); }
    return 0ULL;
  }
  u64 out_e = 0ULL;
  if (kind == LK_SF_TRIG_RUN_SAFE_LQB0_WP) {
    out_e = lk_cpp0_mk_res_ok_pair_expr(
        rt, mctx->res_ok_head, mctx->prod_mk_head, rc_nat, buf_nat);
  } else {
    out_e = lk_cpp0_mk_prod_nat_nat_expr(rt, mctx->prod_mk_head, rc_nat, buf_nat);
  }
  if (out_e == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  return out_e;
}

extern \"C\" u64 lk_sf_v2_mode_v_exec(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx, u32 kind) {
  if (lk_sf_v2_mode_v_check_proof(rt, wctx, mctx) == 0u) { return 0ULL; }
  return lk_sf_v2_mode_v_run_jit(rt, wctx, mctx, kind);
}

extern \"C\" u64 lk_sf_v2_mode_v_cb_gates(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfModeVCtx *mctx, u32 kind) {
  LkEnv *env = wctx->env;
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfWpTrigger *trig = mctx->trig_buf;
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) { return 0ULL; }
  if (lk_sf_verify_env_pinned(rt, env, cfg->pins, cfg->num_pins) == 0u) { return 0ULL; }
  return lk_sf_v2_mode_v_exec(rt, wctx, mctx, kind);
}

extern \"C\" u64 lk_sf_v2_mode_v_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) {
    return 0ULL;
  }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  LkSfModeVCtx *mctx = (LkSfModeVCtx *)cb_ctx;
  if ((u64)mctx->tc_st == 0ULL || (u64)mctx->hook_cfg == 0ULL ||
      (u64)mctx->trig_buf == 0ULL || mctx->jit_exec_fn == nullptr ||
      mctx->prod_mk_head == 0ULL) {
    return 0ULL;
  }
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfWpTrigger *trig = mctx->trig_buf;
  u32 trig_rc = lk_ro_recognize_wp_trigger(e, cfg->rsl_wp_name, cfg->eval_wp_name, trig);
  if (trig_rc != 0u) { return 0ULL; }
  u32 kind = trig->kind;
  if (kind != LK_SF_TRIG_RUN_SAFE_LQB0_WP && kind != LK_SF_TRIG_EVAL_WP_LQB0) {
    return 0ULL;
  }
  if (kind == LK_SF_TRIG_RUN_SAFE_LQB0_WP && mctx->res_ok_head == 0ULL) { return 0ULL; }
  return lk_sf_v2_mode_v_cb_gates(rt, wctx, mctx, kind);
}
"

/-! ## 4. V2 NativeBin Callback (`lk_sf_v2_nb_check_proof`, Explicit `(64, 128)` + Rooted Guards)
-/

lk_cpp0! lkSfV2NbCbSrc "
#include \"lk_sf_v2_ind.hpp\"
#include \"lk_sf_native_bin.hpp\"

extern \"C\" {
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  u64 lk_sf_nb_find_seg_start(u8 *s, u64 pos);
  u32 lk_sf_nb_ro_str_eq_slice(u64 s_o, u8 *ptr, u64 len);
  u32 lk_sf_nb_recognize_trigger(
      u64 e, LkSfNativeBinEntry *tbl, u64 num_entries, LkSfNativeBinTrig *out);
  u64 lk_sf_nb_mk_app_borrowed_nat(LkRuntime *rt, u64 head, u64 nat_obj);
  u64 lk_sf_nb_mk_expected_type(
      LkRuntime *rt, LkSfNativeBinCtx *nctx, LkSfNativeBinTrig *trig);
  u64 lk_sf_nb_alloc_copy_buf(LkRuntime *rt, u64 sb_nat, u64 *len_slot);
  u64 lk_sf_nb_alloc_zero_work(LkRuntime *rt, u64 work_cap);
  u64 lk_sf_nb_run_bin(LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx);
}

/* Shared Pass-1 Plain proof verifier against owned `exp_ty` with explicit `(64, 128)` TC bounds.
   Always releases `exp_ty` via RAII `scoped_obj_ref` on every exit path. */
extern \"C\" u32 lk_sf_v2_nb_verify_exp_ty(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx, u64 exp_ty) {
  LkEnv *env = wctx->env;
  LkTcState *tc_st = nctx->tc_st;
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  lean::scoped_obj_ref own_exp(rt, exp_ty);
  if (lk_env_const_proof_fastpath(
        rt, (BiPool *)0ULL, env, trig->proof_expr, own_exp.raw()) != 0u) {
    return 1u;
  }
  lk_sf_v2_sync_ctx_env(tc_st, env);
  u64 tc_raw = c0_mheap_malloc(&rt->mh, 120ULL);
  if (tc_raw == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  LkTypeChecker *tc = (LkTypeChecker *)tc_raw;
  lk_tc_init(tc, tc_st, LK_SAFETY_SAFE, LK_SF_V2_MAX_REC_DEPTH, LK_SF_V2_FUEL,
             (lean::AccelHooks *)0ULL);
  u64 inf_ty = lk_tc_check(tc, trig->proof_expr, lk_list_nil());
  u32 chk_err = tc->diag.err;
  if (inf_ty == 0ULL || chk_err != LK_ERR_OK) {
    if (inf_ty != 0ULL) { lk_dec(rt, inf_ty); }
    lk_tc_destroy(tc);
    c0_mheap_free(&rt->mh, tc_raw);
    if (chk_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  u32 deq = lk_tc_is_def_eq(tc, inf_ty, own_exp.raw());
  u32 deq_err = tc->diag.err;
  lk_dec(rt, inf_ty);
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, tc_raw);
  if (deq != LK_TC_TRUE || deq_err != LK_ERR_OK) {
    if (deq_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  return 1u;
}

/* Pass-1 Plain NativeBin proof checker with explicit `(64, 128)` stack-safe budgets and
   clean explicit null/bounds guards matching MR 119's rooted contracts. */
extern \"C\" u32 lk_sf_v2_nb_check_proof(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)nctx == 0ULL) {
    return 0u;
  }
  LkEnv *env = wctx->env;
  LkTcState *tc_st = nctx->tc_st;
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  if ((u64)env == 0ULL || (u64)tc_st == 0ULL || (u64)trig == 0ULL ||
      (u64)nctx->sing_heads == 0ULL || nctx->num_entries == 0ULL ||
      nctx->num_entries > LK_NB_MAX_TABLE_ENTRIES ||
      trig->entry_idx >= nctx->num_entries ||
      trig->proof_expr == 0ULL || lk_is_scalar(trig->proof_expr) != 0u) {
    return 0u;
  }
  u64 exp_ty = lk_sf_nb_mk_expected_type(rt, nctx, trig);
  if (exp_ty == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  return lk_sf_v2_nb_verify_exp_ty(rt, wctx, nctx, exp_ty);
}

extern \"C\" u64 lk_sf_v2_nb_cb_gates(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx) {
  LkEnv *env = wctx->env;
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) { return 0ULL; }
  if (lk_sf_verify_env_pinned(rt, env, nctx->pins, nctx->num_pins) == 0u) { return 0ULL; }
  if (lk_sf_v2_nb_check_proof(rt, wctx, nctx) == 0u) { return 0ULL; }
  return lk_sf_nb_run_bin(rt, wctx, nctx);
}

extern \"C\" u64 lk_sf_v2_native_bin_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) {
    return 0ULL;
  }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  LkSfNativeBinCtx *nctx = (LkSfNativeBinCtx *)cb_ctx;
  if ((u64)nctx->tc_st == 0ULL || (u64)nctx->pins == 0ULL || nctx->num_pins == 0ULL ||
      (u64)nctx->table == 0ULL || nctx->num_entries == 0ULL ||
      nctx->num_entries > LK_NB_MAX_TABLE_ENTRIES ||
      (u64)nctx->trig_buf == 0ULL || (u64)nctx->sing_heads == 0ULL ||
      nctx->sized_to_ba_head == 0ULL || nctx->zero_ba_head == 0ULL ||
      nctx->uint64_of_nat_head == 0ULL) {
    return 0ULL;
  }
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  if (lk_sf_nb_recognize_trigger(e, nctx->table, nctx->num_entries, trig) == 0u) {
    return 0ULL;
  }
  if (trig->entry_idx >= nctx->num_entries || nctx->sing_heads[trig->entry_idx] == 0ULL) {
    return 0ULL;
  }
  return lk_sf_v2_nb_cb_gates(rt, wctx, nctx);
}

/* Strictly read-only check that `nm` equals `ByteArray.mk`
   (`Name.str (Name.str Name.anonymous \"ByteArray\") \"mk\"`; `0` stackalloc, `0` allocs). */
extern \"C\" u32 lk_sf_v2_is_ba_mk_name(u64 nm) {
  if (lk_ro_is_ptr(nm) == 0u || lk_ro_obj_tag(nm) != LK_NB_NAME_STR_TAG) { return 0u; }
  u64 pre = lk_ro_ctor_get(nm, 0u);
  u64 s1 = lk_ro_ctor_get(nm, 1u);
  if (lk_ro_is_ptr(pre) == 0u || lk_ro_obj_tag(pre) != LK_NB_NAME_STR_TAG ||
      lk_ro_ctor_get(pre, 0u) != LK_NAME_ANON) {
    return 0u;
  }
  u64 s0 = lk_ro_ctor_get(pre, 1u);
  if (lk_ro_is_ptr(s1) == 0u || lk_ro_obj_tag(s1) != LK_TAG_STRING ||
      *(u64 *)(s1 + 8ULL) != 3ULL) {
    return 0u;
  }
  u8 *d1 = (u8 *)(s1 + 32ULL);
  if (d1[0ULL] != 109u || d1[1ULL] != 107u || d1[2ULL] != 0u) { return 0u; }
  if (lk_ro_is_ptr(s0) == 0u || lk_ro_obj_tag(s0) != LK_TAG_STRING ||
      *(u64 *)(s0 + 8ULL) != 10ULL) {
    return 0u;
  }
  u8 *d0 = (u8 *)(s0 + 32ULL);
  if (d0[0ULL] != 66u || d0[1ULL] != 121u || d0[2ULL] != 116u || d0[3ULL] != 101u ||
      d0[4ULL] != 65u || d0[5ULL] != 114u || d0[6ULL] != 114u || d0[7ULL] != 97u ||
      d0[8ULL] != 121u || d0[9ULL] != 0u) {
    return 0u;
  }
  return 1u;
}

/* Match 5-arg string symbol `sym_str_o` (e.g. `\"bv_solve_bytes_buf\"`) against the last
   `.`-component or full trigger name of an active `.data.rel.ro` `LkSfNativeBinEntry`. */
extern \"C\" u64 lk_sf_v2_nb5_table_find(
    LkSfNativeBinEntry *tbl, u64 num_entries, u64 sym_str_o) {
  u64 i = 0ULL;
  while (i < num_entries) {
    LkSfNativeBinEntry *ent = &tbl[i];
    if (ent->fn_ptr != nullptr && ent->out_len == 0ULL &&
        (u64)ent->trigger_name_ptr != 0ULL && ent->trigger_name_len != 0ULL) {
      u64 seg_start = lk_sf_nb_find_seg_start(ent->trigger_name_ptr, ent->trigger_name_len);
      u64 seg_len = ent->trigger_name_len - seg_start;
      if (seg_len != 0ULL &&
          lk_sf_nb_ro_str_eq_slice(
            sym_str_o, ent->trigger_name_ptr + seg_start, seg_len) != 0u) {
        return i;
      }
      if (lk_sf_nb_ro_str_eq_slice(
            sym_str_o, ent->trigger_name_ptr, ent->trigger_name_len) != 0u) {
        return i;
      }
    }
    i = i + 1ULL;
  }
  return num_entries;
}

/* Recognize ground 5-arg `evalNativeBinRc \"<sym>\" (ByteArray.mk b0) (ByteArray.mk b1) w hwp`
   headed by `eval_wp_name` against `.data.rel.ro` dispatch table `tbl[0..num_entries)`. */
extern \"C\" u32 lk_sf_v2_nb5_recognize(
    u64 e, u64 eval_wp_name, LkSfNativeBinEntry *tbl, u64 num_entries,
    LkSfNativeBinTrig *out) {
  if (eval_wp_name == 0ULL || lk_ro_is_ptr(e) == 0u ||
      lk_ro_obj_tag(e) != LK_EXPR_APP || lk_ro_expr_is_ground(e) == 0u) {
    return 0u;
  }
  u64 a_hwp = lk_ro_ctor_get(e, 1u);
  u64 e1 = lk_ro_ctor_get(e, 0u);
  if (lk_ro_is_ptr(e1) == 0u || lk_ro_obj_tag(e1) != LK_EXPR_APP) { return 0u; }
  u64 a_w = lk_ro_ctor_get(e1, 1u);
  u64 e2 = lk_ro_ctor_get(e1, 0u);
  if (lk_ro_is_ptr(e2) == 0u || lk_ro_obj_tag(e2) != LK_EXPR_APP) { return 0u; }
  u64 a_b1 = lk_ro_ctor_get(e2, 1u);
  u64 e3 = lk_ro_ctor_get(e2, 0u);
  if (lk_ro_is_ptr(e3) == 0u || lk_ro_obj_tag(e3) != LK_EXPR_APP) { return 0u; }
  u64 a_b0 = lk_ro_ctor_get(e3, 1u);
  u64 e4 = lk_ro_ctor_get(e3, 0u);
  if (lk_ro_is_ptr(e4) == 0u || lk_ro_obj_tag(e4) != LK_EXPR_APP) { return 0u; }
  u64 a_sym = lk_ro_ctor_get(e4, 1u);
  u64 hd = lk_ro_ctor_get(e4, 0u);
  if (lk_ro_is_ptr(hd) == 0u || lk_ro_obj_tag(hd) != LK_EXPR_CONST ||
      lk_ro_ctor_get(hd, 1u) != LK_LIST_NIL ||
      lk_name_eq((BiPool *)0ULL, lk_ro_ctor_get(hd, 0u), eval_wp_name) == 0u) {
    return 0u;
  }
  if (lk_ro_is_ptr(a_sym) == 0u || lk_ro_obj_tag(a_sym) != LK_EXPR_LIT) { return 0u; }
  u64 sym_lit = lk_ro_ctor_get(a_sym, 0u);
  if (lk_ro_is_ptr(sym_lit) == 0u || lk_ro_obj_tag(sym_lit) != LK_LIT_STR) { return 0u; }
  u64 idx = lk_sf_v2_nb5_table_find(tbl, num_entries, lk_ro_ctor_get(sym_lit, 0u));
  if (idx >= num_entries) { return 0u; }
  if (lk_ro_is_ptr(a_b0) == 0u || lk_ro_obj_tag(a_b0) != LK_EXPR_APP ||
      lk_ro_is_ptr(a_b1) == 0u || lk_ro_obj_tag(a_b1) != LK_EXPR_APP ||
      lk_ro_is_ptr(a_w) == 0u || lk_ro_obj_tag(a_w) != LK_EXPR_LIT) {
    return 0u;
  }
  u64 b0_fn = lk_ro_ctor_get(a_b0, 0u);
  u64 b1_fn = lk_ro_ctor_get(a_b1, 0u);
  if (lk_ro_is_ptr(b0_fn) == 0u || lk_ro_obj_tag(b0_fn) != LK_EXPR_CONST ||
      lk_ro_ctor_get(b0_fn, 1u) != LK_LIST_NIL ||
      lk_sf_v2_is_ba_mk_name(lk_ro_ctor_get(b0_fn, 0u)) == 0u ||
      lk_ro_is_ptr(b1_fn) == 0u || lk_ro_obj_tag(b1_fn) != LK_EXPR_CONST ||
      lk_ro_ctor_get(b1_fn, 1u) != LK_LIST_NIL ||
      lk_sf_v2_is_ba_mk_name(lk_ro_ctor_get(b1_fn, 0u)) == 0u) {
    return 0u;
  }
  u64 b0_le = lk_ro_ctor_get(a_b0, 1u);
  u64 b1_le = lk_ro_ctor_get(a_b1, 1u);
  if (lk_ro_is_ptr(b0_le) == 0u || lk_ro_obj_tag(b0_le) != LK_EXPR_LIT ||
      lk_ro_is_ptr(b1_le) == 0u || lk_ro_obj_tag(b1_le) != LK_EXPR_LIT) {
    return 0u;
  }
  u64 b0_l = lk_ro_ctor_get(b0_le, 0u);
  u64 b1_l = lk_ro_ctor_get(b1_le, 0u);
  u64 w_l = lk_ro_ctor_get(a_w, 0u);
  if (lk_ro_obj_tag(b0_l) != LK_LIT_NAT || lk_ro_obj_tag(b1_l) != LK_LIT_NAT ||
      lk_ro_obj_tag(w_l) != LK_LIT_NAT) {
    return 0u;
  }
  u64 b0_nat = lk_ro_ctor_get(b0_l, 0u);
  u64 b1_nat = lk_ro_ctor_get(b1_l, 0u);
  out->work_cap = 0ULL;
  if (lk_ro_nat_to_u64(lk_ro_ctor_get(w_l, 0u), &out->work_cap) == 0u ||
      out->work_cap > tbl[idx].max_work_cap) {
    return 0u;
  }
  if (lk_ro_sized_bytes_len(b0_nat, &out->b0_len) == 0u ||
      lk_ro_sized_bytes_len(b1_nat, &out->b1_len) == 0u) {
    return 0u;
  }
  u64 l0 = out->b0_len;
  u64 l1 = out->b1_len;
  u64 wc = out->work_cap;
  if (l0 > LK_NB_QBE3_MAX_BYTES || l1 > LK_NB_QBE3_MAX_BYTES - l0 ||
      wc > LK_NB_QBE3_MAX_BYTES - l0 - l1) {
    return 0u;
  }
  if (lk_ro_is_ptr(a_hwp) == 0u || lk_ro_expr_is_ground(a_hwp) == 0u) {
    return 0u;
  }
  out->entry_idx = idx;
  out->b0_nat = b0_nat;
  out->b1_nat = b1_nat;
  out->proof_expr = a_hwp;
  return 1u;
}

/* Pass-1 Plain 5-arg NativeBin proof checker rebuilding canonical
   `NativeBinWp a_sym (ByteArray.mk b0_nat) (ByteArray.mk b1_nat) a_w` from the pinned
   `ba_mk_name` and extracted `trig->{b0_nat, b1_nat}` (`(64, 128)` bounds, zero-leak OOM). */
extern \"C\" u32 lk_sf_v2_nb5_check_proof(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx, u64 e, u64 ba_mk_name) {
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  u64 wp_head = nctx->sing_heads[trig->entry_idx];
  if (wp_head == 0ULL || ba_mk_name == 0ULL) { return 0u; }
  u64 e1 = lk_ro_ctor_get(e, 0u);
  u64 a_w = lk_ro_ctor_get(e1, 1u);
  u64 e2 = lk_ro_ctor_get(e1, 0u);
  u64 e3 = lk_ro_ctor_get(e2, 0u);
  u64 e4 = lk_ro_ctor_get(e3, 0u);
  u64 a_sym = lk_ro_ctor_get(e4, 1u);
  lk_inc(ba_mk_name);
  u64 ba_mk = lk_expr_mk_const(rt, ba_mk_name, lk_list_nil());
  if (ba_mk == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  lean::scoped_obj_ref own_ba_mk(rt, ba_mk);
  u64 e_b0 = lk_sf_nb_mk_app_borrowed_nat(rt, own_ba_mk.raw(), trig->b0_nat);
  if (e_b0 == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  lean::scoped_obj_ref own_b0(rt, e_b0);
  u64 e_b1 = lk_sf_nb_mk_app_borrowed_nat(rt, own_ba_mk.raw(), trig->b1_nat);
  if (e_b1 == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  lean::scoped_obj_ref own_b1(rt, e_b1);
  lk_inc(wp_head);
  lk_inc(a_sym);
  u64 p1 = lk_expr_mk_app(rt, wp_head, a_sym);
  if (p1 == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  u64 p2 = lk_expr_mk_app(rt, p1, own_b0.steal());
  if (p2 == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  u64 p3 = lk_expr_mk_app(rt, p2, own_b1.steal());
  if (p3 == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  lk_inc(a_w);
  u64 exp_ty = lk_expr_mk_app(rt, p3, a_w);
  if (exp_ty == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0u; }
  return lk_sf_v2_nb_verify_exp_ty(rt, wctx, nctx, exp_ty);
}

/* Post-proof-gate 5-arg native binary runner invoking `.data.rel.ro` `entry->fn_ptr` via
   verified `callInd` and returning compact `NatLit rc` (`0` leaks on every path). */
extern \"C\" u64 lk_sf_v2_nb5_run_bin(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx) {
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  LkSfNativeBinEntry *ent = &nctx->table[trig->entry_idx];
  u64 b0_len = trig->b0_len;
  u64 b1_len = trig->b1_len;
  u64 wcap = trig->work_cap;
  u64 b0_raw = lk_sf_nb_alloc_copy_buf(rt, trig->b0_nat, &trig->b0_len);
  if (b0_raw == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
  u64 b1_raw = lk_sf_nb_alloc_copy_buf(rt, trig->b1_nat, &trig->b1_len);
  if (b1_raw == 0ULL) {
    c0_mheap_free(&rt->mh, b0_raw);
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 work_raw = lk_sf_nb_alloc_zero_work(rt, wcap);
  if (work_raw == 0ULL) {
    c0_mheap_free(&rt->mh, b1_raw);
    c0_mheap_free(&rt->mh, b0_raw);
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  LkSfNativeBinFn fn_ptr = ent->fn_ptr;
  u64 rc = fn_ptr(b0_raw, b0_len, b1_raw, b1_len, work_raw, wcap);
  c0_mheap_free(&rt->mh, work_raw);
  c0_mheap_free(&rt->mh, b1_raw);
  c0_mheap_free(&rt->mh, b0_raw);
  u64 rc_nat = lk_nat_from_u64(rt, rc);
  if (rc_nat == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
  u64 out_e = lk_cpp0_mk_nat_lit_expr(rt, rc_nat);
  if (out_e == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
  return out_e;
}

/* 5-arg `.data.rel.ro` NativeBin callback (`evalNativeBinRc \"<sym>\" b0 b1 w hwp`) enforcing
   `lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`, and `(64, 128)` Pass-1 Plain proof check. */
extern \"C\" u64 lk_sf_v2_native_bin5_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, LkSfNativeBinCtx *nctx, u64 eval_wp_name) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)nctx == 0ULL ||
      e == 0ULL || eval_wp_name == 0ULL) {
    return 0ULL;
  }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  if ((u64)nctx->tc_st == 0ULL || (u64)nctx->pins == 0ULL || nctx->num_pins == 0ULL ||
      (u64)nctx->table == 0ULL || nctx->num_entries == 0ULL ||
      nctx->num_entries > LK_NB_MAX_TABLE_ENTRIES ||
      (u64)nctx->trig_buf == 0ULL || (u64)nctx->sing_heads == 0ULL) {
    return 0ULL;
  }
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  if (lk_sf_v2_nb5_recognize(e, eval_wp_name, nctx->table, nctx->num_entries, trig) == 0u) {
    return 0ULL;
  }
  if (trig->entry_idx >= nctx->num_entries || nctx->sing_heads[trig->entry_idx] == 0ULL) {
    return 0ULL;
  }
  u64 ba_mk_name = 0ULL;
  u64 pi = 0ULL;
  while (pi < nctx->num_pins) {
    if (lk_sf_v2_is_ba_mk_name(nctx->pins[pi].name_obj) != 0u) {
      ba_mk_name = nctx->pins[pi].name_obj;
      break;
    }
    pi = pi + 1ULL;
  }
  if (ba_mk_name == 0ULL) { return 0ULL; }
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) { return 0ULL; }
  if (lk_sf_verify_env_pinned(rt, env, nctx->pins, nctx->num_pins) == 0u) { return 0ULL; }
  if (lk_sf_v2_nb5_check_proof(rt, wctx, nctx, e, ba_mk_name) == 0u) { return 0ULL; }
  return lk_sf_v2_nb5_run_bin(rt, wctx, nctx);
}
"

/-! ## 4b. PIC `.data.rel.ro` Dispatch-Table Accessors & Default Empty Rodata -/

/-- Leaf PIC accessor returning the address of `.data.rel.ro` `lk_sf_native_bin_table`. -/
@[expose] def lk_sf_v2_native_bin_table_ptr_body : Func [] [i64] :=
  fun _ _ _ => .roAddr "lk_sf_native_bin_table" fun p => .ret (.var p, ())

/-- Named `Fn` wrapper for `lk_sf_v2_native_bin_table_ptr`. -/
@[expose] def lk_sf_v2_native_bin_table_ptr : Fn :=
  { name := "lk_sf_v2_native_bin_table_ptr", as := [], rs := [i64]
  , body := lk_sf_v2_native_bin_table_ptr_body }

/-- Leaf PIC accessor loading the `u64` entry count from `.rodata` `lk_sf_native_bin_count`. -/
@[expose] def lk_sf_v2_native_bin_table_count_body : Func [] [i64] :=
  fun _ _ _ => .roAddr "lk_sf_native_bin_count" fun p =>
    .load i64 (.var p) fun n => .ret (.var n, ())

/-- Named `Fn` wrapper for `lk_sf_v2_native_bin_table_count`. -/
@[expose] def lk_sf_v2_native_bin_table_count : Fn :=
  { name := "lk_sf_v2_native_bin_table_count", as := [], rs := [i64]
  , body := lk_sf_v2_native_bin_table_count_body }

/-- Leaf PIC accessor returning the address of baked-in `.rodata` `lk_sf_v2_builtin_mv_bytes`. -/
@[expose] def lk_sf_v2_builtin_mv_ptr_body : Func [] [i64] :=
  fun _ _ _ => .roAddr "lk_sf_v2_builtin_mv_bytes" fun p => .ret (.var p, ())

/-- Named `Fn` wrapper for `lk_sf_v2_builtin_mv_ptr`. -/
@[expose] def lk_sf_v2_builtin_mv_ptr : Fn :=
  { name := "lk_sf_v2_builtin_mv_ptr", as := [], rs := [i64]
  , body := lk_sf_v2_builtin_mv_ptr_body }

/-- Leaf PIC accessor loading the `u64` byte length of baked-in `.rodata` `mv_kissat`. -/
@[expose] def lk_sf_v2_builtin_mv_len_body : Func [] [i64] :=
  fun _ _ _ => .roAddr "lk_sf_v2_builtin_mv_len_val" fun p =>
    .load i64 (.var p) fun n => .ret (.var n, ())

/-- Named `Fn` wrapper for `lk_sf_v2_builtin_mv_len`. -/
@[expose] def lk_sf_v2_builtin_mv_len : Fn :=
  { name := "lk_sf_v2_builtin_mv_len", as := [], rs := [i64]
  , body := lk_sf_v2_builtin_mv_len_body }

/-- All `4` PIC `.data.rel.ro`/`.rodata` accessors (`0` stackalloc, `0` args). -/
@[expose] def lkSfV2NbRoAccessor_fns : List Fn :=
  [ lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count
  , lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len ]

/-- Emit `.rodata` definitions for the baked-in verified `LKMV` pin blob (`mv_kissat` by default)
used by the 1-input `lk_sf_v2_check_single_file_std3` entrypoint. -/
@[expose] def mkLkSfV2BuiltinMvRodataDefs (mvBytes : List UInt8 := mv_kissat) : List RodataDef :=
  let bytesItem : RodataItem :=
    if mvBytes.isEmpty then .zero 8 else .bytes (ByteArray.mk mvBytes.toArray)
  let lenBytes := u64ToLeBytes (BitVec.ofNat 64 mvBytes.length)
  [ { name := "lk_sf_v2_builtin_mv_bytes", align := 8, items := [bytesItem], isGlobal := true }
  , { name := "lk_sf_v2_builtin_mv_len_val", align := 8
    , items := [.bytes (ByteArray.mk lenBytes.toArray)], isGlobal := true } ]

/-- Default `.data.rel.ro`/`.rodata` definitions (`0`-entry dispatch table + baked-in `mv_kissat`)
so `lkSfV2FullMod` and `lkSfV2FullSwarMod` remain 100% self-contained. -/
@[expose] def lkSfV2EmptyRodataDefs : List RodataDef :=
  [ { name := "lk_sf_native_bin_table", align := 8, items := [.zero 40], isGlobal := true }
  , { name := "lk_sf_native_bin_count", align := 8
    , items := [.bytes (ByteArray.mk (u64ToLeBytes 0#64).toArray)], isGlobal := true } ] ++
  mkLkSfV2BuiltinMvRodataDefs mv_kissat

/-- Emit `.rodata` trigger strings + `.data.rel.ro` `tableSym` (`mkNativeBinRodataDefs`) +
`.rodata` `lk_sf_native_bin_count` + baked-in `mv_kissat` `.rodata` for any `entries`. -/
@[expose] def mkLkSfV2NativeBinRodataDefs (tableSym : Sym) (entries : List NativeBinTableEntry)
    (builtinMv : List UInt8 := mv_kissat) : List RodataDef :=
  let cntBytes := u64ToLeBytes (BitVec.ofNat 64 entries.length)
  let tblDefs :=
    if entries.isEmpty then
      [ { name := tableSym, align := 8, items := [.zero 40], isGlobal := true }
      , { name := "lk_sf_native_bin_count", align := 8
        , items := [.bytes (ByteArray.mk (u64ToLeBytes 0#64).toArray)], isGlobal := true } ]
    else
      mkNativeBinRodataDefs tableSym entries ++
      [ { name := "lk_sf_native_bin_count", align := 8
        , items := [.bytes (ByteArray.mk cntBytes.toArray)], isGlobal := true } ]
  tblDefs ++ mkLkSfV2BuiltinMvRodataDefs builtinMv

theorem lk_sf_v2_native_bin_table_ptr_wf : lk_sf_v2_native_bin_table_ptr.Wf := by
  intro _ _ _ _ _ _
  exact .roAddr "lk_sf_native_bin_table" fun _ _ =>
    .ret (.cons (.var (List.Mem.head _)) .nil)

theorem lk_sf_v2_native_bin_table_count_wf : lk_sf_v2_native_bin_table_count.Wf := by
  intro _ _ _ _ _ _
  exact .roAddr "lk_sf_native_bin_count" fun _ _ =>
    .load i64 (.var (List.Mem.head _)) fun _ _ =>
      .ret (.cons (.var (List.Mem.head _)) .nil)

theorem lk_sf_v2_builtin_mv_ptr_wf : lk_sf_v2_builtin_mv_ptr.Wf := by
  intro _ _ _ _ _ _
  exact .roAddr "lk_sf_v2_builtin_mv_bytes" fun _ _ =>
    .ret (.cons (.var (List.Mem.head _)) .nil)

theorem lk_sf_v2_builtin_mv_len_wf : lk_sf_v2_builtin_mv_len.Wf := by
  intro _ _ _ _ _ _
  exact .roAddr "lk_sf_v2_builtin_mv_len_val" fun _ _ =>
    .load i64 (.var (List.Mem.head _)) fun _ _ =>
      .ret (.cons (.var (List.Mem.head _)) .nil)

theorem lkSfV2NbRoAccessor_fns_wf : ∀ f ∈ lkSfV2NbRoAccessor_fns, f.Wf := by
  intro f hf
  simp only [lkSfV2NbRoAccessor_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact lk_sf_v2_native_bin_table_ptr_wf
  · exact lk_sf_v2_native_bin_table_count_wf
  · exact lk_sf_v2_builtin_mv_ptr_wf
  · exact lk_sf_v2_builtin_mv_len_wf

/-! ## 4c. Runtime `<= std3` Canonical-Env & Decl Safety Gate (`lk_sf_v2_check_std3_decl`) -/

lk_cpp0! lkSfV2Std3Src "
#include \"lk_sf_v2_ind.hpp\"
#include \"lk_sf_native_bin.hpp\"

#ifndef LK_CINFO_QUOT
#define LK_CINFO_QUOT   4u
#endif
#ifndef LK_CINFO_INDUCT
#define LK_CINFO_INDUCT 5u
#endif
#ifndef LK_CINFO_CTOR
#define LK_CINFO_CTOR   6u
#endif
#ifndef LK_QUOT_TYPE
#define LK_QUOT_TYPE    0u
#endif
#ifndef LK_QUOT_CTOR
#define LK_QUOT_CTOR    1u
#endif
#ifndef LK_DEFVAL_SAFETY_OFF
#define LK_DEFVAL_SAFETY_OFF   32u
#endif
#ifndef LK_QUOTVAL_KIND_OFF
#define LK_QUOTVAL_KIND_OFF    8u
#endif
#ifndef LK_CTORVAL_IS_UNSAFE_OFF
#define LK_CTORVAL_IS_UNSAFE_OFF 40u
#endif
#ifndef LK_INDVAL_IS_UNSAFE_OFF
#define LK_INDVAL_IS_UNSAFE_OFF  49u
#endif

extern \"C\" {
  u64 lk_sf_env_find_local(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_sc_name_is_str1(u64 nm, u64 sz, u64 w0, u64 w1);
  u32 lk_sc_name_is_str2(u64 nm, u64 p_sz, u64 p_w0, u64 p_w1, u64 s_sz, u64 s_w0);
  u32 lk_sc_std_quot_tag(u64 nm);
  u32 lk_sc_lvl_is_param(BiPool *pool, u64 lv, u64 u_nm);
  u32 lk_sc_expr_is_bvar(u64 e, u64 idx);
  u32 lk_sc_expr_is_sort_zero(u64 e);
  u32 lk_sc_expr_is_const1_lvl(BiPool *pool, u64 e, u64 sz, u64 w0, u32 lvl_kind, u64 u_nm);
  u32 lk_sc_check_canon_std3_axiom(BiPool *pool, u64 ci);
  u64 lk_v2_ind_mk_short_name(LkRuntime *rt, u64 w_le, u64 len);
}

/* Verify `env` binds `Eq` as canonical `InductVal` (`[u]`, `nparams=2`, `nindices=1`, safe,
   `∀ (α : Sort u) (a b : α), Prop`, single ctor `Eq.refl`) and `Eq.refl` as canonical `CtorVal`
   (`cidx=0`, `nparams=2`, `nfields=0`, safe, `∀ (α : Sort u) (a : α), Eq.{u} α a a`). */
extern \"C\" u32 lk_sf_v2_env_has_canon_eq(BiPool *pool, LkEnv *env, u64 eq_nm) {
  u64 ci = lk_sf_env_find_local(pool, env, eq_nm);
  if (ci == 0ULL || lk_is_scalar(ci) != 0u || lk_obj_tag(ci) != LK_CINFO_INDUCT) { return 0u; }
  u64 iv = lk_ctor_get(ci, 0u);
  if (iv == 0ULL || lk_is_scalar(iv) != 0u ||
      lk_ctor_get_uint8(iv, LK_INDVAL_IS_UNSAFE_OFF) != 0u) { return 0u; }
  if (lk_ctor_get(iv, 1u) != 5ULL || lk_ctor_get(iv, 2u) != 3ULL) { return 0u; }
  u64 all = lk_ctor_get(iv, 3u);
  if (all == 0ULL || lk_is_scalar(all) != 0u || lk_ctor_get(all, 1u) != LK_LIST_NIL ||
      lk_sc_name_is_str1(lk_ctor_get(all, 0u), 3ULL, 0x0000000000007145ULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 ctors = lk_ctor_get(iv, 4u);
  if (ctors == 0ULL || lk_is_scalar(ctors) != 0u || lk_ctor_get(ctors, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 refl_nm = lk_ctor_get(ctors, 0u);
  if (lk_sc_name_is_str2(
        refl_nm, 3ULL, 0x0000000000007145ULL, 0ULL, 5ULL, 0x000000006C666572ULL) == 0u) {
    return 0u;
  }
  u64 cv = lk_ctor_get(iv, 0u);
  if (cv == 0ULL || lk_is_scalar(cv) != 0u) { return 0u; }
  if (lk_sc_name_is_str1(lk_ctor_get(cv, 0u), 3ULL, 0x0000000000007145ULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 lps = lk_ctor_get(cv, 1u);
  if (lps == 0ULL || lk_is_scalar(lps) != 0u || lk_ctor_get(lps, 1u) != LK_LIST_NIL) { return 0u; }
  u64 u_nm = lk_ctor_get(lps, 0u);
  u64 ty = lk_ctor_get(cv, 2u);
  if (ty == 0ULL || lk_is_scalar(ty) != 0u || lk_obj_tag(ty) != LK_EXPR_FORALLE) { return 0u; }
  u64 s_u = lk_ctor_get(ty, 1u);
  if (s_u == 0ULL || lk_is_scalar(s_u) != 0u || lk_obj_tag(s_u) != LK_EXPR_SORT ||
      lk_sc_lvl_is_param(pool, lk_ctor_get(s_u, 0u), u_nm) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(ty, 2u);
  if (b1 == 0ULL || lk_is_scalar(b1) != 0u || lk_obj_tag(b1) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(b1, 1u), 0ULL) == 0u) { return 0u; }
  u64 b2 = lk_ctor_get(b1, 2u);
  if (b2 == 0ULL || lk_is_scalar(b2) != 0u || lk_obj_tag(b2) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(b2, 1u), 1ULL) == 0u ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(b2, 2u)) == 0u) { return 0u; }
  u64 rci = lk_sf_env_find_local(pool, env, refl_nm);
  if (rci == 0ULL || lk_is_scalar(rci) != 0u || lk_obj_tag(rci) != LK_CINFO_CTOR) { return 0u; }
  u64 rcv = lk_ctor_get(rci, 0u);
  if (rcv == 0ULL || lk_is_scalar(rcv) != 0u ||
      lk_ctor_get_uint8(rcv, LK_CTORVAL_IS_UNSAFE_OFF) != 0u) { return 0u; }
  if (lk_sc_name_is_str1(lk_ctor_get(rcv, 1u), 3ULL, 0x0000000000007145ULL, 0ULL) == 0u ||
      lk_ctor_get(rcv, 2u) != 1ULL || lk_ctor_get(rcv, 3u) != 5ULL ||
      lk_ctor_get(rcv, 4u) != 1ULL) { return 0u; }
  u64 rcval = lk_ctor_get(rcv, 0u);
  if (rcval == 0ULL || lk_is_scalar(rcval) != 0u) { return 0u; }
  if (lk_sc_name_is_str2(
        lk_ctor_get(rcval, 0u), 3ULL, 0x0000000000007145ULL, 0ULL,
        5ULL, 0x000000006C666572ULL) == 0u) { return 0u; }
  u64 rlps = lk_ctor_get(rcval, 1u);
  if (rlps == 0ULL || lk_is_scalar(rlps) != 0u || lk_ctor_get(rlps, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 ru = lk_ctor_get(rlps, 0u);
  u64 rty = lk_ctor_get(rcval, 2u);
  if (rty == 0ULL || lk_is_scalar(rty) != 0u || lk_obj_tag(rty) != LK_EXPR_FORALLE) { return 0u; }
  u64 rs_u = lk_ctor_get(rty, 1u);
  if (rs_u == 0ULL || lk_is_scalar(rs_u) != 0u || lk_obj_tag(rs_u) != LK_EXPR_SORT ||
      lk_sc_lvl_is_param(pool, lk_ctor_get(rs_u, 0u), ru) == 0u) { return 0u; }
  u64 rb1 = lk_ctor_get(rty, 2u);
  if (rb1 == 0ULL || lk_is_scalar(rb1) != 0u || lk_obj_tag(rb1) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(rb1, 1u), 0ULL) == 0u) { return 0u; }
  u64 ret = lk_ctor_get(rb1, 2u);
  if (ret == 0ULL || lk_is_scalar(ret) != 0u || lk_obj_tag(ret) != LK_EXPR_APP ||
      lk_sc_expr_is_bvar(lk_ctor_get(ret, 1u), 0ULL) == 0u) { return 0u; }
  u64 e2 = lk_ctor_get(ret, 0u);
  if (e2 == 0ULL || lk_is_scalar(e2) != 0u || lk_obj_tag(e2) != LK_EXPR_APP ||
      lk_sc_expr_is_bvar(lk_ctor_get(e2, 1u), 0ULL) == 0u) { return 0u; }
  u64 e1 = lk_ctor_get(e2, 0u);
  if (e1 == 0ULL || lk_is_scalar(e1) != 0u || lk_obj_tag(e1) != LK_EXPR_APP ||
      lk_sc_expr_is_bvar(lk_ctor_get(e1, 1u), 1ULL) == 0u) { return 0u; }
  return lk_sc_expr_is_const1_lvl(pool, lk_ctor_get(e1, 0u), 3ULL, 0x0000000000007145ULL, 1u, ru);
}

/* Verify `env` binds `Iff` as canonical `InductVal` (`[]`, `nparams=2`, `nindices=0`, safe,
   `Prop → Prop → Prop`, single ctor `Iff.intro`) and `Iff.intro` as canonical `CtorVal`
   (`cidx=0`, `nparams=2`, `nfields=2`, safe, `∀ (a b : Prop), (a → b) → (b → a) → Iff a b`). */
extern \"C\" u32 lk_sf_v2_env_has_canon_iff(BiPool *pool, LkEnv *env, u64 iff_nm) {
  u64 ci = lk_sf_env_find_local(pool, env, iff_nm);
  if (ci == 0ULL || lk_is_scalar(ci) != 0u || lk_obj_tag(ci) != LK_CINFO_INDUCT) { return 0u; }
  u64 iv = lk_ctor_get(ci, 0u);
  if (iv == 0ULL || lk_is_scalar(iv) != 0u ||
      lk_ctor_get_uint8(iv, LK_INDVAL_IS_UNSAFE_OFF) != 0u) { return 0u; }
  if (lk_ctor_get(iv, 1u) != 5ULL || lk_ctor_get(iv, 2u) != 1ULL) { return 0u; }
  u64 all = lk_ctor_get(iv, 3u);
  if (all == 0ULL || lk_is_scalar(all) != 0u || lk_ctor_get(all, 1u) != LK_LIST_NIL ||
      lk_sc_name_is_str1(lk_ctor_get(all, 0u), 4ULL, 0x0000000000666649ULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 ctors = lk_ctor_get(iv, 4u);
  if (ctors == 0ULL || lk_is_scalar(ctors) != 0u || lk_ctor_get(ctors, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 in_nm = lk_ctor_get(ctors, 0u);
  if (lk_sc_name_is_str2(
        in_nm, 4ULL, 0x0000000000666649ULL, 0ULL, 6ULL, 0x0000006F72746E69ULL) == 0u) {
    return 0u;
  }
  u64 cv = lk_ctor_get(iv, 0u);
  if (cv == 0ULL || lk_is_scalar(cv) != 0u) { return 0u; }
  if (lk_sc_name_is_str1(lk_ctor_get(cv, 0u), 4ULL, 0x0000000000666649ULL, 0ULL) == 0u ||
      lk_ctor_get(cv, 1u) != LK_LIST_NIL) { return 0u; }
  u64 ty = lk_ctor_get(cv, 2u);
  if (ty == 0ULL || lk_is_scalar(ty) != 0u || lk_obj_tag(ty) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(ty, 1u)) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(ty, 2u);
  if (b1 == 0ULL || lk_is_scalar(b1) != 0u || lk_obj_tag(b1) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(b1, 1u)) == 0u ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(b1, 2u)) == 0u) { return 0u; }
  u64 ici = lk_sf_env_find_local(pool, env, in_nm);
  if (ici == 0ULL || lk_is_scalar(ici) != 0u || lk_obj_tag(ici) != LK_CINFO_CTOR) { return 0u; }
  u64 icv = lk_ctor_get(ici, 0u);
  if (icv == 0ULL || lk_is_scalar(icv) != 0u ||
      lk_ctor_get_uint8(icv, LK_CTORVAL_IS_UNSAFE_OFF) != 0u) { return 0u; }
  if (lk_sc_name_is_str1(lk_ctor_get(icv, 1u), 4ULL, 0x0000000000666649ULL, 0ULL) == 0u ||
      lk_ctor_get(icv, 2u) != 1ULL || lk_ctor_get(icv, 3u) != 5ULL ||
      lk_ctor_get(icv, 4u) != 5ULL) { return 0u; }
  u64 icval = lk_ctor_get(icv, 0u);
  if (icval == 0ULL || lk_is_scalar(icval) != 0u) { return 0u; }
  if (lk_sc_name_is_str2(
        lk_ctor_get(icval, 0u), 4ULL, 0x0000000000666649ULL, 0ULL,
        6ULL, 0x0000006F72746E69ULL) == 0u ||
      lk_ctor_get(icval, 1u) != LK_LIST_NIL) { return 0u; }
  u64 rty = lk_ctor_get(icval, 2u);
  if (rty == 0ULL || lk_is_scalar(rty) != 0u || lk_obj_tag(rty) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(rty, 1u)) == 0u) { return 0u; }
  u64 rb1 = lk_ctor_get(rty, 2u);
  if (rb1 == 0ULL || lk_is_scalar(rb1) != 0u || lk_obj_tag(rb1) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(rb1, 1u)) == 0u) { return 0u; }
  u64 rb2 = lk_ctor_get(rb1, 2u);
  if (rb2 == 0ULL || lk_is_scalar(rb2) != 0u || lk_obj_tag(rb2) != LK_EXPR_FORALLE) { return 0u; }
  u64 d_mp = lk_ctor_get(rb2, 1u);
  if (d_mp == 0ULL || lk_is_scalar(d_mp) != 0u || lk_obj_tag(d_mp) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(d_mp, 1u), 1ULL) == 0u ||
      lk_sc_expr_is_bvar(lk_ctor_get(d_mp, 2u), 1ULL) == 0u) { return 0u; }
  u64 rb3 = lk_ctor_get(rb2, 2u);
  if (rb3 == 0ULL || lk_is_scalar(rb3) != 0u || lk_obj_tag(rb3) != LK_EXPR_FORALLE) { return 0u; }
  u64 d_mpr = lk_ctor_get(rb3, 1u);
  if (d_mpr == 0ULL || lk_is_scalar(d_mpr) != 0u || lk_obj_tag(d_mpr) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(d_mpr, 1u), 1ULL) == 0u ||
      lk_sc_expr_is_bvar(lk_ctor_get(d_mpr, 2u), 3ULL) == 0u) { return 0u; }
  u64 ret = lk_ctor_get(rb3, 2u);
  if (ret == 0ULL || lk_is_scalar(ret) != 0u || lk_obj_tag(ret) != LK_EXPR_APP ||
      lk_sc_expr_is_bvar(lk_ctor_get(ret, 1u), 2ULL) == 0u) { return 0u; }
  u64 e1 = lk_ctor_get(ret, 0u);
  if (e1 == 0ULL || lk_is_scalar(e1) != 0u || lk_obj_tag(e1) != LK_EXPR_APP ||
      lk_sc_expr_is_bvar(lk_ctor_get(e1, 1u), 3ULL) == 0u) { return 0u; }
  u64 hd = lk_ctor_get(e1, 0u);
  if (hd == 0ULL || lk_is_scalar(hd) != 0u || lk_obj_tag(hd) != LK_EXPR_CONST ||
      lk_ctor_get(hd, 1u) != LK_LIST_NIL) { return 0u; }
  return lk_sc_name_is_str1(lk_ctor_get(hd, 0u), 4ULL, 0x0000000000666649ULL, 0ULL);
}

/* Verify `env` binds `Nonempty` as canonical `InductVal` (`[u]`, `nparams=1`, `nindices=0`, safe,
   `Sort u → Prop`, single ctor `Nonempty.intro`) and `Nonempty.intro` as canonical `CtorVal`
   (`cidx=0`, `nparams=1`, `nfields=1`, safe, `∀ (α : Sort u), α → Nonempty.{u} α`). */
extern \"C\" u32 lk_sf_v2_env_has_canon_nonempty(BiPool *pool, LkEnv *env, u64 ne_nm) {
  u64 ci = lk_sf_env_find_local(pool, env, ne_nm);
  if (ci == 0ULL || lk_is_scalar(ci) != 0u || lk_obj_tag(ci) != LK_CINFO_INDUCT) { return 0u; }
  u64 iv = lk_ctor_get(ci, 0u);
  if (iv == 0ULL || lk_is_scalar(iv) != 0u ||
      lk_ctor_get_uint8(iv, LK_INDVAL_IS_UNSAFE_OFF) != 0u) { return 0u; }
  if (lk_ctor_get(iv, 1u) != 3ULL || lk_ctor_get(iv, 2u) != 1ULL) { return 0u; }
  u64 all = lk_ctor_get(iv, 3u);
  if (all == 0ULL || lk_is_scalar(all) != 0u || lk_ctor_get(all, 1u) != LK_LIST_NIL ||
      lk_sc_name_is_str1(lk_ctor_get(all, 0u), 9ULL, 0x7974706D656E6F4EULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 ctors = lk_ctor_get(iv, 4u);
  if (ctors == 0ULL || lk_is_scalar(ctors) != 0u || lk_ctor_get(ctors, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 in_nm = lk_ctor_get(ctors, 0u);
  if (lk_sc_name_is_str2(
        in_nm, 9ULL, 0x7974706D656E6F4EULL, 0ULL, 6ULL, 0x0000006F72746E69ULL) == 0u) {
    return 0u;
  }
  u64 cv = lk_ctor_get(iv, 0u);
  if (cv == 0ULL || lk_is_scalar(cv) != 0u) { return 0u; }
  if (lk_sc_name_is_str1(lk_ctor_get(cv, 0u), 9ULL, 0x7974706D656E6F4EULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 lps = lk_ctor_get(cv, 1u);
  if (lps == 0ULL || lk_is_scalar(lps) != 0u || lk_ctor_get(lps, 1u) != LK_LIST_NIL) { return 0u; }
  u64 u_nm = lk_ctor_get(lps, 0u);
  u64 ty = lk_ctor_get(cv, 2u);
  if (ty == 0ULL || lk_is_scalar(ty) != 0u || lk_obj_tag(ty) != LK_EXPR_FORALLE) { return 0u; }
  u64 s_u = lk_ctor_get(ty, 1u);
  if (s_u == 0ULL || lk_is_scalar(s_u) != 0u || lk_obj_tag(s_u) != LK_EXPR_SORT ||
      lk_sc_lvl_is_param(pool, lk_ctor_get(s_u, 0u), u_nm) == 0u ||
      lk_sc_expr_is_sort_zero(lk_ctor_get(ty, 2u)) == 0u) { return 0u; }
  u64 ici = lk_sf_env_find_local(pool, env, in_nm);
  if (ici == 0ULL || lk_is_scalar(ici) != 0u || lk_obj_tag(ici) != LK_CINFO_CTOR) { return 0u; }
  u64 icv = lk_ctor_get(ici, 0u);
  if (icv == 0ULL || lk_is_scalar(icv) != 0u ||
      lk_ctor_get_uint8(icv, LK_CTORVAL_IS_UNSAFE_OFF) != 0u) { return 0u; }
  if (lk_sc_name_is_str1(lk_ctor_get(icv, 1u), 9ULL, 0x7974706D656E6F4EULL, 0ULL) == 0u ||
      lk_ctor_get(icv, 2u) != 1ULL || lk_ctor_get(icv, 3u) != 3ULL ||
      lk_ctor_get(icv, 4u) != 3ULL) { return 0u; }
  u64 icval = lk_ctor_get(icv, 0u);
  if (icval == 0ULL || lk_is_scalar(icval) != 0u) { return 0u; }
  if (lk_sc_name_is_str2(
        lk_ctor_get(icval, 0u), 9ULL, 0x7974706D656E6F4EULL, 0ULL,
        6ULL, 0x0000006F72746E69ULL) == 0u) { return 0u; }
  u64 rlps = lk_ctor_get(icval, 1u);
  if (rlps == 0ULL || lk_is_scalar(rlps) != 0u || lk_ctor_get(rlps, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 ru = lk_ctor_get(rlps, 0u);
  u64 rty = lk_ctor_get(icval, 2u);
  if (rty == 0ULL || lk_is_scalar(rty) != 0u || lk_obj_tag(rty) != LK_EXPR_FORALLE) { return 0u; }
  u64 rs_u = lk_ctor_get(rty, 1u);
  if (rs_u == 0ULL || lk_is_scalar(rs_u) != 0u || lk_obj_tag(rs_u) != LK_EXPR_SORT ||
      lk_sc_lvl_is_param(pool, lk_ctor_get(rs_u, 0u), ru) == 0u) { return 0u; }
  u64 rb1 = lk_ctor_get(rty, 2u);
  if (rb1 == 0ULL || lk_is_scalar(rb1) != 0u || lk_obj_tag(rb1) != LK_EXPR_FORALLE ||
      lk_sc_expr_is_bvar(lk_ctor_get(rb1, 1u), 0ULL) == 0u) { return 0u; }
  u64 ret = lk_ctor_get(rb1, 2u);
  if (ret == 0ULL || lk_is_scalar(ret) != 0u || lk_obj_tag(ret) != LK_EXPR_APP ||
      lk_sc_expr_is_bvar(lk_ctor_get(ret, 1u), 1ULL) == 0u) { return 0u; }
  return lk_sc_expr_is_const1_lvl(
      pool, lk_ctor_get(ret, 0u), 9ULL, 0x7974706D656E6F4EULL, 1u, ru);
}

/* Verify `env` binds `Quot` as `LK_CINFO_QUOT` (`LK_QUOT_TYPE`) and `Quot.mk` (`LK_QUOT_CTOR`). */
extern \"C\" u32 lk_sf_v2_env_has_canon_quot_types(
    BiPool *pool, LkEnv *env, u64 quot_nm, u64 qmk_nm) {
  u64 qci = lk_sf_env_find_local(pool, env, quot_nm);
  if (qci == 0ULL || lk_is_scalar(qci) != 0u || lk_obj_tag(qci) != LK_CINFO_QUOT) { return 0u; }
  u64 qv = lk_ctor_get(qci, 0u);
  if (qv == 0ULL || lk_is_scalar(qv) != 0u ||
      lk_ctor_get_uint8(qv, LK_QUOTVAL_KIND_OFF) != LK_QUOT_TYPE) { return 0u; }
  u64 mci = lk_sf_env_find_local(pool, env, qmk_nm);
  if (mci == 0ULL || lk_is_scalar(mci) != 0u || lk_obj_tag(mci) != LK_CINFO_QUOT) { return 0u; }
  u64 mv = lk_ctor_get(mci, 0u);
  if (mv == 0ULL || lk_is_scalar(mv) != 0u ||
      lk_ctor_get_uint8(mv, LK_QUOTVAL_KIND_OFF) != LK_QUOT_CTOR) { return 0u; }
  return 1u;
}

/* Full runtime `<= std3` soundness & safety gate over `(env, decl)`:
   - `LK_DECL_QUOT`: requires canonical `Eq`+`Eq.refl` in `env`.
   - `LK_DECL_AXIOM`: requires canonical `propext` / `Classical.choice` / `Quot.sound` via Layer-1
     `lk_sc_check_canon_std3_axiom` AND canonical `Eq`/`Iff`/`Nonempty`/`Quot`+`Quot.mk` in `env`.
   - `LK_DECL_DEFN`: requires `LK_SAFETY_SAFE` and non-`Quot*`/`Eq`/`Iff`/`Nonempty`/`False` name.
   - `LK_DECL_THM`: requires non-`Quot*`/`Eq`/`Iff`/`Nonempty`/`False` name.
   - `LK_DECL_INDUCT`: requires `is_unsafe == 0u` and no `Quot*` inductive or ctor names.
   - `LK_DECL_OPAQUE`, `LK_DECL_MUTUAL_DEFN`, unknown tags: unconditionally rejected (`0u`).
   Returns `1u` ok, `0u` reject, `2u` OOM (zero leaks on every path). */
extern \"C\" u32 lk_sf_v2_check_std3_decl(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || decl == 0ULL) { return 0u; }
  if (decl == LK_DECL_QUOT) {
    u64 eq_nm = lk_v2_ind_mk_short_name(rt, 0x7145ULL, 2ULL);
    if (eq_nm == 0ULL) { return 2u; }
    u32 ok = lk_sf_v2_env_has_canon_eq(pool, env, eq_nm);
    lk_dec(rt, eq_nm);
    return ok;
  }
  if (lk_is_scalar(decl) != 0u) { return 0u; }
  u32 kind = lk_decl_kind(decl);
  if (kind == LK_DECL_AXIOM) {
    if (lk_sc_check_canon_std3_axiom(pool, decl) == 0u) { return 0u; }
    u64 cval = lk_ctor_get(lk_ctor_get(decl, 0u), 0u);
    u64 nm = lk_ctor_get(cval, 0u);
    u64 ty = lk_ctor_get(cval, 2u);
    if (lk_sc_name_is_str1(nm, 8ULL, 0x00747865706F7270ULL, 0ULL) != 0u) {
      u64 b2 = lk_ctor_get(lk_ctor_get(ty, 2u), 2u);
      u64 iff_c = lk_ctor_get(lk_ctor_get(lk_ctor_get(b2, 1u), 0u), 0u);
      u64 eq_c = lk_ctor_get(lk_ctor_get(lk_ctor_get(lk_ctor_get(b2, 2u), 0u), 0u), 0u);
      if (lk_sf_v2_env_has_canon_eq(pool, env, lk_ctor_get(eq_c, 0u)) == 0u) { return 0u; }
      return lk_sf_v2_env_has_canon_iff(pool, env, lk_ctor_get(iff_c, 0u));
    }
    if (lk_sc_name_is_str2(
          nm, 10ULL, 0x6163697373616C43ULL, 0x000000000000006CULL,
          7ULL, 0x00006563696F6863ULL) != 0u) {
      u64 ne_c = lk_ctor_get(lk_ctor_get(lk_ctor_get(ty, 2u), 1u), 0u);
      return lk_sf_v2_env_has_canon_nonempty(pool, env, lk_ctor_get(ne_c, 0u));
    }
    if (lk_sc_name_is_str2(
          nm, 5ULL, 0x00000000746F7551ULL, 0ULL, 6ULL, 0x000000646E756F73ULL) != 0u) {
      u64 b4 = lk_ctor_get(lk_ctor_get(lk_ctor_get(lk_ctor_get(ty, 2u), 2u), 2u), 2u);
      u64 ret = lk_ctor_get(b4, 2u);
      u64 qmk_c = lk_ctor_get(lk_ctor_get(lk_ctor_get(lk_ctor_get(ret, 1u), 0u), 0u), 0u);
      u64 eq1 = lk_ctor_get(lk_ctor_get(ret, 0u), 0u);
      u64 eq_c = lk_ctor_get(eq1, 0u);
      u64 qt_c = lk_ctor_get(lk_ctor_get(lk_ctor_get(eq1, 1u), 0u), 0u);
      if (lk_sf_v2_env_has_canon_eq(pool, env, lk_ctor_get(eq_c, 0u)) == 0u) { return 0u; }
      return lk_sf_v2_env_has_canon_quot_types(
          pool, env, lk_ctor_get(qt_c, 0u), lk_ctor_get(qmk_c, 0u));
    }
    return 0u;
  }
  if (kind == LK_DECL_DEFN) {
    u64 v = lk_ctor_get(decl, 0u);
    if (v == 0ULL || lk_is_scalar(v) != 0u ||
        lk_ctor_get_uint8(v, LK_DEFVAL_SAFETY_OFF) != LK_SAFETY_SAFE) {
      return 0u;
    }
    u64 cval = lk_ctor_get(v, 0u);
    if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
    u64 nm = lk_ctor_get(cval, 0u);
    if (lk_sc_std_quot_tag(nm) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 3ULL, 0x0000000000007145ULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 4ULL, 0x0000000000666649ULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 9ULL, 0x7974706D656E6F4EULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 6ULL, 0x00000065736C6146ULL, 0ULL) != 0u) { return 0u; }
    return 1u;
  }
  if (kind == LK_DECL_THM) {
    u64 v = lk_ctor_get(decl, 0u);
    if (v == 0ULL || lk_is_scalar(v) != 0u) { return 0u; }
    u64 cval = lk_ctor_get(v, 0u);
    if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
    u64 nm = lk_ctor_get(cval, 0u);
    if (lk_sc_std_quot_tag(nm) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 3ULL, 0x0000000000007145ULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 4ULL, 0x0000000000666649ULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 9ULL, 0x7974706D656E6F4EULL, 0ULL) != 0u) { return 0u; }
    if (lk_sc_name_is_str1(nm, 6ULL, 0x00000065736C6146ULL, 0ULL) != 0u) { return 0u; }
    return 1u;
  }
  if (kind == LK_DECL_INDUCT) {
    if (lk_decl_is_unsafe_induct(decl) != 0u) { return 0u; }
    u64 ts = lk_decl_induct_types(decl);
    while (ts != 0ULL && lk_is_scalar(ts) == 0u) {
      u64 it = lk_ctor_get(ts, 0u);
      if (it == 0ULL || lk_is_scalar(it) != 0u) { return 0u; }
      if (lk_sc_std_quot_tag(lk_indtype_name(it)) != 0u) { return 0u; }
      u64 cs = lk_indtype_ctors(it);
      while (cs != 0ULL && lk_is_scalar(cs) == 0u) {
        u64 c = lk_ctor_get(cs, 0u);
        if (c == 0ULL || lk_is_scalar(c) != 0u) { return 0u; }
        if (lk_sc_std_quot_tag(lk_ctor_decl_name(c)) != 0u) { return 0u; }
        cs = lk_ctor_get(cs, 1u);
      }
      ts = lk_ctor_get(ts, 1u);
    }
    return 1u;
  }
  return 0u;
}
"

/-! ## 5. V2 Top-Level Single-File Drivers (`lk_sf_v2_check_*`, Explicit `(64, 128)` + Guard) -/

lk_cpp0! lkSfV2EntrySrc "
#include \"lk_sf_v2_ind.hpp\"
#include \"lk_sf_native_bin.hpp\"

/* Unified Option-B V2 accelerator context holding both Mode-V JIT/CoreVM and `.data.rel.ro`
   NativeBin dispatch contexts (`16` B, heap-allocated, `0` stackalloc). */
struct LkSfV2AccelCtx {
  LkSfModeVCtx     *mctx;
  LkSfNativeBinCtx *nb_ctx;
};

static_assert(sizeof(LkSfV2AccelCtx) == 16ULL, \"LkSfV2AccelCtx must be 16 bytes\");
static_assert(offsetof(LkSfV2AccelCtx, mctx) == 0ULL, \"LkSfV2AccelCtx.mctx off\");
static_assert(offsetof(LkSfV2AccelCtx, nb_ctx) == 8ULL, \"LkSfV2AccelCtx.nb_ctx off\");

extern \"C\" {
  u32 lk_sf_v2_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  u64 lk_sf_v2_ad_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_sf_v2_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_sf_v2_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_sf_v2_ad_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_sf_v2_ad_add_inductive(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u64 lk_sf_v2_mode_v_cb(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  u64 lk_sf_v2_native_bin_cb(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  u64 lk_sf_v2_native_bin5_cb(
      LkRuntime *rt, LkWhnfCtx *wctx, u64 e, LkSfNativeBinCtx *nctx, u64 eval_wp_name);
  u32 lk_sf_v2_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  LkSfNativeBinEntry *lk_sf_v2_native_bin_table_ptr(void);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
}

/* Unified Option-B V2 accelerator callback: tries `.data.rel.ro` NativeBin dispatch first
   (4-arg `lk_sf_v2_native_bin_cb`, then 5-arg `lk_sf_v2_native_bin5_cb`), then falls through
   to Mode-V CoreVM / parametric JIT (`lk_sf_v2_mode_v_cb`). */
extern \"C\" u64 lk_sf_v2_accel_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) {
    return 0ULL;
  }
  LkSfV2AccelCtx *actx = (LkSfV2AccelCtx *)cb_ctx;
  if ((u64)actx->nb_ctx != 0ULL) {
    u64 res = lk_sf_v2_native_bin_cb(rt, wctx, e, (void *)actx->nb_ctx);
    if (res != 0ULL || wctx->last_err != 0u) {
      return res;
    }
    if ((u64)actx->mctx != 0ULL && (u64)actx->mctx->hook_cfg != 0ULL) {
      u64 res5 = lk_sf_v2_native_bin5_cb(
          rt, wctx, e, actx->nb_ctx, actx->mctx->hook_cfg->eval_wp_name);
      if (res5 != 0ULL || wctx->last_err != 0u) {
        return res5;
      }
    }
  }
  if ((u64)actx->mctx != 0ULL) {
    return lk_sf_v2_mode_v_cb(rt, wctx, e, (void *)actx->mctx);
  }
  return 0ULL;
}

/* Option-B single-declaration checker:
   1. Enforces `depth <= 64`, `M = 0` (zero `.mdata`), and name depth `<= 64` via
      `lk_sf_v2_decl_depth_no_mdata`.
   2. Sets explicit `ctx->max_rec_depth = 64ULL; ctx->fuel = 128ULL;`.
   3. Dispatches inductives directly to `lk_sf_v2_ad_add_inductive` (ZERO `Env/Inductive*`). */
extern \"C\" u32 lk_sf_v2_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u32 check_flag,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)st == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) {
    return 13u;
  }
  LkEnv *env = st->env;
  if (env->upstream_env != 0ULL) {
    return 13u;
  }
  u32 gd = lk_sf_v2_decl_depth_no_mdata(rt, decl, LK_SF_V2_MAX_EXPR_DEPTH);
  if (gd == 2u) {
    return 15u;
  }
  if (gd == 0u) {
    return 13u;
  }
  u32 s3 = lk_sf_v2_check_std3_decl(rt, pool, env, decl);
  if (s3 == 2u) {
    return 15u;
  }
  if (s3 == 0u) {
    return 13u;
  }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL);
  if (ctx_raw == 0ULL) {
    return 15u;
  }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) {
    c0_mheap_free(&rt->mh, ctx_raw);
    return 15u;
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st;
  ctx->hooks = hooks;
  ctx->max_rec_depth = LK_SF_V2_MAX_REC_DEPTH;
  ctx->fuel = LK_SF_V2_FUEL;
  ctx->last_err = 0u;
  ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_v2_ad_check;
  ops->ensure_sort_fn = lk_sf_v2_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v2_ad_is_prop;
  ops->is_def_eq_fn = lk_sf_v2_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v2_ad_add_inductive;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u;
  ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, check_flag, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v2_check_decl(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u32 check_flag) {
  return lk_sf_v2_check_decl_hooks(rt, pool, st, decl, check_flag, (lean::AccelHooks *)0ULL);
}

extern \"C\" u32 lk_sf_v2_check_decls_hooks(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL) {
    return 13u;
  }
  if (env->upstream_env != 0ULL) {
    return 13u;
  }
  if (n_decls != 0ULL && (u64)decls == 0ULL) {
    return 13u;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) {
    return 15u;
  }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, pool, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw);
    return 15u;
  }
  u64 i = 0ULL;
  u32 rc = 0u;
  while (i < n_decls) {
    rc = lk_sf_v2_check_decl_hooks(rt, pool, st, decls[i], 1u, hooks);
    if (rc != 0u) {
      break;
    }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  c0_mheap_free(&rt->mh, st_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v2_check_decls(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls) {
  return lk_sf_v2_check_decls_hooks(rt, pool, env, decls, n_decls, (lean::AccelHooks *)0ULL);
}

extern \"C\" u32 lk_sf_v2_check_file_from_empty(
    LkRuntime *rt, BiPool *pool, u64 *decls, u64 n_decls, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) {
    return 13u;
  }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 64ULL);
  if (env_raw == 0ULL) {
    return 15u;
  }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v2_check_decls_hooks(rt, pool, env, decls, n_decls, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

extern \"C\" u64 lk_sf_v2_check_decls_native(
    u64 rt, u64 pool, u64 env, u64 decls, u64 n_decls, u64 hooks) {
  u32 rc = lk_sf_v2_check_decls_hooks(
      (LkRuntime *)rt, (BiPool *)pool, (LkEnv *)env, (u64 *)decls, n_decls,
      (lean::AccelHooks *)hooks);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v2_check_file_native(
    u64 rt, u64 pool, u64 decls, u64 n_decls, u64 hooks) {
  u32 rc = lk_sf_v2_check_file_from_empty(
      (LkRuntime *)rt, (BiPool *)pool, (u64 *)decls, n_decls, (lean::AccelHooks *)hooks);
  return (u64)rc;
}

/* Unified Mode-V + `.data.rel.ro` NativeBin driver taking `jit_exec_fn` parametrically so
   either `lk_sf_corevm_exec_cb` or real `JitWpX64` plugs straight in alongside live Kissat /
   multi-bin `.data.rel.ro` `lk_sf_native_bin_table` dispatch (`0` stackalloc). */
extern \"C\" u32 lk_sf_v2_check_file_mode_v_with_jit(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    LkSfJitExecCb jit_exec_fn, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) {
    return 13u;
  }
  LkSfNativeBinEntry *nb_tbl = lk_sf_v2_native_bin_table_ptr();
  u64 tbl_count = lk_sf_v2_native_bin_table_count();
  if (tbl_count > LK_NB_MAX_TABLE_ENTRIES) {
    return 13u;
  }
  u64 blk = c0_mheap_malloc(&rt->mh, 624ULL + tbl_count * 8ULL);
  if (blk == 0ULL) {
    return 15u;
  }
  LkTcState *tc_st = (LkTcState *)blk;
  if (lk_tc_state_init(tc_st, rt, (BiPool *)0ULL, (LkEnv *)0ULL) == 0u) {
    c0_mheap_free(&rt->mh, blk);
    return 15u;
  }
  LkSfHookCfg *cfg = (LkSfHookCfg *)(blk + 216ULL);
  cfg->rsl_wp_name = mv->rsl_wp_name;
  cfg->eval_wp_name = mv->eval_wp_name;
  cfg->pins = mv->pins;
  cfg->num_pins = mv->num_pins;
  LkSfWpTrigger *trig = (LkSfWpTrigger *)(blk + 248ULL);
  trig->kind = 0u;
  trig->_pad = 0u;
  trig->prog_nat = 0ULL;
  trig->inbuf_nat = 0ULL;
  trig->scr_len = 0ULL;
  trig->fuel = 0ULL;
  trig->proof_expr = 0ULL;
  LkSfModeVCtx *mctx = (LkSfModeVCtx *)(blk + 296ULL);
  mctx->tc_st = tc_st;
  mctx->hook_cfg = cfg;
  mctx->trig_buf = trig;
  mctx->res_ok_head = mv->res_ok_head;
  mctx->prod_mk_head = mv->prod_mk_head;
  mctx->cs_within_head = mv->cs_within_head;
  mctx->cs_head = mv->cs_head;
  mctx->jit_exec_fn = jit_exec_fn;
  mctx->out_rc_nat = 0ULL;
  mctx->out_buf_nat = 0ULL;
  mctx->max_rec_depth = LK_SF_V2_MAX_REC_DEPTH;
  mctx->fuel = LK_SF_V2_FUEL;
  mctx->_reserved = 0ULL;
  LkSfNativeBinTrig *nb_trig = (LkSfNativeBinTrig *)(blk + 448ULL);
  nb_trig->entry_idx = 0ULL;
  nb_trig->b0_nat = 0ULL;
  nb_trig->b1_nat = 0ULL;
  nb_trig->b0_len = 0ULL;
  nb_trig->b1_len = 0ULL;
  nb_trig->work_cap = 0ULL;
  nb_trig->proof_expr = 0ULL;
  u64 *sing_heads = (tbl_count > 0ULL) ? (u64 *)(blk + 624ULL) : (u64 *)0ULL;
  u64 si = 0ULL;
  while (si < tbl_count) {
    sing_heads[si] = mv->cs_head;
    si = si + 1ULL;
  }
  LkSfNativeBinCtx *nb_ctx = (LkSfNativeBinCtx *)(blk + 504ULL);
  nb_ctx->tc_st = tc_st;
  nb_ctx->pins = mv->pins;
  nb_ctx->num_pins = mv->num_pins;
  nb_ctx->table = nb_tbl;
  nb_ctx->num_entries = tbl_count;
  nb_ctx->trig_buf = nb_trig;
  nb_ctx->sing_heads = sing_heads;
  nb_ctx->sized_to_ba_head = mv->res_ok_head;
  nb_ctx->zero_ba_head = mv->prod_mk_head;
  nb_ctx->uint64_of_nat_head = mv->cs_within_head;
  nb_ctx->max_rec_depth = LK_SF_V2_MAX_REC_DEPTH;
  nb_ctx->fuel = LK_SF_V2_FUEL;
  nb_ctx->_reserved = 0ULL;
  LkSfV2AccelCtx *actx = (LkSfV2AccelCtx *)(blk + 608ULL);
  actx->mctx = mctx;
  actx->nb_ctx = nb_ctx;
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  lk_cpp0_accel_hooks_init(hooks, lk_sf_v2_accel_cb, (void *)actx, 1u);
  u32 rc = lk_sf_v2_check_file_from_empty(rt, (BiPool *)0ULL, decls, n_decls, hooks);
  if ((u64)out_hits_ptr != 0ULL) {
    *out_hits_ptr = hooks->hits;
  }
  lk_tc_state_destroy(tc_st);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u32 lk_sf_v2_check_file_mode_v(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv, u64 *out_hits_ptr) {
  return lk_sf_v2_check_file_mode_v_with_jit(
      rt, decls, n_decls, mv, lk_sf_corevm_exec_cb, out_hits_ptr);
}

extern \"C\" u64 lk_sf_v2_run_arena_decoded(
    LkRuntime *rt, u8 *file_ptr, u64 file_len, u8 *trusted_mv_ptr, u64 *out_hits_ptr) {
  u64 ab_raw = c0_mheap_malloc(&rt->mh, 88ULL);
  if (ab_raw == 0ULL) {
    return 15ULL;
  }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)ab_raw;
  ab->decls = (u64 *)0ULL;
  ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL;
  ab->mv.eval_wp_name = 0ULL;
  ab->mv.res_ok_head = 0ULL;
  ab->mv.prod_mk_head = 0ULL;
  ab->mv.cs_within_head = 0ULL;
  ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL;
  ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u;
  ab->mv._pad = 0u;
  u32 drc = lk_sf_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) {
    c0_mheap_free(&rt->mh, ab_raw);
    return (u64)drc;
  }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    rc = lk_sf_v2_check_file_mode_v_with_jit(
        rt, ab->decls, ab->n_decls, &ab->mv, lk_sf_corevm_exec_cb, out_hits_ptr);
  } else {
    rc = lk_sf_v2_check_file_from_empty(
        rt, (BiPool *)0ULL, ab->decls, ab->n_decls, (lean::AccelHooks *)0ULL);
  }
  lk_sf_free_mode_v_spec(rt, &ab->mv);
  lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v2_check_arena_native(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 trusted_mv_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) {
    *(u64 *)out_hits_ptr = 0ULL;
  }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) {
    return 15ULL;
  }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 rc = lk_sf_v2_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) {
    return 13ULL;
  }
  return rc;
}

/* Flagship TRUE 1-input `<= std3` single-file entrypoint: takes ONLY the raw untrusted input file
   `(file_ptr, file_len)` (ZERO `trusted_mv_ptr` side-input!). `mv_len = lk_sf_v2_builtin_mv_len()`
   is a non-zero sentinel indicating the self-delimiting baked-in `.rodata` `mv_kissat` blob is
   present (`lk_sf_decode_mode_v_blob` parses its own `LKMV` header/lengths). Enforces depth<=64,
   M=0, `lk_sf_v2_check_std3_decl`, `(64, 128)` TC bounds, NativeBin+CoreVM, and `leaked == 0`. */
extern \"C\" u64 lk_sf_v2_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  u64 mv_len = lk_sf_v2_builtin_mv_len();
  u64 mv_ptr = (mv_len != 0ULL) ? lk_sf_v2_builtin_mv_ptr() : 0ULL;
  return lk_sf_v2_check_arena_native(
      slab_ptr, slab_len, file_ptr, file_len, mv_ptr, out_hits_ptr);
}
"

/-! ## 6. Strictly Acyclic 4-Stage Option-B V2 DAG (ZERO Layer-3a `Env/Inductive*`!) -/

/-- The `13` strictly Layer-1-only helpers from `SingleFile/NativeBinCb` (excluding V1
`lk_sf_nb_check_proof`, `lk_sf_nb_cb_gates`, `lk_sf_native_bin_cb`, which are replaced by V2's
`(64, 128)`-bounded `lk_sf_v2_nb_*` inside `lkSfV2AdLayerMod`). -/
@[expose] def lkSfV2NbHelper_fns : List Fn :=
  lkSfNativeBin_fns.filter fun f =>
    f.name != "lk_sf_nb_check_proof" &&
    f.name != "lk_sf_nb_cb_gates" &&
    f.name != "lk_sf_native_bin_cb"

/-- Exact external callees of `lkSfV2NbHelper_fns` resolved strictly from Layer 1 (`lkSfRtLiveMod`)
+ Layer 1b (`lkSfAccHookMod`). -/
@[expose] def lkSfV2NbHelperExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV2NbHelper_fns (lkSfRtLive_fns ++ lkSfAccHook_fns))

/-- Acyclic `DirectCertGen` module for the `13` pure NativeBin helpers. -/
@[expose] def lkSfV2NbHelperMod : LeanQbe.T.Module :=
  { fns := lkSfV2NbHelper_fns, externs := lkSfV2NbHelperExterns, exits := [] }

/-- **Option-B Layer-3b (`lkSfV2AdLayerMod`, `108` fns):**
`SimpleInductV2` (`32` fns) + runtime depth/no-mdata guards (`4` fns) + V2 `AddDecl` adapters (`4`
fns) + `Env/AddDecl` (`29` fns) + V2 Mode-V callback (`7` fns) + V2 NativeBin 4-arg/5-arg callbacks
(`10` fns) + PIC `.data.rel.ro`/`.rodata` accessors (`4` fns) + `<= std3` canonical-env/decl gates
(`5` fns) + V2 top-level unified drivers (`13` fns). ZERO `Env/Inductive*` functions! -/
@[expose] def lkSfV2AdLayer_fns : List Fn :=
  lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns ++ lkAddDecl_fns ++
  lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++ lkSfV2Std3Src_fns ++
  lkSfV2EntrySrc_fns

/-- Exact external callees of `lkSfV2AdLayer_fns` resolved strictly from Layer 1 (`lkSfRtLiveMod`)
+ Layer 1b (`lkSfAccHookMod`) + Layer 2 (`lkSfTcEngineSccMod`) + `lkSfV2NbHelperMod`
(ZERO `Env/Inductive*` / `Env/InductiveNested*` / Layer-3a externs!). -/
@[expose] def lkSfV2AdLayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV2AdLayer_fns
        (lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ lkSfV2NbHelper_fns))

/-- Acyclic `DirectCertGen` module for Option-B Layer 3b (`lkSfV2AdLayerMod`). -/
@[expose] def lkSfV2AdLayerMod : LeanQbe.T.Module :=
  { fns := lkSfV2AdLayer_fns, externs := lkSfV2AdLayerExterns, exits := []
  , rodata := lkSfV2EmptyRodataDefs }

/-- Complete self-contained Option-B V2 single-file Lean 4.38.0 kernel module (x86-64, `0` externs,
`0` `UpstreamEnv`, **ZERO `Env/Inductive*` / `Env/InductiveNested*`**, `0` `.exit`, `0`
`stackalloc`, default empty `.data.rel.ro` `lk_sf_native_bin_table`). -/
@[expose] def lkSfV2FullMod : LeanQbe.T.Module :=
  { fns := lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV2AdLayer_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Complete self-contained Option-B V2 single-file kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV2FullSwarMod : LeanQbe.T.Module :=
  { fns := lkSfRtLiveSwar_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV2AdLayer_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Attach parametric `.data.rel.ro` dispatch-table + count `rodata` definitions to
`lkSfV2FullMod`. -/
@[expose] def lkSfV2FullModWithRodata (tableSym : Sym) (entries : List NativeBinTableEntry) :
    LeanQbe.T.Module :=
  { lkSfV2FullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- All newly authored V2 Layer-3b glue functions (`32 + 4 + 4 + 7 + 10 + 4 + 5 + 13 = 79` fns). -/
@[expose] def lkSfV2OwnGlue_fns : List Fn :=
  lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns ++
  lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
  lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns

/-- Public Option-B V2 single-file entrypoints exported by `lkSfV2FullMod`. -/
@[expose] def lkSfV2PublicSyms : List String :=
  [ "lk_sf_v2_name_depth_ok", "lk_sf_v2_expr_depth_no_mdata", "lk_sf_v2_decl_depth_no_mdata"
  , "lk_sf_v2_ad_add_inductive"
  , "lk_sf_v2_mode_v_check_proof", "lk_sf_v2_mode_v_cb"
  , "lk_sf_v2_nb_check_proof", "lk_sf_v2_native_bin_cb", "lk_sf_v2_native_bin5_cb"
  , "lk_sf_v2_native_bin_table_ptr", "lk_sf_v2_native_bin_table_count"
  , "lk_sf_v2_builtin_mv_ptr", "lk_sf_v2_builtin_mv_len"
  , "lk_sf_v2_check_std3_decl", "lk_sf_v2_accel_cb"
  , "lk_sf_v2_check_decl_hooks", "lk_sf_v2_check_decl"
  , "lk_sf_v2_check_decls_hooks", "lk_sf_v2_check_decls"
  , "lk_sf_v2_check_file_from_empty", "lk_sf_v2_check_file_mode_v_with_jit"
  , "lk_sf_v2_check_file_mode_v", "lk_sf_v2_run_arena_decoded"
  , "lk_sf_v2_check_decls_native", "lk_sf_v2_check_file_native"
  , "lk_sf_v2_check_arena_native", "lk_sf_v2_check_single_file_std3"
  ]

end

/-! ## 7. Compile-Time Structural, Zero-Inductive-Layer, & Acyclic DAG Guards -/

#guard lkSfV2GuardSrc_fns.length == 4
#guard lkSfV2AdCbSrc_fns.length == 4
#guard lkSfV2ModeVSrc_fns.length == 7
#guard lkSfV2NbCbSrc_fns.length == 10
#guard lkSfV2NbRoAccessor_fns.length == 4
#guard lkSfV2Std3Src_fns.length == 5
#guard lkSfV2EntrySrc_fns.length == 13
#guard lkSfV2NbHelper_fns.length == 13
#guard lkSfV2OwnGlue_fns.length == 79
#guard lkSfV2AdLayer_fns.length == 108
#guard lkSfV2FullMod.rodata.all RodataDef.alignOk
#guard (lkSfV2FullMod.rodata.map RodataDef.name).eraseDups.length == lkSfV2FullMod.rodata.length
#guard lkSfV2AdLayer_fns.all Fn.noStackAlloc
#guard lkSfV2AdLayer_fns.all (fun f => f.as.length <= 6)
#guard lkSfV2FullMod.fns.all Fn.noStackAlloc
#guard lkSfV2FullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV2FullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV2FullMod.exits == []
#guard lkSfV2FullSwarMod.exits == []
-- ZERO `UpstreamEnv` (`lk_up_*`) AND ZERO Layer-3a `Env/Inductive*` / `Env/InductiveNested*`!
#guard lkSfV2FullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" &&
  !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV2AdLayer_fns.map Fn.name).eraseDups.length == lkSfV2AdLayer_fns.length
#guard (lkSfV2FullMod.fns.map Fn.name).eraseDups.length == lkSfV2FullMod.fns.length
#guard (lkSfV2FullSwarMod.fns.map Fn.name).eraseDups.length == lkSfV2FullSwarMod.fns.length
-- Acyclic DAG verification!
#guard lkSfV2NbHelperMod.checkAcyclicTrie == true
#guard lkSfV2AdLayerMod.checkAcyclicTrie == true
-- Every external callee of `lkSfV2AdLayerMod` resolves strictly in L1 + L1b + L2 + NbHelper!
#guard lkSfV2NbHelperExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name || (lkSfAccHook_fns.map Fn.name).contains e.name)
#guard lkSfV2AdLayerExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name ||
  (lkSfV2NbHelper_fns.map Fn.name).contains e.name)
-- ZERO extern calls into Layer-3a `Env/Inductive*` / `Env/InductiveNested*`!
#guard lkSfV2AdLayerExterns.all (fun e => !(lkSfIndLayer_fns.map Fn.name).contains e.name)
-- Every extern signature of `lkSfV2AdLayerMod` matches its exact target `Fn.sig`!
#guard lkSfV2AdLayerExterns.all (fun e =>
  let pool := lkSfRtLive_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ lkSfV2NbHelper_fns
  match pool.find? (fun f => f.name == e.name) with
  | some f => f.as == e.as && f.rs == e.rs
  | none => false)
-- Zero undefined externs inside `lkSfV2FullMod` (every direct callee is defined with matching sig)!
#guard lkSfV2FullMod.fns.all (fun f =>
  f.callees.all (fun c =>
    match lkSfV2FullMod.fns.find? (fun g => g.name == c.1) with
    | some g => g.as == c.2.1 && g.rs == c.2.2
    | none => false))
#guard lkSfV2PublicSyms.all (fun s => (lkSfV2FullMod.fns.map Fn.name).contains s)

/-! ## 8. Machine-Checked `Fn.Wf`, `Nodup`, Acyclicity, & Extern Signature Proofs (`<= std3`) -/

public section

theorem lkSfV2NbHelper_fns_wf : ∀ f ∈ lkSfV2NbHelper_fns, f.Wf := by
  intro f hf
  exact lkSfNativeBin_fns_wf f (List.mem_filter.mp hf).1

theorem lkSfV2AdLayer_fns_wf : ∀ f ∈ lkSfV2AdLayer_fns, f.Wf := by
  intro f hf
  simp only [lkSfV2AdLayer_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact lkSfV2SimpleInd_fns_wf f h1
  · exact lkSfV2GuardSrc_fns_wf f h2
  · exact lkSfV2AdCbSrc_fns_wf f h3
  · exact lkAddDecl_fns_wf f h4
  · exact lkSfV2ModeVSrc_fns_wf f h5
  · exact lkSfV2NbCbSrc_fns_wf f h6
  · exact lkSfV2NbRoAccessor_fns_wf f h7
  · exact lkSfV2Std3Src_fns_wf f h8
  · exact lkSfV2EntrySrc_fns_wf f h9

theorem lkSfV2OwnGlue_fns_wf : ∀ f ∈ lkSfV2OwnGlue_fns, f.Wf := by
  intro f hf
  simp only [lkSfV2OwnGlue_fns, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact lkSfV2SimpleInd_fns_wf f h1
  · exact lkSfV2GuardSrc_fns_wf f h2
  · exact lkSfV2AdCbSrc_fns_wf f h3
  · exact lkSfV2ModeVSrc_fns_wf f h4
  · exact lkSfV2NbCbSrc_fns_wf f h5
  · exact lkSfV2NbRoAccessor_fns_wf f h6
  · exact lkSfV2Std3Src_fns_wf f h7
  · exact lkSfV2EntrySrc_fns_wf f h8

theorem lkSfV2FullMod_wf : ∀ f ∈ lkSfV2FullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV2FullMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfRtLive_fns_wf f h1
  · exact lkSfAccHook_fns_wf f h2
  · exact lkSfTcEngine_fns_wf f h3
  · exact lkSfV2NbHelper_fns_wf f h4
  · exact lkSfV2AdLayer_fns_wf f h5

theorem lkSfV2FullSwarMod_wf : ∀ f ∈ lkSfV2FullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV2FullSwarMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5
  · exact lkSfRtLiveSwar_fns_wf f h1
  · exact lkSfAccHook_fns_wf f h2
  · exact lkSfTcEngine_fns_wf f h3
  · exact lkSfV2NbHelper_fns_wf f h4
  · exact lkSfV2AdLayer_fns_wf f h5

theorem lkSfV2NbHelperMod_checkAcyclic : lkSfV2NbHelperMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV2AdLayerMod_checkAcyclic : lkSfV2AdLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV2AdLayer_names_nodup : (lkSfV2AdLayer_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV2AdLayer_fns.map Fn.name) = true)

theorem lkSfV2AdLayerExterns_in_l1_l1b_l2_nb :
    lkSfV2AdLayerExterns.all (fun e =>
      lkSfRtLiveNames.contains e.name ||
      (lkSfAccHook_fns.map Fn.name).contains e.name ||
      (lkSfTcEngine_fns.map Fn.name).contains e.name ||
      (lkSfV2NbHelper_fns.map Fn.name).contains e.name) = true := by
  t_kernel_rfl

end

#assert_std3 lkSfV2GuardSrc_fns_wf
#assert_std3 lkSfV2AdCbSrc_fns_wf
#assert_std3 lkSfV2ModeVSrc_fns_wf
#assert_std3 lkSfV2NbCbSrc_fns_wf
#assert_std3 lk_sf_v2_native_bin_table_ptr_wf
#assert_std3 lk_sf_v2_native_bin_table_count_wf
#assert_std3 lk_sf_v2_builtin_mv_ptr_wf
#assert_std3 lk_sf_v2_builtin_mv_len_wf
#assert_std3 lkSfV2NbRoAccessor_fns_wf
#assert_std3 lkSfV2Std3Src_fns_wf
#assert_std3 lkSfV2EntrySrc_fns_wf
#assert_std3 lkSfV2NbHelper_fns_wf
#assert_std3 lkSfV2AdLayer_fns_wf
#assert_std3 lkSfV2OwnGlue_fns_wf
#assert_std3 lkSfV2FullMod_wf
#assert_std3 lkSfV2FullSwarMod_wf
#assert_std3 lkSfV2NbHelperMod_checkAcyclic
#assert_std3 lkSfV2AdLayerMod_checkAcyclic
#assert_std3 lkSfV2AdLayer_names_nodup
#assert_std3 lkSfV2AdLayerExterns_in_l1_l1b_l2_nb

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
