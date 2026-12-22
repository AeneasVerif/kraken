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
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.MainLinkSccAuto
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Full Budget-Propagating Single-File Kernel (`SingleFile/KernelV3Budget`)

100% standalone, arch-free (`0` ISA imports, `<= std3`) Stage-3 kernel module combining
unchanged `DecodeV3.lean`, `KernelV3.lean`, and `SimpleInductV3.lean` into `lkSfV3BudgetFullMod`.

### What `KernelV3Budget` Adds (`S3-J`)
- Routes `ops->add_inductive_fn` in `lk_sf_v3b_check_decl_hooks` through
  `lk_sf_v3_add_inductive_budget` (`SimpleInductV3`) so `budget_packed = (rec_depth << 32) | fuel`
  propagates uniformly through BOTH normal declarations (`def`/`thm`/`axiom`/`quot`) AND `[induct]`
  declarations (`max_rec_depth <= 128`, default `fuel = 256`, probe cap `<= 65536`).
- Preserves EVERY Stage-3 and V2 security invariant verbatim:
  - `LKSF` v1 (`"LKSF"`) + v2 (`"LKS2"` + 1-byte `IndFlags`) decoding (`lk_sf_v3_decode_file`),
  - `LK_SF_V3_MAX_EXPR_DEPTH = 512ULL` & zero `.mdata` (`lk_sf_v3_decl_depth_no_mdata`),
  - `<= std3` canonical-env/decl gate (`lk_sf_v2_check_std3_decl`),
  - Mode-V + NativeBin accelerator (`lk_sf_v3_alloc_accel_blk`, `lk_sf_v2_accel_cb`, `evilBA` pin),
  - baked-in `.rodata` `mv_kissat` accessors, and `leaked == 0` arena teardown verification.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KernelV3Budget leaked arch imports: {arch.toList}"

public section

/-! ## 1. V3-Budget Unified Drivers & `lk_sf_v3b_check_single_file_std3_budget` -/

lk_cpp0! lkSfV3BudgetEntrySrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"

extern \"C\" {
  u32 lk_sf_v3_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u32 lk_sf_v3_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  u64 lk_sf_v3_ad_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_sf_v3_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_sf_v3_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_sf_v3_ad_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_sf_v3_add_inductive_budget(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u32 lk_sf_v2_check_std3_decl(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl);
  u64 lk_sf_v3_alloc_accel_blk(
      LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
}

/* Stage-3 single-decl checker with full budget propagation through BOTH normal decls AND
   `lk_sf_v3_add_inductive_budget` (`depth <= 512`, `M = 0`, `<= std3` gate, `rec_depth <= 128`,
   default `fuel = 256`, probe cap `<= 65536`). */
extern \"C\" u32 lk_sf_v3b_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)st == 0ULL || (u64)st->env == 0ULL || decl == 0ULL) { return 13u; }
  LkEnv *env = st->env;
  if (env->upstream_env != 0ULL) { return 13u; }
  u32 gd = lk_sf_v3_decl_depth_no_mdata(rt, decl, LK_SF_V3_MAX_EXPR_DEPTH);
  if (gd == 2u) { return 15u; }
  if (gd == 0u) { return 13u; }
  u32 s3 = lk_sf_v2_check_std3_decl(rt, pool, env, decl);
  if (s3 == 2u) { return 15u; }
  if (s3 == 0u) { return 13u; }
  u64 ctx_raw = c0_mheap_malloc(&rt->mh, 40ULL);
  if (ctx_raw == 0ULL) { return 15u; }
  u64 ops_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (ops_raw == 0ULL) { c0_mheap_free(&rt->mh, ctx_raw); return 15u; }
  u64 max_rd = LK_SF_V3_MAX_REC_DEPTH;
  u64 fuel = LK_SF_V3_FUEL;
  if (budget_packed != 0ULL) {
    u64 req_rd = budget_packed >> 32ULL;
    u64 req_fl = budget_packed & 0xFFFFFFFFULL;
    if (req_rd != 0ULL && req_rd < max_rd) { max_rd = req_rd; }
    if (req_fl != 0ULL) {
      fuel = (req_fl > LK_SF_V3_PROBE_MAX_FUEL) ? LK_SF_V3_PROBE_MAX_FUEL : req_fl;
    }
  }
  LkSfCtx *ctx = (LkSfCtx *)ctx_raw;
  ctx->st = st;
  ctx->hooks = hooks;
  ctx->max_rec_depth = max_rd;
  ctx->fuel = fuel;
  ctx->last_err = 0u;
  ctx->_pad = 0u;
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)ops_raw;
  ops->check_fn = lk_sf_v3_ad_check;
  ops->ensure_sort_fn = lk_sf_v3_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v3_ad_is_prop;
  ops->is_def_eq_fn = lk_sf_v3_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v3_add_inductive_budget;
  ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u;
  ops->_pad = 0u;
  u32 rc = lk_env_add_decl(rt, (void *)pool, env, decl, 1u, ops);
  c0_mheap_free(&rt->mh, ops_raw);
  c0_mheap_free(&rt->mh, ctx_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3b_check_decls_budget(
    LkRuntime *rt, LkEnv *env, u64 *decls, u64 n_decls, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL) { return 13u; }
  if (n_decls != 0ULL && (u64)decls == 0ULL) { return 13u; }
  if (env->upstream_env != 0ULL) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) { return 15u; }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, (BiPool *)0ULL, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw);
    return 15u;
  }
  u32 rc = 0u;
  u64 i = 0ULL;
  while (i < n_decls && rc == 0u) {
    rc = lk_sf_v3b_check_decl_hooks(rt, (BiPool *)0ULL, st, decls[i], budget_packed, hooks);
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  c0_mheap_free(&rt->mh, st_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3b_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 64ULL);
  if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v3b_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v3b_check_file_mode_v_with_jit(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    LkSfJitExecCb jit_exec_fn, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, jit_exec_fn, 0ULL);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3b_check_file_from_empty_budget(rt, decls, n_decls, 0ULL, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u32 lk_sf_v3b_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v3b_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u64 lk_sf_v3b_run_arena_decoded(
    LkRuntime *rt, u8 *file_ptr, u64 file_len, u8 *trusted_mv_ptr,
    u64 *out_hits_ptr, u64 budget_packed) {
  u64 ab_raw = c0_mheap_malloc(&rt->mh, 88ULL);
  if (ab_raw == 0ULL) { return 15ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)ab_raw;
  ab->decls = (u64 *)0ULL; ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL;
  ab->mv.res_ok_head = 0ULL; ab->mv.prod_mk_head = 0ULL;
  ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u; ab->mv._pad = 0u;
  u32 drc = lk_sf_v3_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) { c0_mheap_free(&rt->mh, ab_raw); return (u64)drc; }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    if (budget_packed == 0ULL) {
      rc = lk_sf_v3b_check_file_mode_v_with_jit(
          rt, ab->decls, ab->n_decls, &ab->mv, lk_sf_corevm_exec_cb, out_hits_ptr);
    } else {
      rc = lk_sf_v3b_check_file_mode_v_budget(
          rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    }
  } else {
    rc = lk_sf_v3b_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_free_mode_v_spec(rt, &ab->mv);
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v3b_check_arena_native(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 trusted_mv_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) { return 15ULL; }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 rc = lk_sf_v3b_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

/* Flagship Stage-3 budgeted single-file entrypoint: propagates `budget_packed = (rd << 32) | fl`
   through BOTH normal decls AND `lk_sf_v3_add_inductive_budget` (`LKSF` v1/v2, `depth <= 512`,
   `M = 0`, `<= std3`, `rec_depth <= 128`, default `fuel = 256`, probe cap `<= 65536`). */
extern \"C\" u64 lk_sf_v3b_check_single_file_std3_budget(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len,
    u64 out_hits_ptr, u64 budget_packed) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  if (slab_ptr == 0ULL || slab_len < 4096ULL) { return 15ULL; }
  u64 mv_len = lk_sf_v2_builtin_mv_len();
  u64 mv_ptr = (mv_len != 0ULL) ? lk_sf_v2_builtin_mv_ptr() : 0ULL;
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 rc = lk_sf_v3b_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

extern \"C\" u64 lk_sf_v3b_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v3b_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 2. Acyclic Module Packaging (Zero Edits to V2/V3, Zero Duplicate Symbols!) -/

/-- Layer-3b with `SimpleInductV2` (`32` fns prefix) replaced in topological order by
`SimpleInductV3` (`34` fns), giving `108 - 32 + 34 = 110` fns. -/
@[expose] def lkSfV3BudgetAdLayer_fns : List Fn :=
  lkSfV3SimpleInd_fns ++ lkSfV2AdLayer_fns.drop lkSfV2SimpleInd_fns.length

/-- Exact external callees of `lkSfV3BudgetEntrySrc_fns` resolved strictly from Layer 1 +
`DecodeV3` + Layer 1b + Layer 2 + V2 `NbHelper` + `lkSfV3BudgetAdLayer_fns` + `KernelV3`. -/
@[expose] def lkSfV3BudgetLayerExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3BudgetEntrySrc_fns
        (lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
         lkSfV2NbHelper_fns ++ lkSfV3BudgetAdLayer_fns ++ lkSfV3OwnGlue_fns))

/-- Acyclic `DirectCertGen`-compatible Stage-3-budget top layer (`9` new `lk_sf_v3b_*` fns). -/
@[expose] def lkSfV3BudgetLayerMod : LeanQbe.T.Module :=
  { fns := lkSfV3BudgetEntrySrc_fns, externs := lkSfV3BudgetLayerExterns, exits := [] }

/-- Complete self-contained Stage-3 budget-propagating single-file Lean 4.38.0 kernel module
(`0` externs, `0` `UpstreamEnv`, ZERO `Env/Inductive*`, `0` `.exit`, `0` `stackalloc`). -/
@[expose] def lkSfV3BudgetFullMod : LeanQbe.T.Module :=
  { fns := lkSfRtLive_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV3BudgetAdLayer_fns ++ lkSfV3OwnGlue_fns ++
           lkSfV3BudgetEntrySrc_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Complete self-contained Stage-3 budget-propagating kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV3BudgetFullSwarMod : LeanQbe.T.Module :=
  { fns := lkSfRtLiveSwar_fns ++ lkSfV3DecSrc_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++
           lkSfV2NbHelper_fns ++ lkSfV3BudgetAdLayer_fns ++ lkSfV3OwnGlue_fns ++
           lkSfV3BudgetEntrySrc_fns
    externs := []
    exits := []
    rodata := lkSfV2EmptyRodataDefs }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV3BudgetFullMod`. -/
@[expose] def lkSfV3BudgetFullModWithRodata (tableSym : Sym) (entries : List NativeBinTableEntry) :
    LeanQbe.T.Module :=
  { lkSfV3BudgetFullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Public Stage-3-budget entrypoints exported by `lkSfV3BudgetFullMod`. -/
@[expose] def lkSfV3BudgetPublicSyms : List String :=
  [ "lk_sf_v3_alloc_tc_budget", "lk_sf_v3_add_inductive_budget"
  , "lk_sf_v3b_check_decl_hooks", "lk_sf_v3b_check_decls_budget"
  , "lk_sf_v3b_check_file_from_empty_budget", "lk_sf_v3b_check_file_mode_v_with_jit"
  , "lk_sf_v3b_check_file_mode_v_budget", "lk_sf_v3b_run_arena_decoded"
  , "lk_sf_v3b_check_arena_native", "lk_sf_v3b_check_single_file_std3_budget"
  , "lk_sf_v3b_check_single_file_std3" ]

end

/-! ## 3. Compile-Time Structural, Zero-Duplicate, & Acyclic DAG Guards -/

#guard lkSfV3BudgetEntrySrc_fns.length == 9
#guard lkSfV3BudgetAdLayer_fns.length == 110
#guard lkSfV3BudgetFullMod.rodata.all RodataDef.alignOk
#guard (lkSfV3BudgetFullMod.rodata.map RodataDef.name).eraseDups.length ==
  lkSfV3BudgetFullMod.rodata.length
#guard lkSfV3BudgetEntrySrc_fns.all Fn.noStackAlloc
#guard lkSfV3BudgetEntrySrc_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3BudgetFullMod.fns.all Fn.noStackAlloc
#guard lkSfV3BudgetFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV3BudgetFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV3BudgetFullMod.exits == []
#guard lkSfV3BudgetFullSwarMod.exits == []
#guard lkSfV3BudgetFullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" &&
  f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" &&
  !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV3BudgetEntrySrc_fns.map Fn.name).eraseDups.length ==
  lkSfV3BudgetEntrySrc_fns.length
#guard (lkSfV3BudgetFullMod.fns.map Fn.name).eraseDups.length ==
  lkSfV3BudgetFullMod.fns.length
#guard (lkSfV3BudgetFullSwarMod.fns.map Fn.name).eraseDups.length ==
  lkSfV3BudgetFullSwarMod.fns.length
#guard lkSfV3BudgetLayerMod.checkAcyclicTrie == true
#guard lkSfV3BudgetLayerExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfV3DecSrc_fns.map Fn.name).contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name ||
  (lkSfV2NbHelper_fns.map Fn.name).contains e.name ||
  (lkSfV3BudgetAdLayer_fns.map Fn.name).contains e.name ||
  (lkSfV3OwnGlue_fns.map Fn.name).contains e.name)

/-! ## 4. Machine-Checked `Fn.Wf`, `Nodup`, & Acyclicity Proofs (`<= std3`, `#assert_std3`) -/

public section

theorem lkSfV3BudgetAdLayer_fns_wf : ∀ f ∈ lkSfV3BudgetAdLayer_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3BudgetAdLayer_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3SimpleInd_fns_wf f h1
  · exact lkSfV2AdLayer_fns_wf f (List.mem_of_mem_drop h2)

theorem lkSfV3BudgetFullMod_wf : ∀ f ∈ lkSfV3BudgetFullMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3BudgetFullMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact lkSfRtLive_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2
  · exact lkSfAccHook_fns_wf f h3
  · exact lkSfTcEngine_fns_wf f h4
  · exact lkSfV2NbHelper_fns_wf f h5
  · exact lkSfV3BudgetAdLayer_fns_wf f h6
  · exact lkSfV3OwnGlue_fns_wf f h7
  · exact lkSfV3BudgetEntrySrc_fns_wf f h8

theorem lkSfV3BudgetFullSwarMod_wf : ∀ f ∈ lkSfV3BudgetFullSwarMod.fns, f.Wf := by
  intro f hf
  simp only [lkSfV3BudgetFullSwarMod, List.mem_append, or_assoc] at hf
  rcases hf with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact lkSfRtLiveSwar_fns_wf f h1
  · exact lkSfV3DecSrc_fns_wf f h2
  · exact lkSfAccHook_fns_wf f h3
  · exact lkSfTcEngine_fns_wf f h4
  · exact lkSfV2NbHelper_fns_wf f h5
  · exact lkSfV3BudgetAdLayer_fns_wf f h6
  · exact lkSfV3OwnGlue_fns_wf f h7
  · exact lkSfV3BudgetEntrySrc_fns_wf f h8

theorem lkSfV3BudgetLayerMod_checkAcyclic : lkSfV3BudgetLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV3BudgetEntrySrc_names_nodup : (lkSfV3BudgetEntrySrc_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV3BudgetEntrySrc_fns.map Fn.name) = true)

end

#assert_std3 lkSfV3BudgetEntrySrc_fns_wf
#assert_std3 lkSfV3BudgetAdLayer_fns_wf
#assert_std3 lkSfV3BudgetFullMod_wf
#assert_std3 lkSfV3BudgetFullSwarMod_wf
#assert_std3 lkSfV3BudgetLayerMod_checkAcyclic
#assert_std3 lkSfV3BudgetEntrySrc_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
