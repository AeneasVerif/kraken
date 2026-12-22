/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.MainLinkSccAuto
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-3 Budget-Propagating Single Non-Nested Inductive Handler (`SingleFile/SimpleInductV3`)

100% standalone, arch-free (`0` ISA imports, `set_option framecalc.check true`,
`0` `Env/Inductive*` dependencies, `<= std3`) extension built on top of unchanged
`SingleFile/SimpleInductV2.lean`.

### Root Cause Resolved (`S3-J`)
`SimpleInductV2.lean` hardcodes `LK_SF_V2_MAX_REC_DEPTH = 64ULL` and `LK_SF_V2_FUEL = 128ULL`
inside `lk_sf_v2_ad_add_inductive` and clamps budgets to `(64, 128)` inside `lk_sf_v2_alloc_tc`,
preventing `KernelV3`'s `budget_packed` (`rec_depth <= 128`, default `fuel = 256`, probe cap
`<= 65536`) from reaching `[induct]` declarations (`SfDeclEnc`, `Nat.le.below`, `BVExpr`, etc.).

### Minimal Additive Design (Zero Duplication of Unchanged V2 Checkers)
Only `7` functions are authored here (`lkSfSimpleInductV3Src`):
1. `lk_sf_v3_alloc_tc_budget` — Stage-3 TC allocator honoring `ctx->max_rec_depth` in `[1, 128]`
   and `ctx->fuel` in `[1, 65536]` (default `(128, 256)`).
2. The `5` TC wrapper adapters (`lk_v2_ind_tc_{whnf,infer,check,ensure_sort,is_def_eq}`) routing
   `&st->tc_ctx` through `lk_sf_v3_alloc_tc_budget` instead of `lk_sf_v2_alloc_tc` (preserving exact
   `(64, 128)` behavior whenever `lk_sf_v2_ad_add_inductive` sets `st->tc_ctx` to `(64, 128)`).
3. `lk_sf_v3_add_inductive_budget` — `LkSfAddIndCb`-compatible entrypoint identical to
   `lk_sf_v2_ad_add_inductive` (all `LKSF v2` 1-byte `IndFlags`, positivity, recursor build/check,
   atomic rollback) except propagating `parent->max_rec_depth` and `parent->fuel` (clamped to V3
   bounds `[1, 128]` and `[1, 65536]`) into `st->tc_ctx`.

All `27` remaining helper/check/build functions of `SimpleInductV2` are reused verbatim.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.SimpleInductV3 leaked arch imports: {arch.toList}"

public section

/-! ## 1. C++0 ABI Header (`lk_sf_v3_ind.hpp`) -/

cpp0_header! "lk_sf_v3_ind.hpp" "
#ifndef LK_SF_V3_IND_HPP
#define LK_SF_V3_IND_HPP

#include \"lk_sf_v2_ind.hpp\"

/* Stage-3 finite TC budgets matching `KernelV3`: `rec_depth <= 128`, default `fuel = 256`,
   probe cap `<= 65536`. */
#define LK_SF_V3_IND_MAX_REC_DEPTH  128ULL
#define LK_SF_V3_IND_DEFAULT_FUEL   256ULL
#define LK_SF_V3_IND_MAX_FUEL       65536ULL

#endif
"

/-! ## 2. Budget-Propagating TC Allocator & TC Wrappers (`lkSfV3IndTcWrapSrc`) -/

lk_cpp0! lkSfV3IndTcWrapSrc "
#include \"lk_sf_v3_ind.hpp\"

extern \"C\" {
  u32 lk_sf_v2_tc_err_to_ad_err(u32 tc_err);
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  void lk_sf_v2_free_tc(LkTypeChecker *tc);
}

/* Stage-3 budgeted TC allocator (`rec_depth in [1, 128]`, `fuel in [1, 65536]`,
   defaults `(128, 256)`). Preserves `(64, 128)` verbatim when called from V2 `tc_ctx`. */
extern \"C\" LkTypeChecker * lk_sf_v3_alloc_tc_budget(
    LkSfCtx *ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety) {
  if ((u64)ctx == 0ULL || (u64)ctx->st == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  LkTcState *st = ctx->st;
  lk_sf_v2_sync_ctx_env(st, env);
  u64 raw = c0_mheap_malloc(&st->rt->mh, 120ULL);
  if (raw == 0ULL) {
    return (LkTypeChecker *)0ULL;
  }
  u64 max_rd = ctx->max_rec_depth;
  if (max_rd == 0ULL || max_rd > LK_SF_V3_IND_MAX_REC_DEPTH) {
    max_rd = LK_SF_V3_IND_MAX_REC_DEPTH;
  }
  u64 fuel = ctx->fuel;
  if (fuel == 0ULL) {
    fuel = LK_SF_V3_IND_DEFAULT_FUEL;
  }
  if (fuel > LK_SF_V3_IND_MAX_FUEL) {
    fuel = LK_SF_V3_IND_MAX_FUEL;
  }
  LkTypeChecker *tc = (LkTypeChecker *)raw;
  lk_tc_init(tc, st, safety, max_rd, fuel, ctx->hooks);
  if ((u64)lctx != 0ULL) {
    lk_inc(lctx->head);
    tc->lctx.head = lctx->head;
    tc->lctx.num_indices = lctx->num_indices;
    tc->lctx.pool = lctx->pool;
  }
  return tc;
}

/* Direct Layer-2 TC wrappers propagating `st->tc_ctx` Stage-3 budgets (`0` `callInd`). */
extern \"C\" u64 lk_v2_ind_tc_whnf(LkSimpleIndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v3_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_whnf(tc, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v2_ind_tc_infer(LkSimpleIndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v3_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_infer(tc, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v2_ind_tc_check(LkSimpleIndSt *st, u64 e, u64 lparams) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v3_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_check(tc, e, lparams);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0ULL;
  }
  return r;
}

extern \"C\" u64 lk_v2_ind_tc_ensure_sort(LkSimpleIndSt *st, u64 e) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v3_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0ULL; }
  u64 r = lk_tc_ensure_sort(tc, e, e);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == 0ULL || te != LK_ERR_OK) {
    if (r != 0ULL) { lk_dec(st->rt, r); }
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_TYPE_EXPECTED;
    return 0ULL;
  }
  return r;
}

extern \"C\" u32 lk_v2_ind_tc_is_def_eq(LkSimpleIndSt *st, u64 t, u64 s) {
  st->tmp_err = LK_V2_AD_OK;
  LkTypeChecker *tc = lk_sf_v3_alloc_tc_budget(&st->tc_ctx, st->env, &st->lctx, LK_SAFETY_SAFE);
  if ((u64)tc == 0ULL) { st->tmp_err = LK_V2_AD_OOM; return 0u; }
  u32 r = lk_tc_is_def_eq(tc, t, s);
  u32 te = tc->diag.err;
  lk_sf_v2_free_tc(tc);
  if (r == LK_TC_ERR || te != LK_ERR_OK) {
    st->tmp_err = (te != LK_ERR_OK) ? lk_sf_v2_tc_err_to_ad_err(te) : LK_V2_AD_OTHER;
    return 0u;
  }
  return (r == LK_TC_TRUE) ? 1u : 0u;
}
"

/-! ## 3. Budget-Propagating Inductive Entrypoint (`lkSfV3IndEntrySrc`) -/

lk_cpp0! lkSfV3IndEntrySrc "
#include \"lk_sf_v3_ind.hpp\"

extern \"C\" {
  u32 lk_v2_ind_check_dup_lparams(BiPool *pool, u64 lparams);
  void lk_v2_ind_destroy(LkSimpleIndSt *st, u32 do_rollback);
  u32 lk_v2_ind_check_type(LkSimpleIndSt *st);
  u32 lk_v2_ind_check_flags_and_elim(LkSimpleIndSt *st);
  u32 lk_v2_ind_check_ctors(LkSimpleIndSt *st);
  u32 lk_v2_ind_declare_ind_ctors(LkSimpleIndSt *st);
  u32 lk_v2_ind_declare_rec(LkSimpleIndSt *st);
  u32 lk_v2_ind_check_rec(LkSimpleIndSt *st);
}

/* Stage-3 `LkSfAddIndCb` entrypoint: single safe non-nested Phase-1 inductives with full
   `(max_rec_depth, fuel)` propagation from `parent` `LkSfCtx` (all V2 soundness checks &
   1-byte `LKSF v2` `IndFlags` validation preserved verbatim). */
extern \"C\" u32 lk_sf_v3_add_inductive_budget(
    void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err) {
  if ((u64)tc_ctx == 0ULL || (u64)rt == 0ULL || (u64)env == 0ULL ||
      decl == 0ULL || lk_is_scalar(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  if (lk_decl_kind(decl) != LK_DECL_INDUCT || lk_decl_is_unsafe_induct(decl) != 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 np_box = lk_decl_induct_nparams(decl);
  if (lk_is_scalar(np_box) == 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 nparams = np_box >> 1ULL;
  u64 types = lk_decl_induct_types(decl);
  if (nparams > LK_V2_IND_MAX_PARAMS || lk_is_scalar(types) != 0u ||
      lk_is_scalar(lk_ctor_get(types, 1u)) == 0u) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 lparams = lk_decl_induct_lparams(decl);
  u32 drc = lk_v2_ind_check_dup_lparams((BiPool *)pool, lparams);
  if (drc != LK_V2_AD_OK) {
    if ((u64)out_err != 0ULL) { *out_err = drc; }
    return drc;
  }
  u64 ind_type = lk_ctor_get(types, 0u);
  u64 ctors = lk_indtype_ctors(ind_type);
  u64 nctors = lk_list_len(ctors);
  if (nctors > LK_V2_IND_MAX_CTORS) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  LkSfCtx *parent = (LkSfCtx *)tc_ctx;
  if ((u64)parent->st == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OTHER; }
    return LK_V2_AD_OTHER;
  }
  u64 st_raw = c0_mheap_malloc(&rt->mh, sizeof(LkSimpleIndSt));
  if (st_raw == 0ULL) {
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OOM; }
    return LK_V2_AD_OOM;
  }
  LkSimpleIndSt *st = (LkSimpleIndSt *)st_raw;
  st->rt = rt;
  st->pool = (BiPool *)pool;
  st->env = env;
  st->tc_st = parent->st;
  st->hooks = parent->hooks;
  st->lparams = lparams;
  st->nparams = nparams;
  st->ind_type = ind_type;
  st->ind_name = lk_indtype_name(ind_type);
  st->orig_ty = lk_indtype_type(ind_type);
  st->ctors = ctors;
  st->nctors = nctors;
  st->levels = 0ULL;
  st->ind_const = 0ULL;
  st->result_level = 0ULL;
  st->elim_level = 0ULL;
  st->rec_name = 0ULL;
  st->is_not_zero = 0u;
  st->is_impred = 0u;
  st->is_k = 0u;
  st->has_projs = 0u;
  st->has_eta = 0u;
  st->has_large_elim = 0u;
  st->is_rec = 0u;
  st->tmp_err = 0u;
  st->n_params_init = 0ULL;
  st->nindices = 0ULL;
  st->n_indices_init = 0ULL;
  st->m_major = 0ULL;
  st->m_C = 0ULL;
  st->nminors = 0ULL;
  st->n_added = 0ULL;
  st->tmp_fvar = 0ULL;
  u64 max_rd = parent->max_rec_depth;
  if (max_rd == 0ULL || max_rd > LK_SF_V3_IND_MAX_REC_DEPTH) {
    max_rd = LK_SF_V3_IND_MAX_REC_DEPTH;
  }
  u64 fuel = parent->fuel;
  if (fuel == 0ULL) {
    fuel = LK_SF_V3_IND_DEFAULT_FUEL;
  }
  if (fuel > LK_SF_V3_IND_MAX_FUEL) {
    fuel = LK_SF_V3_IND_MAX_FUEL;
  }
  st->tc_ctx.st = parent->st;
  st->tc_ctx.hooks = (lean::AccelHooks *)0ULL;
  st->tc_ctx.max_rec_depth = max_rd;
  st->tc_ctx.fuel = fuel;
  st->tc_ctx.last_err = 0u;
  st->tc_ctx._pad = 0u;
  lk_lctx_init(&st->lctx, (BiPool *)pool);
  if (lk_ngen_init_kernel_fresh(rt, &st->ngen) == 0u) {
    lk_lctx_destroy(rt, &st->lctx);
    c0_mheap_free(&rt->mh, st_raw);
    if ((u64)out_err != 0ULL) { *out_err = LK_V2_AD_OOM; }
    return LK_V2_AD_OOM;
  }
  u32 rc = lk_v2_ind_check_type(st);
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_flags_and_elim(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_ctors(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_declare_ind_ctors(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_declare_rec(st); }
  if (rc == LK_V2_AD_OK) { rc = lk_v2_ind_check_rec(st); }
  if (rc == LK_V2_AD_OK) {
    (void)lk_env_update_clean_induct_block(rt, st->pool, env, st->added, st->n_added);
    lk_v2_ind_destroy(st, 0u);
  } else {
    lk_v2_ind_destroy(st, 1u);
  }
  if ((u64)out_err != 0ULL) { *out_err = rc; }
  return rc;
}
"

/-! ## 4. Acyclic Module Packaging & Zero-Layer-3a Structural Guards -/

/-- Exact `5` V2 inductive TC-wrapper symbol names upgraded to call `lk_sf_v3_alloc_tc_budget`. -/
@[expose] def lkSfV3SimpleIndReplacedNames : List String :=
  [ "lk_v2_ind_tc_whnf"
  , "lk_v2_ind_tc_infer"
  , "lk_v2_ind_tc_check"
  , "lk_v2_ind_tc_ensure_sort"
  , "lk_v2_ind_tc_is_def_eq" ]

/-- Newly authored `7` V3-budget inductive functions (`6` TC allocator/wrappers + `1` entry). -/
@[expose] def lkSfSimpleInductV3Src_fns : List Fn :=
  lkSfV3IndTcWrapSrc_fns ++ lkSfV3IndEntrySrc_fns

/-- Topologically ordered V3-budgeted single non-nested Phase-1 inductive functions
(`27` reused V2 + `7` V3 = `34`). -/
@[expose] def lkSfV3SimpleInd_fns : List Fn :=
  lkSfV2SyncSrc_fns ++
  lkSfV3IndTcWrapSrc_fns ++
  (lkSfV2IndHelperSrc_fns.filter fun f => !lkSfV3SimpleIndReplacedNames.contains f.name) ++
  lkSfV2IndCheckSrc_fns ++
  lkSfV2IndBuildSrc_fns ++
  lkSfV2IndEntrySrc_fns ++
  lkSfV3IndEntrySrc_fns

/-- Exact external callees of `lkSfV3SimpleInd_fns` resolved strictly from Layer 1 (`lkSfRtLiveMod`)
and Layer 2 (`lkSfTcEngineSccMod`) — ZERO `Env/Inductive*` or `Env/InductiveNested*` externs! -/
@[expose] def lkSfV3SimpleIndExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfV3SimpleInd_fns (lkSfRtLive_fns ++ lkSfTcEngine_fns))

/-- Acyclic `DirectCertGen` module for `SimpleInductV3`. -/
@[expose] def lkSfV3SimpleIndMod : LeanQbe.T.Module :=
  { fns := lkSfV3SimpleInd_fns, externs := lkSfV3SimpleIndExterns, exits := [] }

end

#guard lkSfV3IndTcWrapSrc_fns.length == 6
#guard lkSfV3IndEntrySrc_fns.length == 1
#guard lkSfSimpleInductV3Src_fns.length == 7
#guard lkSfV3SimpleInd_fns.length == 34
#guard lkSfSimpleInductV3Src_fns.all Fn.noStackAlloc
#guard lkSfSimpleInductV3Src_fns.all (fun f => f.as.length <= 6)
#guard lkSfV3SimpleInd_fns.all Fn.noStackAlloc
#guard lkSfV3SimpleInd_fns.all (fun f => f.as.length <= 6)
#guard (lkSfV3SimpleInd_fns.map Fn.name).eraseDups.length == lkSfV3SimpleInd_fns.length
#guard lkSfV3SimpleIndMod.checkAcyclicTrie == true
#guard lkSfV3SimpleIndExterns.all (fun e =>
  (lkSfRtLive_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name)
#guard lkSfV3SimpleIndExterns.all (fun e => !(lkSfIndLayer_fns.map Fn.name).contains e.name)

/-! ## 5. Machine-Checked `Fn.Wf` & Acyclicity Proofs (`<= std3`, `#assert_std3`) -/

public section

theorem lkSfSimpleInductV3Src_fns_wf : ∀ f ∈ lkSfSimpleInductV3Src_fns, f.Wf := by
  intro f hf
  simp only [lkSfSimpleInductV3Src_fns, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV3IndTcWrapSrc_fns_wf f h1
  · exact lkSfV3IndEntrySrc_fns_wf f h2

theorem lkSfV3SimpleInd_fns_wf : ∀ f ∈ lkSfV3SimpleInd_fns, f.Wf := by
  intro f hf
  simp only [lkSfV3SimpleInd_fns, List.mem_append, List.mem_filter, or_assoc] at hf
  rcases hf with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 | h7
  · exact lkSfV2SyncSrc_fns_wf f h1
  · exact lkSfV3IndTcWrapSrc_fns_wf f h2
  · exact lkSfV2IndHelperSrc_fns_wf f h3
  · exact lkSfV2IndCheckSrc_fns_wf f h4
  · exact lkSfV2IndBuildSrc_fns_wf f h5
  · exact lkSfV2IndEntrySrc_fns_wf f h6
  · exact lkSfV3IndEntrySrc_fns_wf f h7

theorem lkSfV3SimpleIndMod_checkAcyclic : lkSfV3SimpleIndMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfV3SimpleInd_names_nodup : (lkSfV3SimpleInd_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV3SimpleInd_fns.map Fn.name) = true)

end

#assert_std3 lkSfV3IndTcWrapSrc_fns_wf
#assert_std3 lkSfV3IndEntrySrc_fns_wf
#assert_std3 lkSfSimpleInductV3Src_fns_wf
#assert_std3 lkSfV3SimpleInd_fns_wf
#assert_std3 lkSfV3SimpleIndMod_checkAcyclic
#assert_std3 lkSfV3SimpleInd_names_nodup

end LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
