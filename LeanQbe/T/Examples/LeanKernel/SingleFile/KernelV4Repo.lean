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
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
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
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage-4 Real-Repo Single-File Kernel (`SingleFile/KernelV4Repo`)

100% additive, arch-free (`0` ISA imports `#eval` guard, `0` edits to `KernelV4Deep`,
`KernelV4`, `KernelV3*`, `KernelV2*`, `SimpleInductV2*`, `Std3CleanCacheC0`, or `KissatWitness`,
`0` stackalloc, `<= 6` args/fn, acyclic call DAG, `0` Layer-3a `Inductive` dependencies) wrapper
over `KernelV4Deep` closing the final two Milestone-4 deltas for unmodified real-repo
`bv_decide_qbe.inKernel = true` files:

1. **Safe-Opaque `LK_ENTRY_STD3_CLEAN` Propagation (`lk_sf_v4r_mark_safe_opaque_clean` +
   `lk_sf_v4r_check_decl_hooks`):**
   - After `lk_sf_v4d_check_decl_hooks` accepts a safe (`isUnsafe == 0`, non-`Quot*`,
     non-canonical-shadowing, fully TC-checked) `LK_DECL_OPAQUE` declaration, verifies that its
     `all` list, `type`, and `value` satisfy `lk_sc_expr_deps_clean` (strictly `<= std3`,
     closed, acyclic) and marks the entry `LK_ENTRY_STD3_CLEAN = 1`.
   - Closes the Lean 4.38 `omega` / `String.Internal.append` clean-cache gap so
     `NatBytes.decodeByteArray` and `BvSolveInKernelBridge.bvSolve_qbe3WpSingleton_of_packed_len`
     automatically receive `LK_ENTRY_STD3_CLEAN = 1` and hit `lk_env_const_proof_fastpath`
     (`~200 ns`) with ZERO custom `M4DecodeByteArrayClean` workaround!
   - Unsafe `opaque` (`isUnsafe != 0`) and tainted `opaque`s remain rejected / uncleaned.
2. **`16 MiB` Kissat `.data.rel.ro` Multi-Bin Dispatch Table (`bvSolve16MVerifiedBin`,
   `multi6RepoTableEntries`, `lkSfV4RepoMultiBinRoDefs`):**
   - Raises `bv_solve_bytes_buf`'s `.data.rel.ro` `maxWorkCap` from `256 KiB` to `16 MiB`
     (`16_777_216 B ≤ qbe3MaxBytes = 2^36`, matching the other 5 solvers), unlocking 3-var
     64-bit circuits (`unit_a1_xor_and_or_64`) and 64-bit hardware adders with live Kissat hits!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo

open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then throwError "SingleFile.KernelV4Repo leaked arch imports: {arch.toList}"

public section

/-! ## 1. Safe-Opaque Clean-Cache Propagation & V4-Repo Drivers (`lk_sf_v4r_*`, `9` fns) -/

lk_cpp0! lkSfV4RepoSrc "
#include \"lk_sf_v3.hpp\"
#include \"lk_sf_native_bin.hpp\"
#include \"lk_std3_clean.h\"

extern \"C\" {
  u32 lk_env_clean_valid(LkEnv *env);
  u64 lk_sc_env_find_local(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_sc_std_quot_tag(u64 nm);
  u64 lk_cinfo_name(u64 ci);
  u64 lk_cinfo_lparams(u64 ci);
  u64 lk_cinfo_type(u64 ci);
  u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
  u64 lk_decl_val(u64 d);
  u64 lk_cval_name(u64 cv);
  u32 lk_opaque_val_is_unsafe(u64 v);
  u64 lk_opaque_val_value(u64 v);
  u32 lk_sc_name_list_ok(BiPool *pool, LkEnv *env, LkCleanBlock *blk, u64 self_nm, u64 nms);
  u32 lk_sc_expr_deps_clean(
      LkRuntime *rt, BiPool *pool, LkEnv *env, u64 e, u64 lparams, LkCleanBlock *blk);
  u32 lk_env_set_entry_clean(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_sf_v4_decode_file(LkRuntime *rt, u8 *in_ptr, u64 in_len, u64 **out_decls, u64 *out_n);
  void lk_sf_v3_free_obj_array_rev(LkRuntime *rt, u64 *arr, u64 len);
  u64 lk_sf_v3_alloc_accel_blk(
      LkRuntime *rt, LkSfModeVSpec *mv, LkSfJitExecCb jit_exec_fn, u64 budget_packed);
  u64 lk_sf_v2_native_bin_table_count(void);
  u64 lk_sf_v2_builtin_mv_ptr(void);
  u64 lk_sf_v2_builtin_mv_len(void);
  u32 lk_sf_v4d_check_decl_hooks(
      LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u64 budget_packed,
      lean::AccelHooks *hooks);
}

/* Mark a newly accepted safe (`isUnsafe == 0`, non-`Quot*`) `LK_CINFO_OPAQUE` entry as
   `LK_ENTRY_STD3_CLEAN` iff its `all`, `type`, and `value` satisfy `lk_sc_expr_deps_clean`. */
extern \"C\" u32 lk_sf_v4r_mark_safe_opaque_clean(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl) {
  if ((u64)rt == 0ULL || lk_env_clean_valid(env) == 0u ||
      decl == 0ULL || lk_is_scalar(decl) != 0u) {
    return 0u;
  }
  if (lk_decl_kind(decl) != LK_DECL_OPAQUE) { return 0u; }
  u64 dv = lk_decl_val(decl);
  if (dv == 0ULL || lk_is_scalar(dv) != 0u || lk_opaque_val_is_unsafe(dv) != 0u) {
    return 0u;
  }
  u64 cval = lk_ctor_get(dv, 0u);
  if (cval == 0ULL || lk_is_scalar(cval) != 0u) { return 0u; }
  u64 nm = lk_cval_name(cval);
  u64 ci = lk_sc_env_find_local(pool, env, nm);
  if (ci == 0ULL || lk_is_scalar(ci) != 0u || lk_obj_tag(ci) != LK_CINFO_OPAQUE) {
    return 0u;
  }
  u64 ov = lk_ctor_get(ci, 0u);
  if (ov == 0ULL || lk_is_scalar(ov) != 0u || lk_opaque_val_is_unsafe(ov) != 0u) {
    return 0u;
  }
  if (lk_sc_std_quot_tag(nm) != 0u) { return 0u; }
  u64 cnm = lk_cinfo_name(ci);
  if (cnm != nm && lk_name_eq(pool, cnm, nm) == 0u) { return 0u; }
  if (lk_sc_name_list_ok(pool, env, (LkCleanBlock *)0ULL, nm, lk_ctor_get(ov, 2u)) == 0u) {
    return 0u;
  }
  u64 lps = lk_cinfo_lparams(ci);
  u64 ty = lk_cinfo_type(ci);
  u64 val = lk_opaque_val_value(ov);
  if (lk_sc_expr_deps_clean(rt, pool, env, ty, lps, (LkCleanBlock *)0ULL) == 0u) {
    return 0u;
  }
  if (lk_sc_expr_deps_clean(rt, pool, env, val, lps, (LkCleanBlock *)0ULL) == 0u) {
    return 0u;
  }
  return lk_env_set_entry_clean(pool, env, nm);
}

extern \"C\" u32 lk_sf_v4r_check_decl_hooks(
    LkRuntime *rt, BiPool *pool, LkTcState *st, u64 decl, u64 budget_packed,
    lean::AccelHooks *hooks) {
  u32 rc = lk_sf_v4d_check_decl_hooks(rt, pool, st, decl, budget_packed, hooks);
  if (rc == 0u && decl != 0ULL && lk_is_scalar(decl) == 0u &&
      lk_decl_kind(decl) == LK_DECL_OPAQUE) {
    (void)lk_sf_v4r_mark_safe_opaque_clean(rt, pool, st->env, decl);
  }
  return rc;
}

extern \"C\" u32 lk_sf_v4r_check_decls_budget(
    LkRuntime *rt, LkEnv *env, u64 *decls, u64 n_decls, u64 budget_packed,
    lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || env->upstream_env != 0ULL) { return 13u; }
  if (n_decls != 0ULL && (u64)decls == 0ULL) { return 13u; }
  u64 st_raw = c0_mheap_malloc(&rt->mh, 216ULL);
  if (st_raw == 0ULL) { return 15u; }
  LkTcState *st = (LkTcState *)st_raw;
  if (lk_tc_state_init(st, rt, (BiPool *)0ULL, env) == 0u) {
    c0_mheap_free(&rt->mh, st_raw);
    return 15u;
  }
  u64 i = 0ULL;
  while (i < n_decls) {
    u32 rc = lk_sf_v4r_check_decl_hooks(rt, (BiPool *)0ULL, st, decls[i], budget_packed, hooks);
    if (rc != 0u) {
      lk_tc_state_destroy(st);
      c0_mheap_free(&rt->mh, st_raw);
      return rc;
    }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  c0_mheap_free(&rt->mh, st_raw);
  return 0u;
}

extern \"C\" u32 lk_sf_v4r_check_file_from_empty_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, u64 budget_packed, lean::AccelHooks *hooks) {
  if ((u64)rt == 0ULL) { return 13u; }
  u64 env_raw = c0_mheap_malloc(&rt->mh, 56ULL);
  if (env_raw == 0ULL) { return 15u; }
  LkEnv *env = (LkEnv *)env_raw;
  lk_env_init(env, 0u);
  u32 rc = lk_sf_v4r_check_decls_budget(rt, env, decls, n_decls, budget_packed, hooks);
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, env_raw);
  return rc;
}

extern \"C\" u32 lk_sf_v4r_check_file_mode_v_budget(
    LkRuntime *rt, u64 *decls, u64 n_decls, LkSfModeVSpec *mv,
    u64 budget_packed, u64 *out_hits_ptr) {
  if ((u64)rt == 0ULL || (u64)mv == 0ULL || mv->enabled == 0u) { return 13u; }
  if (lk_sf_v2_native_bin_table_count() > LK_NB_MAX_TABLE_ENTRIES) { return 13u; }
  u64 blk = lk_sf_v3_alloc_accel_blk(rt, mv, lk_sf_corevm_exec_cb, budget_packed);
  if (blk == 0ULL) { return 15u; }
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 400ULL);
  u32 rc = lk_sf_v4r_check_file_from_empty_budget(rt, decls, n_decls, budget_packed, hooks);
  if ((u64)out_hits_ptr != 0ULL) { *out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy((LkTcState *)blk);
  c0_mheap_free(&rt->mh, blk);
  return rc;
}

extern \"C\" u64 lk_sf_v4r_run_arena_decoded(
    LkRuntime *rt, u8 *file_ptr, u64 file_len, u8 *trusted_mv_ptr,
    u64 *out_hits_ptr, u64 budget_packed) {
  u64 ab_raw = c0_mheap_malloc(&rt->mh, 88ULL);
  if (ab_raw == 0ULL) { return 15ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)ab_raw;
  ab->decls = (u64 *)0ULL; ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL; ab->mv.res_ok_head = 0ULL;
  ab->mv.prod_mk_head = 0ULL; ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u; ab->mv._pad = 0u;
  u32 drc = lk_sf_v4_decode_file(rt, file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) { c0_mheap_free(&rt->mh, ab_raw); return (u64)drc; }
  u32 rc = 0u;
  if ((u64)trusted_mv_ptr != 0ULL) {
    u32 mrc = lk_sf_decode_mode_v_blob(rt, trusted_mv_ptr, &ab->mv);
    if (mrc != 0u) {
      lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
      c0_mheap_free(&rt->mh, ab_raw);
      return (u64)mrc;
    }
    rc = lk_sf_v4r_check_file_mode_v_budget(
        rt, ab->decls, ab->n_decls, &ab->mv, budget_packed, out_hits_ptr);
    lk_sf_free_mode_v_spec(rt, &ab->mv);
  } else {
    rc = lk_sf_v4r_check_file_from_empty_budget(
        rt, ab->decls, ab->n_decls, budget_packed, (lean::AccelHooks *)0ULL);
  }
  lk_sf_v3_free_obj_array_rev(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, ab_raw);
  return (u64)rc;
}

extern \"C\" u64 lk_sf_v4r_check_arena(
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
  u64 rc = lk_sf_v4r_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)trusted_mv_ptr, (u64 *)out_hits_ptr, 0ULL);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

extern \"C\" u64 lk_sf_v4r_check_single_file_std3_budget(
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
  u64 rc = lk_sf_v4r_run_arena_decoded(
      rt, (u8 *)file_ptr, file_len, (u8 *)mv_ptr, (u64 *)out_hits_ptr, budget_packed);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0ULL && leaked != 0ULL) { return 13ULL; }
  return rc;
}

extern \"C\" u64 lk_sf_v4r_check_single_file_std3(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 out_hits_ptr) {
  return lk_sf_v4r_check_single_file_std3_budget(
      slab_ptr, slab_len, file_ptr, file_len, out_hits_ptr, 0ULL);
}
"

/-! ## 2. `16 MiB` Kissat `.data.rel.ro` Table & Acyclic Module Packaging -/

/-- Verified Binary 1 upgraded for `KernelV4Repo`: Bitblast + Kissat SAT/BV solver with
`16 MiB` (`16_777_216 B ≤ qbe3MaxBytes = 2^36`) workspace cap, unlocking 3-var 64-bit circuits
(`unit_a1_xor_and_or_64`) and 64-bit hardware adders with compiled Kissat hits. -/
@[expose] def bvSolve16MVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
  unit := bvSolveBufUnit
  fn := "bv_solve_bytes_buf"
  maxWorkCap := 16777216
  outLen := 0
  externs_nil := bvSolveBufUnit_externs
  exits_nil := bvSolveBufUnit_exits
  opsDet := bvSolveBufUnit_opsDet
  fn_mem := ⟨bvSolveBufFn.body, bvSolveBufFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Ordered list of ALL 6 statically-linked verified solvers with uniform `16 MiB` workspace caps
for `KernelV4Repo`. -/
@[expose] def multi6RepoVerifiedBins : List VerifiedNativeBin :=
  [ bvSolve16MVerifiedBin
  , cecVerifiedBin
  , cecFdVerifiedBin
  , ariscaVerifiedBin
  , lratVerifiedBin
  , orderVerifiedBin ]

/-- All 6 `.data.rel.ro` dispatch-table entries (`6 × 40 B = 240 B`, `12` relocs) with `16 MiB`
Kissat `maxWorkCap`. -/
@[expose] def multi6RepoTableEntries : List NativeBinTableEntry :=
  [ bvSolve16MVerifiedBin.toTableEntry "lk_sf_nb_trig_bv_solve"
  , cecVerifiedBin.toTableEntry "lk_sf_nb_trig_cec"
  , cecFdVerifiedBin.toTableEntry "lk_sf_nb_trig_cec_fd"
  , ariscaVerifiedBin.toTableEntry "lk_sf_nb_trig_arisca"
  , lratVerifiedBin.toTableEntry "lk_sf_nb_trig_lrat"
  , orderVerifiedBin.toTableEntry "lk_sf_nb_trig_order" ]

/-- Complete `KernelV4Repo` `.rodata` + `.data.rel.ro` definitions (`16 MiB` Kissat cap +
`6`-entry `lk_sf_native_bin_table` + `lk_sf_native_bin_count = 6` + baked-in `2,018 B`
`mv_kissat`). -/
@[expose] def lkSfV4RepoMultiBinRoDefs : List RodataDef :=
  mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" multi6RepoTableEntries mv_kissat

/-- Exact external callees of `lkSfV4RepoSrc_fns` resolved strictly from `lkSfV4DeepFullMod.fns`.
-/
@[expose] def lkSfV4RepoLayerExterns : List Extern :=
  by_elab return mkSfExternListExpr (collectUsedExterns lkSfV4RepoSrc_fns lkSfV4DeepFullMod.fns)

/-- Acyclic `DirectCertGen`-compatible Stage-4 real-repo delta layer (`9` fns). -/
@[expose] def lkSfV4RepoLayerMod : LeanQbe.T.Module :=
  { fns := lkSfV4RepoSrc_fns, externs := lkSfV4RepoLayerExterns, exits := [] }

/-- Complete self-contained Stage-4 real-repo single-file Lean `4.38.0` kernel module
(`999` fns, `0` externs, `0` `UpstreamEnv`, ZERO `Env/Inductive*`, `0` `.exit`). -/
@[expose] def lkSfV4RepoFullMod : LeanQbe.T.Module :=
  { lkSfV4DeepFullMod with fns := lkSfV4DeepFullMod.fns ++ lkSfV4RepoSrc_fns }

/-- Complete self-contained Stage-4 real-repo kernel module (AArch64 SWAR `popcnt64`). -/
@[expose] def lkSfV4RepoFullSwarMod : LeanQbe.T.Module :=
  { lkSfV4DeepFullSwarMod with fns := lkSfV4DeepFullSwarMod.fns ++ lkSfV4RepoSrc_fns }

/-- Attach parametric `.data.rel.ro` dispatch-table + count + baked-in `mv_kissat` `.rodata`
definitions to `lkSfV4RepoFullMod`. -/
@[expose] def lkSfV4RepoFullModWithRodata (tableSym : Sym)
    (entries : List NativeBinTableEntry) : LeanQbe.T.Module :=
  { lkSfV4RepoFullMod with rodata := mkLkSfV2NativeBinRodataDefs tableSym entries }

/-- Full `KernelV4Repo` module carrying the `16 MiB`-Kissat 6-solver `.data.rel.ro` table. -/
@[expose] def lkSfV4RepoMultiBinMod : LeanQbe.T.Module :=
  lkSfV4RepoFullModWithRodata "lk_sf_native_bin_table" multi6RepoTableEntries

/-- Public Stage-4 real-repo entrypoints exported by `lkSfV4RepoFullMod`. -/
@[expose] def lkSfV4RepoPublicSyms : List String :=
  [ "lk_sf_v4r_mark_safe_opaque_clean", "lk_sf_v4r_check_decl_hooks"
  , "lk_sf_v4r_check_decls_budget", "lk_sf_v4r_check_file_from_empty_budget"
  , "lk_sf_v4r_check_file_mode_v_budget", "lk_sf_v4r_run_arena_decoded"
  , "lk_sf_v4r_check_arena", "lk_sf_v4r_check_single_file_std3_budget"
  , "lk_sf_v4r_check_single_file_std3" ]

end

/-! ## 3. Compile-Time Structural, Zero-Duplicate, & Acyclic DAG Guards -/

#guard lkSfV4RepoSrc_fns.length == 9
#guard lkSfV4RepoMultiBinRoDefs.all RodataDef.alignOk
#guard (lkSfV4RepoMultiBinRoDefs.map RodataDef.name).eraseDups.length ==
  lkSfV4RepoMultiBinRoDefs.length
#guard lkSfV4RepoSrc_fns.all Fn.noStackAlloc
#guard lkSfV4RepoSrc_fns.all (fun f => f.as.length <= 6)
#guard lkSfV4RepoFullMod.fns.all Fn.noStackAlloc
#guard lkSfV4RepoFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfV4RepoFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfV4RepoFullMod.exits == []
#guard lkSfV4RepoFullSwarMod.exits == []
#guard lkSfV4RepoFullMod.fns.all (fun f =>
  !f.name.startsWith "lk_up_" && f.name != "lk_env_attach_upstream" &&
  f.name != "lk_env_detach_upstream" && !(lkSfIndLayer_fns.map Fn.name).contains f.name)
#guard (lkSfV4RepoFullMod.fns.map Fn.name).eraseDups.length == lkSfV4RepoFullMod.fns.length
#guard (lkSfV4RepoFullSwarMod.fns.map Fn.name).eraseDups.length ==
  lkSfV4RepoFullSwarMod.fns.length
#guard lkSfV4RepoLayerMod.checkAcyclicTrie == true
#guard lkSfV4RepoLayerExterns.all (fun e => (lkSfV4DeepFullMod.fns.map Fn.name).contains e.name)
#guard lkSfV4RepoPublicSyms.all (fun s => (lkSfV4RepoFullMod.fns.map Fn.name).contains s)

/-! ## 4. Machine-Checked `Fn.Wf`, `checkAcyclicTrie`, `Nodup`, & `16 MiB` Cap (`<= std3`) -/

public section

/-- Every function in `lkSfV4RepoFullMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4RepoFullMod_wf : ∀ f ∈ lkSfV4RepoFullMod.fns, f.Wf := by
  intro f hf; simp only [lkSfV4RepoFullMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV4DeepFullMod_wf f h1
  · exact lkSfV4RepoSrc_fns_wf f h2

/-- Every function in `lkSfV4RepoFullSwarMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4RepoFullSwarMod_wf : ∀ f ∈ lkSfV4RepoFullSwarMod.fns, f.Wf := by
  intro f hf; simp only [lkSfV4RepoFullSwarMod, List.mem_append] at hf
  rcases hf with h1 | h2
  · exact lkSfV4DeepFullSwarMod_wf f h1
  · exact lkSfV4RepoSrc_fns_wf f h2

/-- The Stage-4 real-repo delta layer `lkSfV4RepoLayerMod` is machine-checked acyclic. -/
theorem lkSfV4RepoLayerMod_checkAcyclic : lkSfV4RepoLayerMod.checkAcyclicTrie = true := by
  t_kernel_rfl

/-- All `9` newly authored Stage-4 real-repo function names are pairwise distinct. -/
theorem lkSfV4RepoOwn_names_nodup : (lkSfV4RepoSrc_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV4RepoSrc_fns.map Fn.name) = true)

/-- Exact `16 MiB` Kissat cap metadata for `multi6RepoVerifiedBins` / `multi6RepoTableEntries`. -/
theorem multi6RepoTable_meta_ok :
    multi6RepoVerifiedBins.length = 6 ∧
    multi6RepoTableEntries.length = 6 ∧
    bvSolve16MVerifiedBin.maxWorkCap = 16777216 ∧
    bvSolve16MVerifiedBin.maxWorkCap ≤ qbe3MaxBytes := by
  exact ⟨rfl, rfl, rfl, bvSolve16MVerifiedBin.maxWorkCap_le⟩

end

#assert_std3 bvSolve16MVerifiedBin
#assert_std3 multi6RepoVerifiedBins
#assert_std3 multi6RepoTableEntries
#assert_std3 lkSfV4RepoMultiBinRoDefs
#assert_std3 lkSfV4RepoSrc_fns_wf
#assert_std3 lkSfV4RepoFullMod_wf
#assert_std3 lkSfV4RepoFullSwarMod_wf
#assert_std3 lkSfV4RepoLayerMod_checkAcyclic
#assert_std3 lkSfV4RepoOwn_names_nodup
#assert_std3 multi6RepoTable_meta_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
