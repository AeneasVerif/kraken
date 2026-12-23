/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Scc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `KernelV2` Formal Well-Formedness & Live `FastInterp.RB64` Kissat Smoke Suite
(`SingleFile/UnivKernelV2SmokeTest`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new open hypothesis `structure`s) formal & concrete execution verification
suite for Option-B `KernelV2` + `SimpleInductV2`:

1. **Formal Structural Guarantees (`<= std3`, `#assert_std3`):**
   - `lkSfV2AdLayer_fns_wf_verified`: every function in `lkSfV2AdLayerMod.fns` (`108` fns) is
     PHOAS well-formed (`Fn.Wf`), `Nodup`, acyclic (`checkAcyclicTrie = true`), with `0` extern
     calls into Layer-3a `Env/Inductive*` / `Env/InductiveNested*` and exact extern signatures.
2. **Live `FastInterp.RB64` Execution on REAL `lkSfV2FullModWithRodata` + Live Kissat:**
   - **Suite A (`bs_kissat` 1-Input & 2-Input, all `10` decls):**
     - **TRUE 1-input `lk_sf_v2_check_single_file_std3`** on `bs_kissat` ALONE (ZERO `mv`
       side-input; baked-in `.rodata` `mv_kissat`!) → **`rc = 0`, `hits = 1`, `leaked = 0`**!
     - Canonical `std3` axioms (`propext` over genuine `Eq`+`Iff`, `Classical.choice` over genuine
       `Nonempty`, `Quot`+`Quot.sound` over genuine `Eq`) ALL pass (`rc = 0`, `leaked = 0`);
       non-`std3` `axiom bad : False`, `bs_kissat_sorry`, fake `Nonempty`/`Eq`/`Iff` exploits,
       bogus 0-field `Iff`, `unsafe def badLoop`, `opaque`, `Quot`-shadowing `def`, and
       `LK_DECL_QUOT` over fake `Eq` ALL rejected (`rc = 13`, `hits = 0`, `leaked = 0`)!
     - Direct `lk_sf_v2_check_arena_native` on `#[bs_kissat, mv_kissat]` via `.data.rel.ro`
       `lk_sf_v2_accel_cb` → `lk_sf_v2_native_bin5_cb` → live Kissat `bv_solve_bytes_buf` =
       `20` UNSAT → **`rc = 0`, `hits = 1`, `leaked = 0`** (plus harness parity check)!
     - `bs_kissat_prelude` (`9` decls) → **`rc = 0`, `leaked = 0`** + `mv_kissat` `12` pins `ok = 1`
     - `bs_kissat_cic` (`10` decls, plain & Mode-V) → **`rc = 0`, `leaked = 0`**
     - `bs_kissat_bad_hdr`, `bs_kissat_sorry`, `bs_kissat_sat_forged`, `bs_kissat_unpinned`,
       `bs_kissat_evil_ba_wrapper` (`def evilBA _ := ByteArray.mk unsat`, passing `evilBA sat`) →
       ALL **`rc ≠ 0`, `leaked = 0`** via `lk_sf_v2_check_single_file_std3` & `check_arena_native`!
   - **Suite B (`nb4Kissat` via `.data.rel.ro` `lk_sf_v2_check_arena_native` & `native_bin_cb`):**
     - `nb4Kissat` + `nb4XorSelf` → **`rc = 0`, `hits = 1`, `leaked = 0`** (direct & harness)
     - `nb4BadHdr`, `nb4Sorry`, `nb4SatForged`, `nb4Unpinned` → ALL **`rc ≠ 0`, `leaked = 0`**!
   - **Suite C (`ConcreteWitnesses` Plain & Mode-V CoreVM `progCopyXor`):**
     - `sfWitness1Bytes` & `sfWitness2FileBytes` + `sfWitness2MvBytes` → **`rc = 0`, `leaked = 0`**!
   - **Suite D (`SimpleInductV2` & Runtime Guards):**
     - Mutual (`ntypes = 2`), nested (`Box Tree → Tree`), non-positive (`(Bad → Nat) → Bad`),
       unsafe (`is_unsafe = 1`), `.mdata`-wrapped (`M = 1`), and depth `> 64` decls → ALL
       **`rc ≠ 0`, `leaked = 0`**!
     - Live `Nat.rec` reduction & polymorphic `List` recursor (`Eq.refl`) →
       **`rc = 0`, `leaked = 0`**!
   - **Suite E (Exact Peak `fuel` & `max_rec_depth` Measurement):**
     - Verifies exact minimum `(fuel, max_rec_depth)` passing on `bs_kissat_prelude` and
       `bs_kissat_cic`, confirming `(64, 128)` has substantial headroom!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKernelV2SmokeTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.Native.NativeBvSolveProc

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKernelV2SmokeTest leaked arch imports: {arch.toList}"

/-! ## 1. Formal Structural Verification Theorems (`<= std3`, `#assert_std3`) -/

public section

/-- Combined formal structural theorem for Option-B `lkSfV2AdLayerMod`:
all `108` fns are PHOAS well-formed (`Fn.Wf`), `Nodup`, acyclic (`checkAcyclicTrie = true`),
every extern resolves strictly in `L1 + L1b + L2 + NbHelper`, and `lkSfV2FullMod` is PHOAS
well-formed. -/
theorem lkSfV2AdLayer_fns_wf_verified :
    (∀ f ∈ lkSfV2AdLayerMod.fns, f.Wf) ∧
    (lkSfV2AdLayerMod.fns.map Fn.name).Nodup ∧
    lkSfV2AdLayerMod.checkAcyclicTrie = true ∧
    lkSfV2AdLayerMod.externs.all (fun e =>
      lkSfRtLiveNames.contains e.name ||
      (lkSfAccHook_fns.map Fn.name).contains e.name ||
      (lkSfTcEngine_fns.map Fn.name).contains e.name ||
      (lkSfV2NbHelper_fns.map Fn.name).contains e.name) = true ∧
    (∀ f ∈ lkSfV2FullMod.fns, f.Wf) :=
  ⟨lkSfV2AdLayer_fns_wf, lkSfV2AdLayer_names_nodup, lkSfV2AdLayerMod_checkAcyclic,
   lkSfV2AdLayerExterns_in_l1_l1b_l2_nb, lkSfV2FullMod_wf⟩

end

/-! ## 2. Test-Only C++0 Live Kissat Drivers & Fuel Probe (For `FastInterp.RB64`) -/

lk_cpp0! lkSfV2SmokeHarnessSrc "
#include \"lk_sf_v2_ind.hpp\"
#include \"lk_sf_native_bin.hpp\"

extern \"C\" {
  void lk_sf_v2_sync_ctx_env(LkTcState *st, LkEnv *env);
  u32 lk_sf_v2_decl_depth_no_mdata(LkRuntime *rt, u64 decl, u64 max_depth);
  u64 lk_sf_v2_ad_check(void *tc_ctx, LkEnv *env, u32 safety, u64 e, u64 lparams, u32 *out_err);
  u64 lk_sf_v2_ad_ensure_sort(
      void *tc_ctx, LkEnv *env, u32 safety, u64 sort_e, u64 orig_e, u32 *out_err);
  u32 lk_sf_v2_ad_is_prop(void *tc_ctx, LkEnv *env, u32 safety, u64 ty, u32 *out_err);
  u32 lk_sf_v2_ad_is_def_eq(void *tc_ctx, LkEnv *env, u32 safety, u64 t, u64 s, u32 *out_err);
  u32 lk_sf_v2_ad_add_inductive(
      void *tc_ctx, LkRuntime *rt, void *pool, LkEnv *env, u64 decl, u32 *out_err);
  u32 lk_sf_v2_is_ba_mk_name(u64 nm);
  u64 lk_sf_v2_native_bin_cb(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  u64 lk_sf_v2_check_file_native(u64 rt, u64 pool, u64 decls, u64 n_decls, u64 hooks);
  u32 lk_sf_nb_ro_str_eq_slice(u64 s_o, u8 *ptr, u64 len);
  u64 lk_sf_nb_mk_app_borrowed_nat(LkRuntime *rt, u64 head, u64 nat_obj);
  u64 lk_sf_nb_alloc_copy_buf(LkRuntime *rt, u64 sb_nat, u64 *len_slot);
  u64 lk_sf_nb_alloc_zero_work(LkRuntime *rt, u64 work_cap);
  u32 lk_ro_is_ptr(u64 o);
  u32 lk_ro_obj_tag(u64 o);
  u64 lk_ro_ctor_get(u64 o, u32 i);
  u32 lk_ro_expr_is_ground(u64 e);
  u32 lk_ro_nat_to_u64(u64 n, u64 *out);
  u32 lk_ro_sized_bytes_len(u64 sb_nat, u64 *out_len);
  u64 bv_solve_bytes_buf(u64 b0, u64 l0, u64 b1, u64 l1, u64 work, u64 wcap);
}

/* Heap context for 5-arg `bs_kissat` + `mv_kissat` live Kissat dispatch (`0` stackalloc). */
struct LkV2SmokeK5Ctx {
  LkTcState    *tc_st;
  LkSfPinEntry *pins;
  u64           num_pins;
  u64           eval_wp_name;
  u64           wp_head;
  u8           *sym_bytes;
  u64           sym_len;
  u64           b0_len;
  u64           b1_len;
  u64           wcap;
  u64           test_max_rd;
  u64           test_fuel;
};

/* Check `e` is `evalNativeBinRc \"bv_solve_bytes_buf\" (ByteArray.mk b0) (ByteArray.mk b1) w hwp`,
   enforce `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` + `(64, 128)` TC proof check,
   and run LIVE Kissat `bv_solve_bytes_buf`! */
extern \"C\" u64 lk_sf_v2_smoke_kissat5_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) { return 0ULL; }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  LkV2SmokeK5Ctx *kctx = (LkV2SmokeK5Ctx *)cb_ctx;
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != LK_EXPR_APP ||
      lk_ro_expr_is_ground(e) == 0u) {
    return 0ULL;
  }
  u64 a_hwp = lk_ro_ctor_get(e, 1u);
  u64 e1 = lk_ro_ctor_get(e, 0u);
  if (lk_ro_is_ptr(e1) == 0u || lk_ro_obj_tag(e1) != LK_EXPR_APP) { return 0ULL; }
  u64 a_w = lk_ro_ctor_get(e1, 1u);
  u64 e2 = lk_ro_ctor_get(e1, 0u);
  if (lk_ro_is_ptr(e2) == 0u || lk_ro_obj_tag(e2) != LK_EXPR_APP) { return 0ULL; }
  u64 a_b1 = lk_ro_ctor_get(e2, 1u);
  u64 e3 = lk_ro_ctor_get(e2, 0u);
  if (lk_ro_is_ptr(e3) == 0u || lk_ro_obj_tag(e3) != LK_EXPR_APP) { return 0ULL; }
  u64 a_b0 = lk_ro_ctor_get(e3, 1u);
  u64 e4 = lk_ro_ctor_get(e3, 0u);
  if (lk_ro_is_ptr(e4) == 0u || lk_ro_obj_tag(e4) != LK_EXPR_APP) { return 0ULL; }
  u64 a_sym = lk_ro_ctor_get(e4, 1u);
  u64 hd = lk_ro_ctor_get(e4, 0u);
  if (lk_ro_is_ptr(hd) == 0u || lk_ro_obj_tag(hd) != LK_EXPR_CONST) { return 0ULL; }
  if (lk_name_eq((BiPool *)0ULL, lk_ro_ctor_get(hd, 0u), kctx->eval_wp_name) == 0u) {
    return 0ULL;
  }
  if (lk_ro_is_ptr(a_sym) == 0u || lk_ro_obj_tag(a_sym) != LK_EXPR_LIT) { return 0ULL; }
  u64 sym_lit = lk_ro_ctor_get(a_sym, 0u);
  if (lk_ro_is_ptr(sym_lit) == 0u || lk_ro_obj_tag(sym_lit) != LK_LIT_STR) { return 0ULL; }
  if (lk_sf_nb_ro_str_eq_slice(
        lk_ro_ctor_get(sym_lit, 0u), kctx->sym_bytes, kctx->sym_len) == 0u) {
    return 0ULL;
  }
  if (lk_ro_is_ptr(a_b0) == 0u || lk_ro_obj_tag(a_b0) != LK_EXPR_APP ||
      lk_ro_is_ptr(a_b1) == 0u || lk_ro_obj_tag(a_b1) != LK_EXPR_APP ||
      lk_ro_is_ptr(a_w) == 0u || lk_ro_obj_tag(a_w) != LK_EXPR_LIT) {
    return 0ULL;
  }
  u64 b0_fn = lk_ro_ctor_get(a_b0, 0u);
  u64 b1_fn = lk_ro_ctor_get(a_b1, 0u);
  if (lk_ro_is_ptr(b0_fn) == 0u || lk_ro_obj_tag(b0_fn) != LK_EXPR_CONST ||
      lk_ro_ctor_get(b0_fn, 1u) != LK_LIST_NIL ||
      lk_sf_v2_is_ba_mk_name(lk_ro_ctor_get(b0_fn, 0u)) == 0u ||
      lk_ro_is_ptr(b1_fn) == 0u || lk_ro_obj_tag(b1_fn) != LK_EXPR_CONST ||
      lk_ro_ctor_get(b1_fn, 1u) != LK_LIST_NIL ||
      lk_sf_v2_is_ba_mk_name(lk_ro_ctor_get(b1_fn, 0u)) == 0u) {
    return 0ULL;
  }
  u64 b0_le = lk_ro_ctor_get(a_b0, 1u);
  u64 b1_le = lk_ro_ctor_get(a_b1, 1u);
  if (lk_ro_is_ptr(b0_le) == 0u || lk_ro_obj_tag(b0_le) != LK_EXPR_LIT ||
      lk_ro_is_ptr(b1_le) == 0u || lk_ro_obj_tag(b1_le) != LK_EXPR_LIT) {
    return 0ULL;
  }
  u64 b0_l = lk_ro_ctor_get(b0_le, 0u);
  u64 b1_l = lk_ro_ctor_get(b1_le, 0u);
  u64 w_l = lk_ro_ctor_get(a_w, 0u);
  if (lk_ro_obj_tag(b0_l) != LK_LIT_NAT || lk_ro_obj_tag(b1_l) != LK_LIT_NAT ||
      lk_ro_obj_tag(w_l) != LK_LIT_NAT) {
    return 0ULL;
  }
  u64 b0_nat = lk_ro_ctor_get(b0_l, 0u);
  u64 b1_nat = lk_ro_ctor_get(b1_l, 0u);
  kctx->wcap = 0ULL;
  if (lk_ro_nat_to_u64(lk_ro_ctor_get(w_l, 0u), &kctx->wcap) == 0u || kctx->wcap > 65536ULL) {
    return 0ULL;
  }
  if (lk_ro_sized_bytes_len(b0_nat, &kctx->b0_len) == 0u ||
      lk_ro_sized_bytes_len(b1_nat, &kctx->b1_len) == 0u) { return 0ULL; }
  /* Gates 1 & 2: strict <= std3 proof-term gate + pinned ByteArray.mk + 12-pin EnvPinned gate. */
  u64 ba_mk_name = 0ULL;
  u64 pi = 0ULL;
  while (pi < kctx->num_pins) {
    if (lk_sf_v2_is_ba_mk_name(kctx->pins[pi].name_obj) != 0u) {
      ba_mk_name = kctx->pins[pi].name_obj; break;
    }
    pi = pi + 1ULL;
  }
  if (ba_mk_name == 0ULL || lk_sf_check_expr_std3(rt, env, a_hwp) == 0u ||
      lk_sf_verify_env_pinned(rt, env, kctx->pins, kctx->num_pins) == 0u) { return 0ULL; }
  /* Gate 3: Build canonical `NativeBinWp a_sym (ByteArray.mk b0_nat) (ByteArray.mk b1_nat) a_w`. */
  lk_inc(ba_mk_name);
  u64 ba_mk = lk_expr_mk_const(rt, ba_mk_name, lk_list_nil());
  if (ba_mk == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_ba_mk(rt, ba_mk);
  u64 e_b0 = lk_sf_nb_mk_app_borrowed_nat(rt, own_ba_mk.raw(), b0_nat);
  if (e_b0 == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_b0(rt, e_b0);
  u64 e_b1 = lk_sf_nb_mk_app_borrowed_nat(rt, own_ba_mk.raw(), b1_nat);
  if (e_b1 == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_b1(rt, e_b1);
  lk_inc(kctx->wp_head); lk_inc(a_sym);
  u64 p1 = lk_expr_mk_app(rt, kctx->wp_head, a_sym);
  if (p1 == 0ULL) { return 0ULL; }
  u64 p2 = lk_expr_mk_app(rt, p1, own_b0.steal());
  if (p2 == 0ULL) { return 0ULL; }
  u64 p3 = lk_expr_mk_app(rt, p2, own_b1.steal());
  if (p3 == 0ULL) { return 0ULL; }
  lk_inc(a_w);
  u64 exp_ty = lk_expr_mk_app(rt, p3, a_w);
  if (exp_ty == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_exp(rt, exp_ty);
  u32 prf_ok = lk_env_const_proof_fastpath(rt, (BiPool *)0ULL, env, a_hwp, own_exp.raw());
  if (prf_ok == 0u) {
    lk_sf_v2_sync_ctx_env(kctx->tc_st, env);
    u64 tc_raw = c0_mheap_malloc(&rt->mh, 120ULL);
    if (tc_raw == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
    LkTypeChecker *tc = (LkTypeChecker *)tc_raw;
    lk_tc_init(tc, kctx->tc_st, LK_SAFETY_SAFE, kctx->test_max_rd, kctx->test_fuel,
               (lean::AccelHooks *)0ULL);
    u64 inf_ty = lk_tc_check(tc, a_hwp, lk_list_nil());
    u32 ce = tc->diag.err;
    if (inf_ty != 0ULL && ce == LK_ERR_OK) {
      u32 deq = lk_tc_is_def_eq(tc, inf_ty, own_exp.raw());
      if (deq == LK_TC_TRUE && tc->diag.err == LK_ERR_OK) { prf_ok = 1u; }
    }
    if (inf_ty != 0ULL) { lk_dec(rt, inf_ty); }
    lk_tc_destroy(tc);
    c0_mheap_free(&rt->mh, tc_raw);
  }
  if (prf_ok == 0u) { return 0ULL; }
  /* Execute LIVE Kissat `bv_solve_bytes_buf`! */
  u64 b0_raw = lk_sf_nb_alloc_copy_buf(rt, b0_nat, &kctx->b0_len);
  if (b0_raw == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
  u64 b1_raw = lk_sf_nb_alloc_copy_buf(rt, b1_nat, &kctx->b1_len);
  if (b1_raw == 0ULL) {
    c0_mheap_free(&rt->mh, b0_raw);
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 work_raw = lk_sf_nb_alloc_zero_work(rt, kctx->wcap);
  if (work_raw == 0ULL) {
    c0_mheap_free(&rt->mh, b1_raw);
    c0_mheap_free(&rt->mh, b0_raw);
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 rc = bv_solve_bytes_buf(b0_raw, kctx->b0_len, b1_raw, kctx->b1_len, work_raw, kctx->wcap);
  c0_mheap_free(&rt->mh, work_raw);
  c0_mheap_free(&rt->mh, b1_raw);
  c0_mheap_free(&rt->mh, b0_raw);
  u64 rc_nat = lk_nat_from_u64(rt, rc);
  if (rc_nat == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
  u64 out_e = lk_cpp0_mk_nat_lit_expr(rt, rc_nat);
  if (out_e == 0ULL) { wctx->last_err = LK_WHNF_ERR_OOM; return 0ULL; }
  return out_e;
}

/* Write ASCII `\"bv_solve_bytes_buf\"` (18 bytes) into `dst`. */
extern \"C\" void lk_sf_v2_write_bv_sym(u8 *dst) {
  dst[0ULL] = 98u; dst[1ULL] = 118u; dst[2ULL] = 95u; dst[3ULL] = 115u;
  dst[4ULL] = 111u; dst[5ULL] = 108u; dst[6ULL] = 118u; dst[7ULL] = 101u;
  dst[8ULL] = 95u; dst[9ULL] = 98u; dst[10ULL] = 121u; dst[11ULL] = 116u;
  dst[12ULL] = 101u; dst[13ULL] = 115u; dst[14ULL] = 95u; dst[15ULL] = 98u;
  dst[16ULL] = 117u; dst[17ULL] = 102u;
}

/* Write ASCII `\"LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf\"` (49 bytes) into `dst`. */
extern \"C\" void lk_sf_v2_write_nb4_trig(u8 *dst) {
  dst[0ULL] = 76u; dst[1ULL] = 101u; dst[2ULL] = 97u; dst[3ULL] = 110u;
  dst[4ULL] = 81u; dst[5ULL] = 98u; dst[6ULL] = 101u; dst[7ULL] = 46u;
  dst[8ULL] = 78u; dst[9ULL] = 97u; dst[10ULL] = 116u; dst[11ULL] = 105u;
  dst[12ULL] = 118u; dst[13ULL] = 101u; dst[14ULL] = 46u; dst[15ULL] = 101u;
  dst[16ULL] = 118u; dst[17ULL] = 97u; dst[18ULL] = 108u; dst[19ULL] = 78u;
  dst[20ULL] = 97u; dst[21ULL] = 116u; dst[22ULL] = 105u; dst[23ULL] = 118u;
  dst[24ULL] = 101u; dst[25ULL] = 66u; dst[26ULL] = 105u; dst[27ULL] = 110u;
  dst[28ULL] = 82u; dst[29ULL] = 99u; dst[30ULL] = 46u;
  lk_sf_v2_write_bv_sym(dst + 31ULL);
}

/* End-to-end live Kissat driver for `bs_kissat` + `mv_kissat` (enforces `leaked == 0`). */
extern \"C\" u64 lk_sf_v2_smoke_run_bs_kissat(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 mv_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 blk = c0_mheap_malloc(&rt->mh, 640ULL);
  if (blk == 0ULL) { lk_rt_destroy(rt); return 15ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)blk;
  ab->decls = (u64 *)0ULL;
  ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL;
  ab->mv.res_ok_head = 0ULL; ab->mv.prod_mk_head = 0ULL;
  ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u; ab->mv._pad = 0u;
  u32 drc = lk_sf_decode_file(rt, (u8 *)file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) {
    c0_mheap_free(&rt->mh, blk);
    u64 lk0 = rt->live_objs;
    lk_rt_destroy(rt);
    return (lk0 != 0ULL) ? 99ULL : (u64)drc;
  }
  u32 mrc = lk_sf_decode_mode_v_blob(rt, (u8 *)mv_ptr, &ab->mv);
  if (mrc != 0u) {
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk);
    lk_rt_destroy(rt);
    return (u64)mrc;
  }
  LkTcState *tc_st = (LkTcState *)(blk + 96ULL);
  if (lk_tc_state_init(tc_st, rt, (BiPool *)0ULL, (LkEnv *)0ULL) == 0u) {
    lk_sf_free_mode_v_spec(rt, &ab->mv);
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk);
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u8 *sym_buf = (u8 *)(blk + 576ULL);
  lk_sf_v2_write_bv_sym(sym_buf);
  LkV2SmokeK5Ctx *kctx = (LkV2SmokeK5Ctx *)(blk + 320ULL);
  kctx->tc_st = tc_st;
  kctx->pins = ab->mv.pins;
  kctx->num_pins = ab->mv.num_pins;
  kctx->eval_wp_name = ab->mv.eval_wp_name;
  kctx->wp_head = ab->mv.cs_head;
  kctx->sym_bytes = sym_buf;
  kctx->sym_len = 18ULL;
  kctx->b0_len = 0ULL;
  kctx->b1_len = 0ULL;
  kctx->wcap = 0ULL;
  kctx->test_max_rd = LK_SF_V2_MAX_REC_DEPTH;
  kctx->test_fuel = LK_SF_V2_FUEL;
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 448ULL);
  lk_cpp0_accel_hooks_init(hooks, lk_sf_v2_smoke_kissat5_cb, (void *)kctx, 1u);
  u64 rc = lk_sf_v2_check_file_native(
      (u64)rt, 0ULL, (u64)ab->decls, ab->n_decls, (u64)hooks);
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy(tc_st);
  lk_sf_free_mode_v_spec(rt, &ab->mv);
  lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, blk);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (leaked != 0ULL) { return 99ULL; }
  return rc;
}

/* End-to-end live Kissat driver for `nb4Kissat` via Option-B `lk_sf_v2_native_bin_cb`! */
extern \"C\" u64 lk_sf_v2_smoke_run_nb4(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 pins_ptr, u64 out_hits_ptr) {
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = 0ULL; }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 blk = c0_mheap_malloc(&rt->mh, 768ULL);
  if (blk == 0ULL) { lk_rt_destroy(rt); return 15ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)blk;
  ab->decls = (u64 *)0ULL; ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL;
  ab->mv.res_ok_head = 0ULL; ab->mv.prod_mk_head = 0ULL;
  ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u; ab->mv._pad = 0u;
  u32 drc = lk_sf_decode_file(rt, (u8 *)file_ptr, file_len, &ab->decls, &ab->n_decls);
  if (drc != 0u) {
    c0_mheap_free(&rt->mh, blk);
    u64 lk0 = rt->live_objs;
    lk_rt_destroy(rt);
    return (lk0 != 0ULL) ? 99ULL : (u64)drc;
  }
  u32 mrc = lk_sf_decode_mode_v_blob(rt, (u8 *)pins_ptr, &ab->mv);
  if (mrc != 0u) {
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk);
    lk_rt_destroy(rt);
    return (u64)mrc;
  }
  LkTcState *tc_st = (LkTcState *)(blk + 96ULL);
  if (lk_tc_state_init(tc_st, rt, (BiPool *)0ULL, (LkEnv *)0ULL) == 0u) {
    lk_sf_free_mode_v_spec(rt, &ab->mv);
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk);
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u8 *trig_name = (u8 *)(blk + 640ULL);
  lk_sf_v2_write_nb4_trig(trig_name);
  LkSfNativeBinEntry *tbl = (LkSfNativeBinEntry *)(blk + 320ULL);
  tbl->trigger_name_ptr = trig_name;
  tbl->trigger_name_len = 49ULL;
  tbl->fn_ptr = bv_solve_bytes_buf;
  tbl->max_work_cap = 65536ULL;
  tbl->out_len = 0ULL;
  LkSfNativeBinTrig *trig = (LkSfNativeBinTrig *)(blk + 368ULL);
  trig->entry_idx = 0ULL; trig->b0_nat = 0ULL; trig->b1_nat = 0ULL;
  trig->b0_len = 0ULL; trig->b1_len = 0ULL; trig->work_cap = 0ULL; trig->proof_expr = 0ULL;
  u64 *sing_heads = (u64 *)(blk + 432ULL);
  sing_heads[0ULL] = ab->mv.cs_head;
  LkSfNativeBinCtx *nctx = (LkSfNativeBinCtx *)(blk + 448ULL);
  nctx->tc_st = tc_st;
  nctx->pins = ab->mv.pins;
  nctx->num_pins = ab->mv.num_pins;
  nctx->table = tbl;
  nctx->num_entries = 1ULL;
  nctx->trig_buf = trig;
  nctx->sing_heads = sing_heads;
  nctx->sized_to_ba_head = ab->mv.res_ok_head;
  nctx->zero_ba_head = ab->mv.prod_mk_head;
  nctx->uint64_of_nat_head = ab->mv.cs_within_head;
  nctx->max_rec_depth = LK_SF_V2_MAX_REC_DEPTH;
  nctx->fuel = LK_SF_V2_FUEL;
  nctx->_reserved = 0ULL;
  lean::AccelHooks *hooks = (lean::AccelHooks *)(blk + 560ULL);
  lk_cpp0_accel_hooks_init(hooks, lk_sf_v2_native_bin_cb, (void *)nctx, 1u);
  u64 rc = lk_sf_v2_check_file_native(
      (u64)rt, 0ULL, (u64)ab->decls, ab->n_decls, (u64)hooks);
  if (out_hits_ptr != 0ULL) { *(u64 *)out_hits_ptr = hooks->hits; }
  lk_tc_state_destroy(tc_st);
  lk_sf_free_mode_v_spec(rt, &ab->mv);
  lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, blk);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (leaked != 0ULL) { return 99ULL; }
  return rc;
}

/* Fuel/depth probe: checks all decls in `file_ptr[0..file_len)` with custom `(fuel, max_rd)`
   (clamped `<= (128, 64)`) to determine exact minimum fuel/depth required by `bs_kissat`. */
extern \"C\" u64 lk_sf_v2_smoke_probe_budget(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 test_fuel, u64 test_rd) {
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 1600ULL, slab_len - 1600ULL) == 0ULL) {
    lk_rt_destroy(rt);
    return 15ULL;
  }
  u64 blk = c0_mheap_malloc(&rt->mh, 512ULL);
  if (blk == 0ULL) { lk_rt_destroy(rt); return 15ULL; }
  u64 **decls_p = (u64 **)blk;
  u64 *n_p = (u64 *)(blk + 8ULL);
  *decls_p = (u64 *)0ULL;
  *n_p = 0ULL;
  u32 drc = lk_sf_decode_file(rt, (u8 *)file_ptr, file_len, decls_p, n_p);
  if (drc != 0u) { c0_mheap_free(&rt->mh, blk); lk_rt_destroy(rt); return (u64)drc; }
  LkEnv *env = (LkEnv *)(blk + 16ULL);
  lk_env_init(env, 0u);
  LkTcState *st = (LkTcState *)(blk + 80ULL);
  if (lk_tc_state_init(st, rt, (BiPool *)0ULL, env) == 0u) {
    lk_env_destroy(rt, env);
    lk_sf_free_obj_array(rt, *decls_p, *n_p);
    c0_mheap_free(&rt->mh, blk);
    lk_rt_destroy(rt);
    return 15ULL;
  }
  LkSfCtx *ctx = (LkSfCtx *)(blk + 304ULL);
  LkSfAddDeclOps *ops = (LkSfAddDeclOps *)(blk + 352ULL);
  ctx->st = st;
  ctx->hooks = (lean::AccelHooks *)0ULL;
  ctx->max_rec_depth = test_rd;
  ctx->fuel = test_fuel;
  ctx->last_err = 0u;
  ctx->_pad = 0u;
  ops->check_fn = lk_sf_v2_ad_check; ops->ensure_sort_fn = lk_sf_v2_ad_ensure_sort;
  ops->is_prop_fn = lk_sf_v2_ad_is_prop; ops->is_def_eq_fn = lk_sf_v2_ad_is_def_eq;
  ops->add_inductive_fn = lk_sf_v2_ad_add_inductive; ops->tc_ctx = (void *)ctx;
  ops->err_buf = 0u; ops->_pad = 0u;
  u64 i = 0ULL;
  u32 rc = 0u;
  u64 *ds = *decls_p;
  u64 nd = *n_p;
  while (i < nd) {
    u32 gd = lk_sf_v2_decl_depth_no_mdata(rt, ds[i], LK_SF_V2_MAX_EXPR_DEPTH);
    if (gd != 1u) { rc = (gd == 2u) ? 15u : 13u; break; }
    rc = lk_env_add_decl(rt, (void *)0ULL, env, ds[i], 1u, ops);
    if (rc != 0u) { break; }
    i = i + 1ULL;
  }
  lk_tc_state_destroy(st);
  lk_env_destroy(rt, env);
  lk_sf_free_obj_array(rt, ds, nd);
  c0_mheap_free(&rt->mh, blk);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  if (rc == 0u && leaked != 0ULL) { return 99ULL; }
  return (u64)rc;
}
"

/-! ## 3. Adversarial Inductive, Recursor-Reduction, `.mdata`, & Deep-Expr Test Streams -/

/-- Adversarial stream: 2-way mutual inductive (`Even`/`Odd`, `ntypes = 2`). Must return `rc ≠ 0`.
-/
private def bsMutualInd : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Even", .str 0 "Odd", .str 1 "ez", .str 2 "os"]
    [.zero, .succ 0]
    [ .sort 1, .const 1 [], .const 2 [], .forallE 0 1 2 ]
    [ .inductDecl [] 0 0 [(1, 0, [(3, 1)]), (2, 0, [(4, 3)])] ]

/-- Adversarial stream: nested inductive (`Box : Type → Type`, `Tree` with `Box Tree → Tree`).
Must return `rc ≠ 0`! -/
private def bsNestedInd : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Box", .str 1 "mk", .str 0 "Tree", .str 3 "node", .str 0 "a", .str 0 "x"]
    [.zero, .succ 0]
    [ .sort 1                                   -- 0: Type 0
    , .forallE 5 0 0                            -- 1: Type 0 → Type 0
    , .const 1 []                               -- 2: Box
    , .bvar 0                                   -- 3: bvar 0
    , .bvar 1                                   -- 4: bvar 1
    , .app 2 4                                  -- 5: Box #1
    , .forallE 6 3 5                            -- 6: ∀ (x : #0), Box #1
    , .forallE 5 0 6                            -- 7: ∀ (a : Type 0) (x : a), Box a
    , .const 3 []                               -- 8: Tree
    , .app 2 8                                  -- 9: Box Tree
    , .forallE 6 9 8 ]                          -- 10: Box Tree → Tree
    [ .inductDecl [] 1 0 [(1, 1, [(2, 7)])]
    , .inductDecl [] 0 0 [(3, 0, [(4, 10)])] ]

/-- Adversarial stream: non-positive inductive (`Bad` with `(Bad → Nat) → Bad`). Must fail! -/
private def bsNonPosInd : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Nat", .str 1 "zero", .str 0 "Bad", .str 3 "mk", .str 0 "f"]
    [.zero, .succ 0]
    [ .sort 1, .const 1 [], .const 3 [], .forallE 5 2 1, .forallE 5 3 2 ]
    [ .inductDecl [] 0 0 [(1, 0, [(2, 1)])]
    , .inductDecl [] 0 0 [(3, 0, [(4, 4)])] ]

/-- Adversarial stream: unsafe inductive (`is_unsafe = 1`). Must fail! -/
private def bsUnsafeInd : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "UInd", .str 1 "mk"]
    [.zero, .succ 0]
    [.sort 1, .const 1 []]
    [.inductDecl [] 0 1 [(1, 0, [(2, 1)])]]

/-- Positive recursor-reduction stream: `Nat` + `Eq.{u}` + `theorem nat_rec_ok` reducing
`Nat.rec (fun _ => Eq.{1} Nat Nat.zero Nat.zero) (Eq.refl.{1} Nat Nat.zero) (fun _ ih => ih)
(Nat.succ Nat.zero) = Eq.refl.{1} Nat Nat.zero` via `Eq.refl`! -/
private def bsNatRecOk : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ"
    , .str 0 "Eq", .str 4 "refl", .str 1 "rec", .str 0 "nat_rec_ok"
    , .str 0 "a", .str 0 "b", .str 0 "u", .str 0 "α", .str 0 "n", .str 0 "ih" ]
    [.zero, .succ 0, .param 10]
    [ .sort 0                                   -- 0: Prop
    , .sort 1                                   -- 1: Type 0
    , .sort 2                                   -- 2: Sort u
    , .const 1 []                               -- 3: Nat
    , .forallE 8 3 3                            -- 4: Nat → Nat
    , .bvar 0                                   -- 5: #0
    , .bvar 1                                   -- 6: #1
    , .forallE 9 6 0                            -- 7: ∀ (b : #1), Prop
    , .forallE 8 5 7                            -- 8: ∀ (a : #0) (b : #1), Prop
    , .forallE 11 2 8                           -- 9: ∀ (α : Sort u) (a b : α), Prop
    , .const 4 [2]                              -- 10: Eq.{u}
    , .app 10 6                                 -- 11: Eq.{u} #1
    , .app 11 5                                 -- 12: Eq.{u} #1 #0
    , .app 12 5                                 -- 13: Eq.{u} #1 #0 #0
    , .forallE 8 5 13                           -- 14: ∀ (a : #0), Eq.{u} #1 a a
    , .forallE 11 2 14                          -- 15: ∀ (α : Sort u) (a : α), Eq.{u} α a a
    , .const 2 []                               -- 16: Nat.zero
    , .const 3 []                               -- 17: Nat.succ
    , .app 17 16                                -- 18: Nat.succ Nat.zero
    , .const 4 [1]                              -- 19: Eq.{1}
    , .app 19 3                                 -- 20: Eq.{1} Nat
    , .app 20 16                                -- 21: Eq.{1} Nat Nat.zero
    , .app 21 16                                -- 22: Eq.{1} Nat Nat.zero Nat.zero  (= P : Prop)
    , .const 5 [1]                              -- 23: Eq.refl.{1}
    , .app 23 3                                 -- 24: Eq.refl.{1} Nat
    , .app 24 16                                -- 25: Eq.refl.{1} Nat Nat.zero     (= r : P)
    , .lam 12 3 22                              -- 26: fun (_ : Nat) => P
    , .lam 13 22 5                              -- 27: fun (ih : P) => ih
    , .lam 12 3 27                              -- 28: fun (_ : Nat) (ih : P) => ih
    , .const 6 []                               -- 29: Nat.rec
    , .app 29 26                                -- 30: Nat.rec motive
    , .app 30 25                                -- 31: Nat.rec motive r
    , .app 31 28                                -- 32: Nat.rec motive r step
    , .app 32 18                                -- 33: Nat.rec motive r step (succ zero)
    , .const 4 [0]                              -- 34: Eq.{0}
    , .app 34 22                                -- 35: Eq.{0} P
    , .app 35 33                                -- 36: Eq.{0} P (Nat.rec ... (succ zero))
    , .app 36 25                                -- 37: Eq.{0} P (Nat.rec ... (succ zero)) r
    , .const 5 [0]                              -- 38: Eq.refl.{0}
    , .app 38 22                                -- 39: Eq.refl.{0} P
    , .app 39 25 ]                              -- 40: Eq.refl.{0} P r
    [ .inductDecl [] 0 0 [(1, 1, [(2, 3), (3, 4)])]
    , .inductDecl [10] 2 0 [(4, 9, [(5, 15)])]
    , .thmDecl 7 [] 37 40 ]

/-- Positive parameterized recursive inductive stream: `List.{u}` (`nparams = 1`, recursive). -/
private def bsListOk : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "List", .str 1 "nil", .str 1 "cons", .str 0 "u", .str 0 "α",
     .str 0 "hd", .str 0 "tl"]
    [.zero, .param 4]
    [ .sort 1                                   -- 0: Sort u
    , .forallE 5 0 0                            -- 1: Sort u → Sort u
    , .const 1 [1]                              -- 2: List.{u}
    , .bvar 0                                   -- 3: #0
    , .bvar 1                                   -- 4: #1
    , .bvar 2                                   -- 5: #2
    , .app 2 3                                  -- 6: List.{u} #0
    , .forallE 5 0 6                            -- 7: ∀ (α : Sort u), List.{u} α
    , .app 2 4                                  -- 8: List.{u} #1
    , .app 2 5                                  -- 9: List.{u} #2
    , .forallE 7 8 9                            -- 10: ∀ (tl : List #1), List #2
    , .forallE 6 3 10                           -- 11: ∀ (hd : #0) (tl : List #1), List #2
    , .forallE 5 0 11 ]                         -- 12: ∀ (α : Sort u) (hd : α) (tl : List α), List α
    [ .inductDecl [4] 1 0 [(1, 1, [(2, 7), (3, 12)])] ]

/-- Adversarial `.mdata` stream: raw wire tag `13` (`Expr.mdata [] (Sort 0)`). Must be rejected by
`lk_sf_v2_decl_depth_no_mdata`! -/
private def bsMdataDecl : List UInt8 :=
  let names : List SfNameEnc := [.anon, .str 0 "mdataAx"]
  let lvls : List SfLevelEnc := [.zero]
  let exprsRaw : List (List UInt8) :=
    [ sfPu8 3 ++ sfPu32 0       -- 0: Sort 0
    , sfPu8 13 ++ sfPu32 0 ]    -- 1: MData [] (Sort 0)
  let decls : List SfDeclEnc := [.axDecl 1 [] 1 0]
  sfPu32 lkSfMagic ++ sfPu32 1 ++
  sfPu32 names.length ++ names.flatMap sfEncName ++
  sfPu32 lvls.length ++ lvls.flatMap sfEncLevel ++
  sfPu32 exprsRaw.length ++ exprsRaw.flatten ++
  sfPu32 decls.length ++ decls.flatMap sfEncDecl

/-- Adversarial deep-expression stream: `66` nested `forallE` binders (`depth = 66 > 64`). Must be
rejected by `lk_sf_v2_decl_depth_no_mdata`! -/
private def bsDeepExpr66 : List UInt8 :=
  let chain : List SfExprEnc :=
    (List.range 66).foldl (fun acc k => acc ++ [.forallE 2 0 k]) [.sort 0]
  encLksfStream
    [.anon, .str 0 "deepAx", .str 0 "x"]
    [.zero]
    chain
    [.axDecl 1 [] 66 0]

/-- Adversarial `P0-1` regression stream: defines `def evilBA (_ : Nat) : ByteArray :=
ByteArray.mk kissatUnsatProgNat` and applies `evalNativeBinRc "bv_solve_bytes_buf"
(evilBA kissatSatProgNat) (ByteArray.mk kissatFuelNat) 65536 NativeBinWp.mk_bv_unsat = 10`
against unmodified `mv_kissat`. Must be rejected (`hits = 0, rc != 0, leaked = 0`)! -/
private def bs_kissat_evil_ba_wrapper : List UInt8 :=
  let names := kwBaseNames "mk_bv_unsat" "kissat_unsat_ok" ++
    [.str 0 "evilBA", .str 0 "evil_20_eq_10"]
  let baseExprs :=
    kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20
  let extraExprs : List KwExprEnc :=
    [ .base (.lam 17 2 31)                   -- 84: fun (_ : Nat) => ByteArray.mk unsat
    , .base (.const 26 [])                   -- 85: evilBA
    , .base (.litNatBig kissatSatProgNat)    -- 86: kissatSatProgNat
    , .base (.app 85 86)                     -- 87: evilBA kissatSatProgNat
    , .base (.app 62 87)                     -- 88: evalNativeBinRc "bv_..." (evilBA sat)
    , .base (.app 88 33)                     -- 89: ... (ByteArray.mk fuel)
    , .base (.app 89 34)                     -- 90: ... 65536
    , .base (.app 90 71)                     -- 91: ... NativeBinWp.mk_bv_unsat
    , .base (.litNat 10)                     -- 92: 10 (SAT)
    , .base (.app 78 91)                     -- 93: Eq.{1} UInt64 (eval... evilBA...)
    , .base (.app 93 92)                     -- 94: Eq.{1} UInt64 (eval... evilBA...) 10
    , .base (.app 82 92) ]                   -- 95: Eq.refl.{1} UInt64 10
  kwEncLksfStream names kwBaseLevels (baseExprs ++ extraExprs)
    (kwBasePreludeDecls ++ [.defnDecl 26 [] 8 84 2 1 1, .thmDecl 27 [] 94 95])

/-- Adversarial non-`std3` axiom stream: `inductive False : Prop` + `axiom bad : False`.
Must be rejected by `lk_sf_v2_check_std3_axiom` with `rc = 13, leaked = 0`! -/
private def bsBadAxiomFalse : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "bad"]
    [.zero]
    [.sort 0, .const 1 []]
    [.inductDecl [] 0 0 [(1, 0, [])], .axDecl 2 [] 1 0]

/-- Encode an `LKSF` stream from pre-encoded declaration byte slices (supports raw wire tags
`3` `LK_DECL_OPAQUE` and `4` `LK_DECL_QUOT_TAG` alongside `sfEncDecl`). -/
private def encLksfRawDecls (names : List SfNameEnc) (rawLvls : List (List UInt8))
    (exprs : List SfExprEnc) (rawDecls : List (List UInt8)) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 rawLvls.length ++
  sfPu32 exprs.length ++ sfPu32 rawDecls.length ++
  names.flatMap sfEncName ++ rawLvls.flatMap id ++
  exprs.flatMap sfEncExpr ++ rawDecls.flatMap id

/-- Positive canonical `std3` axiom stream: genuine `Eq.{u}` (`Eq.refl`), genuine `Iff`
(`Iff.intro : ∀ (a b : Prop), (a → b) → (b → a) → Iff a b`), and canonical `axiom propext`. -/
private def bsPropextOk : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "Eq", .str 1 "refl", .str 0 "Iff", .str 3 "intro", .str 0 "propext"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "mp", .str 0 "mpr" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0                                   -- 0: Prop
    , .sort 2                                   -- 1: Sort u
    , .bvar 0                                   -- 2: #0
    , .bvar 1                                   -- 3: #1
    , .bvar 2                                   -- 4: #2
    , .bvar 3                                   -- 5: #3
    , .forallE 9 3 0                            -- 6: ∀ (b : #1), Prop
    , .forallE 8 2 6                            -- 7: ∀ (a : #0) (b : #1), Prop
    , .forallE 7 1 7                            -- 8: ∀ (α : Sort u) (a b : α), Prop
    , .const 1 [2]                              -- 9: Eq.{u}
    , .app 9 3                                  -- 10: Eq.{u} #1
    , .app 10 2                                 -- 11: Eq.{u} #1 #0
    , .app 11 2                                 -- 12: Eq.{u} #1 #0 #0
    , .forallE 8 2 12                           -- 13: ∀ (a : #0), Eq.{u} #1 a a
    , .forallE 7 1 13                           -- 14: ∀ (α : Sort u) (a : α), Eq.{u} α a a
    , .forallE 9 0 0                            -- 15: Prop → Prop
    , .forallE 8 0 15                           -- 16: Prop → Prop → Prop
    , .const 3 []                               -- 17: Iff
    , .app 17 5                                 -- 18: Iff #3
    , .app 18 4                                 -- 19: Iff #3 #2
    , .forallE 11 3 5                           -- 20: #1 → #3 (b → a under a, b, mp)
    , .forallE 11 20 19                         -- 21: (b → a) → Iff a b
    , .forallE 10 3 3                           -- 22: #1 → #1 (a → b under a, b)
    , .forallE 10 22 21                         -- 23: (a → b) → (b → a) → Iff a b
    , .forallE 9 0 23                           -- 24: ∀ (b : Prop), ...
    , .forallE 8 0 24                           -- 25: ∀ (a b : Prop), (a → b) → (b → a) → Iff a b
    , .app 17 3                                 -- 26: Iff #1
    , .app 26 2                                 -- 27: Iff #1 #0
    , .const 1 [1]                              -- 28: Eq.{1}
    , .app 28 0                                 -- 29: Eq.{1} Prop
    , .app 29 4                                 -- 30: Eq.{1} Prop #2
    , .app 30 3                                 -- 31: Eq.{1} Prop #2 #1
    , .forallE 10 27 31                         -- 32: Iff #1 #0 → Eq.{1} Prop #2 #1
    , .forallE 9 0 32                           -- 33: ∀ (b : Prop), ...
    , .forallE 8 0 33 ]                         -- 34: ∀ (a b : Prop), Iff a b → Eq.{1} Prop a b
    [ .inductDecl [6] 2 0 [(1, 8, [(2, 14)])]
    , .inductDecl [] 2 0 [(3, 16, [(4, 25)])]
    , .axDecl 5 [] 34 0 ]

/-- Positive canonical `Classical.choice` stream: genuine `Nonempty.{u}` (`Nonempty.intro`) +
canonical `axiom Classical.choice`. -/
private def bsChoiceOk : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "Nonempty", .str 1 "intro", .str 0 "Classical", .str 3 "choice"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "h" ]
    [.zero, .param 5]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1
    , .forallE 6 1 0                            -- 4: Sort u → Prop
    , .const 1 [1]                              -- 5: Nonempty.{u}
    , .app 5 3                                  -- 6: Nonempty.{u} #1
    , .forallE 7 2 6                            -- 7: ∀ (_ : #0), Nonempty.{u} #1
    , .forallE 6 1 7                            -- 8: ∀ (α : Sort u) (_ : α), Nonempty.{u} α
    , .app 5 2                                  -- 9: Nonempty.{u} #0
    , .forallE 8 9 3                            -- 10: ∀ (_ : Nonempty.{u} #0), #1
    , .forallE 6 1 10 ]                         -- 11: ∀ (α : Sort u), Nonempty.{u} α → α
    [ .inductDecl [5] 1 0 [(1, 4, [(2, 8)])]
    , .axDecl 4 [5] 11 0 ]

/-- Positive canonical `Quot` + `Quot.sound` stream: genuine `Eq.{u}` + `LK_DECL_QUOT` +
canonical `axiom Quot.sound`. -/
private def bsQuotSoundOk : List UInt8 :=
  encLksfRawDecls
    [ .anon, .str 0 "Eq", .str 1 "refl", .str 0 "Quot", .str 3 "mk", .str 3 "sound"
    , .str 0 "u", .str 0 "α", .str 0 "r", .str 0 "a", .str 0 "b", .str 0 "h" ]
    [sfEncLevel .zero, sfEncLevel (.succ 0), sfEncLevel (.param 6), sfPu8 2 ++ sfPu32 1 ++ sfPu32 2]
    [ .sort 0, .sort 2                          -- 0: Prop, 1: Sort u
    , .bvar 0, .bvar 1, .bvar 2, .bvar 3, .bvar 4 -- 2..6: #0..#4
    , .forallE 10 3 0                           -- 7: ∀ (b : #1), Prop
    , .forallE 9 2 7                            -- 8: ∀ (a : #0) (b : #1), Prop
    , .forallE 7 1 8                            -- 9: ∀ (α : Sort u) (a b : α), Prop
    , .const 1 [2]                              -- 10: Eq.{u}
    , .app 10 3, .app 11 2, .app 12 2           -- 11..13: Eq.{u} #1 #0 #0
    , .forallE 9 2 13, .forallE 7 1 14          -- 14..15: Eq.refl type
    , .const 3 [2], .const 4 [2]                -- 16: Quot.{u}, 17: Quot.mk.{u}
    , .app 16 6, .app 18 5                      -- 18..19: Quot.{u} #4 #3
    , .app 17 6, .app 20 5, .app 21 4           -- 20..22: Quot.mk.{u} #4 #3 #2
    , .app 21 3                                 -- 23: Quot.mk.{u} #4 #3 #1
    , .const 1 [3]                              -- 24: Eq.{max 1 u}
    , .app 24 19, .app 25 22, .app 26 23        -- 25..27: Eq.{max 1 u} (Quot #4 #3) (mk #2) (mk #1)
    , .app 4 3, .app 28 2                       -- 28..29: #2 #1 #0 (r a b)
    , .forallE 11 29 27                         -- 30: h : r a b → Eq ...
    , .forallE 10 4 30                          -- 31: b : α → ...
    , .forallE 9 3 31                           -- 32: a : α → ...
    , .forallE 8 8 32                           -- 33: r : (α → α → Prop) → ...
    , .forallE 7 1 33 ]                         -- 34: Quot.sound type
    [ sfEncDecl (.inductDecl [6] 2 0 [(1, 9, [(2, 15)])])
    , sfPu8 4
    , sfEncDecl (.axDecl 5 [6] 34 0) ]

/-- Adversarial `P0-R2-1` exploit #1: `def Nonempty := ∀ p : Prop, p → p` + `axiom Classical.choice`
+ `theorem boom : False`. Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsFakeNonemptyChoiceFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Nonempty", .str 0 "Classical", .str 3 "choice"
    , .str 0 "boom", .str 0 "u", .str 0 "α", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .param 6]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1        -- 0: Prop, 1: Sort u, 2: #0, 3: #1
    , .forallE 7 1 0                            -- 4: Sort u → Prop
    , .forallE 9 2 3                            -- 5: #0 → #1 (p → p)
    , .forallE 8 0 5                            -- 6: ∀ (p : Prop), p → p
    , .lam 7 1 6                                -- 7: fun (_ : Sort u) => ∀ p, p → p
    , .const 2 [1]                              -- 8: Nonempty.{u}
    , .app 8 2                                  -- 9: Nonempty.{u} #0
    , .forallE 10 9 3                           -- 10: Nonempty.{u} #0 → #1
    , .forallE 7 1 10                           -- 11: Classical.choice type
    , .const 1 []                               -- 12: False
    , .const 4 [0]                              -- 13: Classical.choice.{0}
    , .app 13 12                                -- 14: Classical.choice.{0} False
    , .lam 9 2 2, .lam 8 0 15                   -- 15..16: fun (p : Prop) (hp : p) => hp
    , .app 14 16 ]                              -- 17: Classical.choice.{0} False (fun p hp => hp)
    [ .inductDecl [] 0 0 [(1, 0, [])]
    , .defnDecl 2 [6] 4 7 2 1 1
    , .axDecl 4 [6] 11 0
    , .thmDecl 5 [] 12 17 ]

/-- Adversarial `P0-R2-1` exploit #2: `def Iff := ∀ p, p → p; def Eq := False` + `axiom propext`
+ `theorem boom : False`. Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsFakeEqIffPropextFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Iff", .str 0 "Eq", .str 0 "propext", .str 0 "boom"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2 -- 0: Prop, 1: Sort u, 2..4: #0..#2
    , .const 1 []                               -- 5: False
    , .forallE 9 0 0, .forallE 8 0 6            -- 6..7: Prop → Prop → Prop
    , .forallE 11 2 3, .forallE 10 0 8          -- 8..9: ∀ p : Prop, p → p
    , .lam 9 0 9, .lam 8 0 10                   -- 10..11: fun _ _ => ∀ p, p → p
    , .forallE 9 3 0, .forallE 8 2 12, .forallE 7 1 13 -- 12..14: Eq type
    , .lam 9 3 5, .lam 8 2 15, .lam 7 1 16      -- 15..17: fun _ _ _ => False
    , .const 2 [], .app 18 3, .app 19 2         -- 18..20: Iff #1 #0
    , .const 3 [1], .app 21 0, .app 22 4, .app 23 3 -- 21..24: Eq.{1} Prop #2 #1
    , .forallE 12 20 24, .forallE 9 0 25, .forallE 8 0 26 -- 25..27: propext type
    , .const 4 [], .app 28 5, .app 29 5         -- 28..30: propext False False
    , .lam 11 2 2, .lam 10 0 31, .app 30 32 ]   -- 31..33: propext False False (fun p hp => hp)
    [ .inductDecl [] 0 0 [(1, 0, [])]
    , .defnDecl 2 [] 7 11 2 1 1
    , .defnDecl 3 [6] 14 17 2 1 1
    , .axDecl 4 [] 27 0
    , .thmDecl 5 [] 5 33 ]

/-- Adversarial `P0-R2-1` exploit #3: canonical `Eq` + bogus 0-field `inductive Iff | intro : Iff`
+ `axiom propext`. Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsBogusIffPropext : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "Eq", .str 1 "refl", .str 0 "Iff", .str 3 "intro", .str 0 "propext"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "h" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2
    , .forallE 9 3 0, .forallE 8 2 5, .forallE 7 1 6
    , .const 1 [2], .app 8 3, .app 9 2, .app 10 2, .forallE 8 2 11, .forallE 7 1 12
    , .forallE 9 0 0, .forallE 8 0 14
    , .const 3 [], .app 16 3, .app 17 2, .forallE 9 0 18, .forallE 8 0 19
    , .const 1 [1], .app 21 0, .app 22 4, .app 23 3
    , .forallE 10 18 24, .forallE 9 0 25, .forallE 8 0 26 ]
    [ .inductDecl [6] 2 0 [(1, 7, [(2, 13)])]
    , .inductDecl [] 2 0 [(3, 15, [(4, 20)])]
    , .axDecl 5 [] 27 0 ]

/-- Adversarial `P0-R2-2` exploit #4: `unsafe def badLoop : False := badLoop` (`safety = 0`).
Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsUnsafeDefBadLoop : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "badLoop"]
    [.zero]
    [.sort 0, .const 1 [], .const 2 []]
    [.inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 1 2 2 1 0]

/-- Adversarial `P0-R2-2` exploit #5: raw `LK_DECL_OPAQUE` (`opaque bad : False`).
Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsOpaqueBad : List UInt8 :=
  encLksfRawDecls
    [.anon, .str 0 "False", .str 0 "bad"]
    [sfEncLevel .zero]
    [.sort 0, .const 1 [], .const 2 []]
    [ sfEncDecl (.inductDecl [] 0 0 [(1, 0, [])])
    , sfPu8 3 ++ sfEncCval 2 [] 1 ++ sfPu32 2 ++ sfPu8 0 ]

/-- Adversarial `P0-R2-2` exploit #6a: `def Quot : Prop := ∀ p : Prop, p → p` shadowing `Quot`.
Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsShadowQuotDef : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "Quot", .str 0 "p", .str 0 "hp"]
    [.zero]
    [.sort 0, .bvar 0, .bvar 1, .forallE 3 1 2, .forallE 2 0 3]
    [.defnDecl 1 [] 0 4 2 1 1]

/-- Adversarial `P0-R2-1`/`P0-R2-2` exploit #6b: `def Eq := False` + `LK_DECL_QUOT`.
Must be rejected (`rc = 13, hits = 0, leaked = 0`)! -/
private def bsFakeEqQuot : List UInt8 :=
  encLksfRawDecls
    [.anon, .str 0 "False", .str 0 "Eq", .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b"]
    [sfEncLevel .zero, sfEncLevel (.param 3)]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1, .const 1 []
    , .forallE 6 3 0, .forallE 5 2 5, .forallE 4 1 6
    , .lam 6 3 4, .lam 5 2 8, .lam 4 1 9 ]
    [ sfEncDecl (.inductDecl [] 0 0 [(1, 0, [])])
    , sfEncDecl (.defnDecl 2 [3] 7 10 2 1 1)
    , sfPu8 4 ]

/-! ## 4. Live `FastInterp.RB64` Execution Suite (`#eval show IO Unit`) -/

private def lkSfV2SmokeRoEntry : NativeBinTableEntry :=
  { roNameSym := "lk_sf_v2_smoke_ro_bv_solve"
  , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
  , fnSym := "bv_solve_bytes_buf"
  , maxWorkCap := 65536
  , outLen := 0 }

private def lkSfV2SmokeMod : LeanQbe.T.Module :=
  let base := lkSfV2FullModWithRodata "lk_sf_native_bin_table" [lkSfV2SmokeRoEntry]
  { fns := base.fns ++ bvSolveBufUnit.mod.fns ++ lkSfV2SmokeHarnessSrc_fns
    externs := []
    exits := []
    rodata := base.rodata }

#guard (lkSfV2SmokeMod.fns.map Fn.name).eraseDups.length == lkSfV2SmokeMod.fns.length
#guard lkSfV2SmokeHarnessSrc_fns.all Fn.noStackAlloc
#guard lkSfV2SmokeHarnessSrc_fns.all (fun f => f.as.length <= 6)

private def overlaySmokeMem (baseSlab : Mem 64) (inBase : BitVec 64) (inBytes : List UInt8)
    (mvBase : BitVec 64) (mv? : Option (List UInt8)) (auxBase : BitVec 64) : Mem 64 :=
  let m1 := baseSlab.union (inBytes.At inBase)
  let m2 := match mv? with
    | some bs => m1.union (bs.At mvBase)
    | none => m1
  m2.union ((List.replicate 256 (0 : UInt8)).At auxBase)

private def readU64Smoke (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private def runSmokeAvm (prog : FastInterp.Prog) (fn : String) (args : List UInt64)
    (m : Mem 64) : IO (List UInt64 × Mem 64) := do
  match FastInterp.AVM.run prog 200000000 (FastInterp.AVM.init prog fn args m) with
  | .done vs m' => pure (vs, m')
  | _ => throw (IO.userError s!"AVM call {fn} did not terminate cleanly")

private def runArenaV2 (prog : FastInterp.Prog) (baseSlab : Mem 64) (name : String)
    (fileBs : List UInt8) (mv? : Option (List UInt8))
    (expectOk : Bool) (expectRc? : Option Nat := none)
    (expectMinHits : Nat := 0) (expectMaxHits? : Option Nat := none) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 524288
  let inAddr : Nat := 0x100000
  let mvAddr : Nat := 0x140000
  let auxAddr : Nat := 0x4000
  let m0 := overlaySmokeMem baseSlab (BitVec.ofNat 64 inAddr) fileBs
    (BitVec.ofNat 64 mvAddr) mv? (BitVec.ofNat 64 auxAddr)
  let mvPtr : UInt64 := if mv?.isSome then UInt64.ofNat mvAddr else 0
  let args : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat fileBs.length, mvPtr, UInt64.ofNat auxAddr ]
  let ([rc], mF) ← runSmokeAvm prog "lk_sf_v2_check_arena_native" args m0
    | throw (IO.userError s!"{name}: arity mismatch")
  let hits := readU64Smoke mF (BitVec.ofNat 64 auxAddr)
  if expectOk && (rc.toNat != 0 || hits < expectMinHits) then
    throw (IO.userError
      s!"{name}: expected rc=0 hits>={expectMinHits}, got rc={rc.toNat} hits={hits}")
  if !expectOk && rc.toNat == 0 then
    throw (IO.userError s!"{name}: unexpectedly accepted (rc=0, hits={hits})")
  if !expectOk && expectMinHits > 0 && hits < expectMinHits then
    throw (IO.userError s!"{name}: expected hits>={expectMinHits}, got hits={hits}")
  if let some maxH := expectMaxHits? then
    if hits > maxH then
      throw (IO.userError s!"{name}: expected hits<={maxH}, got hits={hits}")
  if let some expRc := expectRc? then
    if rc.toNat != expRc then
      throw (IO.userError s!"{name}: expected exact rc={expRc}, got rc={rc.toNat}")

private def runSingleFileStd3 (prog : FastInterp.Prog) (baseSlab : Mem 64) (name : String)
    (fileBs : List UInt8) (expectOk : Bool) (expectRc? : Option Nat := none)
    (expectMinHits : Nat := 0) (expectMaxHits? : Option Nat := none) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 524288
  let inAddr : Nat := 0x100000
  let auxAddr : Nat := 0x4000
  let m0 := overlaySmokeMem baseSlab (BitVec.ofNat 64 inAddr) fileBs
    (BitVec.ofNat 64 0x140000) none (BitVec.ofNat 64 auxAddr)
  let args : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat fileBs.length, UInt64.ofNat auxAddr ]
  let ([rc], mF) ← runSmokeAvm prog "lk_sf_v2_check_single_file_std3" args m0
    | throw (IO.userError s!"{name}: arity mismatch")
  let hits := readU64Smoke mF (BitVec.ofNat 64 auxAddr)
  if expectOk && (rc.toNat != 0 || hits < expectMinHits) then
    throw (IO.userError
      s!"{name}: expected rc=0 hits>={expectMinHits}, got rc={rc.toNat} hits={hits}")
  if !expectOk && rc.toNat == 0 then
    throw (IO.userError s!"{name}: unexpectedly accepted (rc=0, hits={hits})")
  if !expectOk && expectMinHits > 0 && hits < expectMinHits then
    throw (IO.userError s!"{name}: expected hits>={expectMinHits}, got hits={hits}")
  if let some maxH := expectMaxHits? then
    if hits > maxH then
      throw (IO.userError s!"{name}: expected hits<={maxH}, got hits={hits}")
  if let some expRc := expectRc? then
    if rc.toNat != expRc then
      throw (IO.userError s!"{name}: expected exact rc={expRc}, got rc={rc.toNat}")

private def runHarnessCase (prog : FastInterp.Prog) (baseSlab : Mem 64) (entry : String)
    (name : String) (fileBs pinsBs : List UInt8) (expectOk : Bool)
    (expectMinHits : Nat := 0) (expectMaxHits? : Option Nat := none)
    (expectRc? : Option Nat := none) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 524288
  let inAddr : Nat := 0x100000
  let mvAddr : Nat := 0x140000
  let auxAddr : Nat := 0x4000
  let m0 := overlaySmokeMem baseSlab (BitVec.ofNat 64 inAddr) fileBs
    (BitVec.ofNat 64 mvAddr) (some pinsBs) (BitVec.ofNat 64 auxAddr)
  let args : List UInt64 :=
    [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
    , UInt64.ofNat fileBs.length, UInt64.ofNat mvAddr, UInt64.ofNat auxAddr ]
  let ([rc], mF) ← runSmokeAvm prog entry args m0
    | throw (IO.userError s!"{name}: arity mismatch")
  let hits := readU64Smoke mF (BitVec.ofNat 64 auxAddr)
  if rc.toNat == 99 then
    throw (IO.userError s!"{name}: MEMORY LEAK DETECTED (live_objs != 0)!")
  if expectOk && (rc.toNat != 0 || hits < expectMinHits) then
    throw (IO.userError
      s!"{name}: expected rc=0 hits>={expectMinHits}, got rc={rc.toNat} hits={hits}")
  if !expectOk && rc.toNat == 0 then
    throw (IO.userError s!"{name}: unexpectedly accepted (rc=0, hits={hits})")
  if !expectOk && expectMinHits > 0 && hits < expectMinHits then
    throw (IO.userError s!"{name}: expected hits>={expectMinHits}, got hits={hits}")
  if let some maxH := expectMaxHits? then
    if hits > maxH then
      throw (IO.userError s!"{name}: expected hits<={maxH}, got hits={hits}")
  if let some expRc := expectRc? then
    if rc.toNat != expRc then
      throw (IO.userError s!"{name}: expected exact rc={expRc}, got rc={rc.toNat}")

private def checkV2PinsMatch (prog : FastInterp.Prog) (baseSlab : Mem 64)
    (preludeBs mvBs : List UInt8) (expectPins : Nat) : IO Unit := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 524288
  let inAddr : Nat := 0x100000
  let mvAddr : Nat := 0x140000
  let auxAddr : Nat := 0x4000
  let mvSpecAddr : Nat := auxAddr + 16
  let envAddr : Nat := auxAddr + 128
  let m0 := overlaySmokeMem baseSlab (BitVec.ofNat 64 inAddr) preludeBs
    (BitVec.ofNat 64 mvAddr) (some mvBs) (BitVec.ofNat 64 auxAddr)
  let (_, m1) ← runSmokeAvm prog "lk_rt_init" [UInt64.ofNat slabAddr] m0
  let (_, m2) ← runSmokeAvm prog "lk_rt_add_region"
    [UInt64.ofNat slabAddr, UInt64.ofNat (slabAddr + 1600), UInt64.ofNat (slabLen - 1600)] m1
  let ([drc], m3) ← runSmokeAvm prog "lk_sf_decode_file"
    [ UInt64.ofNat slabAddr, UInt64.ofNat inAddr, UInt64.ofNat preludeBs.length
    , UInt64.ofNat auxAddr, UInt64.ofNat (auxAddr + 8) ] m2
    | throw (IO.userError "pins: decode_file arity")
  let declsPtr := readU64Smoke m3 (BitVec.ofNat 64 auxAddr)
  let nDecls := readU64Smoke m3 (BitVec.ofNat 64 (auxAddr + 8))
  if drc.toNat != 0 then throw (IO.userError s!"pins: decode_file rc={drc.toNat}")
  let ([mrc], m4) ← runSmokeAvm prog "lk_sf_decode_mode_v_blob"
    [UInt64.ofNat slabAddr, UInt64.ofNat mvAddr, UInt64.ofNat mvSpecAddr] m3
    | throw (IO.userError "pins: decode_mv arity")
  let pinsPtr := readU64Smoke m4 (BitVec.ofNat 64 (mvSpecAddr + 48))
  let numPins := readU64Smoke m4 (BitVec.ofNat 64 (mvSpecAddr + 56))
  if mrc.toNat != 0 || numPins != expectPins then
    throw (IO.userError s!"pins: decode_mv rc={mrc.toNat} numPins={numPins}")
  let (_, m5) ← runSmokeAvm prog "lk_env_init" [UInt64.ofNat envAddr, 0] m4
  let ([crc], m6) ← runSmokeAvm prog "lk_sf_v2_check_decls"
    [ UInt64.ofNat slabAddr, 0, UInt64.ofNat envAddr
    , UInt64.ofNat declsPtr, UInt64.ofNat nDecls ] m5
    | throw (IO.userError "pins: check_decls arity")
  if crc.toNat != 0 then throw (IO.userError s!"pins: lk_sf_v2_check_decls rc={crc.toNat}")
  let ([pinOk], m7) ← runSmokeAvm prog "lk_sf_verify_env_pinned"
    [ UInt64.ofNat slabAddr, UInt64.ofNat envAddr
    , UInt64.ofNat pinsPtr, UInt64.ofNat numPins ] m6
    | throw (IO.userError "pins: verify_env_pinned arity")
  if pinOk.toNat != 1 then
    throw (IO.userError s!"pins: expected 1 on (bs_kissat_prelude, mv_kissat), got {pinOk.toNat}")
  let (_, m8) ← runSmokeAvm prog "lk_env_destroy"
    [UInt64.ofNat slabAddr, UInt64.ofNat envAddr] m7
  let (_, m9) ← runSmokeAvm prog "lk_sf_free_mode_v_spec"
    [UInt64.ofNat slabAddr, UInt64.ofNat mvSpecAddr] m8
  let (_, m10) ← runSmokeAvm prog "lk_sf_free_obj_array"
    [UInt64.ofNat slabAddr, UInt64.ofNat declsPtr, UInt64.ofNat nDecls] m9
  let leaked := readU64Smoke m10 (BitVec.ofNat 64 (slabAddr + 1576))
  if leaked != 0 then throw (IO.userError s!"pins: leaked {leaked} objs")
  let _ ← runSmokeAvm prog "lk_rt_destroy" [UInt64.ofNat slabAddr] m10

private def probeMinBudget (prog : FastInterp.Prog) (baseSlab : Mem 64) (name : String)
    (fileBs : List UInt8) : IO (Nat × Nat) := do
  let slabAddr : Nat := 0x10000
  let slabLen : Nat := 524288
  let inAddr : Nat := 0x100000
  let auxAddr : Nat := 0x4000
  let m0 := overlaySmokeMem baseSlab (BitVec.ofNat 64 inAddr) fileBs
    (BitVec.ofNat 64 0x140000) none (BitVec.ofNat 64 auxAddr)
  let mut minFuel := 129
  for fl in [1, 2, 4, 8, 12, 16, 20, 24, 32, 48, 64, 96, 128] do
    let ([rc], _) ← runSmokeAvm prog "lk_sf_v2_smoke_probe_budget"
      [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
      , UInt64.ofNat fileBs.length, UInt64.ofNat fl, 64 ] m0
      | throw (IO.userError s!"probe {name}: arity")
    if rc.toNat == 0 && minFuel == 129 then
      minFuel := fl
  let mut minRd := 65
  for rd in [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64] do
    let ([rc], _) ← runSmokeAvm prog "lk_sf_v2_smoke_probe_budget"
      [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
      , UInt64.ofNat fileBs.length, 128, UInt64.ofNat rd ] m0
      | throw (IO.userError s!"probe {name}: arity")
    if rc.toNat == 0 && minRd == 65 then
      minRd := rd
  if minFuel > 128 || minRd > 64 then
    throw (IO.userError s!"probe {name}: exceeded (128, 64): minFuel={minFuel} minRd={minRd}")
  pure (minFuel, minRd)

#eval show IO Unit from do
  let prog ← match FastInterp.RB64.compileModuleRoOpt lkSfV2SmokeMod
      0x1000_0000 0x2000_0000 true true true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile lkSfV2SmokeMod failed: {repr e}")
  let roBA ← match FastInterp.materializeRodataBytes lkSfV2SmokeMod 0x1000_0000 with
    | .ok (ba, _, _) => pure ba
    | .error e => throw (IO.userError s!"materializeRodataBytes failed: {e}")
  let baseSlab :=
    ((List.replicate 524288 (0 : UInt8)).At (BitVec.ofNat 64 0x10000)).union
      (roBA.data.toList.At (BitVec.ofNat 64 0x1000_0000))
  -- Suite A0: Flagship TRUE 1-input `lk_sf_v2_check_single_file_std3` (ZERO `mv` side-input!)
  runSingleFileStd3 prog baseSlab "bs_kissat_1input_std3_unsat20"
    bs_kissat true (some 0) 1 (some 1)
  runSingleFileStd3 prog baseSlab "canon_propext_1input_std3"
    bsPropextOk true (some 0) 0 (some 0)
  runSingleFileStd3 prog baseSlab "canon_choice_1input_std3"
    bsChoiceOk true (some 0) 0 (some 0)
  runSingleFileStd3 prog baseSlab "canon_quot_sound_1input_std3"
    bsQuotSoundOk true (some 0) 0 (some 0)
  runSingleFileStd3 prog baseSlab "bad_axiom_false_1input_std3"
    bsBadAxiomFalse false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "bs_kissat_sorry_1input_std3"
    bs_kissat_sorry false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "bs_kissat_evil_ba_1input_std3"
    bs_kissat_evil_ba_wrapper false none 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_fake_nonempty_choice_false"
    bsFakeNonemptyChoiceFalse false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_fake_eq_iff_propext_false"
    bsFakeEqIffPropextFalse false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_bogus_iff_propext"
    bsBogusIffPropext false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_unsafe_def_bad_loop"
    bsUnsafeDefBadLoop false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_opaque_bad"
    bsOpaqueBad false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_shadow_quot_def"
    bsShadowQuotDef false (some 13) 0 (some 0)
  runSingleFileStd3 prog baseSlab "exploit_fake_eq_quot"
    bsFakeEqQuot false (some 13) 0 (some 0)
  -- Suite A: DIRECT `lk_sf_v2_check_arena_native` on `#[bs_kissat, mv_kissat]` (live UNSAT 20!)
  runArenaV2 prog baseSlab "bs_kissat_direct_arena_unsat20"
    bs_kissat (some mv_kissat) true (some 0) 1 (some 1)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_live_unsat20" bs_kissat mv_kissat true 1
  runArenaV2 prog baseSlab "bs_kissat_prelude" bs_kissat_prelude none true (some 0)
  checkV2PinsMatch prog baseSlab bs_kissat_prelude mv_kissat 12
  runArenaV2 prog baseSlab "bs_kissat_cic_plain" bs_kissat_cic none true (some 0)
  runArenaV2 prog baseSlab "bs_kissat_cic_mv" bs_kissat_cic (some mv_kissat) true (some 0)
  runArenaV2 prog baseSlab "bs_kissat_plain_rej" bs_kissat none false
  runArenaV2 prog baseSlab "bs_kissat_bad_hdr_plain" bs_kissat_bad_hdr none false (some 13)
  runArenaV2 prog baseSlab "bs_kissat_bad_hdr_arena"
    bs_kissat_bad_hdr (some mv_kissat) false (some 13) 0 (some 0)
  runArenaV2 prog baseSlab "bs_kissat_sorry_arena"
    bs_kissat_sorry (some mv_kissat) false none 0 (some 0)
  runArenaV2 prog baseSlab "bs_kissat_sat_forged_arena"
    bs_kissat_sat_forged (some mv_kissat) false none 0 (some 0)
  runArenaV2 prog baseSlab "bs_kissat_unpinned_arena"
    bs_kissat_unpinned (some mv_kissat) false none 0 (some 0)
  runArenaV2 prog baseSlab "bs_kissat_evil_ba_wrapper_arena"
    bs_kissat_evil_ba_wrapper (some mv_kissat) false none 0 (some 0)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_evil_ba_wrapper_mv" bs_kissat_evil_ba_wrapper mv_kissat false 0 (some 0)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_bad_hdr_mv" bs_kissat_bad_hdr mv_kissat false 0 (some 0) (some 13)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_sorry_mv" bs_kissat_sorry mv_kissat false 0 (some 0)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_sat_forged_mv" bs_kissat_sat_forged mv_kissat false 0 (some 0)
  let mvKissatSat : List UInt8 :=
    kwEncLkmvBlob (kwBaseNames "mk_bv_sat" "kissat_sat_forged") kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatSatProgNat kissatFuelNat kissatWorkCap 0 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins }
  runArenaV2 prog baseSlab "bs_kissat_sat_forged_arena_live10"
    bs_kissat_sat_forged (some mvKissatSat) false none 1 (some 1)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_sat_forged_live10" bs_kissat_sat_forged mvKissatSat false 1
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_bs_kissat"
    "bs_kissat_unpinned_mv" bs_kissat_unpinned mv_kissat false 0 (some 0)
  -- Suite B: `nb4Kissat` via Option-B `lk_sf_v2_native_bin_cb` + live Kissat UNSAT 20!
  let nb4Kissat := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_unsat_ok"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4KissatPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap
  let nb4XorSelf := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_xorself_ok"
    kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4XorPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatXorSelfProgBytes kissatFuelBytes kissatWorkCap
  let nb4BadHdr := [0xEF, 0xBE, 0xAD, 0xDE] ++ nb4Kissat.drop 4
  let nb4Sorry := mkNb4SorryStream "bv_solve_bytes_buf" "kissat_sorry_bad"
    kissatUnsatProgBytes kissatFuelBytes kissatWorkCap 20
  let nb4SatForged := mkNb4LksfStream "bv_solve_bytes_buf" "kissat_sat_forged"
    kissatSatProgBytes kissatFuelBytes kissatWorkCap 0 20
  let nb4SatPins := mkNb4TrustedPinsBlob "bv_solve_bytes_buf"
    kissatSatProgBytes kissatFuelBytes kissatWorkCap
  let nb4WrongPins := mkNb4TrustedPinsBlob "cec_check_bytes"
    cecMiterBytes cecHintsBytes cecWorkCap
  runArenaV2 prog baseSlab "nb4_kissat_direct_arena_unsat20"
    nb4Kissat (some nb4KissatPins) true (some 0) 1 (some 1)
  runArenaV2 prog baseSlab "nb4_xorself_direct_arena_unsat20"
    nb4XorSelf (some nb4XorPins) true (some 0) 1 (some 1)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_nb4"
    "nb4_kissat_unsat20" nb4Kissat nb4KissatPins true 1
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_nb4"
    "nb4_kissat_xorself20" nb4XorSelf nb4XorPins true 1
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_nb4"
    "nb4_bad_hdr" nb4BadHdr nb4KissatPins false 0 (some 0) (some 13)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_nb4"
    "nb4_sorry" nb4Sorry nb4KissatPins false 0 (some 0)
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_nb4"
    "nb4_sat_forged" nb4SatForged nb4SatPins false 1
  runHarnessCase prog baseSlab "lk_sf_v2_smoke_run_nb4"
    "nb4_unpinned" nb4Kissat nb4WrongPins false 0 (some 0)
  -- Suite C: `ConcreteWitnesses` Plain & Mode-V CoreVM `progCopyXor` via `lk_sf_v2_mode_v_cb`!
  runArenaV2 prog baseSlab "sfWitness1_plain" sfWitness1Bytes none true (some 0)
  runArenaV2 prog baseSlab "sfWitness2_modeV_corevm"
    sfWitness2FileBytes (some sfWitness2MvBytes) true (some 0) 1
  -- Suite D: `SimpleInductV2` & Runtime Guards (adversarial rejections + positive recursor/List)
  runArenaV2 prog baseSlab "adv_mutual_ind" bsMutualInd none false
  runArenaV2 prog baseSlab "adv_nested_ind" bsNestedInd none false
  runArenaV2 prog baseSlab "adv_nonpos_ind" bsNonPosInd none false
  runArenaV2 prog baseSlab "adv_unsafe_ind" bsUnsafeInd none false
  runArenaV2 prog baseSlab "adv_mdata_guard" bsMdataDecl none false (some 13)
  runArenaV2 prog baseSlab "adv_deep66_guard" bsDeepExpr66 none false (some 13)
  runArenaV2 prog baseSlab "pos_nat_rec_red" bsNatRecOk none true (some 0)
  runArenaV2 prog baseSlab "pos_list_param_rec" bsListOk none true (some 0)
  -- Suite E: Measure exact minimum `(fuel, max_rec_depth)` on `bs_kissat_prelude` & `bs_kissat_cic`
  let (fPre, rdPre) ← probeMinBudget prog baseSlab "bs_kissat_prelude" bs_kissat_prelude
  let (fCic, rdCic) ← probeMinBudget prog baseSlab "bs_kissat_cic" bs_kissat_cic
  IO.println s!"KERNEL_V2_SMOKE_ALL_PASSED 1input_std3_kissat=(rc=0,hits=1) \
    prelude=({fPre},{rdPre}) cic=({fCic},{rdCic})"

/-! ## 5. Direct `#assert_std3` Audit -/

#assert_std3 lkSfV2AdLayer_fns_wf_verified
#assert_std3 lkSfV2SmokeHarnessSrc_fns_wf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKernelV2SmokeTest
