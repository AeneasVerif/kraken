/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Companion FrameCalc V2.10 Glue WPs & Honest Concrete Witnesses (`SingleFile/Wp2`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`C191`-clean, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`) companion to `SingleFile/Wp.lean`:
1. **Remaining Single-File Glue WPs (`100%` glue WP coverage across `SingleFile/Kernel`)**:
   - `lk_sf_tc_unfold_app_spine_wp` & `lk_sf_tc_unfold_definition_wp`
   - `lk_sf_resolve_ind_err_wp` & `lk_sf_ad_add_inductive_wp`
   - `lk_sf_mk_expected_cs_type_wp`
   - `lk_sf_mode_v_exec_wp` & `lk_sf_mode_v_cb_wp` (ALL branches, ZERO `ro_env_view`, direct
     `wctx->env : LkEnv *` checks via `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned`, P1-1
     null-head guards, empty-`lctx` non-reentrant `lk_tc_check`/`lk_tc_is_def_eq`, `callInd` JIT
     via non-`False` `Ψ`, and `Res.ok (Prod.mk ...)` / `Prod.mk ...` construction).
2. **Position-Independent In-Arena Mode-V / Decoded-Stream Driver WPs**:
   - `lk_sf_check_file_mode_v_wp` (in-arena `AccelHooks` init via `ro.codeAddr` + exact offset-0
     `*out_hits_ptr = hooks->hits` writeback)
   - `lk_sf_run_arena_decoded_wp` (`lk_sf_decode_file` on untrusted `ins[0]` + separate
     `lk_sf_decode_mode_v_blob` on trusted `ins[1]` + plain/Mode-V dispatch + cleanup).
3. **Honest Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`<= std3`, `#assert_std3`)**:
   - `nv_lk_sf_mode_v_cb_live_fire_unit`: genuinely steps through compiled `lk_sf_mode_v_cb.body`
     AND `lk_sf_mode_v_exec.body` on concrete mapped `Mem 64` with non-`False` `Ψ` coupled to
     `progCopyXor -> (4, sampleOutBuf)`.
   - `nv_lk_sf_mode_v_cb_rejects_upstream_env`: steps through `lk_sf_mode_v_cb.body` with
     `env->upstream_env = 0x1234#64` and `Ψ := False`, failing closed with `0#64`.
   - `nv_lk_sf_mode_v_cb_rejects_null_res_ok_head`: steps through `lk_sf_mode_v_cb.body` with
     `kind = 2#32` and `mctx->res_ok_head = 0#64`, failing closed with `0#64`.
   - `nv_lk_sf_check_decls_hooks_false_step_unit`: steps through `lk_sf_check_decls_hooks.body`
     via `lkSfDeclLoopSpec_sound_bounded` on a real `LkSingleFileStepB` for `inductive False`.

**Scope & Candor Note:** The concrete finite-`Mem 64` witnesses in Section 6 are **C0 unit-WP
non-vacuity witnesses** verifying that the compiled bodies (`lk_sf_mode_v_cb.body`,
`lk_sf_mode_v_exec.body`, `lk_sf_check_decls_hooks.body`) execute cleanly on mapped finite memory
with unit-harness callee specs in `Γ`/`Ψ`; linking all 5 layers into closed x86-64/AArch64
`RoCodeImage`s under `Amd64.Native.byteSemRoRel` / `Arm64.Native.byteSemRoRel` is Wave 4f-1.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.Wp2 leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lk_sf_tc_unfold_app_spine_wp` & `lk_sf_tc_unfold_definition_wp` -/

/-- Complete CPS spec for `lk_sf_tc_unfold_app_spine(tc, e)` (RAII `ScopedU64Vec` +
`scoped_obj_ref` zero-leak OOM cleanup). -/
@[expose] def lkSfTcUnfoldAppSpineSpec
    (S_appFn : Spec [i64] [i64]) (S_core : Spec [i64, i64] [i64])
    (S_numArgs : Spec [i64] [i64]) (S_vecAlloc : Spec [i64, i64, i64] [i64])
    (S_vecFill : Spec [i64, i64, i64] [i64]) (S_vecFree : Spec [i64, i64] [])
    (S_setErr : Spec [i64, i32, i64, i64, i64] [])
    (S_apply : Spec [i64, i64, i64, i64] [i64]) (S_dec : Spec [i64, i64] [i32]) :
    Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (st rt : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ R0) m ∧
      lkCps S_appFn (e, ()) (fun (f0, ()) m2 =>
      lkCps S_core (tc, f0, ()) (fun (f, ()) m3 =>
        if f = 0#64 then Q (0#64, ()) m3
        else
          let kAfterCollect (okCol vecData vecSz : BitVec 64) (mC : Mem 64) : Prop :=
            if okCol = 0#64 then
              lkCps S_setErr (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () mE =>
              lkCps S_vecFree (rt, vecData, ()) (fun () mF =>
              lkCps S_dec (rt, f, ()) (fun _ mD => Q (0#64, ()) mD) mF) mE) mC
            else
              lkCps S_apply (rt, f, vecData, vecSz, ()) (fun (out, ()) mA =>
                if out = 0#64 then
                  lkCps S_setErr (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () mE =>
                  lkCps S_vecFree (rt, vecData, ()) (fun () mF =>
                  lkCps S_dec (rt, 1#64, ()) (fun _ mD => Q (0#64, ()) mD) mF) mE) mA
                else
                  lkCps S_vecFree (rt, vecData, ()) (fun () mF =>
                  lkCps S_dec (rt, 1#64, ()) (fun _ mD => Q (out, ()) mD) mF) mA) mC
          lkCps S_numArgs (e, ()) (fun (n, ()) m4 =>
            if n = 0#64 then kAfterCollect e 0#64 0#64 m4
            else lkCps S_vecAlloc (rt, 0#64, n, ()) (fun (raw, ()) m5 =>
              if raw = 0#64 then kAfterCollect 0#64 0#64 0#64 m5
              else lkCps S_vecFill (e, raw, n, ()) (fun (filled, ()) m6 =>
                kAfterCollect filled raw n m6) m5) m4) m3) m2) m

theorem lk_sf_tc_unfold_app_spine_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_appFn : Spec [i64] [i64]} {S_core : Spec [i64, i64] [i64]}
    {S_numArgs : Spec [i64] [i64]} {S_vecAlloc : Spec [i64, i64, i64] [i64]}
    {S_vecFill : Spec [i64, i64, i64] [i64]} {S_vecFree : Spec [i64, i64] []}
    {S_setErr : Spec [i64, i32, i64, i64, i64] []}
    {S_apply : Spec [i64, i64, i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    (hAfM : SpecMono S_appFn) (hCoM : SpecMono S_core) (hNaM : SpecMono S_numArgs)
    (hVaM : SpecMono S_vecAlloc) (hVfM : SpecMono S_vecFill) (hFrM : SpecMono S_vecFree)
    (hSeM : SpecMono S_setErr) (hApM : SpecMono S_apply) (hDeM : SpecMono S_dec)
    (hAf : Γ.Has "lk_expr_get_app_fn" S_appFn)
    (hCo : Γ.Has "lk_tc_unfold_definition_core" S_core)
    (hNa : Γ.Has "lk_expr_get_app_num_args" S_numArgs)
    (hVa : Γ.Has "lk_tc_u64_vec_alloc" S_vecAlloc)
    (hVf : Γ.Has "lk_tc_u64_vec_fill_rev" S_vecFill)
    (hFr : Γ.Has "lk_tc_u64_vec_free" S_vecFree)
    (hSe : Γ.Has "lk_tc_set_err" S_setErr)
    (hAp : Γ.Has "lk_apply_rev_args" S_apply) (hDe : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfTcUnfoldAppSpineSpec S_appFn S_core S_numArgs S_vecAlloc S_vecFill
        S_vecFree S_setErr S_apply S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_tc_unfold_app_spine.body xs m Q X := by
  dsimp [lk_sf_tc_unfold_app_spine]; rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨st, rt, R0, hm0, hAf0⟩
  unfold Func.wpRoInd lk_sf_tc_unfold_app_spine_body
  sym => fsteps; ftactic =>
    refine wpRoInd_call_m hAf hAfM hAf0 fun ⟨f0, ⟨⟩⟩ m2 h2 => ?_
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hCo hCoM h2 fun ⟨f, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0] at h3; subst hf0; sym => fsteps
      · rw [ite_eq_right hf0] at h3; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hNa hNaM h3 fun ⟨n, ⟨⟩⟩ m4 h4 => ?_
          dsimp only at h4 ⊢
          by_cases hn0 : n = 0#64
          · rw [ite_eq_left hn0] at h4; subst hn0
            by_cases he0 : e = 0#64
            · rw [ite_eq_left he0] at h4; subst he0; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hSe hSeM h4 fun () mE hE => ?_
                sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hFr hFrM hE fun () mF hF => ?_
                  sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps
            · rw [ite_eq_right he0] at h4; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hAp hApM h4 fun ⟨out, ⟨⟩⟩ mA hA => ?_
                dsimp only at hA ⊢
                by_cases ho : out = 0#64
                · rw [ite_eq_left ho] at hA; subst ho; sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hSe hSeM hA fun () mE hE => ?_
                    sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hFr hFrM hE fun () mF hF => ?_
                      sym => fsteps; ftactic =>
                        exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right ho] at hA; sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hFr hFrM hA fun () mF hF => ?_
                    sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps
          · rw [ite_eq_right hn0] at h4; sym => fsteps; ftactic =>
              refine wpRoInd_call_m hVa hVaM h4 fun ⟨raw, ⟨⟩⟩ m5 h5 => ?_
              dsimp only at h5 ⊢
              by_cases hr0 : raw = 0#64
              · rw [ite_eq_left hr0] at h5; subst hr0; simp only [↓reduceIte] at h5
                sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hSe hSeM h5 fun () mE hE => ?_
                  sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hFr hFrM hE fun () mF hF => ?_
                    sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps
              · rw [ite_eq_right hr0] at h5; sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hVf hVfM h5 fun ⟨fl, ⟨⟩⟩ m6 h6 => ?_
                  dsimp only at h6 ⊢
                  by_cases hfl : fl = 0#64
                  · rw [ite_eq_left hfl] at h6; subst hfl; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hSe hSeM h6 fun () mE hE => ?_
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hFr hFrM hE fun () mF hF => ?_
                        sym => fsteps; ftactic =>
                          exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps
                  · rw [ite_eq_right hfl] at h6; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hAp hApM h6 fun ⟨out, ⟨⟩⟩ mA hA => ?_
                      dsimp only at hA ⊢
                      by_cases ho : out = 0#64
                      · rw [ite_eq_left ho] at hA; subst ho; sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hSe hSeM hA fun () mE hE => ?_
                          sym => fsteps; ftactic =>
                            refine wpRoInd_call_m hFr hFrM hE fun () mF hF => ?_
                            sym => fsteps; ftactic =>
                              exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps
                      · rw [ite_eq_right ho] at hA; sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hFr hFrM hA fun () mF hF => ?_
                          sym => fsteps; ftactic =>
                            exact wpRoInd_call_m hDe hDeM hF fun _ _ hq => by sym => fsteps

/-- Complete CPS spec for `lk_sf_tc_unfold_definition(tc, e)` (Mode-V dispatch + app/core). -/
@[expose] def lkSfTcUnfoldDefnSpec
    (S_accel : Spec [i64, i64] [i64]) (S_dec : Spec [i64, i64] [i32])
    (S_tag : Spec [i64] [i32]) (S_spine : Spec [i64, i64] [i64])
    (S_core : Spec [i64, i64] [i64]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (st rt hooks : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (tc + 104#64) hooks ⋆ R0) m ∧
      let kRest (m1 : Mem 64) : Prop :=
        lkCps S_tag (e, ()) (fun (tg, ()) m2 =>
          if tg = 5#32 then lkCps S_spine (tc, e, ()) Q m2
          else lkCps S_core (tc, e, ()) Q m2) m1
      if hooks ≠ 0#64 then
        lkCps S_accel (tc, e, ()) (fun (ar, ()) m1 =>
          ∃ (de : BitVec 32) (Rd : Mem 64 → Prop),
            (cell (t := i32) (tc + 72#64) de ⋆ Rd) m1 ∧
            if de ≠ 0#32 then
              if ar ≠ 0#64 then lkCps S_dec (rt, ar, ()) (fun _ m2 => Q (0#64, ()) m2) m1
              else Q (0#64, ()) m1
            else if ar ≠ 0#64 then Q (ar, ()) m1
            else kRest m1) m
      else kRest m

theorem lk_sf_tc_unfold_definition_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_accel : Spec [i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    {S_tag : Spec [i64] [i32]} {S_spine : Spec [i64, i64] [i64]}
    {S_core : Spec [i64, i64] [i64]}
    (hAcM : SpecMono S_accel) (hDeM : SpecMono S_dec) (hTgM : SpecMono S_tag)
    (hSpM : SpecMono S_spine) (hCoM : SpecMono S_core)
    (hAc : Γ.Has "lk_tc_accel_dispatch" S_accel) (hDe : Γ.Has "lk_dec" S_dec)
    (hTg : Γ.Has "lk_obj_tag" S_tag) (hSp : Γ.Has "lk_sf_tc_unfold_app_spine" S_spine)
    (hCo : Γ.Has "lk_tc_unfold_definition_core" S_core) :
    ∀ xs m Q X, lkSfTcUnfoldDefnSpec S_accel S_dec S_tag S_spine S_core xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_tc_unfold_definition.body xs m Q X := by
  dsimp [lk_sf_tc_unfold_definition]; rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨st, rt, hooks, R0, hm0, hbr⟩
  unfold Func.wpRoInd lk_sf_tc_unfold_definition_body
  by_cases hhk : hooks ≠ 0#64
  · rw [ite_eq_left hhk] at hbr; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hAc hAcM hbr fun ⟨ar, ⟨⟩⟩ m1 ⟨de, Rd, hm1, hde⟩ => ?_
      dsimp only at hde ⊢
      by_cases hde0 : de ≠ 0#32
      · rw [ite_eq_left hde0] at hde
        by_cases har : ar ≠ 0#64
        · rw [ite_eq_left har] at hde; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDe hDeM hde fun _ _ hq => by sym => fsteps
        · rw [ite_eq_right har] at hde
          have ha0 : ar = 0#64 := Classical.not_not.mp har; subst ha0; sym => fsteps
      · rw [ite_eq_right hde0] at hde
        have hd0 : de = 0#32 := Classical.not_not.mp hde0; subst hd0
        by_cases har : ar ≠ 0#64
        · rw [ite_eq_left har] at hde; sym => fsteps
        · rw [ite_eq_right har] at hde
          have ha0 : ar = 0#64 := Classical.not_not.mp har; subst ha0
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hTg hTgM hde fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
            dsimp only at h2 ⊢
            by_cases htg : tg = 5#32
            · rw [ite_eq_left htg] at h2; subst htg; sym => fsteps; ftactic =>
                exact wpRoInd_call_m hSp hSpM h2 fun _ _ hq => hq
            · rw [ite_eq_right htg] at h2; sym => fsteps; ftactic =>
                exact wpRoInd_call_m hCo hCoM h2 fun _ _ hq => hq
  · rw [ite_eq_right hhk] at hbr
    have hh0 : hooks = 0#64 := Classical.not_not.mp hhk; subst hh0
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTg hTgM hbr fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases htg : tg = 5#32
      · rw [ite_eq_left htg] at h2; subst htg; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hSp hSpM h2 fun _ _ hq => hq
      · rw [ite_eq_right htg] at h2; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hCo hCoM h2 fun _ _ hq => hq

/-! ## 2. `lk_sf_resolve_ind_err_wp` & `lk_sf_ad_add_inductive_wp` -/

/-- Exact error-resolution helper matching `lk_sf_resolve_ind_err(irc, inner_err)`. -/
@[expose] def lkSfResolveIndErr (irc innerErr : BitVec 32) : BitVec 32 :=
  let mapped := lkSfIndErrToAdErr irc
  if irc ≠ 0#32 then
    if innerErr = 15#32 then 15#32
    else if (irc = 14#32 ∨ irc = 15#32) ∧ innerErr ≠ 0#32 then innerErr
    else mapped
  else mapped

@[expose] def lkSfResolveIndErrSpec : Spec [i32, i32] [i32] :=
  fun (irc, inE, ()) m Q _ => Q (lkSfResolveIndErr irc inE, ()) m

theorem lkSfResolveIndErrSpec_mono : SpecMono lkSfResolveIndErrSpec :=
  fun _ _ _ _ _ _ h f => f _ _ h

theorem lk_sf_resolve_ind_err_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMap : Γ.Has "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec) :
    ∀ xs m Q X, lkSfResolveIndErrSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_resolve_ind_err.body xs m Q X := by
  dsimp [lk_sf_resolve_ind_err]; rintro ⟨irc, inE, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_resolve_ind_err_body
  dsimp only [lkSfResolveIndErrSpec, lkSfResolveIndErr] at h
  refine wpRoInd_call_m hMap lkSfIndErrToAdErrSpec_mono
    (show lkCps lkSfIndErrToAdErrSpec (irc, ())
      (fun (mp, ()) m' => mp = lkSfIndErrToAdErr irc ∧ m' = m) m from ⟨rfl, rfl⟩)
    fun ⟨mp, ⟨⟩⟩ m' ⟨hmp, hmEq⟩ => ?_
  subst hmp; subst hmEq
  by_cases hirc : irc = 0#32
  · subst hirc; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h; sym => fsteps
  · simp only [hirc, ne_eq, not_false_eq_true, ↓reduceIte] at h
    by_cases hi15 : inE = 15#32
    · subst hi15; simp only [↓reduceIte] at h; sym => fsteps
    · simp only [hi15, ↓reduceIte] at h
      by_cases h14 : irc = 14#32
      · subst h14; simp only [true_or, true_and] at h
        by_cases hin0 : inE = 0#32
        · subst hin0; simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
        · simp only [hin0, not_false_eq_true, ↓reduceIte] at h; sym => fsteps
      · by_cases h15 : irc = 15#32
        · subst h15; simp only [or_true, true_and] at h
          by_cases hin0 : inE = 0#32
          · subst hin0; simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
          · simp only [hin0, not_false_eq_true, ↓reduceIte] at h; sym => fsteps
        · simp only [h14, h15, or_self, false_and, ↓reduceIte] at h; sym => fsteps

/-- Complete CPS contract for `lk_sf_ad_add_inductive_run(parent, ind_st, ind_ctx, ind_ops, decl,
out_err)`: populates `ind_ctx` & 6 `LkIndTcOps` `fnAddr` slots, invokes `lk_env_add_inductive`,
destroys/frees all 3 heap blocks, merges error via `lk_sf_resolve_ind_err`, and writes `out_err`. -/
@[expose] def lkSfAdAddInductiveRunSpec (ro : RoState)
    (S_stDest : Spec [i64] []) (S_free : Spec [i64, i64] [])
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (parent, indSt, indCtx, indOps, decl, outErr, ()) m Q _ =>
    ∃ (rt pool env pH pM pF : BitVec 64)
      (pWhnf pInf pChk pES pET pDE : BitVec 64)
      (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
      (o0 o1 o2 o3 o4 o5 o6 : BitVec 64) (Rm : Mem 64 → Prop),
      ro.codeAddr "lk_sf_ind_whnf" = some pWhnf ∧
      ro.codeAddr "lk_sf_ind_infer" = some pInf ∧
      ro.codeAddr "lk_sf_ind_check" = some pChk ∧
      ro.codeAddr "lk_sf_ind_ensure_sort" = some pES ∧
      ro.codeAddr "lk_sf_ind_ensure_type" = some pET ∧
      ro.codeAddr "lk_sf_ind_is_def_eq" = some pDE ∧
      (cell64 indSt rt ⋆ cell64 (indSt + 8#64) pool ⋆ cell64 (indSt + 16#64) env ⋆
       cell64 (parent + 8#64) pH ⋆ cell64 (parent + 16#64) pM ⋆ cell64 (parent + 24#64) pF ⋆
       lkSfCtxMem indCtx c0 c1 c2 c3 c4 c5 ⋆
       lkSfIndTcOpsMem indOps o0 o1 o2 o3 o4 o5 o6 ⋆ Rm) m ∧
      ∀ m1,
        (cell64 indSt rt ⋆ cell64 (indSt + 8#64) pool ⋆ cell64 (indSt + 16#64) env ⋆
         cell64 (parent + 8#64) pH ⋆ cell64 (parent + 16#64) pM ⋆ cell64 (parent + 24#64) pF ⋆
         lkSfCtxMem indCtx indSt pH pM pF 0#32 0#32 ⋆
         lkSfIndTcOpsMem indOps pWhnf pInf pChk pES pET pDE indCtx ⋆ Rm) m1 →
        lkCps S_addInd (rt, pool, env, decl, indOps, ()) (fun (irc, ()) m2 =>
          ∃ (innerErr : BitVec 32) (Ri : Mem 64 → Prop),
            (cell (t := i32) (indCtx + 32#64) innerErr ⋆ Ri) m2 ∧
            lkCps S_stDest (indSt, ()) (fun () m3 =>
            lkCps S_free (rt, indOps, ()) (fun () m4 =>
            lkCps S_free (rt, indCtx, ()) (fun () m5 =>
            lkCps S_free (rt, indSt, ()) (fun () m6 =>
              let fin := lkSfResolveIndErr irc innerErr
              sfWriteOptU32 outErr fin m6 fun m7 => Q (fin, ()) m7)
              m5) m4) m3) m2) m1

theorem lk_sf_ad_add_inductive_run_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_stDest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hSd : SpecMono S_stDest) (hFr : SpecMono S_free) (hAi : SpecMono S_addInd)
    (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hAddInd : Γ.Has "lk_env_add_inductive" S_addInd)
    (hRes : Γ.Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec) :
    ∀ xs m Q X, lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_ad_add_inductive_run.body xs m Q X := by
  dsimp [lk_sf_ad_add_inductive_run]
  rintro ⟨parent, indSt, indCtx, indOps, decl, outErr, ⟨⟩⟩ m Q X
    ⟨rt, pool, env, pH, pM, pF, pWhnf, pInf, pChk, pES, pET, pDE,
     c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
     hW, hI, hC, hS, hT, hD, hm0, hk1⟩
  unfold Func.wpRoInd lk_sf_ad_add_inductive_run_body
  unfold lkSfCtxMem lkSfIndTcOpsMem at hm0
  sym => fsteps; ftactic =>
    rename_i m1 hm1
    have h1 := hk1 m1 (by unfold lkSfCtxMem lkSfIndTcOpsMem; framecalc using hm1)
    clear hm0 hm1 hk1 hW hI hC hS hT hD
    refine wpRoInd_call_m hAddInd hAi h1 fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ => ?_
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hStDest hSd hd2 fun () m3 h3 => ?_
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hFree hFr h3 fun () m4 h4 => ?_
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hFree hFr h4 fun () m5 h5 => ?_
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hFree hFr h5 fun () m6 h6 => ?_
            clear hm2 hAddInd hStDest hFree hAi hSd hFr
            sym => fsteps; ftactic =>
              refine wpRoInd_call_m hRes lkSfResolveIndErrSpec_mono
                (show lkCps lkSfResolveIndErrSpec (irc, inE, ())
                  (fun (fin, ()) m6' => fin = lkSfResolveIndErr irc inE ∧ m6' = m6) m6
                  from ⟨rfl, rfl⟩) fun ⟨fin, ⟨⟩⟩ m6' ⟨hfin, hmEq⟩ => ?_
              subst hfin; subst hmEq; dsimp only [sfWriteOptU32] at h6
              by_cases hoe : outErr = 0#64
              · rw [ite_eq_left hoe] at h6; subst hoe; sym => fsteps
              · rw [ite_eq_right hoe] at h6; rcases h6 with ⟨_, _, _, _⟩
                sym => fsteps; ftactic => framecalc

/-- Complete CPS contract for `lk_sf_ad_add_inductive(tc_ctx, rt, pool, env, decl, out_err)`:
covers null-guard, all 4 OOM rollback paths, and delegation to `lk_sf_ad_add_inductive_run`. -/
@[expose] def lkSfAdAddInductiveSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32])
    (S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tcCtx, rt, pool, env, decl, outErr, ()) m Q _ =>
    if tcCtx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 then
      sfWriteOptU32 outErr 13#32 m fun m1 => Q (13#32, ()) m1
    else lkCps S_mal (rt, 216#64, ()) (fun (stRaw, ()) m1 =>
      if stRaw = 0#64 then sfWriteOptU32 outErr 15#32 m1 fun m2 => Q (15#32, ()) m2
      else lkCps S_mal (rt, 40#64, ()) (fun (ctxRaw, ()) m2 =>
        if ctxRaw = 0#64 then
          lkCps S_free (rt, stRaw, ()) (fun () m3 =>
            sfWriteOptU32 outErr 15#32 m3 fun m4 => Q (15#32, ()) m4) m2
        else lkCps S_mal (rt, 56#64, ()) (fun (opsRaw, ()) m3 =>
          if opsRaw = 0#64 then
            lkCps S_free (rt, ctxRaw, ()) (fun () m4 =>
            lkCps S_free (rt, stRaw, ()) (fun () m5 =>
              sfWriteOptU32 outErr 15#32 m5 fun m6 => Q (15#32, ()) m6) m4) m3
          else lkCps S_stInit (stRaw, rt, pool, env, ()) (fun (ok, ()) m4 =>
            if ok = 0#32 then
              lkCps S_free (rt, opsRaw, ()) (fun () m5 =>
              lkCps S_free (rt, ctxRaw, ()) (fun () m6 =>
              lkCps S_free (rt, stRaw, ()) (fun () m7 =>
                sfWriteOptU32 outErr 15#32 m7 fun m8 => Q (15#32, ()) m8) m6) m5) m4
            else lkCps S_run (tcCtx, stRaw, ctxRaw, opsRaw, decl, outErr, ()) Q m4)
            m3) m2) m1) m

private theorem lk_sf_ad_add_inductive_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {tcCtx rt pool env decl outErr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hbad : tcCtx = 0#64 ∨ rt = 0#64 ∨ env = 0#64)
    (h : sfWriteOptU32 outErr 13#32 m fun m1 => Q (13#32, ()) m1) :
    Func.wpRoInd ro Γ Ψ lk_sf_ad_add_inductive.body
      (tcCtx, rt, pool, env, decl, outErr, ()) m Q X := by
  dsimp [lk_sf_ad_add_inductive]; unfold Func.wpRoInd lk_sf_ad_add_inductive_body
  dsimp only [sfWriteOptU32] at h
  by_cases htc : tcCtx = 0#64
  · subst htc; by_cases hoe : outErr = 0#64
    · rw [ite_eq_left hoe] at h; subst hoe; sym => fsteps
    · rw [ite_eq_right hoe] at h; rcases h with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  · by_cases hrt : rt = 0#64
    · subst hrt; by_cases hoe : outErr = 0#64
      · rw [ite_eq_left hoe] at h; subst hoe; sym => fsteps
      · rw [ite_eq_right hoe] at h; rcases h with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
    · have hen : env = 0#64 := (hbad.resolve_left htc).resolve_left hrt; subst hen
      by_cases hoe : outErr = 0#64
      · rw [ite_eq_left hoe] at h; subst hoe; sym => fsteps
      · rw [ite_eq_right hoe] at h; rcases h with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc

theorem lk_sf_ad_add_inductive_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hRn : SpecMono S_run)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit)
    (hRun : Γ.Has "lk_sf_ad_add_inductive_run" S_run) :
    ∀ xs m Q X, lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_ad_add_inductive.body xs m Q X := by
  rintro ⟨tcCtx, rt, pool, env, decl, outErr, ⟨⟩⟩ m Q X h
  dsimp only [lkSfAdAddInductiveSpec] at h
  by_cases hbad : tcCtx = 0#64 ∨ rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hbad] at h; exact lk_sf_ad_add_inductive_null_wp ro Γ Ψ hbad h
  · rw [ite_eq_right hbad] at h
    dsimp [lk_sf_ad_add_inductive]; unfold Func.wpRoInd lk_sf_ad_add_inductive_body
    have ⟨htc0, hrest⟩ := not_or.mp hbad
    have ⟨hrt0, hen0⟩ := not_or.mp hrest
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMal hMa h fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hst : stRaw = 0#64
      · rw [ite_eq_left hst] at h1; subst hst; dsimp only [sfWriteOptU32] at h1
        by_cases hoe : outErr = 0#64
        · rw [ite_eq_left hoe] at h1; subst hoe; sym => fsteps
        · rw [ite_eq_right hoe] at h1; rcases h1 with ⟨_, _, _, _⟩
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hst] at h1; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hMal hMa h1 fun ⟨ctxRaw, ⟨⟩⟩ m2 h2 => ?_
          dsimp only at h2 ⊢
          by_cases hcx : ctxRaw = 0#64
          · rw [ite_eq_left hcx] at h2; subst hcx; sym => fsteps; ftactic =>
              refine wpRoInd_call_m hFree hFr h2 fun () m3 h3 => ?_
              dsimp only [sfWriteOptU32] at h3
              by_cases hoe : outErr = 0#64
              · rw [ite_eq_left hoe] at h3; subst hoe; sym => fsteps
              · rw [ite_eq_right hoe] at h3; rcases h3 with ⟨_, _, _, _⟩
                sym => fsteps; ftactic => framecalc
          · rw [ite_eq_right hcx] at h2; sym => fsteps; ftactic =>
              refine wpRoInd_call_m hMal hMa h2 fun ⟨opsRaw, ⟨⟩⟩ m3 h3 => ?_
              dsimp only at h3 ⊢
              by_cases hop : opsRaw = 0#64
              · rw [ite_eq_left hop] at h3; subst hop; sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hFree hFr h3 fun () m4 h4 => ?_
                  sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hFree hFr h4 fun () m5 h5 => ?_
                    dsimp only [sfWriteOptU32] at h5
                    by_cases hoe : outErr = 0#64
                    · rw [ite_eq_left hoe] at h5; subst hoe; sym => fsteps
                    · rw [ite_eq_right hoe] at h5; rcases h5 with ⟨_, _, _, _⟩
                      sym => fsteps; ftactic => framecalc
              · rw [ite_eq_right hop] at h3; sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hStInit hSi h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_
                  dsimp only at h4 ⊢
                  by_cases hok : ok = 0#32
                  · rw [ite_eq_left hok] at h4; subst hok; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hFree hFr h4 fun () m5 h5 => ?_
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hFree hFr h5 fun () m6 h6 => ?_
                        sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hFree hFr h6 fun () m7 h7 => ?_
                          dsimp only [sfWriteOptU32] at h7
                          by_cases hoe : outErr = 0#64
                          · rw [ite_eq_left hoe] at h7; subst hoe; sym => fsteps
                          · rw [ite_eq_right hoe] at h7; rcases h7 with ⟨_, _, _, _⟩
                            sym => fsteps; ftactic => framecalc
                  · rw [ite_eq_right hok] at h4; sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hRun hRn h4 fun _ _ hq => hq

/-! ## 3. `lk_sf_mk_cs_app3_wp` & `lk_sf_mk_expected_cs_type_wp` -/

/-- Spatial layout of `LkSfWpTrigger` (`48` B). -/
@[expose] def lkSfWpTriggerMem (p : BitVec 64) (kind pad : BitVec 32)
    (progNat inbufNat scrLen fuel proofExpr : BitVec 64) : Mem 64 → Prop :=
  cell (t := i32) p kind ⋆ cell (t := i32) (p + 4#64) pad ⋆
  cell64 (p + 8#64) progNat ⋆ cell64 (p + 16#64) inbufNat ⋆
  cell64 (p + 24#64) scrLen ⋆ cell64 (p + 32#64) fuel ⋆ cell64 (p + 40#64) proofExpr

/-- Complete CPS contract for `lk_sf_mk_cs_app3(rt, head, trig)`: builds
`((head prog_lit) inbuf_lit) scr_lit` with RAII zero-leak OOM cleanup. -/
@[expose] def lkSfMkCsApp3Spec
    (S_inc : Spec [i64] []) (S_dec : Spec [i64, i64] [i32])
    (S_mkLit : Spec [i64, i64] [i64]) (S_nat : Spec [i64, i64] [i64])
    (S_app : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, head, trig, ()) m Q _ =>
    ∃ (progN : BitVec 64) (R0 : Mem 64 → Prop), (cell64 (trig + 8#64) progN ⋆ R0) m ∧
    lkCps S_inc (progN, ()) (fun () m1 =>
      ∃ (progN1 : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (trig + 8#64) progN1 ⋆ R1) m1 ∧
      lkCps S_mkLit (rt, progN1, ()) (fun (eProg, ()) m2 =>
        if eProg = 0#64 then Q (0#64, ()) m2
        else ∃ (inbufN : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (trig + 16#64) inbufN ⋆ R2) m2 ∧
          lkCps S_inc (inbufN, ()) (fun () m3 =>
          ∃ (inbufN1 : BitVec 64) (R3 : Mem 64 → Prop),
            (cell64 (trig + 16#64) inbufN1 ⋆ R3) m3 ∧
          lkCps S_mkLit (rt, inbufN1, ()) (fun (eIn, ()) m4 =>
            if eIn = 0#64 then lkCps S_dec (rt, eProg, ()) (fun _ m5 => Q (0#64, ()) m5) m4
            else ∃ (scrL : BitVec 64) (R4 : Mem 64 → Prop),
              (cell64 (trig + 24#64) scrL ⋆ R4) m4 ∧
              lkCps S_nat (rt, scrL, ()) (fun (scrN, ()) m5 =>
                if scrN = 0#64 then
                  lkCps S_dec (rt, eIn, ()) (fun _ m6 =>
                  lkCps S_dec (rt, eProg, ()) (fun _ m7 => Q (0#64, ()) m7) m6) m5
                else lkCps S_mkLit (rt, scrN, ()) (fun (eScr, ()) m6 =>
                  if eScr = 0#64 then
                    lkCps S_dec (rt, eIn, ()) (fun _ m7 =>
                    lkCps S_dec (rt, eProg, ()) (fun _ m8 => Q (0#64, ()) m8) m7) m6
                  else lkCps S_inc (head, ()) (fun () m7 =>
                    lkCps S_app (rt, head, eProg, ()) (fun (a1, ()) m8 =>
                      if a1 = 0#64 then
                        lkCps S_dec (rt, eScr, ()) (fun _ m9 =>
                        lkCps S_dec (rt, eIn, ()) (fun _ m10 =>
                        lkCps S_dec (rt, 1#64, ()) (fun _ m11 => Q (0#64, ()) m11) m10) m9) m8
                      else lkCps S_app (rt, a1, eIn, ()) (fun (a2, ()) m9 =>
                        if a2 = 0#64 then
                          lkCps S_dec (rt, eScr, ()) (fun _ m10 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m11 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m12 => Q (0#64, ()) m12) m11) m10) m9
                        else lkCps S_app (rt, a2, eScr, ()) (fun (a3, ()) m10 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m11 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m12 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m13 => Q (a3, ()) m13) m12) m11) m10)
                          m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lk_sf_mk_cs_app3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_inc : Spec [i64] []} {S_dec : Spec [i64, i64] [i32]}
    {S_mkLit : Spec [i64, i64] [i64]} {S_nat : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hInM : SpecMono S_inc) (hDeM : SpecMono S_dec) (hMlM : SpecMono S_mkLit)
    (hNaM : SpecMono S_nat) (hApM : SpecMono S_app)
    (hInc : Γ.Has "lk_inc" S_inc) (hDec : Γ.Has "lk_dec" S_dec)
    (hMkLit : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit) (hNat : Γ.Has "lk_nat_from_u64" S_nat)
    (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfMkCsApp3Spec S_inc S_dec S_mkLit S_nat S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mk_cs_app3.body xs m Q X := by
  dsimp [lk_sf_mk_cs_app3]; rintro ⟨rt, head, trig, ⟨⟩⟩ m Q X ⟨progN, R0, hm0, h0⟩
  unfold Func.wpRoInd lk_sf_mk_cs_app3_body
  sym => fsteps; ftactic =>
    refine wpRoInd_call_m hInc hInM h0 fun () m1 ⟨pN1, R1, hm1, h1⟩ => ?_
    clear hm0
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hMkLit hMlM h1 fun ⟨eP, ⟨⟩⟩ m2 h2 => ?_
      clear hm1; dsimp only at h2 ⊢
      by_cases hep : eP = 0#64
      · rw [ite_eq_left hep] at h2; subst hep; sym => fsteps
      · rw [ite_eq_right hep] at h2; rcases h2 with ⟨iN, R2, hm2, h2b⟩
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hInc hInM h2b fun () m3 ⟨iN1, R3, hm3, h3⟩ => ?_
          clear hm2
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMkLit hMlM h3 fun ⟨eI, ⟨⟩⟩ m4 h4 => ?_
            clear hm3; dsimp only at h4 ⊢
            by_cases hei : eI = 0#64
            · rw [ite_eq_left hei] at h4; subst hei; sym => fsteps; ftactic =>
                exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps
            · rw [ite_eq_right hei] at h4; rcases h4 with ⟨sL, R4, hm4, h4b⟩
              sym => fsteps; ftactic =>
                refine wpRoInd_call_m hNat hNaM h4b fun ⟨sN, ⟨⟩⟩ m5 h5 => ?_
                clear hm4; dsimp only at h5 ⊢
                by_cases hsn : sN = 0#64
                · rw [ite_eq_left hsn] at h5; subst hsn; sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hDec hDeM h5 fun _ m6 h6 => ?_
                    sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hDec hDeM h6 fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right hsn] at h5; sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hMkLit hMlM h5 fun ⟨eS, ⟨⟩⟩ m6 h6 => ?_
                    dsimp only at h6 ⊢
                    by_cases hes : eS = 0#64
                    · rw [ite_eq_left hes] at h6; subst hes; sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hDec hDeM h6 fun _ m7 h7 => ?_
                        sym => fsteps; ftactic =>
                          exact wpRoInd_call_m hDec hDeM h7 fun _ _ hq => by sym => fsteps
                    · rw [ite_eq_right hes] at h6; sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hInc hInM h6 fun () m7 h7 => ?_
                        sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hApp hApM h7 fun ⟨a1, ⟨⟩⟩ m8 h8 => ?_
                          dsimp only at h8 ⊢
                          by_cases ha1 : a1 = 0#64
                          · rw [ite_eq_left ha1] at h8; subst ha1; sym => fsteps; ftactic =>
                              refine wpRoInd_call_m hDec hDeM h8 fun _ m9 h9 => ?_
                              sym => fsteps; ftactic =>
                                refine wpRoInd_call_m hDec hDeM h9 fun _ m10 h10 => ?_
                                sym => fsteps; ftactic =>
                                  exact wpRoInd_call_m hDec hDeM h10 fun _ _ hq => by
                                    sym => fsteps
                          · rw [ite_eq_right ha1] at h8; sym => fsteps; ftactic =>
                              refine wpRoInd_call_m hApp hApM h8 fun ⟨a2, ⟨⟩⟩ m9 h9 => ?_
                              dsimp only at h9 ⊢
                              by_cases ha2 : a2 = 0#64
                              · rw [ite_eq_left ha2] at h9; subst ha2; sym => fsteps; ftactic =>
                                  refine wpRoInd_call_m hDec hDeM h9 fun _ m10 h10 => ?_
                                  sym => fsteps; ftactic =>
                                    refine wpRoInd_call_m hDec hDeM h10 fun _ m11 h11 => ?_
                                    sym => fsteps; ftactic =>
                                      exact wpRoInd_call_m hDec hDeM h11 fun _ _ hq => by
                                        sym => fsteps
                              · rw [ite_eq_right ha2] at h9; sym => fsteps; ftactic =>
                                  refine wpRoInd_call_m hApp hApM h9 fun ⟨a3, ⟨⟩⟩ m10 h10 => ?_
                                  sym => fsteps; ftactic =>
                                    refine wpRoInd_call_m hDec hDeM h10 fun _ m11 h11 => ?_
                                    sym => fsteps; ftactic =>
                                      refine wpRoInd_call_m hDec hDeM h11 fun _ m12 h12 => ?_
                                      sym => fsteps; ftactic =>
                                        exact wpRoInd_call_m hDec hDeM h12 fun _ _ hq => by
                                          sym => fsteps

/-- Complete CPS contract for `lk_sf_mk_expected_cs_type(rt, mctx, trig)`. -/
@[expose] def lkSfMkExpectedCsTypeSpec
    (S_app3 : Spec [i64, i64, i64] [i64]) (S_dec : Spec [i64, i64] [i32])
    (S_nat : Spec [i64, i64] [i64]) (S_mkLit : Spec [i64, i64] [i64])
    (S_app : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, mctx, trig, ()) m Q _ =>
    ∃ (kind : BitVec 32) (csW cs : BitVec 64) (R0 : Mem 64 → Prop),
      (cell (t := i32) trig kind ⋆ cell64 (mctx + 40#64) csW ⋆ cell64 (mctx + 48#64) cs ⋆ R0) m ∧
      let head := if kind = 2#32 then csW else cs
      if head = 0#64 then Q (0#64, ()) m
      else lkCps S_app3 (rt, head, trig, ()) (fun (a3, ()) m1 =>
        if a3 = 0#64 then Q (0#64, ()) m1
        else if kind = 3#32 then Q (a3, ()) m1
        else ∃ (fuel : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (trig + 32#64) fuel ⋆ R1) m1 ∧
          lkCps S_nat (rt, fuel, ()) (fun (fN, ()) m2 =>
            if fN = 0#64 then lkCps S_dec (rt, a3, ()) (fun _ m3 => Q (0#64, ()) m3) m2
            else lkCps S_mkLit (rt, fN, ()) (fun (eF, ()) m3 =>
              if eF = 0#64 then lkCps S_dec (rt, a3, ()) (fun _ m4 => Q (0#64, ()) m4) m3
              else lkCps S_app (rt, a3, eF, ()) (fun (a4, ()) m4 =>
                lkCps S_dec (rt, 1#64, ()) (fun _ m5 => Q (a4, ()) m5) m4) m3) m2) m1) m

theorem lk_sf_mk_expected_cs_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_app3 : Spec [i64, i64, i64] [i64]} {S_dec : Spec [i64, i64] [i32]}
    {S_nat : Spec [i64, i64] [i64]} {S_mkLit : Spec [i64, i64] [i64]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hA3M : SpecMono S_app3) (hDeM : SpecMono S_dec) (hNaM : SpecMono S_nat)
    (hMlM : SpecMono S_mkLit) (hApM : SpecMono S_app)
    (hApp3 : Γ.Has "lk_sf_mk_cs_app3" S_app3) (hDec : Γ.Has "lk_dec" S_dec)
    (hNat : Γ.Has "lk_nat_from_u64" S_nat) (hMkLit : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfMkExpectedCsTypeSpec S_app3 S_dec S_nat S_mkLit S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mk_expected_cs_type.body xs m Q X := by
  dsimp [lk_sf_mk_expected_cs_type]
  rintro ⟨rt, mctx, trig, ⟨⟩⟩ m Q X ⟨kind, csW, cs, R0, hm0, hbr⟩
  unfold Func.wpRoInd lk_sf_mk_expected_cs_type_body; dsimp only at hbr
  by_cases hk2 : kind = 2#32
  · subst hk2; simp only [↓reduceIte, show (2#32 : BitVec 32) ≠ 3#32 by decide] at hbr
    by_cases hhd : csW = 0#64
    · rw [ite_eq_left hhd] at hbr; subst hhd; sym => fsteps
    · rw [ite_eq_right hhd] at hbr; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hApp3 hA3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
        clear hm0; dsimp only at h1 ⊢
        by_cases ha3 : a3 = 0#64
        · rw [ite_eq_left ha3] at h1; subst ha3; sym => fsteps
        · rw [ite_eq_right ha3] at h1; rcases h1 with ⟨fl, R1, hm1, h1b⟩
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hNat hNaM h1b fun ⟨fN, ⟨⟩⟩ m2 h2 => ?_
            clear hm1; dsimp only at h2 ⊢
            by_cases hfn : fN = 0#64
            · rw [ite_eq_left hfn] at h2; subst hfn; sym => fsteps; ftactic =>
                exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
            · rw [ite_eq_right hfn] at h2; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hMkLit hMlM h2 fun ⟨eF, ⟨⟩⟩ m3 h3 => ?_
                dsimp only at h3 ⊢
                by_cases hef : eF = 0#64
                · rw [ite_eq_left hef] at h3; subst hef; sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right hef] at h3; sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hApp hApM h3 fun ⟨a4, ⟨⟩⟩ m4 h4 => ?_
                    sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps
  · rw [ite_eq_right hk2] at hbr
    by_cases hhd : cs = 0#64
    · rw [ite_eq_left hhd] at hbr; subst hhd; sym => fsteps
    · rw [ite_eq_right hhd] at hbr; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hApp3 hA3M hbr fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_
        clear hm0; dsimp only at h1 ⊢
        by_cases ha3 : a3 = 0#64
        · rw [ite_eq_left ha3] at h1; subst ha3; sym => fsteps
        · rw [ite_eq_right ha3] at h1
          by_cases hk3 : kind = 3#32
          · rw [ite_eq_left hk3] at h1; subst hk3; sym => fsteps
          · rw [ite_eq_right hk3] at h1; rcases h1 with ⟨fl, R1, hm1, h1b⟩
            sym => fsteps; ftactic =>
              refine wpRoInd_call_m hNat hNaM h1b fun ⟨fN, ⟨⟩⟩ m2 h2 => ?_
              clear hm1; dsimp only at h2 ⊢
              by_cases hfn : fN = 0#64
              · rw [ite_eq_left hfn] at h2; subst hfn; sym => fsteps; ftactic =>
                  exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
              · rw [ite_eq_right hfn] at h2; sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hMkLit hMlM h2 fun ⟨eF, ⟨⟩⟩ m3 h3 => ?_
                  dsimp only at h3 ⊢
                  by_cases hef : eF = 0#64
                  · rw [ite_eq_left hef] at h3; subst hef; sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
                  · rw [ite_eq_right hef] at h3; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hApp hApM h3 fun ⟨a4, ⟨⟩⟩ m4 h4 => ?_
                      sym => fsteps; ftactic =>
                        exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps

/-! ## 4. `lk_sf_mode_v_exec_wp` & `lk_sf_mode_v_cb_wp` (ALL Branches, ZERO `ro_env_view`) -/

/-- Optional `wctx->last_err = LK_WHNF_ERR_OOM` (`1#32`) update when `errCode = 15#32`. -/
@[expose] def sfPropOomToWctx (wctx : BitVec 64) (errCode : BitVec 32) (m : Mem 64)
    (k : Mem 64 → Prop) : Prop :=
  if errCode = 15#32 then
    ∃ (old : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (wctx + 64#64) old ⋆ R) m ∧
      ∀ m', (cell (t := i32) (wctx + 64#64) 1#32 ⋆ R) m' → k m'
  else k m

/-- Exact specification of `lk_list_nil()` returning tagged `1#64`. -/
@[expose] def lkSfListNilSpec : Spec [] [i64] := fun _ m Q _ => Q (1#64, PUnit.unit) m

/-- Complete all-branch CPS contract for `lk_sf_mode_v_check_proof(rt, wctx, mctx)`:
constructs expected `CallSafe[Within]` type, tries the `~200 ns` `lk_env_const_proof_fastpath`
(dropping `own_exp` and returning `1#32` on hit), otherwise runs empty-`lctx` non-reentrant
`lk_tc_check` & `lk_tc_is_def_eq` directly on `wctx->env`, dropping `own_exp` on every exit. -/
@[expose] def lkSfModeVCheckProofSpec
    (S_mkExp : Spec [i64, i64, i64] [i64]) (S_fp : Spec [i64, i64, i64, i64, i64] [i32])
    (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []) (S_tcDest : Spec [i64] [])
    (S_chk : Spec [i64, i64, i64] [i64]) (S_deq : Spec [i64, i64, i64] [i32])
    (S_dec : Spec [i64, i64] [i32]) : Spec [i64, i64, i64] [i32] :=
  fun (rt, wctx, cbCtx, ()) m Q _ =>
    ∃ (env trBuf : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 (cbCtx + 16#64) trBuf ⋆ R0) m ∧
      lkCps S_mkExp (rt, cbCtx, trBuf, ()) (fun (expTy, ()) m4 =>
        if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q (0#32, ()) m5
        else ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
          (cell64 (trBuf + 40#64) proofE4 ⋆ Rp4) m4 ∧
          lkCps S_fp (rt, 0#64, env, proofE4, expTy, ()) (fun (fp, ()) m4b =>
            if fp ≠ 0#32 then
              lkCps S_dec (rt, expTy, ()) (fun _ m4c => Q (1#32, ()) m4c) m4b
            else ∃ (tcSt4 : BitVec 64) (Rs4 : Mem 64 → Prop),
              (cell64 cbCtx tcSt4 ⋆ Rs4) m4b ∧
              lkCps S_sync (tcSt4, env, ()) (fun () m5 =>
              lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m6 =>
                if tcRaw = 0#64 then
                  sfPropOomToWctx wctx 15#32 m6 fun m7 =>
                    lkCps S_dec (rt, expTy, ()) (fun _ m8 => Q (0#32, ()) m8) m7
                else ∃ (mrd6 fl6 : BitVec 64) (Rm6 : Mem 64 → Prop),
                  (cell64 (cbCtx + 80#64) mrd6 ⋆ cell64 (cbCtx + 88#64) fl6 ⋆ Rm6) m6 ∧
                  lkCps S_tcInit (tcRaw, tcSt4, 1#32, mrd6, fl6, 0#64, ()) (fun () m7 =>
                    ∃ (proofE7 : BitVec 64) (Rp7 : Mem 64 → Prop),
                      (cell64 (trBuf + 40#64) proofE7 ⋆ Rp7) m7 ∧
                    lkCps S_chk (tcRaw, proofE7, 1#64, ()) (fun (infTy, ()) m8 =>
                      ∃ (chkErr : BitVec 32) (Rc8 : Mem 64 → Prop),
                        (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc8) m8 ∧
                        if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                          let kFail (m8b : Mem 64) : Prop :=
                            lkCps S_tcDest (tcRaw, ()) (fun () m9 =>
                            lkCps S_free (rt, tcRaw, ()) (fun () m10 =>
                              sfPropOomToWctx wctx chkErr m10 fun m11 =>
                                lkCps S_dec (rt, expTy, ())
                                  (fun _ m12 => Q (0#32, ()) m12) m11) m9) m8b
                          if infTy ≠ 0#64 then
                            lkCps S_dec (rt, infTy, ()) (fun _ m8b => kFail m8b) m8
                          else kFail m8
                        else lkCps S_deq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m9 =>
                          ∃ (deqErr : BitVec 32) (Rd9 : Mem 64 → Prop),
                            (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd9) m9 ∧
                          lkCps S_dec (rt, infTy, ()) (fun _ m10 =>
                          lkCps S_tcDest (tcRaw, ()) (fun () m11 =>
                          lkCps S_free (rt, tcRaw, ()) (fun () m12 =>
                            if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                              sfPropOomToWctx wctx deqErr m12 fun m13 =>
                                lkCps S_dec (rt, expTy, ()) (fun _ m14 => Q (0#32, ()) m14) m13
                            else lkCps S_dec (rt, expTy, ()) (fun _ m13 => Q (1#32, ()) m13) m12)
                            m11) m10) m9) m8) m7) m6) m5) m4b) m4) m

theorem lk_sf_mode_v_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hMeM : SpecMono S_mkExp) (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hTiM : SpecMono S_tcInit)
    (hTdM : SpecMono S_tcDest) (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec)
    (hMkExp : Γ.Has "lk_sf_mk_expected_cs_type" S_mkExp)
    (hFp : Γ.Has "lk_env_const_proof_fastpath" S_fp)
    (hSync : Γ.Has "lk_sf_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hTcInit : Γ.Has "lk_tc_init" S_tcInit) (hTcDest : Γ.Has "lk_tc_destroy" S_tcDest)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" S_chk) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfModeVCheckProofSpec S_mkExp S_fp S_sync S_mal S_free S_tcInit S_tcDest
        S_chk S_deq S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mode_v_check_proof.body xs m Q X := by
  dsimp [lk_sf_mode_v_check_proof]; rintro ⟨rt, wctx, cbCtx, ⟨⟩⟩ m Q X ⟨env, trBuf, R0, hm0, hMk⟩
  unfold Func.wpRoInd lk_sf_mode_v_check_proof_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkExp hMeM hMk fun r m4 h4 => ?_
  rcases r with ⟨expTy, ⟨⟩⟩; clear hMk hm0; dsimp only at h4 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h4; subst hex
    dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
    rcases h4 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hex] at h4; rcases h4 with ⟨proofE4, Rp4, hmp4, hFpCall⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFp hFpM hFpCall fun r m4b h4b => ?_
  rcases r with ⟨fp, ⟨⟩⟩; clear hFpCall hmp4; dsimp only at h4b ⊢
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp] at h4b
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h4b fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hfp] at h4b
  have hfp0 : fp = 0#32 := Classical.not_not.mp hfp; subst hfp0
  rcases h4b with ⟨tcSt4, Rs4, hms4, hSy⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hSync hSyM hSy fun _ m5 h5 => ?_
  clear hSy hms4; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMal hMaM h5 fun r m6 h6 => ?_
  rcases r with ⟨tcRaw, ⟨⟩⟩; clear h5; dsimp only at h6 ⊢
  by_cases htrw : tcRaw = 0#64
  · rw [ite_eq_left htrw] at h6; subst htrw
    dsimp only [sfPropOomToWctx] at h6; simp only [↓reduceIte] at h6
    rcases h6 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
      rename_i m7 hm7
      exact wpRoInd_call_m hDec hDeM (hkw m7 (by framecalc using hm7))
        fun _ _ hq => by sym => fsteps
  rw [ite_eq_right htrw] at h6; rcases h6 with ⟨mrd6, fl6, Rm6, hmm6, hTi⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcInit hTiM hTi fun _ m7 h7 => ?_
  rcases h7 with ⟨pE7, Rp7, hmp7, hCk⟩
  clear hTi hmm6; sym => fsteps; ftactic =>
  refine ⟨fun r m7' => r = (1#64, ()) ∧ m7' = m7, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => False.elim h⟩
  intro r m7' hr; rcases r with ⟨nl, ⟨⟩⟩; rcases hr with ⟨hnl, rfl⟩
  injection hnl with hnl; subst hnl
  refine wpRoInd_call_m hChk hCkM hCk fun r m8 h8 => ?_
  rcases r with ⟨infTy, ⟨⟩⟩; rcases h8 with ⟨cErr, Rc8, hmc8, hcBr⟩
  clear hCk hmp7 hMkExp hFp hSync hMal hTcInit hNil hChk hMeM hFpM hSyM hMaM hTiM hCkM
  dsimp only at hcBr ⊢
  by_cases hcf : infTy = 0#64 ∨ cErr ≠ 0#32
  · rw [ite_eq_left hcf] at hcBr; clear hDeq hDqM
    by_cases hinf0 : infTy = 0#64
    · subst hinf0; simp only [not_true_eq_false, ↓reduceIte] at hcBr
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTcDest hTdM hcBr fun _ m9 h9 => ?_
      clear hcBr; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h9 fun _ m10 h10 => ?_
      clear h9 hTcDest hTdM hFree hFrM
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      have hDecRet : ∀ m11, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
          (fun _ m12 => Q (0#32, PUnit.unit) m12) m11 → _Joom () m11 := fun m11 h11 =>
        hJoom () m11 (wpRoInd_call_m hDec hDeM h11 fun _ _ hq => by sym => fsteps)
      clear hJoom hDec hDeM; dsimp only [sfPropOomToWctx] at h10
      by_cases hce15 : cErr = 15#32
      · rw [ite_eq_left hce15] at h10; subst hce15
        rcases h10 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
          rename_i m11 hm11; exact hkw m11 (by framecalc using hm11)
      · rw [ite_eq_right hce15] at h10
        have hgo := hDecRet m10 h10; clear hDecRet; sym => fsteps
    · have hce0 : cErr ≠ 0#32 := hcf.resolve_left hinf0
      simp only [hinf0, not_false_eq_true, ↓reduceIte] at hcBr
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM hcBr fun _ m8b h8b => ?_
      clear hcBr; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTcDest hTdM h8b fun _ m9 h9 => ?_
      clear h8b; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h9 fun _ m10 h10 => ?_
      clear h9 hTcDest hTdM hFree hFrM
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      have hDecRet : ∀ m11, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
          (fun _ m12 => Q (0#32, PUnit.unit) m12) m11 → _Joom () m11 := fun m11 h11 =>
        hJoom () m11 (wpRoInd_call_m hDec hDeM h11 fun _ _ hq => by sym => fsteps)
      clear hJoom hDec hDeM; dsimp only [sfPropOomToWctx] at h10
      by_cases hce15 : cErr = 15#32
      · rw [ite_eq_left hce15] at h10; subst hce15
        rcases h10 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
          rename_i m11 hm11; exact hkw m11 (by framecalc using hm11)
      · rw [ite_eq_right hce15] at h10
        have hgo := hDecRet m10 h10; clear hDecRet; sym => fsteps
  rw [ite_eq_right hcf] at hcBr
  have ⟨hinf0, hcEn⟩ := not_or.mp hcf
  have hcE0 : cErr = 0#32 := Classical.not_not.mp hcEn; subst hcE0
  clear hcf hcEn
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq hDqM hcBr fun r m9 h9 => ?_
  rcases r with ⟨deq, ⟨⟩⟩; rcases h9 with ⟨dErr, Rd9, hmd9, hDc9⟩
  clear hcBr hmc8 hinf0 hDeq hDqM
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM hDc9 fun _ m10 h10 => ?_
  clear hDc9 hmd9; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcDest hTdM h10 fun _ m11 h11 => ?_
  clear h10 hTcDest hTdM; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h11 fun _ m12 h12 => ?_
  clear h11 hFree hFrM
  by_cases hdf : deq ≠ 1#32 ∨ dErr ≠ 0#32
  · rw [ite_eq_left hdf] at h12; dsimp only [sfPropOomToWctx] at h12
    rintro ⟨_Jdeq, ⟨⟩⟩ ⟨hJdeq, _⟩; dsimp only [Blocks.get] at hJdeq
    have hGo : _Jdeq () m12 := by
      apply hJdeq
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      have hDecRet : ∀ m13, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
          (fun _ m14 => Q (0#32, PUnit.unit) m14) m13 → _Joom () m13 := fun m13 h13 =>
        hJoom () m13 (wpRoInd_call_m hDec hDeM h13 fun _ _ hq => by sym => fsteps)
      clear hJoom hDec hDeM
      by_cases hde15 : dErr = 15#32
      · rw [ite_eq_left hde15] at h12; subst hde15
        rcases h12 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
          rename_i m13 hm13; exact hkw m13 (by framecalc using hm13)
      · rw [ite_eq_right hde15] at h12
        have hgo := hDecRet m12 h12; clear hDecRet; sym => fsteps
    clear hJdeq h12
    by_cases hd1 : deq = 1#32
    · subst hd1
      have hde0 : dErr ≠ 0#32 := hdf.resolve_left (by decide)
      sym => fsteps
    · sym => fsteps
  rw [ite_eq_right hdf] at h12
  have ⟨hd1n, hdEn⟩ := not_or.mp hdf
  have hd1 : deq = 1#32 := Classical.not_not.mp hd1n
  have hdE0 : dErr = 0#32 := Classical.not_not.mp hdEn
  subst hd1; subst hdE0
  sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec hDeM h12 fun _ _ hq => by sym => fsteps

/-- Complete all-branch CPS contract for `lk_sf_mode_v_run_jit(rt, wctx, mctx, kind)`:
invokes `callInd mctx->jit_exec_fn` via `Ψ`, frees partial outputs on failure, and builds
`Res.ok (Prod.mk rc out)` (`kind == 2`) or `Prod.mk rc out` (`kind == 3`). -/
@[expose] def lkSfModeVRunJitSpec (Ψ : CodeSpecEnv)
    (S_dec : Spec [i64, i64] [i32])
    (S_mkRes : Spec [i64, i64, i64, i64, i64] [i64])
    (S_mkProd : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, wctx, cbCtx, kind, ()) m Q _ =>
    ∃ (trBuf pN iN sL jf a1 a2 : BitVec 64) (Rj : Mem 64 → Prop),
      (cell64 (cbCtx + 16#64) trBuf ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
       cell64 (trBuf + 24#64) sL ⋆ cell64 (cbCtx + 56#64) jf ⋆
       cell64 (cbCtx + 64#64) a1 ⋆ cell64 (cbCtx + 72#64) a2 ⋆ Rj) m ∧
      ∀ m1,
        (cell64 (cbCtx + 16#64) trBuf ⋆
         cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
         cell64 (trBuf + 24#64) sL ⋆ cell64 (cbCtx + 56#64) jf ⋆
         cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rj) m1 →
        Ψ jf [i64, i64, i64, i64, i64, i64] [i32]
          (rt, pN, iN, sL, cbCtx + 64#64, cbCtx + 72#64, ()) m1
          (fun (ok, ()) m2 =>
            ∃ (rcN bufN : BitVec 64) (Rk : Mem 64 → Prop),
              (cell64 (cbCtx + 64#64) rcN ⋆ cell64 (cbCtx + 72#64) bufN ⋆ Rk) m2 ∧
              ∀ m3,
                (cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk) m3 →
                if ok = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64 then
                  let kA (mA : Mem 64) : Prop :=
                    if bufN ≠ 0#64 then
                      lkCps S_dec (rt, bufN, ()) (fun _ mF => Q (0#64, ()) mF) mA
                    else Q (0#64, ()) mA
                  if rcN ≠ 0#64 then
                    lkCps S_dec (rt, rcN, ()) (fun _ mA => kA mA) m3
                  else kA m3
                else
                  let kOut : Post [i64] := fun (outE, ()) m4 =>
                    if outE = 0#64 then
                      sfPropOomToWctx wctx 15#32 m4 fun m5 => Q (0#64, ()) m5
                    else Q (outE, ()) m4
                  if kind = 2#32 then
                    ∃ (rH pH : BitVec 64) (Rh : Mem 64 → Prop),
                      (cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆ Rh) m3 ∧
                      lkCps S_mkRes (rt, rH, pH, rcN, bufN, ()) kOut m3
                  else
                    ∃ (pH : BitVec 64) (Rh : Mem 64 → Prop),
                      (cell64 (cbCtx + 32#64) pH ⋆ Rh) m3 ∧
                      lkCps S_mkProd (rt, pH, rcN, bufN, ()) kOut m3)
          (fun _ _ _ _ => False)

private theorem wpRoInd_callInd_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

private theorem sf_use_heap {P : Mem 64 → Prop} {G : Mem 64 → Prop} {m : Mem 64}
    (hm : P m) (h : P m → G m) : G m := h hm

theorem lk_sf_mode_v_run_jit_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_dec : Spec [i64, i64] [i32]}
    {S_mkRes : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mkProd : Spec [i64, i64, i64, i64] [i64]}
    (hDeM : SpecMono S_dec) (hMrM : SpecMono S_mkRes) (hMpM : SpecMono S_mkProd)
    (hDec : Γ.Has "lk_dec" S_dec)
    (hMkRes : Γ.Has "lk_cpp0_mk_res_ok_pair_expr" S_mkRes)
    (hMkProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr" S_mkProd) :
    ∀ xs m Q X, lkSfModeVRunJitSpec Ψ S_dec S_mkRes S_mkProd xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mode_v_run_jit.body xs m Q X := by
  dsimp [lk_sf_mode_v_run_jit]
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, hPsi⟩
  unfold Func.wpRoInd lk_sf_mode_v_run_jit_body
  sym => fsteps; ftactic =>
    rename_i m1 hm1
    have h1 := hPsi m1 (by framecalc using hm1)
    clear hmj hm1 hPsi
    refine wpRoInd_callInd_m h1 fun ⟨ok, ⟨⟩⟩ m2 ⟨rcN, bufN, Rk, hmk, hk3⟩ => ?_
    by_cases hjf : ok = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
    · have hJC : ok = 0#32 ∨ (ok ≠ 0#32 ∧ rcN = 0#64) ∨
          (ok ≠ 0#32 ∧ rcN ≠ 0#64 ∧ bufN = 0#64) := by
        by_cases h1 : ok = 0#32
        · exact Or.inl h1
        · by_cases h2 : rcN = 0#64
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h1, h2, (hjf.resolve_left h1).resolve_left h2⟩)
      by_cases hrc : rcN = 0#64
      · by_cases hbf : bufN = 0#64
        · rcases hJC with rfl | ⟨hok, _⟩ | ⟨_, hne, _⟩
          · subst hrc; subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := fun m3 => Q (0#64, ()) m3)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                (by framecalc) fun hm3 => ?_
              have h3 := hk3 _ hm3
              rw [ite_eq_left hjf] at h3; simp only [not_true_eq_false, ↓reduceIte] at h3; exact h3
          · subst hrc; subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := fun m3 => Q (0#64, ()) m3)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                (by framecalc) fun hm3 => ?_
              have h3 := hk3 _ hm3
              rw [ite_eq_left hjf] at h3; simp only [not_true_eq_false, ↓reduceIte] at h3; exact h3
          · exact absurd hrc hne
        · rcases hJC with rfl | ⟨hok, _⟩ | ⟨_, hne, _⟩
          · subst hrc; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [not_true_eq_false, hbf, not_false_eq_true, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
          · subst hrc; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [not_true_eq_false, hbf, not_false_eq_true, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
          · exact absurd hrc hne
      · by_cases hbf : bufN = 0#64
        · rcases hJC with rfl | ⟨_, hr0⟩ | ⟨hok, _, _⟩
          · subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [hrc, not_false_eq_true, not_true_eq_false, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
          · exact absurd hr0 hrc
          · subst hbf; sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [hrc, not_false_eq_true, not_true_eq_false, ↓reduceIte] at h3
              exact wpRoInd_call_m hDec hDeM h3 fun _ _ hq => by sym => fsteps
        · rcases hJC with rfl | ⟨_, hr0⟩ | ⟨_, _, hb0⟩
          · sym => fsteps; ftactic =>
              refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
                (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
                ?_ fun hm3 => ?_
              · framecalc
              have h3 := hk3 _ hm3; rw [ite_eq_left hjf] at h3
              simp only [hrc, hbf, not_false_eq_true, ↓reduceIte] at h3
              refine wpRoInd_call_m hDec hDeM h3 fun _ mA hA => ?_
              sym => fsteps; ftactic =>
                exact wpRoInd_call_m hDec hDeM hA fun _ _ hq => by sym => fsteps
          · exact absurd hr0 hrc
          · exact absurd hb0 hbf
    · have ⟨hok, hjf2⟩ := not_or.mp hjf
      have ⟨hrc, hbf⟩ := not_or.mp hjf2
      by_cases hk2 : kind = 2#32
      · subst hk2; sym => fsteps; ftactic =>
          refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
            (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
            ?_ fun hm3 => ?_
          · framecalc
          have h3 := hk3 _ hm3
          rw [ite_eq_right hjf] at h3; simp only [↓reduceIte] at h3
          rcases h3 with ⟨rH, pH, Rh, hmh, hMr⟩
          clear hmk hk3 hjf hjf2 hok hrc hbf
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMkRes hMrM hMr fun ⟨outE, ⟨⟩⟩ m4 h4 => ?_
            clear hmh; dsimp only at h4 ⊢
            by_cases ho0 : outE = 0#64
            · rw [ite_eq_left ho0] at h4; subst ho0
              dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
              rcases h4 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
            · rw [ite_eq_right ho0] at h4; sym => fsteps
      · sym => fsteps; ftactic =>
          refine sf_use_heap (G := wpRoInd (rs := [i64]) ro Γ Ψ Q X _)
            (P := cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆ Rk)
            ?_ fun hm3 => ?_
          · framecalc
          have h3 := hk3 _ hm3
          rw [ite_eq_right hjf] at h3; simp only [hk2, ↓reduceIte] at h3
          rcases h3 with ⟨pH, Rh, hmh, hMp⟩
          clear hmk hk3 hjf hjf2 hok hrc hbf
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hMkProd hMpM hMp fun ⟨outE, ⟨⟩⟩ m4 h4 => ?_
            clear hmh; dsimp only at h4 ⊢
            by_cases ho0 : outE = 0#64
            · rw [ite_eq_left ho0] at h4; subst ho0
              dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
              rcases h4 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
            · rw [ite_eq_right ho0] at h4; sym => fsteps

/-- Complete CPS contract for `lk_sf_mode_v_exec(rt, wctx, mctx, kind)`: composes
`lk_sf_mode_v_check_proof` with `lk_sf_mode_v_run_jit`. -/
@[expose] def lkSfModeVExecSpec
    (S_chkPrf : Spec [i64, i64, i64] [i32])
    (S_runJit : Spec [i64, i64, i64, i32] [i64]) : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, wctx, cbCtx, kind, ()) m Q _ =>
    lkCps S_chkPrf (rt, wctx, cbCtx, ()) (fun (ok, ()) m1 =>
      if ok = 0#32 then Q (0#64, ()) m1
      else lkCps S_runJit (rt, wctx, cbCtx, kind, ()) Q m1) m

theorem lk_sf_mode_v_exec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runJit : Spec [i64, i64, i64, i32] [i64]}
    (hCpM : SpecMono S_chkPrf) (hRjM : SpecMono S_runJit)
    (hChkPrf : Γ.Has "lk_sf_mode_v_check_proof" S_chkPrf)
    (hRunJit : Γ.Has "lk_sf_mode_v_run_jit" S_runJit) :
    ∀ xs m Q X, lkSfModeVExecSpec S_chkPrf S_runJit xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mode_v_exec.body xs m Q X := by
  dsimp [lk_sf_mode_v_exec]; rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_mode_v_exec_body; dsimp only [lkSfModeVExecSpec] at h
  refine wpRoInd_call_m hChkPrf hCpM h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h1; subst hok; sym => fsteps
  · rw [ite_eq_right hok] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hRunJit hRjM h1 fun _ _ hq => hq

/-- Complete CPS contract for `lk_sf_mode_v_cb_gates(rt, wctx, mctx, kind)`:
runs direct local-`LkEnv` `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` (ZERO split-view
`ro_env_view`!), then delegates to `lk_sf_mode_v_exec`. -/
@[expose] def lkSfModeVCbGatesSpec
    (S_std3 : Spec [i64, i64, i64] [i32]) (S_pin : Spec [i64, i64, i64, i64] [i32])
    (S_exec : Spec [i64, i64, i64, i32] [i64]) : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, wctx, cbCtx, kind, ()) m Q _ =>
    ∃ (env hCfg trBuf proofE : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 (cbCtx + 8#64) hCfg ⋆ cell64 (cbCtx + 16#64) trBuf ⋆
       cell64 (trBuf + 40#64) proofE ⋆ R0) m ∧
      lkCps S_std3 (rt, env, proofE, ()) (fun (stdOk, ()) m1 =>
        if stdOk = 0#32 then Q (0#64, ()) m1
        else ∃ (pinsPtr numPins : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (hCfg + 16#64) pinsPtr ⋆ cell64 (hCfg + 24#64) numPins ⋆ R1) m1 ∧
          lkCps S_pin (rt, env, pinsPtr, numPins, ()) (fun (pinOk, ()) m2 =>
            if pinOk = 0#32 then Q (0#64, ()) m2
            else lkCps S_exec (rt, wctx, cbCtx, kind, ()) Q m2) m1) m

theorem lk_sf_mode_v_cb_gates_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_exec : Spec [i64, i64, i64, i32] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin) (hExM : SpecMono S_exec)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hExec : Γ.Has "lk_sf_mode_v_exec" S_exec) :
    ∀ xs m Q X, lkSfModeVCbGatesSpec S_std3 S_pin S_exec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb_gates.body xs m Q X := by
  dsimp [lk_sf_mode_v_cb_gates]
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q X ⟨env, hCfg, trBuf, proofE, R0, hm0, hStd⟩
  unfold Func.wpRoInd lk_sf_mode_v_cb_gates_body
  sym => fsteps; ftactic =>
    refine wpRoInd_call_m hStd3 hStM hStd fun ⟨stdOk, ⟨⟩⟩ m1 h1 => ?_
    clear hm0; dsimp only at h1 ⊢
    by_cases hso : stdOk = 0#32
    · rw [ite_eq_left hso] at h1; subst hso; sym => fsteps
    · rw [ite_eq_right hso] at h1; rcases h1 with ⟨pinsP, numP, R1, hm1, hPn⟩
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m2 h2 => ?_
        clear hm1; dsimp only at h2 ⊢
        by_cases hpo : pinOk = 0#32
        · rw [ite_eq_left hpo] at h2; subst hpo; sym => fsteps
        · rw [ite_eq_right hpo] at h2; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hExec hExM h2 fun _ _ hq => hq

/-- Complete all-branch CPS contract for `lk_sf_mode_v_cb(rt, wctx, e, cb_ctx)`:
ZERO `ro_env_view`, enforces `env->upstream_env == 0`, decodes ground trigger, enforces P1-1
null-head guards (`prod_mk_head`, `res_ok_head`), and delegates to `lk_sf_mode_v_cb_gates`! -/
@[expose] def lkSfModeVCbSpec
    (S_recog : Spec [i64, i64, i64, i64] [i32])
    (S_gates : Spec [i64, i64, i64, i32] [i64]) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, cbCtx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv : BitVec 64)
          (Rm : Mem 64 → Prop),
        (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv ⋆ Rm) m ∧
        if tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64 then
          Q (0#64, ()) m
        else ∃ (rslNm evNm : BitVec 64) (Rc0 : Mem 64 → Prop),
          (cell64 hCfg rslNm ⋆ cell64 (hCfg + 8#64) evNm ⋆ Rc0) m ∧
          lkCps S_recog (e, rslNm, evNm, trBuf, ()) (fun (trRc, ()) m1 =>
            if trRc ≠ 0#32 then Q (0#64, ()) m1
            else ∃ (kind : BitVec 32) (Rt1 : Mem 64 → Prop),
              (cell (t := i32) trBuf kind ⋆ Rt1) m1 ∧
              if kind ≠ 2#32 ∧ kind ≠ 3#32 then Q (0#64, ()) m1
              else ∃ (resOk1 : BitVec 64) (Rr1 : Mem 64 → Prop),
                (if kind = 2#32 then cell64 (cbCtx + 24#64) resOk1 ⋆ Rr1 else Rr1) m1 ∧
                if kind = 2#32 ∧ resOk1 = 0#64 then Q (0#64, ()) m1
                else lkCps S_gates (rt, wctx, cbCtx, kind, ()) Q m1) m

private theorem lk_sf_mode_v_cb_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64) (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_mode_v_cb]; unfold Func.wpRoInd lk_sf_mode_v_cb_body
  by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
  by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
  by_cases hc : cbCtx = 0#64; · subst hc; sym => fsteps
  have he : e = 0#64 := ((h0.resolve_left hrt).resolve_left hw).resolve_left hc; subst he
  sym => fsteps

private theorem lk_sf_mode_v_cb_mctx_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hw0 : wctx ≠ 0#64) (hc0 : cbCtx ≠ 0#64) (he0 : e ≠ 0#64)
    (henv0 : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv ⋆ Rm)
      m)
    (hmBad : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_mode_v_cb]; unfold Func.wpRoInd lk_sf_mode_v_cb_body
  unfold lkSfModeVCtxMem at hmM
  by_cases h1 : tcSt = 0#64; · subst h1; sym => fsteps
  by_cases h2 : hCfg = 0#64; · subst h2; sym => fsteps
  by_cases h3 : trBuf = 0#64; · subst h3; sym => fsteps
  by_cases h4 : jitFn = 0#64; · subst h4; sym => fsteps
  have h5 : prodMk = 0#64 :=
    (((hmBad.resolve_left h1).resolve_left h2).resolve_left h3).resolve_left h4
  subst h5; sym => fsteps

theorem lk_sf_mode_v_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]}
    {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_mode_v_cb_gates" S_gates) :
    ∀ xs m Q X, lkSfModeVCbSpec S_recog S_gates xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb.body xs m Q X := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  dsimp only [lkSfModeVCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h; exact lk_sf_mode_v_cb_null_wp ro Γ Ψ h0 h
  · rw [ite_eq_right h0] at h
    have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
    have ⟨hc0, he0⟩ := not_or.mp h02
    rcases h with ⟨env, upEnv, R0, hm0, hbr⟩
    by_cases henv : env = 0#64 ∨ upEnv ≠ 0#64
    · rw [ite_eq_left henv] at hbr
      dsimp [lk_sf_mode_v_cb]; unfold Func.wpRoInd lk_sf_mode_v_cb_body
      by_cases hez : env = 0#64
      · subst hez; simp only [↓reduceIte] at hm0; sym => fsteps
      · have hup : upEnv ≠ 0#64 := henv.resolve_left hez
        simp only [hez, ↓reduceIte] at hm0; sym => fsteps
    · rw [ite_eq_right henv] at hbr
      have ⟨henv0, hupn⟩ := not_or.mp henv
      have hup0 : upEnv = 0#64 := Classical.not_not.mp hupn; subst hup0
      simp only [henv0, ↓reduceIte] at hm0
      rcases hbr with ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv,
        Rm, hmM, hbr2⟩
      by_cases hmBad : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64
      · rw [ite_eq_left hmBad] at hbr2
        exact lk_sf_mode_v_cb_mctx_null_wp ro Γ Ψ hrt0 hw0 hc0 he0 henv0 hm0 hmM hmBad hbr2
      · rw [ite_eq_right hmBad] at hbr2
        dsimp [lk_sf_mode_v_cb]; unfold Func.wpRoInd lk_sf_mode_v_cb_body
        unfold lkSfModeVCtxMem at hmM
        have ⟨h1, h12⟩ := not_or.mp hmBad; have ⟨h2, h23⟩ := not_or.mp h12
        have ⟨h3, h34⟩ := not_or.mp h23; have ⟨h4, h5⟩ := not_or.mp h34
        rcases hbr2 with ⟨rslNm, evNm, Rc0, hmC0, hRec⟩
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hRecog hRcM hRec fun ⟨trRc, ⟨⟩⟩ m1 h1 => ?_
          clear h0 h01 h02 henv hmBad h12 h23 h34 hm0 hmM hmC0 hRecog hRcM
          dsimp only at h1 ⊢
          by_cases htr : trRc ≠ 0#32
          · rw [ite_eq_left htr] at h1; sym => fsteps
          · rw [ite_eq_right htr] at h1
            have htr0 : trRc = 0#32 := Classical.not_not.mp htr; subst htr0
            rcases h1 with ⟨kind, Rt1, hmt1, hknd⟩
            by_cases hkBad : kind ≠ 2#32 ∧ kind ≠ 3#32
            · rw [ite_eq_left hkBad] at hknd; have ⟨hn2, hn3⟩ := hkBad; sym => fsteps
            · rw [ite_eq_right hkBad] at hknd
              have hk23 : kind = 2#32 ∨ kind = 3#32 := by
                by_cases h2k : kind = 2#32
                · exact Or.inl h2k
                · exact Or.inr (Classical.byContradiction fun h3k => hkBad ⟨h2k, h3k⟩)
              rcases hknd with ⟨resOk1, Rr1, hmr1, hro⟩
              by_cases hroBad : kind = 2#32 ∧ resOk1 = 0#64
              · rw [ite_eq_left hroBad] at hro
                rcases hroBad with ⟨rfl, rfl⟩; simp only [↓reduceIte] at hmr1; sym => fsteps
              · rw [ite_eq_right hroBad] at hro
                rcases hk23 with rfl | rfl
                · simp only [↓reduceIte] at hmr1
                  have hroNz : resOk1 ≠ 0#64 := fun h => hroBad ⟨rfl, h⟩
                  sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hGates hGtM hro fun _ _ hq => hq
                · sym => fsteps; ftactic =>
                    exact wpRoInd_call_m hGates hGtM hro fun _ _ hq => hq

/-! ## 5. In-Arena Mode-V & Position-Independent Decoded Runner WPs -/

/-- Spatial layout of `LkSfModeVSpec` (`72` B). -/
@[expose] def lkSfModeVSpecMem (p rslNm evNm resOk prodMk csW cs pins numPins : BitVec 64)
    (enabled pad : BitVec 32) : Mem 64 → Prop :=
  cell64 p rslNm ⋆ cell64 (p + 8#64) evNm ⋆ cell64 (p + 16#64) resOk ⋆
  cell64 (p + 24#64) prodMk ⋆ cell64 (p + 32#64) csW ⋆ cell64 (p + 40#64) cs ⋆
  cell64 (p + 48#64) pins ⋆ cell64 (p + 56#64) numPins ⋆
  cell (t := i32) (p + 64#64) enabled ⋆ cell (t := i32) (p + 68#64) pad

/-- Spatial layout of `LkSfHookCfg` (`32` B). -/
@[expose] def lkSfHookCfgMem (p rslNm evNm pins numPins : BitVec 64) : Mem 64 → Prop :=
  cell64 p rslNm ⋆ cell64 (p + 8#64) evNm ⋆ cell64 (p + 16#64) pins ⋆ cell64 (p + 24#64) numPins

/-- CPS contract for `lk_sf_check_file_mode_v(rt, decls, n_decls, mv, out_hits_ptr)`:
initializes `AccelHooks` strictly inside `rt->mh` using `ro.codeAddr "lk_sf_mode_v_cb"` and
`ro.codeAddr "lk_sf_corevm_exec_cb"`, runs `lk_sf_check_file_from_empty`, and writes exact
`hooks->hits` to offset `0` of `*out_hits_ptr`! -/
@[expose] def lkSfCheckFileModeVSpec (ro : RoState)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_stInit : Spec [i64, i64, i64, i64] [i32]) (S_stDest : Spec [i64] [])
    (S_hkInit : Spec [i64, i64, i64, i32] [])
    (S_file : Spec [i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, decls, nDecls, mv, outHits, ()) m Q _ =>
    if rt = 0#64 ∨ mv = 0#64 then Q (13#32, ()) m
    else ∃ (en : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (mv + 64#64) en ⋆ Re) m ∧
      if en = 0#32 then Q (13#32, ()) m
      else lkCps S_mal (rt, 448#64, ()) (fun (blk, ()) m1 =>
        if blk = 0#64 then Q (15#32, ()) m1
        else lkCps S_stInit (blk, rt, 0#64, 0#64, ()) (fun (ok, ()) m2 =>
          if ok = 0#32 then lkCps S_free (rt, blk, ()) (fun () m3 => Q (15#32, ()) m3) m2
          else
            ∃ (rslNm evNm resOk prodMk csW cs pins numPins : BitVec 64) (en2 pad2 : BitVec 32)
              (pCb pExec : BitVec 64)
              (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
              (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64) (Rm : Mem 64 → Prop),
              ro.codeAddr "lk_sf_mode_v_cb" = some pCb ∧
              ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
              (lkSfModeVSpecMem mv rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
               lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
               lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
               lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ Rm) m2 ∧
              ∀ m3,
                (lkSfModeVSpecMem mv rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
                 lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
                 lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
                 lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                   resOk prodMk csW cs pExec 0#64 0#64 0#64 0#64 0#64 ⋆ Rm) m3 →
                lkCps S_hkInit (blk + 400#64, pCb, blk + 296#64, 1#32, ()) (fun () m4 =>
                lkCps S_file (rt, 0#64, decls, nDecls, blk + 400#64, ()) (fun (rc, ()) m5 =>
                  let kDone (m6 : Mem 64) : Prop :=
                    lkCps S_stDest (blk, ()) (fun () m7 =>
                    lkCps S_free (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6
                  if outHits = 0#64 then kDone m5
                  else ∃ (hits oldOut : BitVec 64) (Rh : Mem 64 → Prop),
                    (cell64 (blk + 424#64) hits ⋆ cell64 outHits oldOut ⋆ Rh) m5 ∧
                    ∀ m6, (cell64 (blk + 424#64) hits ⋆ cell64 outHits hits ⋆ Rh) m6 → kDone m6)
                  m4) m3) m1) m

theorem lk_sf_check_file_mode_v_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_hkInit : Spec [i64, i64, i64, i32] []}
    {S_file : Spec [i64, i64, i64, i64, i64] [i32]}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hSi : SpecMono S_stInit)
    (hSd : SpecMono S_stDest) (hHk : SpecMono S_hkInit) (hFl : SpecMono S_file)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hStInit : Γ.Has "lk_tc_state_init" S_stInit) (hStDest : Γ.Has "lk_tc_state_destroy" S_stDest)
    (hHkInit : Γ.Has "lk_cpp0_accel_hooks_init" S_hkInit)
    (hFile : Γ.Has "lk_sf_check_file_from_empty" S_file) :
    ∀ xs m Q X, lkSfCheckFileModeVSpec ro S_mal S_free S_stInit S_stDest S_hkInit S_file
        xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_file_mode_v.body xs m Q X := by
  dsimp [lk_sf_check_file_mode_v]; rintro ⟨rt, decls, nDecls, mv, outHits, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_check_file_mode_v_body; dsimp only [lkSfCheckFileModeVSpec] at h
  by_cases h0 : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right h0] at h; have ⟨hrt0, hmv0⟩ := not_or.mp h0
    rcases h with ⟨en, Re, hme, hbr⟩
    by_cases hen : en = 0#32
    · rw [ite_eq_left hen] at hbr; subst hen; sym => fsteps
    · rw [ite_eq_right hen] at hbr; sym => fsteps; ftactic =>
        refine wpRoInd_call_m hMal hMa hbr fun ⟨blk, ⟨⟩⟩ m1 h1 => ?_
        dsimp only at h1 ⊢
        by_cases hbk : blk = 0#64
        · rw [ite_eq_left hbk] at h1; subst hbk; sym => fsteps
        · rw [ite_eq_right hbk] at h1; sym => fsteps; ftactic =>
            refine wpRoInd_call_m hStInit hSi h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
            dsimp only at h2 ⊢
            by_cases hok : ok = 0#32
            · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
                exact wpRoInd_call_m hFree hFr h2 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hok] at h2
              rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2,
                pCb, pExec, c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
                u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, Rm,
                hCb, hEx, hm2, hk3⟩
              unfold lkSfModeVSpecMem lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem at hm2
              sym => fsteps; ftactic =>
                rename_i m3 hm3
                have h3 := hk3 m3 (by
                  unfold lkSfModeVSpecMem lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
                  framecalc using hm3)
                refine wpRoInd_call_m hHkInit hHk h3 fun () m4 h4 => ?_
                sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hFile hFl h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => ?_
                  dsimp only at h5 ⊢
                  by_cases hoh : outHits = 0#64
                  · rw [ite_eq_left hoh] at h5; subst hoh; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hStDest hSd h5 fun () m7 h7 => ?_
                      sym => fsteps; ftactic =>
                        exact wpRoInd_call_m hFree hFr h7 fun () _ hq => by sym => fsteps
                  · rw [ite_eq_right hoh] at h5; rcases h5 with ⟨hits, oldO, Rh, hm5, hk6⟩
                    sym => fsteps; ftactic =>
                      rename_i m6 hm6
                      have h6 := hk6 m6 (by framecalc using hm6)
                      refine wpRoInd_call_m hStDest hSd h6 fun () m7 h7 => ?_
                      sym => fsteps; ftactic =>
                        exact wpRoInd_call_m hFree hFr h7 fun () _ hq => by sym => fsteps

/-- CPS contract for `lk_sf_run_arena_decoded(rt, file_ptr, file_len, trusted_mv_ptr, out_hits)`:
decodes untrusted `LKSF` declarations strictly via `lk_sf_decode_file`, decodes optional separate
caller-owned trusted `LKMV` config/pins strictly from `trusted_mv_ptr` via
`lk_sf_decode_mode_v_blob`, runs plain or Mode-V checking, and cleans up all objects on every
exit! -/
@[expose] def lkSfRunArenaDecodedSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_decFile : Spec [i64, i64, i64, i64, i64] [i32])
    (S_decMv : Spec [i64, i64, i64] [i32])
    (S_modeV : Spec [i64, i64, i64, i64, i64] [i32])
    (S_plain : Spec [i64, i64, i64, i64, i64] [i32])
    (S_freeMv : Spec [i64, i64] []) (S_freeArr : Spec [i64, i64, i64] []) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, filePtr, fileLen, trustedMvPtr, outHits, ()) m Q _ =>
    lkCps S_mal (rt, 88#64, ()) (fun (ab, ()) m1 =>
      if ab = 0#64 then Q (15#64, ()) m1
      else ∃ (d0 d1 m0 m1v m2 m3 m4 m5 m6 m7 : BitVec 64) (m8 m9 : BitVec 32)
          (Rab : Mem 64 → Prop),
        (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
         lkSfModeVSpecMem (ab + 16#64) m0 m1v m2 m3 m4 m5 m6 m7 m8 m9 ⋆ Rab) m1 ∧
        ∀ m2,
          (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
           lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
           Rab) m2 →
          lkCps S_decFile (rt, filePtr, fileLen, ab, ab + 8#64, ()) (fun (drc, ()) m3 =>
            if drc ≠ 0#32 then
              lkCps S_free (rt, ab, ()) (fun () m4 => Q (drc.setWidth 64, ()) m4) m3
            else
              let kClean : Post [i32] := fun (rc, ()) m4 =>
                lkCps S_freeMv (rt, ab + 16#64, ()) (fun () m5 =>
                ∃ (decls5 nDecls5 : BitVec 64) (Rd5 : Mem 64 → Prop),
                  (cell64 ab decls5 ⋆ cell64 (ab + 8#64) nDecls5 ⋆ Rd5) m5 ∧
                  lkCps S_freeArr (rt, decls5, nDecls5, ()) (fun () m6 =>
                  lkCps S_free (rt, ab, ()) (fun () m7 => Q (rc.setWidth 64, ()) m7) m6) m5) m4
              if trustedMvPtr ≠ 0#64 then
                lkCps S_decMv (rt, trustedMvPtr, ab + 16#64, ()) (fun (mrc, ()) m3b =>
                  ∃ (decls nDecls : BitVec 64) (Rd : Mem 64 → Prop),
                    (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3b ∧
                    if mrc ≠ 0#32 then
                      lkCps S_freeArr (rt, decls, nDecls, ()) (fun () m4 =>
                      lkCps S_free (rt, ab, ()) (fun () m5 => Q (mrc.setWidth 64, ()) m5) m4) m3b
                    else
                      lkCps S_modeV (rt, decls, nDecls, ab + 16#64, outHits, ()) kClean m3b) m3
              else ∃ (decls nDecls : BitVec 64) (Rd : Mem 64 → Prop),
                (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3 ∧
                lkCps S_plain (rt, 0#64, decls, nDecls, 0#64, ()) kClean m3) m2) m

theorem lk_sf_run_arena_decoded_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hDf : SpecMono S_decFile)
    (hDm : SpecMono S_decMv) (hMv : SpecMono S_modeV) (hPl : SpecMono S_plain)
    (hFm : SpecMono S_freeMv) (hFa : SpecMono S_freeArr)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hDecFile : Γ.Has "lk_sf_decode_file" S_decFile)
    (hDecMv : Γ.Has "lk_sf_decode_mode_v_blob" S_decMv)
    (hModeV : Γ.Has "lk_sf_check_file_mode_v" S_modeV)
    (hPlain : Γ.Has "lk_sf_check_file_from_empty" S_plain)
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" S_freeMv)
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" S_freeArr) :
    ∀ xs m Q X, lkSfRunArenaDecodedSpec S_mal S_free S_decFile S_decMv S_modeV S_plain
        S_freeMv S_freeArr xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_run_arena_decoded.body xs m Q X := by
  dsimp [lk_sf_run_arena_decoded]; rintro ⟨rt, filePtr, fileLen, trustedMv, outHits, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_run_arena_decoded_body; dsimp only [lkSfRunArenaDecodedSpec] at h
  refine wpRoInd_call_m hMal hMa h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at h1
    rcases h1 with ⟨d0, d1, m0, m1v, m2, m3, m4, m5, m6, m7, m8, m9, Rab, hm1, hk2⟩
    unfold lkSfModeVSpecMem at hm1
    sym => fsteps; ftactic =>
      rename_i m2' hm2'
      have h2 := hk2 m2' (by unfold lkSfModeVSpecMem; framecalc using hm2')
      refine wpRoInd_call_m hDecFile hDf h2 fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hdrc : drc ≠ 0#32
      · rw [ite_eq_left hdrc] at h3; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hFree hFr h3 fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hdrc] at h3
        have hd0 : drc = 0#32 := Classical.not_not.mp hdrc; subst hd0
        by_cases hmv : trustedMv ≠ 0#64
        · rw [ite_eq_left hmv] at h3; sym => fsteps; ftactic =>
            refine wpRoInd_call_m hDecMv hDm h3 fun ⟨mrc, ⟨⟩⟩ m3b ⟨decls, nDecls, Rd, hm3b, h3b⟩ =>
              ?_
            dsimp only at h3b ⊢
            by_cases hmrc : mrc ≠ 0#32
            · rw [ite_eq_left hmrc] at h3b; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hFreeArr hFa h3b fun () m4 h4 => ?_
                sym => fsteps; ftactic =>
                  exact wpRoInd_call_m hFree hFr h4 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hmrc] at h3b
              have hm0 : mrc = 0#32 := Classical.not_not.mp hmrc; subst hm0
              sym => fsteps; ftactic =>
                refine wpRoInd_call_m hModeV hMv h3b fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
                sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hFreeMv hFm h4 fun () m5 ⟨d5, n5, Rd5, hm5, h5⟩ => ?_
                  sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hFreeArr hFa h5 fun () m6 h6 => ?_
                    sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hFree hFr h6 fun () _ hq => by sym => fsteps
        · rw [ite_eq_right hmv] at h3
          have hmv0 : trustedMv = 0#64 := Classical.not_not.mp hmv; subst hmv0
          rcases h3 with ⟨decls, nDecls, Rd, hm3, h3b⟩
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hPlain hPl h3b fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
            sym => fsteps; ftactic =>
              refine wpRoInd_call_m hFreeMv hFm h4 fun () m5 ⟨d5, n5, Rd5, hm5, h5⟩ => ?_
              sym => fsteps; ftactic =>
                refine wpRoInd_call_m hFreeArr hFa h5 fun () m6 h6 => ?_
                sym => fsteps; ftactic =>
                  exact wpRoInd_call_m hFree hFr h6 fun () _ hq => by sym => fsteps

/-! ## 6. Honest Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`<= std3`, `#assert_std3`) -/

@[expose] def nv2RtPtr : BitVec 64 := 0x20000#64
@[expose] def nv2WctxPtr : BitVec 64 := 0x20100#64
@[expose] def nv2EnvPtr : BitVec 64 := 0x200D8#64      -- `nv2EnvPtr + 48 = 0x20108`
@[expose] def nv2CbCtxPtr : BitVec 64 := 0x20110#64     -- 104 B: `0x20110 .. 0x20178`
@[expose] def nv2HookCfgPtr : BitVec 64 := 0x20178#64   -- 32 B:  `0x20178 .. 0x20198`
@[expose] def nv2TrigPtr : BitVec 64 := 0x20198#64      -- 48 B:  `0x20198 .. 0x201C8`
@[expose] def nv2TcRawPtr : BitVec 64 := 0x20180#64     -- `nv2TcRawPtr + 72 = 0x201C8`
@[expose] def nv2TcStPtr : BitVec 64 := 0x20400#64
@[expose] def nv2JitFnAddr : BitVec 64 := 0x40000#64
@[expose] def nv2OutExprPtr : BitVec 64 := 0x55000#64
@[expose] def nv2ExpTyPtr : BitVec 64 := 0x55100#64
@[expose] def nv2InfTyPtr : BitVec 64 := 0x55200#64
@[expose] def nv2ProofExprPtr : BitVec 64 := 0x55300#64
@[expose] def nv2ProdMkHead : BitVec 64 := 0x55400#64
@[expose] def nv2ProgNat : BitVec 64 := 0x55500#64
@[expose] def nv2InbufNat : BitVec 64 := 0x55600#64
@[expose] def nv2RcNat : BitVec 64 := 9#64              -- tagged scalar `Nat.ofNat 4`
@[expose] def nv2BufNat : BitVec 64 := 0x55700#64

private theorem bytes64_length (ws : List (BitVec 64)) :
    (bytes64 ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have h1 : bytes64 (w :: rest) = Int.toBytes 8 w.toInt ++ bytes64 rest := rfl
    rw [h1, List.length_append, Int.toBytes_length, ih, List.length_cons]; omega

private theorem bytes64_len_le {ws : List (BitVec 64)} (h : ws.length ≤ 100) :
    (bytes64 ws).length ≤ 2 ^ 64 := by
  rw [bytes64_length]; omega

private theorem bytes64_at_cons (w : BitVec 64) (ws : List (BitVec 64)) (base : BitVec 64)
    (hfit : (bytes64 (w :: ws)).length ≤ 2 ^ 64) :
    (cell64 base w ⋆ Eq ((bytes64 ws).At (base + 8#64))) ((bytes64 (w :: ws)).At base) := by
  have hb : bytes64 (w :: ws) = Int.toBytes 8 w.toInt ++ bytes64 ws := rfl
  rw [hb]
  have hsp := Mem.At_append_sep (Int.toBytes 8 w.toInt) (bytes64 ws) base (by simpa [hb] using hfit)
  rw [Int.toBytes_length] at hsp
  exact hsp ▸ rfl

private theorem cell64_split2 (a : BitVec 64) (w0 w1 : BitVec 64) :
    (cell64 a w0 ⋆ cell64 (a + 8#64) w1) ((bytes64 [w0, w1]).At a) := by
  have h1 := bytes64_at_cons w0 [w1] a (bytes64_len_le (by simp))
  have h2 : bytes64 [w1] = Int.toBytes 8 w1.toInt := by simp [bytes64]
  rw [h2] at h1; exact h1

/-- Contiguous 204-byte finite `Mem 64` at `0x20100` holding `LkWhnfCtx.env`,
`LkEnv.upstream_env`, `LkSfModeVCtx` (`104` B), `LkSfHookCfg` (`32` B), `LkSfWpTrigger` (`48` B),
and `LkTypeChecker.diag.err` (`4` B). -/
@[expose] def nv2ModeVMem (upEnv resOk : BitVec 64) (trigKind : BitVec 32) : Mem 64 :=
  let prefixBytes := bytes64
    [ nv2EnvPtr, upEnv
    , nv2TcStPtr, nv2HookCfgPtr, nv2TrigPtr, resOk, nv2ProdMkHead, 0x55410#64, 0x55420#64
    , nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64
    , 0x55800#64, 0x55810#64, 0x55820#64, 1#64 ]
  let trigBytes := Int.toBytes 4 trigKind.toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++
    bytes64 [nv2ProgNat, nv2InbufNat, 8#64, 64#64, nv2ProofExprPtr]
  let tcBytes := Int.toBytes 4 (0#32 : BitVec 32).toInt
  (prefixBytes ++ trigBytes ++ tcBytes).At nv2WctxPtr

private theorem nv2ModeVMem_split (upEnv resOk : BitVec 64) (trigKind : BitVec 32) :
    (cell64 nv2WctxPtr nv2EnvPtr ⋆ cell64 (nv2EnvPtr + 48#64) upEnv ⋆
     lkSfModeVCtxMem nv2CbCtxPtr nv2TcStPtr nv2HookCfgPtr nv2TrigPtr resOk nv2ProdMkHead
       0x55410#64 0x55420#64 nv2JitFnAddr 0#64 0#64 0#64 0#64 0#64 ⋆
     lkSfHookCfgMem nv2HookCfgPtr 0x55800#64 0x55810#64 0x55820#64 1#64 ⋆
     cell (t := i32) nv2TrigPtr trigKind ⋆
     cell (t := i32) (nv2TrigPtr + 4#64) 0#32 ⋆
     cell64 (nv2TrigPtr + 8#64) nv2ProgNat ⋆ cell64 (nv2TrigPtr + 16#64) nv2InbufNat ⋆
     cell64 (nv2TrigPtr + 24#64) 8#64 ⋆ cell64 (nv2TrigPtr + 32#64) 64#64 ⋆
     cell64 (nv2TrigPtr + 40#64) nv2ProofExprPtr ⋆
     cell (t := i32) (nv2TcRawPtr + 72#64) 0#32) (nv2ModeVMem upEnv resOk trigKind) := by
  let pfx := bytes64
    [ nv2EnvPtr, upEnv
    , nv2TcStPtr, nv2HookCfgPtr, nv2TrigPtr, resOk, nv2ProdMkHead, 0x55410#64, 0x55420#64
    , nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64
    , 0x55800#64, 0x55810#64, 0x55820#64, 1#64 ]
  let bKind := Int.toBytes 4 trigKind.toInt
  let bPad := Int.toBytes 4 (0#32 : BitVec 32).toInt
  let bBody := bytes64 [nv2ProgNat, nv2InbufNat, 8#64, 64#64, nv2ProofExprPtr]
  let bTc := Int.toBytes 4 (0#32 : BitVec 32).toInt
  have hLpfx : pfx.length = 152 := by simp [pfx, bytes64_length]
  have hLk : bKind.length = 4 := Int.toBytes_length 4 _
  have hLp : bPad.length = 4 := Int.toBytes_length 4 _
  have hLb : bBody.length = 40 := by simp [bBody, bytes64_length]
  have hLt : bTc.length = 4 := Int.toBytes_length 4 _
  have hTop : nv2ModeVMem upEnv resOk trigKind = ((pfx ++ ((bKind ++ bPad) ++ bBody)) ++ bTc).At
      nv2WctxPtr := rfl
  have s1 := Mem.At_append_sep (pfx ++ ((bKind ++ bPad) ++ bBody)) bTc nv2WctxPtr
    (by simp only [List.length_append, hLpfx, hLk, hLp, hLb, hLt]; decide)
  have s2 := Mem.At_append_sep pfx ((bKind ++ bPad) ++ bBody) nv2WctxPtr
    (by simp only [List.length_append, hLpfx, hLk, hLp, hLb]; decide)
  have s3 := Mem.At_append_sep (bKind ++ bPad) bBody (nv2WctxPtr + BitVec.ofNat 64 pfx.length)
    (by simp only [List.length_append, hLk, hLp, hLb]; decide)
  have s4 := Mem.At_append_sep bKind bPad (nv2WctxPtr + BitVec.ofNat 64 pfx.length)
    (by simp only [hLk, hLp]; decide)
  have hpfx : (cell64 nv2WctxPtr nv2EnvPtr ⋆ cell64 (nv2EnvPtr + 48#64) upEnv ⋆
      lkSfModeVCtxMem nv2CbCtxPtr nv2TcStPtr nv2HookCfgPtr nv2TrigPtr resOk nv2ProdMkHead
        0x55410#64 0x55420#64 nv2JitFnAddr 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfHookCfgMem nv2HookCfgPtr 0x55800#64 0x55810#64 0x55820#64 1#64)
      (pfx.At nv2WctxPtr) := by
    unfold pfx lkSfModeVCtxMem lkSfHookCfgMem
    have c0 := bytes64_at_cons nv2EnvPtr [upEnv, nv2TcStPtr, nv2HookCfgPtr, nv2TrigPtr, resOk,
      nv2ProdMkHead, 0x55410#64, 0x55420#64, nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] nv2WctxPtr (bytes64_len_le (by simp))
    have c1 := bytes64_at_cons upEnv [nv2TcStPtr, nv2HookCfgPtr, nv2TrigPtr, resOk,
      nv2ProdMkHead, 0x55410#64, 0x55420#64, nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] (nv2WctxPtr + 8#64) (bytes64_len_le (by simp))
    have c2 := bytes64_at_cons nv2TcStPtr [nv2HookCfgPtr, nv2TrigPtr, resOk, nv2ProdMkHead,
      0x55410#64, 0x55420#64, nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] nv2CbCtxPtr (bytes64_len_le (by simp))
    have c3 := bytes64_at_cons nv2HookCfgPtr [nv2TrigPtr, resOk, nv2ProdMkHead,
      0x55410#64, 0x55420#64, nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] (nv2CbCtxPtr + 8#64) (bytes64_len_le (by simp))
    have c4 := bytes64_at_cons nv2TrigPtr [resOk, nv2ProdMkHead, 0x55410#64, 0x55420#64,
      nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 16#64) (bytes64_len_le (by simp))
    have c5 := bytes64_at_cons resOk [nv2ProdMkHead, 0x55410#64, 0x55420#64, nv2JitFnAddr,
      0#64, 0#64, 0#64, 0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 24#64) (bytes64_len_le (by simp))
    have c6 := bytes64_at_cons nv2ProdMkHead [0x55410#64, 0x55420#64, nv2JitFnAddr, 0#64, 0#64,
      0#64, 0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 32#64) (bytes64_len_le (by simp))
    have c7 := bytes64_at_cons 0x55410#64 [0x55420#64, nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] (nv2CbCtxPtr + 40#64) (bytes64_len_le (by simp))
    have c8 := bytes64_at_cons 0x55420#64 [nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] (nv2CbCtxPtr + 48#64) (bytes64_len_le (by simp))
    have c9 := bytes64_at_cons nv2JitFnAddr [0#64, 0#64, 0#64, 0#64, 0#64,
      0x55800#64, 0x55810#64, 0x55820#64, 1#64] (nv2CbCtxPtr + 56#64) (bytes64_len_le (by simp))
    have c10 := bytes64_at_cons 0#64 [0#64, 0#64, 0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64,
      1#64] (nv2CbCtxPtr + 64#64) (bytes64_len_le (by simp))
    have c11 := bytes64_at_cons 0#64 [0#64, 0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 72#64) (bytes64_len_le (by simp))
    have c12 := bytes64_at_cons 0#64 [0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 80#64) (bytes64_len_le (by simp))
    have c13 := bytes64_at_cons 0#64 [0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 88#64) (bytes64_len_le (by simp))
    have c14 := bytes64_at_cons 0#64 [0x55800#64, 0x55810#64, 0x55820#64, 1#64]
      (nv2CbCtxPtr + 96#64) (bytes64_len_le (by simp))
    have c15 := bytes64_at_cons 0x55800#64 [0x55810#64, 0x55820#64, 1#64]
      nv2HookCfgPtr (bytes64_len_le (by simp))
    have c16 := bytes64_at_cons 0x55810#64 [0x55820#64, 1#64]
      (nv2HookCfgPtr + 8#64) (bytes64_len_le (by simp))
    have c17 := cell64_split2 (nv2HookCfgPtr + 16#64) 0x55820#64 1#64
    have p16 := sep_mono_r (fun _ h => by subst h; exact c17) c16
    have p15 := sep_mono_r (fun _ h => by subst h; exact p16) c15
    have p14 := sep_mono_r (fun _ h => by
      subst h; simpa [show nv2CbCtxPtr + 96#64 + 8#64 = nv2HookCfgPtr by decide] using p15) c14
    have p13 := sep_mono_r (fun _ h => by subst h; exact p14) c13
    have p12 := sep_mono_r (fun _ h => by subst h; exact p13) c12
    have p11 := sep_mono_r (fun _ h => by subst h; exact p12) c11
    have p10 := sep_mono_r (fun _ h => by subst h; exact p11) c10
    have p9 := sep_mono_r (fun _ h => by subst h; exact p10) c9
    have p8 := sep_mono_r (fun _ h => by subst h; exact p9) c8
    have p7 := sep_mono_r (fun _ h => by subst h; exact p8) c7
    have p6 := sep_mono_r (fun _ h => by subst h; exact p7) c6
    have p5 := sep_mono_r (fun _ h => by subst h; exact p6) c5
    have p4 := sep_mono_r (fun _ h => by subst h; exact p5) c4
    have p3 := sep_mono_r (fun _ h => by subst h; exact p4) c3
    have p2 := sep_mono_r (fun _ h => by subst h; exact p3) c2
    have p1 := sep_mono_r (fun _ h => by
      subst h; simpa [show nv2WctxPtr + 8#64 + 8#64 = nv2CbCtxPtr by decide] using p2) c1
    have p0 := sep_mono_r (fun _ h => by subst h; exact p1) c0
    have heE : nv2WctxPtr + 8#64 = nv2EnvPtr + 48#64 := by decide
    rw [heE] at p0
    framecalc using p0
  have hbody : (cell64 (nv2TrigPtr + 8#64) nv2ProgNat ⋆ cell64 (nv2TrigPtr + 16#64) nv2InbufNat ⋆
      cell64 (nv2TrigPtr + 24#64) 8#64 ⋆ cell64 (nv2TrigPtr + 32#64) 64#64 ⋆
      cell64 (nv2TrigPtr + 40#64) nv2ProofExprPtr) (bBody.At (nv2TrigPtr + 8#64)) := by
    unfold bBody
    have b0 := bytes64_at_cons nv2ProgNat [nv2InbufNat, 8#64, 64#64, nv2ProofExprPtr]
      (nv2TrigPtr + 8#64) (bytes64_len_le (by simp))
    have b1 := bytes64_at_cons nv2InbufNat [8#64, 64#64, nv2ProofExprPtr]
      (nv2TrigPtr + 16#64) (bytes64_len_le (by simp))
    have b2 := bytes64_at_cons 8#64 [64#64, nv2ProofExprPtr]
      (nv2TrigPtr + 24#64) (bytes64_len_le (by simp))
    have b3 := cell64_split2 (nv2TrigPtr + 32#64) 64#64 nv2ProofExprPtr
    have q2 := sep_mono_r (fun _ h => by subst h; exact b3) b2
    have q1 := sep_mono_r (fun _ h => by subst h; exact q2) b1
    have q0 := sep_mono_r (fun _ h => by subst h; exact q1) b0
    framecalc using q0
  have eTrig : nv2WctxPtr + BitVec.ofNat 64 pfx.length = nv2TrigPtr := by rw [hLpfx]; decide
  have eBody : nv2WctxPtr + BitVec.ofNat 64 pfx.length +
      BitVec.ofNat 64 (bKind ++ bPad).length = nv2TrigPtr + 8#64 := by
    simp only [List.length_append, hLpfx, hLk, hLp]; decide
  have eTc : nv2WctxPtr + BitVec.ofNat 64 (pfx ++ ((bKind ++ bPad) ++ bBody)).length =
      nv2TcRawPtr + 72#64 := by
    simp only [List.length_append, hLpfx, hLk, hLp, hLb]; decide
  have hA : (Eq (bKind.At nv2TrigPtr) ⋆ Eq (bPad.At (nv2TrigPtr + 4#64)))
      ((bKind ++ bPad).At nv2TrigPtr) := by
    rw [eTrig, hLk] at s4; exact s4 ▸ rfl
  have hB : ((Eq (bKind.At nv2TrigPtr) ⋆ Eq (bPad.At (nv2TrigPtr + 4#64))) ⋆
      Eq (bBody.At (nv2TrigPtr + 8#64))) (((bKind ++ bPad) ++ bBody).At nv2TrigPtr) := by
    have h0 : (Eq ((bKind ++ bPad).At nv2TrigPtr) ⋆ Eq (bBody.At (nv2TrigPtr + 8#64)))
        (((bKind ++ bPad) ++ bBody).At nv2TrigPtr) := by
      rw [eBody, eTrig] at s3; exact s3 ▸ rfl
    exact sep_mono (fun _ h => by subst h; exact hA) h0
  have hC : (Eq (pfx.At nv2WctxPtr) ⋆
      ((Eq (bKind.At nv2TrigPtr) ⋆ Eq (bPad.At (nv2TrigPtr + 4#64))) ⋆
       Eq (bBody.At (nv2TrigPtr + 8#64))))
      ((pfx ++ ((bKind ++ bPad) ++ bBody)).At nv2WctxPtr) := by
    have h0 : (Eq (pfx.At nv2WctxPtr) ⋆ Eq (((bKind ++ bPad) ++ bBody).At nv2TrigPtr))
        ((pfx ++ ((bKind ++ bPad) ++ bBody)).At nv2WctxPtr) := by
      rw [eTrig] at s2; exact s2 ▸ rfl
    exact sep_mono_r (fun _ h => by subst h; exact hB) h0
  have hD : ((Eq (pfx.At nv2WctxPtr) ⋆
      ((Eq (bKind.At nv2TrigPtr) ⋆ Eq (bPad.At (nv2TrigPtr + 4#64))) ⋆
       Eq (bBody.At (nv2TrigPtr + 8#64)))) ⋆
      Eq (bTc.At (nv2TcRawPtr + 72#64))) (nv2ModeVMem upEnv resOk trigKind) := by
    rw [hTop]
    have h0 : (Eq ((pfx ++ ((bKind ++ bPad) ++ bBody)).At nv2WctxPtr) ⋆
        Eq (bTc.At (nv2TcRawPtr + 72#64)))
        (((pfx ++ ((bKind ++ bPad) ++ bBody)) ++ bTc).At nv2WctxPtr) := by
      rw [eTc] at s1; exact s1 ▸ rfl
    exact sep_mono (fun _ h => by subst h; exact hC) h0
  have hE := sep_mono
    (fun _ h1 => sep_mono (fun _ h => by subst h; exact hpfx)
      (sep_mono_r (fun _ h2 => sep_mono_r (fun _ h => by subst h; exact hbody) h2) h1)) hD
  change (((_ ⋆ ((cell (t := i32) nv2TrigPtr trigKind ⋆ cell (t := i32) (nv2TrigPtr + 4#64) 0#32) ⋆
      _)) ⋆ cell (t := i32) (nv2TcRawPtr + 72#64) 0#32)) (nv2ModeVMem upEnv resOk trigKind) at hE
  framecalc using hE

private def nv2UnitRecogSpec : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
private def nv2UnitStd3Spec : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
private def nv2UnitPinSpec : Spec [i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
private def nv2UnitMkExpSpec : Spec [i64, i64, i64] [i64] := fun _ m Q _ => Q (nv2ExpTyPtr, ()) m
private def nv2UnitFpSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun _ m Q _ => Q (0#32, ()) m
private def nv2UnitSyncSpec : Spec [i64, i64] [] := fun _ m Q _ => Q () m
private def nv2UnitMalSpec : Spec [i64, i64] [i64] := fun _ m Q _ => Q (nv2TcRawPtr, ()) m
private def nv2UnitFreeSpec : Spec [i64, i64] [] := fun _ m Q _ => Q () m
private def nv2UnitTcInitSpec : Spec [i64, i64, i32, i64, i64, i64] [] := fun _ m Q _ => Q () m
private def nv2UnitTcDestSpec : Spec [i64] [] := fun _ m Q _ => Q () m
private def nv2UnitChkSpec : Spec [i64, i64, i64] [i64] := fun _ m Q _ => Q (nv2InfTyPtr, ()) m
private def nv2UnitDeqSpec : Spec [i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
private def nv2UnitDecSpec : Spec [i64, i64] [i32] := fun _ m Q _ => Q (0#32, ()) m
private def nv2UnitMkResSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun _ m Q _ => Q (nv2OutExprPtr, ()) m
private def nv2UnitMkProdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun _ m Q _ => Q (nv2OutExprPtr, ()) m

private def nv2ModeVUnitPsi : CodeSpecEnv := fun fnAddr as bs xs m Q _ =>
  match as, bs with
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
    fnAddr = nv2JitFnAddr ∧
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) ∧
    ∃ (a1 a2 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 xs.2.2.2.2.1 a1 ⋆ cell64 xs.2.2.2.2.2.1 a2 ⋆ R) m ∧
      ∀ m', (cell64 xs.2.2.2.2.1 nv2RcNat ⋆ cell64 xs.2.2.2.2.2.1 nv2BufNat ⋆ R) m' →
        Q (1#32, ()) m'
  | _, _ => False

private def nv2ChkPrfSpec : Spec [i64, i64, i64] [i32] :=
  lkSfModeVCheckProofSpec nv2UnitMkExpSpec nv2UnitFpSpec nv2UnitSyncSpec nv2UnitMalSpec
    nv2UnitFreeSpec nv2UnitTcInitSpec nv2UnitTcDestSpec nv2UnitChkSpec nv2UnitDeqSpec
    nv2UnitDecSpec

private def nv2RunJitSpec : Spec [i64, i64, i64, i32] [i64] :=
  lkSfModeVRunJitSpec nv2ModeVUnitPsi nv2UnitDecSpec nv2UnitMkResSpec nv2UnitMkProdSpec

private def nv2ExecSpec : Spec [i64, i64, i64, i32] [i64] :=
  lkSfModeVExecSpec nv2ChkPrfSpec nv2RunJitSpec

private def nv2GatesSpec : Spec [i64, i64, i64, i32] [i64] :=
  lkSfModeVCbGatesSpec nv2UnitStd3Spec nv2UnitPinSpec nv2ExecSpec

private def nv2ModeVUnitEnv : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lk_ro_recognize_wp_trigger", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      nv2UnitRecogSpec xs m Q X
  | "lk_sf_check_expr_std3", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      nv2UnitStd3Spec xs m Q X
  | "lk_sf_verify_env_pinned", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      nv2UnitPinSpec xs m Q X
  | "lk_sf_mk_expected_cs_type", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      nv2UnitMkExpSpec xs m Q X
  | "lk_env_const_proof_fastpath", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      nv2UnitFpSpec xs m Q X
  | "lk_sf_sync_ctx_env", [.bits 64, .bits 64], [] => nv2UnitSyncSpec xs m Q X
  | "c0_mheap_malloc", [.bits 64, .bits 64], [.bits 64] => nv2UnitMalSpec xs m Q X
  | "c0_mheap_free", [.bits 64, .bits 64], [] => nv2UnitFreeSpec xs m Q X
  | "lk_tc_init", [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] =>
      nv2UnitTcInitSpec xs m Q X
  | "lk_tc_destroy", [.bits 64], [] => nv2UnitTcDestSpec xs m Q X
  | "lk_list_nil", [], [.bits 64] => Q (1#64, ()) m
  | "lk_tc_check", [.bits 64, .bits 64, .bits 64], [.bits 64] => nv2UnitChkSpec xs m Q X
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] => nv2UnitDeqSpec xs m Q X
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => nv2UnitDecSpec xs m Q X
  | "lk_cpp0_mk_res_ok_pair_expr",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      nv2UnitMkResSpec xs m Q X
  | "lk_cpp0_mk_prod_nat_nat_expr", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      nv2UnitMkProdSpec xs m Q X
  | "lk_sf_mode_v_check_proof", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      nv2ChkPrfSpec xs m Q X
  | "lk_sf_mode_v_run_jit", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      nv2RunJitSpec xs m Q X
  | "lk_sf_mode_v_exec", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      nv2ExecSpec xs m Q X
  | "lk_sf_mode_v_cb_gates", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      nv2GatesSpec xs m Q X
  | _, _, _ => False

private theorem nv2ChkPrfSpec_mono : SpecMono nv2ChkPrfSpec := by
  rintro ⟨rt, wctx, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  unfold nv2ChkPrfSpec lkSfModeVCheckProofSpec at h ⊢
  rcases h with ⟨env, trBuf, R0, hm0, h4⟩
  refine ⟨env, trBuf, R0, hm0, ?_⟩
  dsimp only [lkCps, nv2UnitMkExpSpec] at h4 ⊢
  rw [ite_eq_right (by unfold nv2ExpTyPtr; decide)] at h4 ⊢
  rcases h4 with ⟨pE4, Rp4, hmp4, h4b⟩; refine ⟨pE4, Rp4, hmp4, ?_⟩
  dsimp only [lkCps, nv2UnitFpSpec] at h4b ⊢
  rw [ite_eq_right (by decide)] at h4b ⊢
  rcases h4b with ⟨tcSt4, Rs4, hms4, h6⟩; refine ⟨tcSt4, Rs4, hms4, ?_⟩
  dsimp only [lkCps, nv2UnitSyncSpec, nv2UnitMalSpec] at h6 ⊢
  rw [ite_eq_right (by unfold nv2TcRawPtr; decide)] at h6 ⊢
  rcases h6 with ⟨mrd6, fl6, Rm6, hmm6, pE7, Rp7, hmp7, cErr, Rc8, hmc8, hcBr⟩
  refine ⟨mrd6, fl6, Rm6, hmm6, pE7, Rp7, hmp7, cErr, Rc8, hmc8, ?_⟩
  dsimp only [lkCps, nv2UnitTcInitSpec, nv2UnitChkSpec] at hcBr ⊢
  by_cases hcf : nv2InfTyPtr = 0#64 ∨ cErr ≠ 0#32
  · rw [ite_eq_left hcf] at hcBr ⊢
    by_cases hinf0 : nv2InfTyPtr ≠ 0#64
    · rw [ite_eq_left hinf0] at hcBr ⊢
      dsimp only [lkCps, nv2UnitDecSpec, nv2UnitTcDestSpec, nv2UnitFreeSpec, sfPropOomToWctx]
        at hcBr ⊢
      by_cases h15 : cErr = 15#32
      · rw [ite_eq_left h15] at hcBr ⊢; rcases hcBr with ⟨old, R, hm, hk⟩
        exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩
      · rw [ite_eq_right h15] at hcBr ⊢; exact himp _ _ hcBr
    · exact absurd (by unfold nv2InfTyPtr; decide) hinf0
  · rw [ite_eq_right hcf] at hcBr ⊢
    rcases hcBr with ⟨dErr, Rd9, hmd9, h12⟩; refine ⟨dErr, Rd9, hmd9, ?_⟩
    dsimp only [lkCps, nv2UnitDeqSpec, nv2UnitDecSpec, nv2UnitTcDestSpec, nv2UnitFreeSpec] at h12 ⊢
    by_cases hdf : (1#32 : BitVec 32) ≠ 1#32 ∨ dErr ≠ 0#32
    · rw [ite_eq_left hdf] at h12 ⊢; dsimp only [sfPropOomToWctx] at h12 ⊢
      by_cases h15 : dErr = 15#32
      · rw [ite_eq_left h15] at h12 ⊢; rcases h12 with ⟨old, R, hm, hk⟩
        exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩
      · rw [ite_eq_right h15] at h12 ⊢; exact himp _ _ h12
    · rw [ite_eq_right hdf] at h12 ⊢; exact himp _ _ h12

private theorem nv2RunJitSpec_mono : SpecMono nv2RunJitSpec := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  unfold nv2RunJitSpec lkSfModeVRunJitSpec at h ⊢
  rcases h with ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, hPsi⟩
  refine ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, fun m1 hm1 => ?_⟩
  rcases hPsi m1 hm1 with ⟨hjf, hrun, b1, b2, Rk, hmk, hk2⟩
  refine ⟨hjf, hrun, b1, b2, Rk, hmk, fun m2 hm2 => ?_⟩
  rcases hk2 m2 hm2 with ⟨rcN, bufN, Rl, hml, hk3⟩
  refine ⟨rcN, bufN, Rl, hml, fun m3 hm3 => ?_⟩
  have h3 := hk3 m3 hm3
  by_cases hjb : (1#32 : BitVec 32) = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
  · rw [ite_eq_left hjb] at h3 ⊢
    by_cases hr : rcN ≠ 0#64
    · rw [ite_eq_left hr] at h3 ⊢
      dsimp only [lkCps, nv2UnitDecSpec] at h3 ⊢
      by_cases hb : bufN ≠ 0#64
      · rw [ite_eq_left hb] at h3 ⊢; exact himp _ _ h3
      · rw [ite_eq_right hb] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hr] at h3 ⊢
      dsimp only [lkCps, nv2UnitDecSpec] at h3 ⊢
      by_cases hb : bufN ≠ 0#64
      · rw [ite_eq_left hb] at h3 ⊢; exact himp _ _ h3
      · rw [ite_eq_right hb] at h3 ⊢; exact himp _ _ h3
  · rw [ite_eq_right hjb] at h3 ⊢
    by_cases hk2 : kind = 2#32
    · rw [ite_eq_left hk2] at h3 ⊢; rcases h3 with ⟨rH, pH, Rh, hmh, hMr⟩
      refine ⟨rH, pH, Rh, hmh, ?_⟩
      dsimp only [lkCps, nv2UnitMkResSpec] at hMr ⊢
      rw [ite_eq_right (by unfold nv2OutExprPtr; decide)] at hMr ⊢; exact himp _ _ hMr
    · rw [ite_eq_right hk2] at h3 ⊢; rcases h3 with ⟨pH, Rh, hmh, hMp⟩
      refine ⟨pH, Rh, hmh, ?_⟩
      dsimp only [lkCps, nv2UnitMkProdSpec] at hMp ⊢
      rw [ite_eq_right (by unfold nv2OutExprPtr; decide)] at hMp ⊢; exact himp _ _ hMp

private theorem nv2ModeVExecSpec_mono : SpecMono nv2ExecSpec := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  unfold nv2ExecSpec lkSfModeVExecSpec lkCps at h ⊢
  refine nv2ChkPrfSpec_mono _ _ _ _ _ _ h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hok] at h1 ⊢; exact nv2RunJitSpec_mono _ _ _ _ _ _ h1 himp

private theorem nv2ModeVCbGatesSpec_mono : SpecMono nv2GatesSpec := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  unfold nv2GatesSpec lkSfModeVCbGatesSpec at h ⊢
  rcases h with ⟨env, hCfg, trBuf, proofE, R0, hm0, hStd⟩
  refine ⟨env, hCfg, trBuf, proofE, R0, hm0, ?_⟩
  dsimp only [lkCps, nv2UnitStd3Spec] at hStd ⊢
  rw [ite_eq_right (by decide)] at hStd ⊢
  rcases hStd with ⟨pinsP, numP, R1, hm1, hPn⟩
  refine ⟨pinsP, numP, R1, hm1, ?_⟩
  dsimp only [lkCps, nv2UnitPinSpec] at hPn ⊢
  rw [ite_eq_right (by decide)] at hPn ⊢
  exact nv2ModeVExecSpec_mono _ _ _ _ _ _ hPn himp

private theorem nv2RunPre_ok :
    nv2RunJitSpec (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, 3#32, ())
      (nv2ModeVMem 0#64 0x55430#64 3#32)
      (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
  unfold nv2RunJitSpec lkSfModeVRunJitSpec
  have hm := nv2ModeVMem_split 0#64 0x55430#64 3#32
  refine ⟨nv2TrigPtr, nv2ProgNat, nv2InbufNat, 8#64, nv2JitFnAddr, 0#64, 0#64, _,
    (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  intro m1 hm1
  refine ⟨rfl, nv_progCopyXor_runSafe, 0#64, 0#64, _, (by framecalc using hm1), ?_⟩
  intro m2 hm2
  refine ⟨nv2RcNat, nv2BufNat, _, (by framecalc using hm2), ?_⟩
  intro m3 hm3
  rw [ite_eq_right (by unfold nv2RcNat nv2BufNat; decide)]
  simp only [show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte]
  refine ⟨nv2ProdMkHead, _, (by framecalc using hm3), ?_⟩
  dsimp only [lkCps, nv2UnitMkProdSpec]
  rw [ite_eq_right (by unfold nv2OutExprPtr; decide)]
  exact ⟨rfl, by unfold nv2OutExprPtr; decide⟩

private theorem nv2ChkPre_ok (Q1 : Post [i32])
    (hq : Q1 (1#32, ()) (nv2ModeVMem 0#64 0x55430#64 3#32)) :
    nv2ChkPrfSpec (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, ())
      (nv2ModeVMem 0#64 0x55430#64 3#32) Q1 (fun _ _ _ _ => False) := by
  unfold nv2ChkPrfSpec lkSfModeVCheckProofSpec
  have hm := nv2ModeVMem_split 0#64 0x55430#64 3#32
  refine ⟨nv2EnvPtr, nv2TrigPtr, _, (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitMkExpSpec]
  rw [ite_eq_right (by unfold nv2ExpTyPtr; decide)]
  refine ⟨nv2ProofExprPtr, _, (by framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitFpSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨nv2TcStPtr, _, (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitSyncSpec, nv2UnitMalSpec]
  rw [ite_eq_right (by unfold nv2TcRawPtr; decide)]
  refine ⟨0#64, 0#64, _, (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitTcInitSpec]
  refine ⟨nv2ProofExprPtr, _, (by framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitChkSpec]
  refine ⟨0#32, _, (by framecalc using hm), ?_⟩
  rw [ite_eq_right (by unfold nv2InfTyPtr; decide)]
  dsimp only [lkCps, nv2UnitDeqSpec]
  refine ⟨0#32, _, (by framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitDecSpec, nv2UnitTcDestSpec, nv2UnitFreeSpec]
  rw [ite_eq_right (by decide)]
  exact hq

private theorem nv2ExecPre_ok :
    nv2ExecSpec (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, 3#32, ())
      (nv2ModeVMem 0#64 0x55430#64 3#32)
      (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
  unfold nv2ExecSpec lkSfModeVExecSpec lkCps
  exact nv2ChkPre_ok _ (by dsimp only; rw [ite_eq_right (by decide)]; exact nv2RunPre_ok)

private theorem nv2GatesPre_ok :
    nv2GatesSpec (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, 3#32, ())
      (nv2ModeVMem 0#64 0x55430#64 3#32)
      (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
  unfold nv2GatesSpec lkSfModeVCbGatesSpec
  have hm := nv2ModeVMem_split 0#64 0x55430#64 3#32
  refine ⟨nv2EnvPtr, nv2HookCfgPtr, nv2TrigPtr, nv2ProofExprPtr, _,
    (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitStd3Spec]
  rw [ite_eq_right (by decide)]
  refine ⟨0x55820#64, 1#64, _, (by unfold lkSfHookCfgMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitPinSpec]
  rw [ite_eq_right (by decide)]
  exact nv2ExecPre_ok

/-- **Honest Concrete Finite-`Mem 64` Unit-WP Witness 1 (`nv_lk_sf_mode_v_cb_live_fire_unit`):**
genuinely steps through compiled **`lk_sf_mode_v_cb.body`**, **`lk_sf_mode_v_cb_gates.body`**,
**`lk_sf_mode_v_exec.body`**, **`lk_sf_mode_v_check_proof.body`**, and
**`lk_sf_mode_v_run_jit.body`** on concrete mapped `Mem 64` with `env->upstream_env = 0#64`,
`kind = 3#32` (`evalWpLqb0`), and **NON-FALSE `Ψ`** (`nv2ModeVUnitPsi`) coupled to
`progCopyXor -> (4, sampleOutBuf)`, returning `out_e = nv2OutExprPtr ≠ 0#64`!
(Unit-WP harness supplies callee specs in `Γ`/`Ψ`; closed 5-layer native linking is Wave 4f-1.) -/
theorem nv_lk_sf_mode_v_cb_live_fire_unit :
    ∃ (Γ : Env) (Ψ : CodeSpecEnv) (m0 : Mem 64),
      runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) ∧
      (∀ (hsafe : ∃ e, (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ e)).isOk),
        evalFuelFree (encodeMod0 progCopyXor) sampleInBuf 8 hsafe = (4, sampleOutBuf)) ∧
      Func.wpRoInd RoState.empty Γ Ψ lk_sf_mode_v_cb.body
        (nv2RtPtr, nv2WctxPtr, 0x55900#64, nv2CbCtxPtr, ()) m0
        (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64)
        (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γ Ψ lk_sf_mode_v_cb_gates.body
        (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, 3#32, ()) m0
        (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64)
        (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γ Ψ lk_sf_mode_v_exec.body
        (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, 3#32, ()) m0
        (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64)
        (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γ Ψ lk_sf_mode_v_check_proof.body
        (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, ()) m0
        (fun (ok, ()) _ => ok = 1#32)
        (fun _ _ _ _ => False) ∧
      Func.wpRoInd RoState.empty Γ Ψ lk_sf_mode_v_run_jit.body
        (nv2RtPtr, nv2WctxPtr, nv2CbCtxPtr, 3#32, ()) m0
        (fun (outE, ()) _ => outE = nv2OutExprPtr ∧ outE ≠ 0#64)
        (fun _ _ _ _ => False) := by
  have hm := nv2ModeVMem_split 0#64 0x55430#64 3#32
  refine ⟨nv2ModeVUnitEnv, nv2ModeVUnitPsi, nv2ModeVMem 0#64 0x55430#64 3#32,
    nv_progCopyXor_runSafe, fun h => nv_progCopyXor_evalFuelFree h, ?_, ?_, ?_, ?_, ?_⟩
  · refine lk_sf_mode_v_cb_wp RoState.empty nv2ModeVUnitEnv nv2ModeVUnitPsi
      (S_recog := nv2UnitRecogSpec) (S_gates := nv2GatesSpec)
      (fun _ _ _ _ _ _ h f => f _ _ h) nv2ModeVCbGatesSpec_mono
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      _ (nv2ModeVMem 0#64 0x55430#64 3#32) _ _ ?_
    dsimp only [lkSfModeVCbSpec]
    rw [ite_eq_right (by unfold nv2RtPtr nv2WctxPtr nv2CbCtxPtr; decide)]
    refine ⟨nv2EnvPtr, 0#64, _, (by
      simp only [show nv2EnvPtr ≠ 0#64 by decide, ↓reduceIte]; framecalc using hm), ?_⟩
    rw [ite_eq_right (by unfold nv2EnvPtr; decide)]
    refine ⟨nv2TcStPtr, nv2HookCfgPtr, nv2TrigPtr, 0x55430#64, nv2ProdMkHead, 0x55410#64,
      0x55420#64, nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64, _, (by framecalc using hm), ?_⟩
    rw [ite_eq_right (by
      unfold nv2TcStPtr nv2HookCfgPtr nv2TrigPtr nv2JitFnAddr nv2ProdMkHead; decide)]
    refine ⟨0x55800#64, 0x55810#64, _, (by unfold lkSfHookCfgMem at hm; framecalc using hm), ?_⟩
    dsimp only [lkCps, nv2UnitRecogSpec]
    rw [ite_eq_right (by decide)]
    refine ⟨3#32, _, (by framecalc using hm), ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨0x55430#64, _, (by
      simp only [show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte]; exact hm), ?_⟩
    rw [ite_eq_right (by decide)]
    exact nv2GatesPre_ok
  · exact lk_sf_mode_v_cb_gates_wp RoState.empty nv2ModeVUnitEnv nv2ModeVUnitPsi
      (S_std3 := nv2UnitStd3Spec) (S_pin := nv2UnitPinSpec) (S_exec := nv2ExecSpec)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h) nv2ModeVExecSpec_mono
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      _ (nv2ModeVMem 0#64 0x55430#64 3#32) _ _ nv2GatesPre_ok
  · exact lk_sf_mode_v_exec_wp RoState.empty nv2ModeVUnitEnv nv2ModeVUnitPsi
      (S_chkPrf := nv2ChkPrfSpec) (S_runJit := nv2RunJitSpec)
      nv2ChkPrfSpec_mono nv2RunJitSpec_mono
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      _ (nv2ModeVMem 0#64 0x55430#64 3#32) _ _ nv2ExecPre_ok
  · exact lk_sf_mode_v_check_proof_wp RoState.empty nv2ModeVUnitEnv nv2ModeVUnitPsi
      (S_mkExp := nv2UnitMkExpSpec) (S_fp := nv2UnitFpSpec) (S_sync := nv2UnitSyncSpec)
      (S_mal := nv2UnitMalSpec) (S_free := nv2UnitFreeSpec)
      (S_tcInit := nv2UnitTcInitSpec) (S_tcDest := nv2UnitTcDestSpec)
      (S_chk := nv2UnitChkSpec) (S_deq := nv2UnitDeqSpec) (S_dec := nv2UnitDecSpec)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      _ (nv2ModeVMem 0#64 0x55430#64 3#32) _ _ (nv2ChkPre_ok _ rfl)
  · exact lk_sf_mode_v_run_jit_wp RoState.empty nv2ModeVUnitEnv nv2ModeVUnitPsi
      (S_dec := nv2UnitDecSpec) (S_mkRes := nv2UnitMkResSpec) (S_mkProd := nv2UnitMkProdSpec)
      (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ _ _ h f => f _ _ h)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      _ (nv2ModeVMem 0#64 0x55430#64 3#32) _ _ nv2RunPre_ok

/-- **Honest Concrete Finite-`Mem 64` Negative Witness 2
(`nv_lk_sf_mode_v_cb_rejects_upstream_env`):**
genuinely steps through compiled **`lk_sf_mode_v_cb.body`** with corrupted
`env->upstream_env = 0x1234#64` and `Ψ := False` (proving `jit_exec_fn` is unreachable) and
proves fail-closed return `0#64`! -/
theorem nv_lk_sf_mode_v_cb_rejects_upstream_env :
    ∃ (Γ : Env) (m0 : Mem 64),
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) lk_sf_mode_v_cb.body
        (nv2RtPtr, nv2WctxPtr, 0x55900#64, nv2CbCtxPtr, ()) m0
        (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) := by
  refine ⟨nv2ModeVUnitEnv, nv2ModeVMem 0x1234#64 0x55430#64 3#32, ?_⟩
  refine lk_sf_mode_v_cb_wp RoState.empty nv2ModeVUnitEnv (fun _ _ _ _ _ _ _ => False)
    (S_recog := nv2UnitRecogSpec) (S_gates := nv2GatesSpec)
    (fun _ _ _ _ _ _ h f => f _ _ h) nv2ModeVCbGatesSpec_mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    _ (nv2ModeVMem 0x1234#64 0x55430#64 3#32) _ _ ?_
  have hm := nv2ModeVMem_split 0x1234#64 0x55430#64 3#32
  dsimp only [lkSfModeVCbSpec]
  rw [ite_eq_right (by unfold nv2RtPtr nv2WctxPtr nv2CbCtxPtr; decide)]
  refine ⟨nv2EnvPtr, 0x1234#64, _, (by
    simp only [show nv2EnvPtr ≠ 0#64 by decide, ↓reduceIte]; framecalc using hm), ?_⟩
  rw [ite_eq_left (by decide)]

/-- **Honest Concrete Finite-`Mem 64` Negative Witness 3 (P1-1 Null Head Guard):**
genuinely steps through compiled **`lk_sf_mode_v_cb.body`** with `kind = 2#32` (`runSafeLqb0Wp`)
and **`mctx->res_ok_head = 0#64`** and proves fail-closed return `0#64` with `Ψ := False`! -/
theorem nv_lk_sf_mode_v_cb_rejects_null_res_ok_head :
    ∃ (Γ : Env) (m0 : Mem 64),
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) lk_sf_mode_v_cb.body
        (nv2RtPtr, nv2WctxPtr, 0x55900#64, nv2CbCtxPtr, ()) m0
        (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) := by
  refine ⟨nv2ModeVUnitEnv, nv2ModeVMem 0#64 0#64 2#32, ?_⟩
  refine lk_sf_mode_v_cb_wp RoState.empty nv2ModeVUnitEnv (fun _ _ _ _ _ _ _ => False)
    (S_recog := nv2UnitRecogSpec) (S_gates := nv2GatesSpec)
    (fun _ _ _ _ _ _ h f => f _ _ h) nv2ModeVCbGatesSpec_mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    _ (nv2ModeVMem 0#64 0#64 2#32) _ _ ?_
  have hm := nv2ModeVMem_split 0#64 0#64 2#32
  dsimp only [lkSfModeVCbSpec]
  rw [ite_eq_right (by unfold nv2RtPtr nv2WctxPtr nv2CbCtxPtr; decide)]
  refine ⟨nv2EnvPtr, 0#64, _, (by
    simp only [show nv2EnvPtr ≠ 0#64 by decide, ↓reduceIte]; framecalc using hm), ?_⟩
  rw [ite_eq_right (by unfold nv2EnvPtr; decide)]
  refine ⟨nv2TcStPtr, nv2HookCfgPtr, nv2TrigPtr, 0#64, nv2ProdMkHead, 0x55410#64, 0x55420#64,
    nv2JitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64, _, (by framecalc using hm), ?_⟩
  rw [ite_eq_right (by
    unfold nv2TcStPtr nv2HookCfgPtr nv2TrigPtr nv2JitFnAddr nv2ProdMkHead; decide)]
  refine ⟨0x55800#64, 0x55810#64, _, (by unfold lkSfHookCfgMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps, nv2UnitRecogSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨2#32, _, (by framecalc using hm), ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨0#64, _, (by simp only [↓reduceIte]; unfold lkSfModeVCtxMem at hm; framecalc using hm),
    ?_⟩
  rw [ite_eq_left (by decide)]

/-- **Honest Concrete Finite-`Mem 64` Loop-Induction Witness 4
(`nv_lk_sf_check_decls_hooks_false_step_unit`):**
genuinely steps through compiled **`lk_sf_check_decls_hooks.body`** on concrete mapped finite
`Mem 64` using **`lkSfDeclLoopSpec_sound_bounded`** with a real `SfDeclStepSoundB` step admitting
a non-empty `LkDecl` sequence `[d]` whose final environment declares `False : Prop`, proving
`rc = 0#32`, `LkSingleFileSeqB (≤ 8)`, `WFStd3B (≤ 8)`, `TrEnv'`, AND unconditional unprovability
of `False`! (Parameterized by any single-step proof `hStep : LkSingleFileStepB (≤ 8)`.) -/
theorem nv_lk_sf_check_decls_hooks_false_step_unit
    {d : LkDecl} {bud1 : VBudget} {lk1 : LkEnv} {e1 : SpecVEnv}
    (hStep : LkSingleFileStepB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty d bud1 lk1 e1)
    (hFalse : e1.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    ∃ (Γ : Env) (m0 : Mem 64),
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) lk_sf_check_decls_hooks.body
        (nv2RtPtr, 0#64, nv2EnvPtr, nv2EnvPtr + 56#64, 1#64, 0#64, ()) m0
        (fun (rc, ()) _ =>
          rc = 0#32 ∧
          ∃ (bud' : VBudget) (lk' : LkEnv) (e' : SpecVEnv),
            LkSingleFileSeqB (fun k => k ≤ 8) VBudget.empty {} Spec.VEnv.empty [d] bud' lk' e' ∧
            WFStd3B (fun k => k ≤ 8) bud' e' ∧
            TrEnv' lk' e' ∧
            e'.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
            (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' e' 0 (fun _ => 0) [] t
              (.const stdFalseName [])))
        (fun _ _ _ _ => False) := by
  let m0 : Mem 64 := (bytes64 [0#64, 0x30000#64, 0#64]).At (nv2EnvPtr + 48#64)
  let m1 : Mem 64 := (bytes64 [0#64, 0x30000#64, 1#64]).At (nv2EnvPtr + 48#64)
  have hm0 : (cell64 (nv2EnvPtr + 48#64) 0#64 ⋆
      cell64 (nv2EnvPtr + 56#64) 0x30000#64 ⋆
      cell64 (nv2EnvPtr + 64#64) 0#64) m0 := by
    have h0 := bytes64_at_cons 0#64 [0x30000#64, 0#64] (nv2EnvPtr + 48#64)
      (bytes64_len_le (by simp))
    have h1 := cell64_split2 (nv2EnvPtr + 48#64 + 8#64) 0x30000#64 0#64
    have hs := sep_mono_r (fun _ h => by subst h; exact h1) h0
    have e1 : nv2EnvPtr + 48#64 + 8#64 = nv2EnvPtr + 56#64 := by decide
    have e2 : nv2EnvPtr + 56#64 + 8#64 = nv2EnvPtr + 64#64 := by decide
    rw [e1, e2] at hs; change (_ ⋆ _) m0 at hs; framecalc using hs
  have hm1 : (cell64 (nv2EnvPtr + 48#64) 0#64 ⋆
      cell64 (nv2EnvPtr + 56#64) 0x30000#64 ⋆
      cell64 (nv2EnvPtr + 64#64) 1#64) m1 := by
    have h0 := bytes64_at_cons 0#64 [0x30000#64, 1#64] (nv2EnvPtr + 48#64)
      (bytes64_len_le (by simp))
    have h1 := cell64_split2 (nv2EnvPtr + 48#64 + 8#64) 0x30000#64 1#64
    have hs := sep_mono_r (fun _ h => by subst h; exact h1) h0
    have e1 : nv2EnvPtr + 48#64 + 8#64 = nv2EnvPtr + 56#64 := by decide
    have e2 : nv2EnvPtr + 56#64 + 8#64 = nv2EnvPtr + 64#64 := by decide
    rw [e1, e2] at hs; change (_ ⋆ _) m1 at hs; framecalc using hs
  have hne01 : m0 ≠ m1 := fun heq => by
    have h0 := loadVal_cell64 (show (cell64 (nv2EnvPtr + 64#64) 0#64 ⋆ _) m0 by
      framecalc using hm0)
    have h1 := loadVal_cell64 (show (cell64 (nv2EnvPtr + 64#64) 1#64 ⋆ _) m1 by
      framecalc using hm1)
    rw [heq] at h0
    exact absurd (Option.some.inj (h0.symm.trans h1)) (by decide)
  let EnvState : Mem 64 → VBudget → LkEnv → SpecVEnv → Prop := fun m bud lk e =>
    (m = m0 ∧ bud = VBudget.empty ∧ lk = {} ∧ e = Spec.VEnv.empty) ∨
    (m = m1 ∧ bud = bud1 ∧ lk = lk1 ∧ e = e1)
  let DeclAt : Mem 64 → BitVec 64 → LkDecl → Prop := fun _ p d' => p = 0x30000#64 ∧ d' = d
  let S_declStep : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
    fun (_, _, _, dp, _, _, ()) m Q _ =>
      dp = 0x30000#64 ∧ ((m = m0 ∧ Q (0#32, ()) m1) ∨ (m = m1 ∧ Q (2#32, ()) m1))
  let Γ : Env := fun f as bs xs m Q X =>
    match f, as, bs with
    | "c0_mheap_malloc", [.bits 64, .bits 64], [.bits 64] => nv2UnitMalSpec xs m Q X
    | "c0_mheap_free", [.bits 64, .bits 64], [] => nv2UnitFreeSpec xs m Q X
    | "lk_tc_state_init", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] => Q (1#32, ()) m
    | "lk_tc_state_destroy", [.bits 64], [] => nv2UnitTcDestSpec xs m Q X
    | "lk_sf_check_decl_hooks",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 64], [.bits 32] =>
        S_declStep xs m Q X
    | _, _, _ => False
  have hDeclMono : SpecMono S_declStep := by
    rintro ⟨_, _, _, dp, _, _, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hdp, hbr⟩ himp
    refine ⟨hdp, ?_⟩
    rcases hbr with ⟨hm, hq⟩ | ⟨hm, hq⟩
    · exact Or.inl ⟨hm, himp _ _ hq⟩
    · exact Or.inr ⟨hm, himp _ _ hq⟩
  have hStepSound : SfDeclStepSoundB (fun k => k ≤ 8) S_declStep
      nv2RtPtr 0#64 nv2TcRawPtr 0#64 DeclAt EnvState := by
    intro bud lk e dp d' m hEs ⟨hdp, hd'⟩
    subst hdp; subst hd'
    rcases hEs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, Or.inl ⟨rfl, fun _ => ⟨bud1, lk1, e1, Or.inr ⟨rfl, rfl, rfl, rfl⟩, hStep⟩⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, fun hrc => absurd hrc (by decide)⟩⟩
  refine ⟨Γ, m0, ?_⟩
  refine lk_sf_check_decls_hooks_wp RoState.empty Γ (fun _ _ _ _ _ _ _ => False)
    (S_mal := nv2UnitMalSpec) (S_free := nv2UnitFreeSpec)
    (S_stInit := fun _ m Q _ => Q (1#32, ()) m) (S_stDest := nv2UnitTcDestSpec)
    (S_decl := S_declStep)
    (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h)
    (fun _ _ _ _ _ _ h f => f _ _ h) (fun _ _ _ _ _ _ h f => f _ _ h) hDeclMono
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m0 _ _ ?_
  dsimp only [lkSfCheckDeclsHooksSpec]
  rw [ite_eq_right (by unfold nv2RtPtr nv2EnvPtr; decide)]
  refine ⟨0#64, _, by framecalc using hm0, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by unfold nv2EnvPtr; decide)]
  dsimp only [lkCps, nv2UnitMalSpec, nv2UnitTcDestSpec, nv2UnitFreeSpec]
  rw [ite_eq_right (by unfold nv2TcRawPtr; decide), ite_eq_right (by decide)]
  have hLoop := lkSfDeclLoopSpec_sound_bounded hDeclMono hStepSound
    0 [0x30000#64] [d] VBudget.empty {} Spec.VEnv.empty m0 rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun j p d' hp hd m' hm' => by
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hd
        subst hp; subst hd
        rcases hm' with ⟨_, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact ⟨⟨_, by simpa using (show (cell64 (nv2EnvPtr + 56#64) 0x30000#64 ⋆ _) m0 by
            framecalc using hm0)⟩, rfl, rfl⟩
        · exact ⟨⟨_, by simpa using (show (cell64 (nv2EnvPtr + 56#64) 0x30000#64 ⋆ _) m1 by
            framecalc using hm1)⟩, rfl, rfl⟩
      | succ _ => simp at hp)
  refine ⟨[0x30000#64], rfl, by decide, ?_⟩
  obtain ⟨hCell0, hStep0⟩ := hLoop
  refine ⟨hCell0, ?_⟩
  rcases hStep0 with ⟨hdp0, ⟨_, hk1⟩ | ⟨h01, _⟩⟩
  · refine ⟨hdp0, Or.inl ⟨rfl, ?_⟩⟩
    dsimp only at hk1 ⊢
    rw [ite_eq_right (by decide)] at hk1 ⊢
    dsimp only [lkSfDeclLoopSpec] at hk1 ⊢
    obtain ⟨bud', lk', e', hEs', hSeq'⟩ := hk1 rfl
    have hEq1 : e' = e1 := by
      rcases hEs' with ⟨h10, _⟩ | ⟨_, _, _, rfl⟩
      · exact absurd h10.symm hne01
      · rfl
    subst hEq1
    obtain ⟨hwf', htr', hnoF⟩ := lkSingleFile_seq_bounded_consistent hSeq'
    exact ⟨rfl, bud', lk', e', hSeq', hwf', htr', hFalse, (hnoF hFalse).1⟩
  · exact absurd h01 hne01

end

private theorem lkSfWp2_std3_bundle : True := by
  let _ := @lk_sf_tc_unfold_app_spine_wp
  let _ := @lk_sf_tc_unfold_definition_wp
  let _ := @lk_sf_resolve_ind_err_wp
  let _ := @lk_sf_ad_add_inductive_run_wp
  let _ := @lk_sf_ad_add_inductive_wp
  let _ := @lk_sf_mk_cs_app3_wp
  let _ := @lk_sf_mk_expected_cs_type_wp
  let _ := @lk_sf_mode_v_check_proof_wp
  let _ := @lk_sf_mode_v_run_jit_wp
  let _ := @lk_sf_mode_v_exec_wp
  let _ := @lk_sf_mode_v_cb_gates_wp
  let _ := @lk_sf_mode_v_cb_wp
  let _ := @lk_sf_check_file_mode_v_wp
  let _ := @lk_sf_run_arena_decoded_wp
  let _ := @nv_lk_sf_mode_v_cb_live_fire_unit
  let _ := @nv_lk_sf_mode_v_cb_rejects_upstream_env
  let _ := @nv_lk_sf_mode_v_cb_rejects_null_res_ok_head
  let _ := @nv_lk_sf_check_decls_hooks_false_step_unit
  trivial

#assert_std3 lkSfWp2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
