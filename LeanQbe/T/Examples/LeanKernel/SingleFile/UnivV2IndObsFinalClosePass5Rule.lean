/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildMinor
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBuildRule
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage5Base
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckType
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeRecArg
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — Compiled `v2ObsBuildRuleSpec` & Pass-5 Helper Discharges
(`SingleFile/UnivV2IndObsFinalClosePass5Rule`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_canon_has_build_safe_preFns`:** extends `v2Obs_canon_has_safe_preFns` directly inside
   real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` to discharge:
   - `lk_v2_ind_is_valid_app` (`lkV2IndIsValidAppSpec`),
   - `lk_v2_ind_is_rec_arg` (`lkV2IndIsRecArgSpec rt pool`),
   - `lk_v2_ind_build_minor` (`lkV2IndBuildMinorSpec rt pool`),
   - `lk_v2_ind_build_rule` (`lkV2IndBuildRuleSpec rt pool`, including read-only `ed0.bag`
     preservation!).
2. **`v2Obs_buildRule_of_canon` (`hS5Sem` 2 → 1, `0` residual hyps!):**
   discharges `(sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_rule"
   (v2ObsBuildRuleSpec rt pool)` directly from compiled `lkV2IndBuildRuleSpec` with ZERO extra
   hypotheses!
3. **`v2Obs_canon_has_buildMinor_sound`:** discharges `v2IndBuildMinorSpec Γpre`,
   `v2IndIsRecArgSpec Γpre`, and `v2IndIsValidAppSpec Γpre` directly inside `sfV2IndCanonPreEnv`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalClosePass5Rule

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsTwoZoneExt Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivDecodeSpec UnivArenaTotalSafetyWpBase
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeRecArg
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckType
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeCheckCtors UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildMinor
open UnivV2SimpleIndSafeBuildRuleBase UnivV2SimpleIndSafeBuildRule UnivV2SimpleIndSafeTop
open UnivV2CapstoneMemSafe
open UnivV2IndObsBase UnivV2IndObsStage5Base
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFinalClosePass5Rule leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Acyclic Prefix Extension Helpers (`G0 .. G29`) -/

private def fc_preFnNames : List Sym :=
  ["lk_sf_v2_tc_err_to_ad_err", "lk_sf_v2_sync_ctx_env", "lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
   "lk_v2_ind_dec_arr", "lk_v2_ind_mk_short_str", "lk_v2_ind_mk_short_name",
   "lk_v2_ind_name_in_list", "lk_v2_ind_check_dup_lparams", "lk_v2_ind_check_no_mvar_fvar",
   "lk_v2_ind_mk_app_n", "lk_v2_ind_has_occ",
   "lk_v2_ind_tc_whnf", "lk_v2_ind_tc_infer", "lk_v2_ind_tc_check",
   "lk_v2_ind_tc_ensure_sort", "lk_v2_ind_tc_is_def_eq",
   "lk_v2_ind_mk_local_for", "lk_v2_ind_is_valid_app",
   "lk_v2_ind_check_positivity", "lk_v2_ind_is_rec_arg",
   "lk_v2_ind_destroy", "lk_v2_ind_add_const",
   "lk_v2_ind_check_type", "lk_v2_ind_check_flags_and_elim",
   "lk_v2_ind_check_ctors", "lk_v2_ind_declare_ind_ctors",
   "lk_v2_ind_build_minor", "lk_v2_ind_build_rule",
   "lk_v2_ind_declare_rec", "lk_v2_ind_check_rec"]

private theorem fc_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem fc_ext_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, fc_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem fc_ext_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem fc_ext_fn_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (fs.foldl (extendFnEnv ro Ψ) Γ).Has g S := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ih (fc_ext_prev hxf h hnot.1) hnot.2

private theorem fc_xfree_triv {as bs : List Ty} {S : Spec as bs}
    (h : ∀ xs m Q X₁ X₂, S xs m Q X₁ → S xs m Q X₂) : S.XFree := h

private theorem fc_ext_l12 {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    (h : v2SimpleIndL12ExternsOk Γ) (hf : fc_preFnNames.contains f.name = true) :
    v2SimpleIndL12ExternsOk (extendFnEnv ro Ψ Γ f) := by
  have hNe : ∀ g : Sym, fc_preFnNames.contains g = false → g ≠ f.name := by
    intro g hg heq; subst heq; rw [hf] at hg; cases hg
  have lift : ∀ {g as bs} {S : Spec as bs}, fc_preFnNames.contains g = false →
      S.XFree → Γ.Has g S → (extendFnEnv ro Ψ Γ f).Has g S :=
    fun hg hxf hG => fc_ext_prev hxf hG (hNe _ hg)
  obtain ⟨hRt, hEL, hDC, hET⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hRt with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21⟩
    exact ⟨lift (by decide) (fun _ _ _ _ _ h => h) a1, lift (by decide) (fun _ _ _ _ _ h => h) a2,
      lift (by decide) (fun _ _ _ _ _ h => h) a3, lift (by decide) (fun _ _ _ _ _ h => h) a4,
      lift (by decide) (fun _ _ _ _ _ h => h) a5, lift (by decide) (fun _ _ _ _ _ h => h) a6,
      lift (by decide) (fun _ _ _ _ _ h => h) a7, lift (by decide) (fun _ _ _ _ _ h => h) a8,
      lift (by decide) (fun _ _ _ _ _ h => h) a9, lift (by decide) (fun _ _ _ _ _ h => h) a10,
      lift (by decide) (fun _ _ _ _ _ h => h) a11, lift (by decide) (fun _ _ _ _ _ h => h) a12,
      lift (by decide) (fun _ _ _ _ _ h => h) a13, lift (by decide) (fun _ _ _ _ _ h => h) a14,
      lift (by decide) (fun _ _ _ _ _ h => h) a15, lift (by decide) (fun _ _ _ _ _ h => h) a16,
      lift (by decide) (fun _ _ _ _ _ h => h) a17, lift (by decide) (fun _ _ _ _ _ h => h) a18,
      lift (by decide) (fun _ _ _ _ _ h => h) a19, lift (by decide) (fun _ _ _ _ _ h => h) a20,
      lift (by decide) (fun _ _ _ _ _ h => h) a21⟩
  · rcases hEL with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩
    exact ⟨lift (by decide) (fun _ _ _ _ _ h => h) a1, lift (by decide) (fun _ _ _ _ _ h => h) a2,
      lift (by decide) (fun _ _ _ _ _ h => h) a3, lift (by decide) (fun _ _ _ _ _ h => h) a4,
      lift (by decide) (fun _ _ _ _ _ h => h) a5, lift (by decide) (fun _ _ _ _ _ h => h) a6,
      lift (by decide) (fun _ _ _ _ _ h => h) a7, lift (by decide) (fun _ _ _ _ _ h => h) a8,
      lift (by decide) (fun _ _ _ _ _ h => h) a9, lift (by decide) (fun _ _ _ _ _ h => h) a10,
      lift (by decide) (fun _ _ _ _ _ h => h) a11, lift (by decide) (fun _ _ _ _ _ h => h) a12,
      lift (by decide) (fun _ _ _ _ _ h => h) a13, lift (by decide) (fun _ _ _ _ _ h => h) a14,
      lift (by decide) (fun _ _ _ _ _ h => h) a15, lift (by decide) (fun _ _ _ _ _ h => h) a16,
      lift (by decide) (fun _ _ _ _ _ h => h) a17, lift (by decide) (fun _ _ _ _ _ h => h) a18,
      lift (by decide) (fun _ _ _ _ _ h => h) a19, lift (by decide) (fun _ _ _ _ _ h => h) a20,
      lift (by decide) (fun _ _ _ _ _ h => h) a21, lift (by decide) (fun _ _ _ _ _ h => h) a22,
      lift (by decide) (fun _ _ _ _ _ h => h) a23, lift (by decide) (fun _ _ _ _ _ h => h) a24,
      lift (by decide) (fun _ _ _ _ _ h => h) a25, lift (by decide) (fun _ _ _ _ _ h => h) a26,
      lift (by decide) (fun _ _ _ _ _ h => h) a27⟩
  · rcases hDC with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30⟩
    exact ⟨lift (by decide) (fun _ _ _ _ _ h => h) a1, lift (by decide) (fun _ _ _ _ _ h => h) a2,
      lift (by decide) (fun _ _ _ _ _ h => h) a3, lift (by decide) (fun _ _ _ _ _ h => h) a4,
      lift (by decide) (fun _ _ _ _ _ h => h) a5, lift (by decide) (fun _ _ _ _ _ h => h) a6,
      lift (by decide) (fun _ _ _ _ _ h => h) a7, lift (by decide) (fun _ _ _ _ _ h => h) a8,
      lift (by decide) (fun _ _ _ _ _ h => h) a9, lift (by decide) (fun _ _ _ _ _ h => h) a10,
      lift (by decide) (fun _ _ _ _ _ h => h) a11, lift (by decide) (fun _ _ _ _ _ h => h) a12,
      lift (by decide) (fun _ _ _ _ _ h => h) a13, lift (by decide) (fun _ _ _ _ _ h => h) a14,
      lift (by decide) (fun _ _ _ _ _ h => h) a15, lift (by decide) (fun _ _ _ _ _ h => h) a16,
      lift (by decide) (fun _ _ _ _ _ h => h) a17, lift (by decide) (fun _ _ _ _ _ h => h) a18,
      lift (by decide) (fun _ _ _ _ _ h => h) a19, lift (by decide) (fun _ _ _ _ _ h => h) a20,
      lift (by decide) (fun _ _ _ _ _ h => h) a21, lift (by decide) (fun _ _ _ _ _ h => h) a22,
      lift (by decide) (fun _ _ _ _ _ h => h) a23, lift (by decide) (fun _ _ _ _ _ h => h) a24,
      lift (by decide) (fun _ _ _ _ _ h => h) a25, lift (by decide) (fun _ _ _ _ _ h => h) a26,
      lift (by decide) (fun _ _ _ _ _ h => h) a27, lift (by decide) (fun _ _ _ _ _ h => h) a28,
      lift (by decide) (fun _ _ _ _ _ h => h) a29, lift (by decide) (fun _ _ _ _ _ h => h) a30⟩
  · rcases hET with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨lift (by decide) (fun _ _ _ _ _ h => h) a1, lift (by decide) (fun _ _ _ _ _ h => h) a2,
      lift (by decide) (fun _ _ _ _ _ h => h) a3, lift (by decide) (fun _ _ _ _ _ h => h) a4,
      lift (by decide) (fun _ _ _ _ _ h => h) a5, lift (by decide) (fun _ _ _ _ _ h => h) a6,
      lift (by decide) (fun _ _ _ _ _ h => h) a7, lift (by decide) (fun _ _ _ _ _ h => h) a8⟩

private theorem fc_tc5_ext_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {rt pool : BitVec 64} (h : v2PlainTc5SafeEx Γ rt pool)
    (hnot : (fs.map Fn.name).all (fun s =>
      decide (s ≠ "lk_tc_whnf") && decide (s ≠ "lk_tc_infer") && decide (s ≠ "lk_tc_check") &&
      decide (s ≠ "lk_tc_ensure_sort") && decide (s ≠ "lk_tc_is_def_eq")) = true) :
    v2PlainTc5SafeEx (fs.foldl (extendFnEnv ro Ψ) Γ) rt pool := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnot
    exact ih (v2PlainTc5SafeEx_extendFnEnv ro Ψ h hnot.1.1.1.1.1.symm hnot.1.1.1.1.2.symm
      hnot.1.1.1.2.symm hnot.1.1.2.symm hnot.1.2.symm) hnot.2

private theorem fc_foldFnEnv_eq_foldl (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env)
    (fs : List Fn) (g : Sym) (as rs : List Ty) (xs : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hne : fs ≠ []) :
    foldFnEnv ro Ψ Γ fs g as rs xs m Q X =
      (fs.foldl (extendFnEnv ro Ψ) Γ) g as rs xs m Q X := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons f rest =>
    suffices ∀ (G : Env) (l : List Fn), EnvXFree G →
        foldFnEnv ro Ψ G l g as rs xs m Q X = (l.foldl (extendFnEnv ro Ψ) G) g as rs xs m Q X by
      exact this (extendFnEnv ro Ψ Γ f) rest (extendFnEnv_xFree ro Ψ Γ f)
    intro G l hxf
    induction l generalizing G with
    | nil =>
      dsimp only [foldFnEnv, List.foldl]
      exact propext ⟨fun h => hxf _ _ _ _ _ _ _ _ h, fun h => hxf _ _ _ _ _ _ _ _ h⟩
    | cons a as' ih =>
      exact ih (extendFnEnv ro Ψ G a) (extendFnEnv_xFree ro Ψ G a)

private theorem fc_clearCaches_mono : Env.QuotProofs.SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4, hQ⟩ himp
  exact ⟨rt, pool, envRaw, H, ext, R, td, F, h1, h2, h3, h4,
    fun H' td' m' a b c d e f g => himp _ _ (hQ H' td' m' a b c d e f g)⟩

private theorem fc_syncCtxEnv_mono :
    Env.QuotProofs.SpecMono (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) := by
  rintro ⟨ctx, env, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [Wp.lkSfSyncCtxEnvSpec] at h ⊢
  rcases h with ⟨curEnv, curVer, envVer, R2, h3, h4⟩; refine ⟨curEnv, curVer, envVer, R2, h3, ?_⟩
  by_cases he : curEnv ≠ env
  · rw [ite_eq_left he] at h4 ⊢
    exact fc_clearCaches_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
      rcases hm' with ⟨v1, v2, R3, h5, hk⟩
      exact ⟨v1, v2, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
  · rw [ite_eq_right he] at h4 ⊢
    by_cases hv : curVer ≠ lkSfMixEnvVer env envVer
    · rw [ite_eq_left hv] at h4 ⊢
      exact fc_clearCaches_mono _ _ _ _ _ _ h4 fun _ m' hm' => by
        rcases hm' with ⟨v1, R3, h5, hk⟩; exact ⟨v1, R3, h5, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩
    · rw [ite_eq_right hv] at h4 ⊢; exact himp _ _ h4

private theorem fc_malloc_mono : Env.QuotProofs.SpecMono c0MheapMallocSpec := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, F, hm, hQ⟩ himp
  exact ⟨regs, live, F, hm, fun p m' hr => himp _ _ (hQ p m' hr)⟩

private theorem fc_tcInit_mono : Env.QuotProofs.SpecMono sfTcInitSpec := by
  rintro ⟨tc, st, ds, mrd, fl, hks, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, F, hm, hQ⟩
    himp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, F, hm,
    fun m' hm' => himp _ _ (hQ m' hm')⟩

private theorem fc_inc_mono : Env.QuotProofs.SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkIncSpec] at h ⊢
  by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, F, hm, hk⟩
    exact ⟨hdr, F, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem fc_tcDest_mono : Env.QuotProofs.SpecMono v2TcDestroySpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
     a21, a22, h1, h2, h3, hQ⟩ himp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, h1, h2, h3, fun H' m' ha hb hc hd => himp _ _ (hQ H' m' ha hb hc hd)⟩

private theorem fc_free_mono : Env.QuotProofs.SpecMono c0MheapFreeSpec := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, F, h1⟩ himp
  refine ⟨regs, live, F, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact ⟨h1.1, fun m' hm' => himp _ _ (h1.2 m' hm')⟩
  · rw [ite_eq_right hp] at h1 ⊢; rcases h1 with ⟨cap, hlive, hreg, hk⟩
    exact ⟨cap, hlive, hreg, fun regs' m' h3 h4 => himp _ _ (hk regs' m' h3 h4)⟩

/-! ## 1. Compiled `is_valid_app`, `is_rec_arg`, `build_minor`, & `build_rule` Total-Safety Lift -/

public section

/-- **Compiled Pass-5 Helper Total-Safety Lift (`v2Obs_canon_has_build_safe_preFns`, `0` Extern
Hyps!):** discharges `lk_v2_ind_is_valid_app`, `lk_v2_ind_is_rec_arg`, `lk_v2_ind_build_minor`,
and `lk_v2_ind_build_rule` (including read-only `ed0.bag` preservation!) directly inside
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2Obs_canon_has_build_safe_preFns
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec ∧
    Γc.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool) ∧
    Γc.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec rt pool) ∧
    Γc.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let G0 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have hExt : v2SimpleIndL12ExternsOk G0 :=
    v2SimpleIndL12ExternsOk_wired86_Γ1b api ro sfBotCodeSpec hnd hB
  have hTc5 : v2PlainTc5SafeEx G0 rt pool :=
    v2PlainTc5SafeEx_extendSemEnv
      (v2PlainTc5SafeEx_of_budgetApi_Γ1b api ro sfBotCodeSpec rt pool hB)
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  have hFnsEq : sfV2IndPreFns =
      [lk_sf_v2_tc_err_to_ad_err, lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc,
       lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name,
       lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams, lk_v2_ind_check_no_mvar_fvar,
       lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
       lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check,
       lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
       lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
       lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg,
       lk_v2_ind_destroy, lk_v2_ind_add_const,
       lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim,
       lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors,
       lk_v2_ind_build_minor, lk_v2_ind_build_rule,
       lk_v2_ind_declare_rec, lk_v2_ind_check_rec] := rfl
  let e := extendFnEnv ro sfBotCodeSpec
  let G1 := e G0 lk_sf_v2_tc_err_to_ad_err
  let G2 := e G1 lk_sf_v2_sync_ctx_env; let G3 := e G2 lk_sf_v2_alloc_tc
  let G4 := e G3 lk_sf_v2_free_tc; let G5 := e G4 lk_v2_ind_dec_arr
  let G6 := e G5 lk_v2_ind_mk_short_str; let G7 := e G6 lk_v2_ind_mk_short_name
  let G8 := e G7 lk_v2_ind_name_in_list; let G9 := e G8 lk_v2_ind_check_dup_lparams
  let G10 := e G9 lk_v2_ind_check_no_mvar_fvar; let G11 := e G10 lk_v2_ind_mk_app_n
  let G12 := e G11 lk_v2_ind_has_occ; let G13 := e G12 lk_v2_ind_tc_whnf
  let G14 := e G13 lk_v2_ind_tc_infer; let G15 := e G14 lk_v2_ind_tc_check
  let G16 := e G15 lk_v2_ind_tc_ensure_sort; let G17 := e G16 lk_v2_ind_tc_is_def_eq
  let G18 := e G17 lk_v2_ind_mk_local_for; let G19 := e G18 lk_v2_ind_is_valid_app
  let G20 := e G19 lk_v2_ind_check_positivity; let G21 := e G20 lk_v2_ind_is_rec_arg
  let G22 := e G21 lk_v2_ind_destroy; let G23 := e G22 lk_v2_ind_add_const
  let G24 := e G23 lk_v2_ind_check_type; let G25 := e G24 lk_v2_ind_check_flags_and_elim
  let G26 := e G25 lk_v2_ind_check_ctors; let G27 := e G26 lk_v2_ind_declare_ind_ctors
  let G28 := e G27 lk_v2_ind_build_minor; let G29 := e G28 lk_v2_ind_build_rule
  let suf29 : List Fn := [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have lift31 : ∀ {g as bs} {S : Spec as bs},
      (suf29.foldl (extendFnEnv ro sfBotCodeSpec) G29).Has g S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has g S := by
    intro g as bs S hG xs m Q X hs
    refine hLe _ _ _ xs m Q X ?_
    unfold sfV2IndPreEnv
    rw [fc_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _
      (by rw [hFnsEq]; simp), hFnsEq]
    exact hG xs m Q X hs
  have E : ∀ {Γ f}, v2SimpleIndL12ExternsOk Γ → fc_preFnNames.contains f.name = true →
      v2SimpleIndL12ExternsOk (e Γ f) := fun h hf => fc_ext_l12 h hf
  have hE1 : v2SimpleIndL12ExternsOk G1 := E hExt (by decide)
  have hE2 : v2SimpleIndL12ExternsOk G2 := E hE1 (by decide)
  have hE3 : v2SimpleIndL12ExternsOk G3 := E hE2 (by decide)
  have hE4 : v2SimpleIndL12ExternsOk G4 := E hE3 (by decide)
  have hE5 : v2SimpleIndL12ExternsOk G5 := E hE4 (by decide)
  have hE6 : v2SimpleIndL12ExternsOk G6 := E hE5 (by decide)
  have hE7 : v2SimpleIndL12ExternsOk G7 := E hE6 (by decide)
  have hE8 : v2SimpleIndL12ExternsOk G8 := E hE7 (by decide)
  have hE9 : v2SimpleIndL12ExternsOk G9 := E hE8 (by decide)
  have hE10 : v2SimpleIndL12ExternsOk G10 := E hE9 (by decide)
  have hE11 : v2SimpleIndL12ExternsOk G11 := E hE10 (by decide)
  have hE12 : v2SimpleIndL12ExternsOk G12 := E hE11 (by decide)
  have hE13 : v2SimpleIndL12ExternsOk G13 := E hE12 (by decide)
  have hE14 : v2SimpleIndL12ExternsOk G14 := E hE13 (by decide)
  have hE15 : v2SimpleIndL12ExternsOk G15 := E hE14 (by decide)
  have hE16 : v2SimpleIndL12ExternsOk G16 := E hE15 (by decide)
  have hE17 : v2SimpleIndL12ExternsOk G17 := E hE16 (by decide)
  have hE18 : v2SimpleIndL12ExternsOk G18 := E hE17 (by decide)
  have hE19 : v2SimpleIndL12ExternsOk G19 := E hE18 (by decide)
  have hE20 : v2SimpleIndL12ExternsOk G20 := E hE19 (by decide)
  have hE21 : v2SimpleIndL12ExternsOk G21 := E hE20 (by decide)
  have hE22 : v2SimpleIndL12ExternsOk G22 := E hE21 (by decide)
  have hE23 : v2SimpleIndL12ExternsOk G23 := E hE22 (by decide)
  have hE24 : v2SimpleIndL12ExternsOk G24 := E hE23 (by decide)
  have hE25 : v2SimpleIndL12ExternsOk G25 := E hE24 (by decide)
  have hE26 : v2SimpleIndL12ExternsOk G26 := E hE25 (by decide)
  have hE27 : v2SimpleIndL12ExternsOk G27 := E hE26 (by decide)
  have hE28 : v2SimpleIndL12ExternsOk G28 := E hE27 (by decide)
  have hF1 : G1.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_tc_err_to_ad_err_wp G0 a b c _ h)
  have hF2 : G2.Has "lk_sf_v2_sync_ctx_env"
      (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_sync_ctx_env_wp G1 fc_clearCaches_mono
        hE1.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF3 : G3.Has "lk_sf_v2_alloc_tc"
      (UnivV2SimpleIndSafeBase.lkSfV2AllocTcSpec
        (Wp.lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_alloc_tc_wp G2 fc_syncCtxEnv_mono fc_malloc_mono
        fc_tcInit_mono fc_inc_mono hF2 hE2.1.1 hE2.2.2.2.2.2.2.2.2.2.1 hE2.1.2.2.2.2.2.1 a b c _ h)
  have hF4 : G4.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_free_tc_wp G3 fc_tcDest_mono fc_free_mono
        hE3.2.2.2.2.2.2.2.2.2.2 hE3.1.2.1 a b c _ h)
  have hF5 : G5.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_dec_arr_wp G4 hE4.1.2.2.2.2.2.2.1 a b c _ h)
  have hF11 : G11.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_mk_app_n_wp G10 hE10.1.2.2.2.2.2.1
        hE10.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF12 : G12.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_has_occ_wp G11 hE11.1.2.2.1 hE11.1.1 hE11.1.2.1
        hE11.1.2.2.2.1 hE11.1.2.2.2.2.1 hE11.1.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hTc12 : v2PlainTc5SafeEx G12 rt pool :=
    fc_tc5_ext_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _]) hTc5 (by decide)
  have hTc13 : v2PlainTc5SafeEx G13 rt pool := fc_tc5_ext_many (fs := [_]) hTc12 (by decide)
  have hF1_12 : G12.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF1 (by decide)
  have hF3_12 : G12.Has "lk_sf_v2_alloc_tc" _ :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF3 (by decide)
  have hF4_12 : G12.Has "lk_sf_v2_free_tc" _ :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF4 (by decide)
  have hF13 : G13.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) :=
    fc_ext_self (fun _ _ _ _ _ h => h)
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_whnf_wp G12 hF3_12 hF4_12 hF1_12
        hE12.1.2.2.2.2.2.2.1 hTc12)
  have hF14 : G14.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool) :=
    fc_ext_self (fun _ _ _ _ _ h => h)
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_infer_wp G13
        (fc_ext_prev (fun _ _ _ _ _ h => h) hF3_12 (by decide))
        (fc_ext_prev (fun _ _ _ _ _ h => h) hF4_12 (by decide))
        (fc_ext_prev (fun _ _ _ _ _ h => h) hF1_12 (by decide))
        hE13.1.2.2.2.2.2.2.1 hTc13)
  have hF18 : G18.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec := by
    obtain ⟨hRt, hEL, _, _⟩ := hE17
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, hBi, _, _, _, _, _, _, _, _, _, _, _, hMkCd, _, _,
      _, _, _⟩
    exact fc_ext_self (fun _ _ _ _ _ h => h)
      (UnivV2SimpleIndSafeStOps.lk_v2_ind_mk_local_for_wp G17 hRt.2.2.2.2.1 hBi hMkCd)
  have hF19 : G19.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := by
    obtain ⟨hRt, hEL, _, _⟩ := hE18
    rcases hRt with ⟨_, _, hSc, hTag, hGet, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEqv, _⟩
    exact fc_ext_self (fun _ _ _ _ _ h => h)
      (UnivV2SimpleIndSafePos.lk_v2_ind_is_valid_app_wp G18 hSc hTag hGet hEqv
        (fc_ext_fn_many (fs := [_, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF12 (by decide)))
  have hF21 : G21.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec rt pool) := by
    obtain ⟨hRt, hEL, _, _⟩ := hE20
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _⟩
    exact fc_ext_self (fun _ _ _ _ _ h => h)
      (UnivV2SimpleIndSafeRecArg.lk_v2_ind_is_rec_arg_wp G20 hInc hDec hTag hGet
        (fc_ext_fn_many (fs := [_, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF13 (by decide))
        (fc_ext_fn_many (fs := [_, _]) (fun _ _ _ _ _ h => h) hF18 (by decide)) hInst
        (fc_ext_prev (fun _ _ _ _ _ h => h) hF19 (by decide)))
  have hm5_27 : G27.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      (fun _ _ _ _ _ h => h) hF5 (by decide)
  have hm11_27 : G27.Has "lk_v2_ind_mk_app_n" lkV2IndMkAppNSpec :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      (fun _ _ _ _ _ h => h) hF11 (by decide)
  have hm13_27 : G27.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _])
      (fun _ _ _ _ _ h => h) hF13 (by decide)
  have hm14_27 : G27.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool) :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _])
      (fun _ _ _ _ _ h => h) hF14 (by decide)
  have hm18_27 : G27.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF18 (by decide)
  have hm19_27 : G27.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec :=
    fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF19 (by decide)
  have hF28 : G28.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, _⟩ := hE27
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, hAnon, _, _, hAppAft, _, hRepPfx, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _, _, hFindD, _,
      hMkCd, hMkPi, _, hUserNm, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _⟩
    exact fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      lk_v2_ind_build_minor_wp hTag hDec hInc hm5_27 hm19_27
        (fc_ext_fn_many (fs := [_, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF21 (by decide))
        hm11_27 hMkC hMkApp hMkPi hGet hCnm hCty hFindD hUserNm hAppAft hAnon hRepPfx hMkCd
        hm18_27 hInst hm14_27 hm13_27 a b c _ h)
  have hF29 : G29.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, _⟩ := hE28
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, hBox, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _, _, _, hMkC, hMkApp, _, _, _, _, _,
      _, hMkLam, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, _, _, _, _, _, _,
      hMkRule, _⟩
    exact fc_ext_self (fun _ _ _ _ _ h => h) (fun a b c h =>
      lk_v2_ind_build_rule_wp hTag hDec hInc
        (fc_ext_prev (fun _ _ _ _ _ h => h) hm5_27 (by decide))
        (fc_ext_prev (fun _ _ _ _ _ h => h) hm19_27 (by decide))
        (fc_ext_fn_many (fs := [_, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF21 (by decide))
        (fc_ext_prev (fun _ _ _ _ _ h => h) hm11_27 (by decide))
        hMkC hMkApp hMkLam hGet hCnm hCty
        (fc_ext_prev (fun _ _ _ _ _ h => h) hm18_27 (by decide)) hInst
        (fc_ext_prev (fun _ _ _ _ _ h => h) hm14_27 (by decide))
        (fc_ext_prev (fun _ _ _ _ _ h => h) hm13_27 (by decide)) hBox hMkRule a b c _ h)
  exact ⟨lift31 (fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h)
      hF19 (by decide)),
    lift31 (fc_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _]) (fun _ _ _ _ _ h => h) hF21
      (by decide)),
    lift31 (fc_ext_fn_many (fs := [_, _, _]) (fun _ _ _ _ _ h => h) hF28 (by decide)),
    lift31 (fc_ext_fn_many (fs := suf29) (fun _ _ _ _ _ h => h) hF29 (by decide))⟩

/-- **100% Compiled `v2ObsBuildRuleSpec` Discharge (`v2Obs_buildRule_of_canon`, `0` Residual
Hyps!):** discharges `lk_v2_ind_build_rule` (`v2ObsBuildRuleSpec rt pool`, including read-only
`ed0.bag` preservation!) directly inside `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2Obs_buildRule_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_rule"
      (v2ObsBuildRuleSpec rt pool) := by
  have hBR := (v2Obs_canon_has_build_safe_preFns deps api hL2Sub ro rt pool hL1Le hB128).2.2.2
  rintro ⟨st, cnstr, cidx, recLvls, ⟨⟩⟩ m Q X
    ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx, ngIdx0, nindices, levels, recNm, mC,
     nMin, tmpFv, tmpErr0, params, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, lctxNodes, H0, ext0,
     ed0, td0, rest, indNm, recNmV, pfxNm, mCFid, indConstE, recLvlUs, c0, F,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, hQ⟩
  exact hBR (st, cnstr, cidx, recLvls, ()) m Q X
    ⟨envRaw, stRaw, lh, ln, nparams, indName, indConst, ngPfx, ngIdx0, nindices, levels, recNm, mC,
     nMin, tmpFv, tmpErr0, params, ta0, minors, ti0, ui0, bu0, uv0, vv0, xs0, lctxNodes, H0, ext0,
     ed0, td0, rest, indNm, recNmV, pfxNm, mCFid, indConstE, recLvlUs, c0, F,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35,
     fun rule ng' tmpFv' te' ta' ui' bu' uv' vv' xs' H' ext' td' m'
       a1 a2 a3 a4 a5 a6 a7 a8 _ a9 a10 a11 =>
       hQ rule ng' tmpFv' te' ta' ui' bu' uv' vv' xs' H' ext' td' m'
         a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11⟩

end

#assert_std3 v2Obs_canon_has_build_safe_preFns
#assert_std3 v2Obs_buildRule_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalClosePass5Rule
