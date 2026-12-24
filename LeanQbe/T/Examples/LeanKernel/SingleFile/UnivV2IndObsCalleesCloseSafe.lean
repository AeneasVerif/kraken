/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneMemSafe
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundRec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Callees Close — Compiled `86/86` L1/L2, Total-Safety `lkV2Ind*Spec`, &
Soundness-CPS `v2Ind*Spec` Discharges (`SingleFile/UnivV2IndObsCalleesCloseSafe`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Direct `Γ1b` (`86/86`) -> `sfV2IndCanonPreEnv` Embedding
   (`v2Obs_preEnv_wired86_le_canon` & `v2Obs_canon_has_l12_wired86`):**
   lifts MR 185's `v2SimpleIndL12ExternsOk_wired86_Γ1b` (`86/86` L1 & L2 callees, `0` extern
   hyps!) and `v2PlainTc5SafeEx_of_budgetApi_Γ1b` directly into
   `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` using the existing `deps`, `api`, `hL1Le`,
   and `hB128` (`tcMemSafeDagConst 0 = sfTcSoundBudgetC 0 = 26`!).
2. **All `13` Total-Safety `lkV2Ind*Spec` Discharges (`v2Obs_canon_has_safe_preFns`):**
   discharges `lk_v2_ind_dec_arr`, `lk_v2_ind_mk_short_str`, `lk_v2_ind_mk_short_name`,
   `lk_v2_ind_check_no_mvar_fvar`, `lk_v2_ind_tc_{whnf,infer,check,ensure_sort,is_def_eq}`,
   `lk_v2_ind_mk_local_for`, `lk_v2_ind_check_positivity`, `lk_v2_ind_check_type`, and
   `lk_v2_ind_check_ctors` directly inside `sfV2IndCanonPreEnv` (`0` extern hyps!).
3. **All `8` Soundness-CPS `v2Ind*Spec Γc` Discharges (`v2Obs_canon_has_sound_preFns`):**
   discharges `v2IndTc{Whnf,Infer,Check,EnsureSort}Spec`, `v2IndCheckPositivitySpec`,
   `v2IndCheckTypeSpec`, `v2IndCheckCtorsSpec`, and `v2IndDeclareRecSpec` directly inside
   `sfV2IndCanonPreEnv` (`0` extern hyps!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe

open _root_.Std
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj
open Env.Spec Env.ProofsEnv
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundBuild UnivV2SimpleIndSoundRec
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeCheckType UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeCheckCtors
open UnivV2SimpleIndSafeTop
open UnivV2CapstoneMemSafe
open UnivV2IndObsBase UnivV2IndObsCalleesCloseEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsCalleesCloseSafe leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Private Environment-Lifting & `extendFnEnv` Helpers -/

private theorem cs_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem cs_ext_self {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, cs_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs))⟩

private theorem cs_ext_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_right hne]
  exact h xs m Q (fun _ _ _ _ => False) (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem cs_xfree_triv {as rs : List Ty} {P : Tup Val as → Mem 64 → Post rs → Prop} :
    Spec.XFree (fun xs m Q _ => P xs m Q) := fun _ _ _ _ _ h => h

private theorem cs_ext_fn_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs} (hxf : S.XFree)
    (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (fs.foldl (extendFnEnv ro Ψ) Γ).Has g S := by
  induction fs generalizing Γ with
  | nil => exact h
  | cons f fs ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ih (cs_ext_prev hxf h hnot.1) hnot.2

private theorem cs_tc5_ext_many {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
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

private theorem cs_foldFnEnv_eq_foldl (ro : RoState) (Ψ : CodeSpecEnv) (Γ : Env)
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

private theorem cs_clearCaches_mono : Env.QuotProofs.SpecMono v2TcClearCachesSpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, h1, h2, h3, h4, fun H' td' m' x1 x2 x3 x4 x5 x6 x7 =>
      hQ _ _ (hk H' td' m' x1 x2 x3 x4 x5 x6 x7)⟩

private theorem cs_syncCtxEnv_mono :
    Env.QuotProofs.SpecMono (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
  lkSfSyncCtxEnvSpec_mono cs_clearCaches_mono

private theorem cs_malloc_mono : Env.QuotProofs.SpecMono c0MheapMallocSpec :=
  fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨regs, live, R, h1, h2⟩ hQ =>
    ⟨regs, live, R, h1, fun p m' hp => hQ _ _ (h2 p m' hp)⟩

private theorem cs_tcInit_mono : Env.QuotProofs.SpecMono sfTcInitSpec :=
  fun ⟨_, _, _, _, _, _, ⟨⟩⟩ _ _ _ _ _
    ⟨a, b, c, d, e, f, g, h1, i, j, k, l, n, o, p, q, r, s, F, hm, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h1, i, j, k, l, n, o, p, q, r, s, F, hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem cs_inc_mono : Env.QuotProofs.SpecMono lkIncSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q1 Q2 _ _ h hQ; dsimp only [lkIncSpec] at h ⊢
  by_cases hs : x = 0#64 ∨ isTaggedScalar x = true
  · rw [ite_eq_left hs] at h ⊢; exact hQ _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem cs_tcDest_mono : Env.QuotProofs.SpecMono v2TcDestroySpec :=
  fun ⟨_, ⟨⟩⟩ _ _ _ _ _ ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F,
    h1, h2, h3, hk⟩ hQ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q, r, s, H, ext, R, F, h1, h2, h3,
      fun H' m' x1 x2 x3 x4 => hQ _ _ (hk H' m' x1 x2 x3 x4)⟩

private theorem cs_free_mono : Env.QuotProofs.SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, h1⟩ hQ; refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact ⟨h1.1, fun m' hm' => hQ _ _ (h1.2 m' hm')⟩
  · rw [ite_eq_right hp] at h1 ⊢; rcases h1 with ⟨cap, hlive, hreg, hk⟩
    exact ⟨cap, hlive, hreg, fun regs' m' h3 h4 => hQ _ _ (hk regs' m' h3 h4)⟩

private def cs_preFnNames : List Sym :=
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

private theorem cs_ext_l12 {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {f : Fn}
    (h : v2SimpleIndL12ExternsOk Γ) (hf : cs_preFnNames.contains f.name = true) :
    v2SimpleIndL12ExternsOk (extendFnEnv ro Ψ Γ f) := by
  have hne : ∀ s : Sym, cs_preFnNames.contains s = false → s ≠ f.name := fun s hs heq => by
    subst heq; rw [hf] at hs; cases hs
  have P : ∀ {g as rs} {S : Spec as rs}, S.XFree → Γ.Has g S →
      cs_preFnNames.contains g = false → (extendFnEnv ro Ψ Γ f).Has g S :=
    fun hxf hG hg => cs_ext_prev hxf hG (hne _ hg)
  have hSc : ∀ {g as rs} {S : Spec as rs}, (∀ xs m Q X1 X2, S xs m Q X1 → S xs m Q X2) →
      Γ.Has g S → cs_preFnNames.contains g = false → (extendFnEnv ro Ψ Γ f).Has g S :=
    fun hxf hG hg => P hxf hG hg
  rcases h with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20,
      b21, b22, b23, b24, b25, b26, b27⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
      c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩⟩
  refine ⟨⟨hSc cs_xfree_triv a1 (by decide), hSc cs_xfree_triv a2 (by decide),
      hSc cs_xfree_triv a3 (by decide), hSc cs_xfree_triv a4 (by decide),
      hSc cs_xfree_triv a5 (by decide), hSc cs_xfree_triv a6 (by decide),
      hSc (fun _ _ _ _ _ h => h) a7 (by decide), hSc cs_xfree_triv a8 (by decide),
      hSc cs_xfree_triv a9 (by decide), hSc cs_xfree_triv a10 (by decide),
      hSc cs_xfree_triv a11 (by decide), hSc cs_xfree_triv a12 (by decide),
      hSc cs_xfree_triv a13 (by decide), hSc cs_xfree_triv a14 (by decide),
      hSc cs_xfree_triv a15 (by decide), hSc cs_xfree_triv a16 (by decide),
      hSc cs_xfree_triv a17 (by decide), hSc cs_xfree_triv a18 (by decide),
      hSc cs_xfree_triv a19 (by decide), hSc cs_xfree_triv a20 (by decide),
      hSc cs_xfree_triv a21 (by decide)⟩,
    ⟨hSc cs_xfree_triv b1 (by decide), hSc cs_xfree_triv b2 (by decide),
      hSc cs_xfree_triv b3 (by decide), hSc cs_xfree_triv b4 (by decide),
      hSc cs_xfree_triv b5 (by decide), hSc cs_xfree_triv b6 (by decide),
      hSc cs_xfree_triv b7 (by decide), hSc cs_xfree_triv b8 (by decide),
      hSc cs_xfree_triv b9 (by decide), hSc cs_xfree_triv b10 (by decide),
      hSc cs_xfree_triv b11 (by decide), hSc cs_xfree_triv b12 (by decide),
      hSc cs_xfree_triv b13 (by decide), hSc cs_xfree_triv b14 (by decide),
      hSc cs_xfree_triv b15 (by decide), hSc cs_xfree_triv b16 (by decide),
      hSc cs_xfree_triv b17 (by decide), hSc cs_xfree_triv b18 (by decide),
      hSc cs_xfree_triv b19 (by decide), hSc cs_xfree_triv b20 (by decide),
      hSc cs_xfree_triv b21 (by decide), hSc cs_xfree_triv b22 (by decide),
      hSc cs_xfree_triv b23 (by decide), hSc cs_xfree_triv b24 (by decide),
      hSc cs_xfree_triv b25 (by decide), hSc cs_xfree_triv b26 (by decide),
      hSc cs_xfree_triv b27 (by decide)⟩,
    ⟨hSc cs_xfree_triv c1 (by decide), hSc cs_xfree_triv c2 (by decide),
      hSc cs_xfree_triv c3 (by decide), hSc cs_xfree_triv c4 (by decide),
      hSc cs_xfree_triv c5 (by decide), hSc cs_xfree_triv c6 (by decide),
      hSc cs_xfree_triv c7 (by decide), hSc cs_xfree_triv c8 (by decide),
      hSc cs_xfree_triv c9 (by decide), hSc cs_xfree_triv c10 (by decide),
      hSc cs_xfree_triv c11 (by decide), hSc cs_xfree_triv c12 (by decide),
      hSc cs_xfree_triv c13 (by decide), hSc cs_xfree_triv c14 (by decide),
      hSc cs_xfree_triv c15 (by decide), hSc cs_xfree_triv c16 (by decide),
      hSc cs_xfree_triv c17 (by decide), hSc cs_xfree_triv c18 (by decide),
      hSc cs_xfree_triv c19 (by decide), hSc cs_xfree_triv c20 (by decide),
      hSc cs_xfree_triv c21 (by decide), hSc cs_xfree_triv c22 (by decide),
      hSc cs_xfree_triv c23 (by decide), hSc cs_xfree_triv c24 (by decide),
      hSc cs_xfree_triv c25 (by decide), hSc cs_xfree_triv c26 (by decide),
      hSc cs_xfree_triv c27 (by decide), hSc cs_xfree_triv c28 (by decide),
      hSc cs_xfree_triv c29 (by decide), hSc cs_xfree_triv c30 (by decide)⟩,
    ⟨hSc cs_xfree_triv d1 (by decide), hSc cs_xfree_triv d2 (by decide),
      hSc cs_xfree_triv d3 (by decide), hSc cs_xfree_triv d4 (by decide),
      hSc cs_xfree_triv d5 (by decide), hSc cs_xfree_triv d6 (by decide),
      hSc cs_xfree_triv d7 (by decide), hSc cs_xfree_triv d8 (by decide)⟩⟩

private theorem cs_v2Call0_mono {Γ : Env} {fn : Sym} {as : List Ty} {xs : Tup Val as}
    {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Call0 Γ fn as xs K1 m) (hk : ∀ m', K1 m' → K2 m') :
    v2Call0 Γ fn as xs K2 m :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun r m' hp => hk m' (h2 r m' hp)⟩

private theorem cs_foldFnEnv_mono {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fs : List Fn} {Γ₁ Γ₂ : Env}, Env.le Γ₁ Γ₂ →
      Env.le (foldFnEnv ro Ψ Γ₁ fs) (foldFnEnv ro Ψ Γ₂ fs)
  | [], _, _, hle => fun g as bs xs m P E h => hle g as bs xs m P (fun _ _ _ _ => False) h
  | f :: fs, Γ₁, Γ₂, hle => by
    refine cs_foldFnEnv_mono (fs := fs) fun g as bs xs m P E h => ?_
    dsimp only [extendFnEnv] at h ⊢
    by_cases hgf : g = f.name
    · rw [ite_eq_left hgf] at h ⊢
      rcases h with ⟨ha, hr, hwp⟩
      exact ⟨ha, hr, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle
        (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right hgf] at h ⊢
      exact hle g as bs xs m P (fun _ _ _ _ => False) h

/-! ## 1. Direct `Γ1b` (`86/86`) -> `sfV2IndCanonPreEnv` Embedding -/

public section

/-- **Direct `Γ1b` (`86/86`) -> `sfV2IndCanonPreEnv` Monotonicity
(`v2Obs_preEnv_wired86_le_canon`):**
embeds MR 185's `Γ1b` + `lkSfTcEngineSccMod` environment straight into
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (`0` new hypotheses!). -/
theorem v2Obs_preEnv_wired86_le_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro)) :
    let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
    Env.le (sfV2IndPreEnv ro sfBotCodeSpec Γ2)
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  intro Γ1b Γ2
  have h1bLe : Env.le Γ1b (sfCanonΓ1bPlain L1Mod ro) := by
    unfold Γ1b sfCanonΓ1bPlain
    exact cs_foldFnEnv_mono hL1Le
  have hMemIff : ∀ g, g ∈ lkSfTcEngineSccMod.fns.map Fn.name ↔ g ∈ L2PlainMod.fns.map Fn.name := by
    intro g; constructor
    · intro hm; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map_of_mem (hL2Sub f hf)
    · intro hm; rw [deps.hL2PlainNames] at hm
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  have h2Le : Env.le Γ2 (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold Γ2 sfCanonΓ2Plain
    intro g as bs xs m P E h
    dsimp only [extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h; rw [ite_eq_left ((hMemIff g).mp hm)]
      exact deps.hSemPlainMono _ _ h1bLe g as bs xs m P (fun _ _ _ _ => False) h
    · rw [ite_eq_right hm] at h; rw [ite_eq_right (mt (hMemIff g).mpr hm)]
      exact h1bLe g as bs xs m P (fun _ _ _ _ => False) h
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv
  exact cs_foldFnEnv_mono h2Le

/-- **`86 / 86` (`100.0%`!) L1/L2 `v2SimpleIndL12ExternsOk` Directly Inside `sfV2IndCanonPreEnv`
(`v2Obs_canon_has_l12_wired86`, `0` Extern Hyps!):**
lifts ALL `86 / 86` L1 & L2 specs directly into `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`!
-/
theorem v2Obs_canon_has_l12_wired86
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    v2SimpleIndL12ExternsOk (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) := by
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hB : minFloor + tcMemSafeDagConst 0 * (128 + 1) * stepCost ≤ maxB := hB128
  let Γ1b := foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2Plain Γ1b
  have h86 := v2SimpleIndL12ExternsOk_wired86_Γ1b api ro sfBotCodeSpec hnd hB
  have hLe := v2Obs_preEnv_wired86_le_canon deps hL2Sub ro hL1Le
  have hPreEq : ∀ {g as bs} {S : Spec as bs}, S.XFree → Γ2.Has g S →
      cs_preFnNames.contains g = false →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has g S := by
    intro g as bs S hxf hG hg xs m Q X hs
    have hPre : (sfV2IndPreEnv ro sfBotCodeSpec Γ2).Has g S := by
      intro xs' m' Q' X' hs'
      unfold sfV2IndPreEnv
      have hne : sfV2IndPreFns ≠ [] := by decide
      rw [cs_foldFnEnv_eq_foldl ro sfBotCodeSpec Γ2 sfV2IndPreFns _ _ _ _ _ _ _ hne]
      exact cs_ext_fn_many hxf hG (by
        have hM : sfV2IndPreFns.map Fn.name = cs_preFnNames := rfl
        rw [hM]; exact hg) xs' m' Q' X' hs'
    exact hLe _ _ _ xs m Q X (hPre xs m Q X hs)
  rcases h86 with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20,
      b21, b22, b23, b24, b25, b26, b27⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
      c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩,
    ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩⟩
  exact ⟨⟨hPreEq cs_xfree_triv a1 (by decide), hPreEq cs_xfree_triv a2 (by decide),
      hPreEq cs_xfree_triv a3 (by decide), hPreEq cs_xfree_triv a4 (by decide),
      hPreEq cs_xfree_triv a5 (by decide), hPreEq cs_xfree_triv a6 (by decide),
      hPreEq (fun _ _ _ _ _ h => h) a7 (by decide), hPreEq cs_xfree_triv a8 (by decide),
      hPreEq cs_xfree_triv a9 (by decide), hPreEq cs_xfree_triv a10 (by decide),
      hPreEq cs_xfree_triv a11 (by decide), hPreEq cs_xfree_triv a12 (by decide),
      hPreEq cs_xfree_triv a13 (by decide), hPreEq cs_xfree_triv a14 (by decide),
      hPreEq cs_xfree_triv a15 (by decide), hPreEq cs_xfree_triv a16 (by decide),
      hPreEq cs_xfree_triv a17 (by decide), hPreEq cs_xfree_triv a18 (by decide),
      hPreEq cs_xfree_triv a19 (by decide), hPreEq cs_xfree_triv a20 (by decide),
      hPreEq cs_xfree_triv a21 (by decide)⟩,
    ⟨hPreEq cs_xfree_triv b1 (by decide), hPreEq cs_xfree_triv b2 (by decide),
      hPreEq cs_xfree_triv b3 (by decide), hPreEq cs_xfree_triv b4 (by decide),
      hPreEq cs_xfree_triv b5 (by decide), hPreEq cs_xfree_triv b6 (by decide),
      hPreEq cs_xfree_triv b7 (by decide), hPreEq cs_xfree_triv b8 (by decide),
      hPreEq cs_xfree_triv b9 (by decide), hPreEq cs_xfree_triv b10 (by decide),
      hPreEq cs_xfree_triv b11 (by decide), hPreEq cs_xfree_triv b12 (by decide),
      hPreEq cs_xfree_triv b13 (by decide), hPreEq cs_xfree_triv b14 (by decide),
      hPreEq cs_xfree_triv b15 (by decide), hPreEq cs_xfree_triv b16 (by decide),
      hPreEq cs_xfree_triv b17 (by decide), hPreEq cs_xfree_triv b18 (by decide),
      hPreEq cs_xfree_triv b19 (by decide), hPreEq cs_xfree_triv b20 (by decide),
      hPreEq cs_xfree_triv b21 (by decide), hPreEq cs_xfree_triv b22 (by decide),
      hPreEq cs_xfree_triv b23 (by decide), hPreEq cs_xfree_triv b24 (by decide),
      hPreEq cs_xfree_triv b25 (by decide), hPreEq cs_xfree_triv b26 (by decide),
      hPreEq cs_xfree_triv b27 (by decide)⟩,
    ⟨hPreEq cs_xfree_triv c1 (by decide), hPreEq cs_xfree_triv c2 (by decide),
      hPreEq cs_xfree_triv c3 (by decide), hPreEq cs_xfree_triv c4 (by decide),
      hPreEq cs_xfree_triv c5 (by decide), hPreEq cs_xfree_triv c6 (by decide),
      hPreEq cs_xfree_triv c7 (by decide), hPreEq cs_xfree_triv c8 (by decide),
      hPreEq cs_xfree_triv c9 (by decide), hPreEq cs_xfree_triv c10 (by decide),
      hPreEq cs_xfree_triv c11 (by decide), hPreEq cs_xfree_triv c12 (by decide),
      hPreEq cs_xfree_triv c13 (by decide), hPreEq cs_xfree_triv c14 (by decide),
      hPreEq cs_xfree_triv c15 (by decide), hPreEq cs_xfree_triv c16 (by decide),
      hPreEq cs_xfree_triv c17 (by decide), hPreEq cs_xfree_triv c18 (by decide),
      hPreEq cs_xfree_triv c19 (by decide), hPreEq cs_xfree_triv c20 (by decide),
      hPreEq cs_xfree_triv c21 (by decide), hPreEq cs_xfree_triv c22 (by decide),
      hPreEq cs_xfree_triv c23 (by decide), hPreEq cs_xfree_triv c24 (by decide),
      hPreEq cs_xfree_triv c25 (by decide), hPreEq cs_xfree_triv c26 (by decide),
      hPreEq cs_xfree_triv c27 (by decide), hPreEq cs_xfree_triv c28 (by decide),
      hPreEq cs_xfree_triv c29 (by decide), hPreEq cs_xfree_triv c30 (by decide)⟩,
    ⟨hPreEq cs_xfree_triv d1 (by decide), hPreEq cs_xfree_triv d2 (by decide),
      hPreEq cs_xfree_triv d3 (by decide), hPreEq cs_xfree_triv d4 (by decide),
      hPreEq cs_xfree_triv d5 (by decide), hPreEq cs_xfree_triv d6 (by decide),
      hPreEq cs_xfree_triv d7 (by decide), hPreEq cs_xfree_triv d8 (by decide)⟩⟩

/-! ## 2. All `13` Total-Safety `lkV2Ind*Spec` Discharges (`0` Extern Hyps!) -/

/-- **All `13` Compiled `SimpleInductV2` Total-Safety Pre-Function Specs
(`v2Obs_canon_has_safe_preFns`, `0` Extern Hyps!):**
discharges `lk_v2_ind_dec_arr`, `lk_v2_ind_mk_short_str`, `lk_v2_ind_mk_short_name`,
`lk_v2_ind_check_no_mvar_fvar`, `lk_v2_ind_tc_{whnf,infer,check,ensure_sort,is_def_eq}`,
`lk_v2_ind_mk_local_for`, `lk_v2_ind_check_positivity`, `lk_v2_ind_check_type`, and
`lk_v2_ind_check_ctors` directly inside `sfV2IndCanonPreEnv`! -/
theorem v2Obs_canon_has_safe_preFns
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
    Γc.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec ∧
    Γc.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec ∧
    Γc.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec ∧
    Γc.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec ∧
    Γc.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) ∧
    Γc.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool) ∧
    Γc.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool) ∧
    Γc.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool) ∧
    Γc.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool) ∧
    Γc.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec ∧
    Γc.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) ∧
    Γc.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool) ∧
    Γc.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool) := by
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
  let G26 := e G25 lk_v2_ind_check_ctors
  let suf26 : List Fn := [lk_v2_ind_declare_ind_ctors, lk_v2_ind_build_minor,
    lk_v2_ind_build_rule, lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have lift31 : ∀ {g as bs} {S : Spec as bs}, S.XFree →
      (suf26.foldl (extendFnEnv ro sfBotCodeSpec) G26).Has g S →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has g S := by
    intro g as bs S _ hG xs m Q X hs
    refine hLe _ _ _ xs m Q X ?_
    unfold sfV2IndPreEnv
    rw [cs_foldFnEnv_eq_foldl ro sfBotCodeSpec G0 sfV2IndPreFns _ _ _ _ _ _ _
      (by rw [hFnsEq]; simp)]
    rw [hFnsEq]
    exact hG xs m Q X hs
  have E : ∀ {Γ f}, v2SimpleIndL12ExternsOk Γ → cs_preFnNames.contains f.name = true →
      v2SimpleIndL12ExternsOk (e Γ f) := fun h hf => cs_ext_l12 h hf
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
  have hF1 : G1.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_tc_err_to_ad_err_wp G0 a b c _ h)
  have hF2 : G2.Has "lk_sf_v2_sync_ctx_env" (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_sync_ctx_env_wp G1 cs_clearCaches_mono
        hE1.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF3 : G3.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_alloc_tc_wp G2 cs_syncCtxEnv_mono cs_malloc_mono
        cs_tcInit_mono cs_inc_mono hF2 hE2.1.1 hE2.2.2.2.2.2.2.2.2.2.1 hE2.1.2.2.2.2.2.1 a b c _ h)
  have hF4 : G4.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_sf_v2_free_tc_wp G3 cs_tcDest_mono cs_free_mono
        hE3.2.2.2.2.2.2.2.2.2.2 hE3.1.2.1 a b c _ h)
  have hF5 : G5.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_dec_arr_wp G4 hE4.1.2.2.2.2.2.2.1 a b c _ h)
  have hF6 : G6.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_mk_short_str_wp G5 hE5.1.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF7 : G7.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_mk_short_name_wp G6 hF6 hE6.1.2.2.2.2.2.2.2.2.2.1
        hE6.1.2.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hF10 : G10.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_check_no_mvar_fvar_wp G9 hE9.1.2.2.1
        hE9.2.1.2.2.2.2.2.2.1 hE9.2.1.2.2.2.2.2.2.2.1 a b c _ h)
  have hF12 : G12.Has "lk_v2_ind_has_occ" lkV2IndHasOccSpec :=
    cs_ext_self cs_xfree_triv (fun a b c h =>
      UnivV2SimpleIndSafeBase.lk_v2_ind_has_occ_wp G11 hE11.1.2.2.1 hE11.1.1 hE11.1.2.1
        hE11.1.2.2.2.1 hE11.1.2.2.2.2.1 hE11.1.2.2.2.2.2.2.2.2.2.2.1 a b c _ h)
  have hTc12 : v2PlainTc5SafeEx G12 rt pool :=
    cs_tc5_ext_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _]) hTc5 (by decide)
  have hTc13 : v2PlainTc5SafeEx G13 rt pool := cs_tc5_ext_many (fs := [_]) hTc12 (by decide)
  have hTc14 : v2PlainTc5SafeEx G14 rt pool := cs_tc5_ext_many (fs := [_]) hTc13 (by decide)
  have hTc15 : v2PlainTc5SafeEx G15 rt pool := cs_tc5_ext_many (fs := [_]) hTc14 (by decide)
  have hTc16 : v2PlainTc5SafeEx G16 rt pool := cs_tc5_ext_many (fs := [_]) hTc15 (by decide)
  have hF1_12 : G12.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec :=
    cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _]) cs_xfree_triv hF1 (by decide)
  have hF3_12 : G12.Has "lk_sf_v2_alloc_tc" _ :=
    cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) cs_xfree_triv hF3 (by decide)
  have hF4_12 : G12.Has "lk_sf_v2_free_tc" _ :=
    cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) cs_xfree_triv hF4 (by decide)
  have hF13 : G13.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec rt pool) :=
    cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_whnf_wp G12 hF3_12 hF4_12 hF1_12
        hE12.1.2.2.2.2.2.2.1 hTc12)
  have hF14 : G14.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec rt pool) :=
    cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_infer_wp G13
        (cs_ext_prev cs_xfree_triv hF3_12 (by decide))
        (cs_ext_prev cs_xfree_triv hF4_12 (by decide))
        (cs_ext_prev cs_xfree_triv hF1_12 (by decide))
        hE13.1.2.2.2.2.2.2.1 hTc13)
  have hF15 : G15.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec rt pool) :=
    cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_check_wp G14
        (cs_ext_fn_many (fs := [_, _]) cs_xfree_triv hF3_12 (by decide))
        (cs_ext_fn_many (fs := [_, _]) cs_xfree_triv hF4_12 (by decide))
        (cs_ext_fn_many (fs := [_, _]) cs_xfree_triv hF1_12 (by decide))
        hE14.1.2.2.2.2.2.2.1 hTc14)
  have hF16 : G16.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec rt pool) :=
    cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_ensure_sort_wp G15
        (cs_ext_fn_many (fs := [_, _, _]) cs_xfree_triv hF3_12 (by decide))
        (cs_ext_fn_many (fs := [_, _, _]) cs_xfree_triv hF4_12 (by decide))
        (cs_ext_fn_many (fs := [_, _, _]) cs_xfree_triv hF1_12 (by decide))
        hE15.1.2.2.2.2.2.2.1 hTc15)
  have hF17 : G17.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec rt pool) :=
    cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeTcAdapters.lk_v2_ind_tc_is_def_eq_wp G16
        (cs_ext_fn_many (fs := [_, _, _, _]) cs_xfree_triv hF3_12 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _]) cs_xfree_triv hF4_12 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _]) cs_xfree_triv hF1_12 (by decide))
        hTc16)
  have hF18 : G18.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec := by
    obtain ⟨hRt, hEL, _, _⟩ := hE17
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, hBi, _, _, _, _, _, _, _, _, _, _, _, hMkCd, _, _,
      _, _, _⟩
    exact cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeStOps.lk_v2_ind_mk_local_for_wp G17 hRt.2.2.2.2.1 hBi hMkCd)
  have hF19 : G19.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec := by
    obtain ⟨hRt, hEL, _, _⟩ := hE18
    rcases hRt with ⟨_, _, hSc, hTag, hGet, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEqv, _⟩
    exact cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafePos.lk_v2_ind_is_valid_app_wp G18 hSc hTag hGet hEqv
        (cs_ext_fn_many (fs := [_, _, _, _, _, _]) cs_xfree_triv hF12 (by decide)))
  have hF20 : G20.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec rt pool) := by
    obtain ⟨hRt, hEL, _, _⟩ := hE19
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _⟩
    rcases hEL with ⟨_, _, _, _, _, _, _, _, _, _, _, hInst, _⟩
    exact cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafePos.lk_v2_ind_check_positivity_wp G19 hInc hDec hTag hGet
        (cs_ext_fn_many (fs := [_, _, _, _, _, _]) cs_xfree_triv hF13 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _]) cs_xfree_triv hF12 (by decide))
        (cs_ext_prev cs_xfree_triv hF18 (by decide)) hInst hF19)
  have hF24 : G24.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec rt pool) := by
    obtain ⟨hRt, hEL, _, hET⟩ := hE23
    rcases hRt with ⟨_, _, _, hTag, hGet, hInc, hDec, _, _, _, _, _, _, _, _, hMkRec, _⟩
    rcases hEL with ⟨_, _, hLp2L, _, hNz, _, _, _, hLoose, _, hStruct, hInst, _, _, _, hMkC, _⟩
    rcases hET with ⟨hCont, _⟩
    exact cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeCheckType.lk_v2_ind_check_type_wp G23 hCont hMkRec hStruct hLoose
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _])
          cs_xfree_triv hF10 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) cs_xfree_triv hF15 (by decide))
        hDec hLp2L
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _]) cs_xfree_triv hF13 (by decide))
        hTag (cs_ext_fn_many (fs := [_, _, _, _, _]) cs_xfree_triv hF18 (by decide))
        hGet hInst hInc
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _]) cs_xfree_triv hF16 (by decide))
        hNz hMkC)
  have hF26 : G26.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec rt pool) := by
    obtain ⟨hRt, hEL, hDC, hET⟩ := hE25
    rcases hRt with ⟨_, _, hScal, hTag, hGet, hInc, hDec, _, _, _, hNEq, _⟩
    rcases hEL with ⟨_, _, _, hGeq, _, hNormZ, _, _, hLoose, _, hStruct, hInst, _, _, _, _, _, _, _,
      _, hLctxTy, _⟩
    rcases hDC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hCnm, hCty, _, _, hCval, hAx, _, _, _,
      _, _, _, _, hCiAx, _⟩
    rcases hET with ⟨hCont, _, hAdd, hEr, _⟩
    exact cs_ext_self cs_xfree_triv
      (UnivV2SimpleIndSafeCheckCtors.lk_v2_ind_check_ctors_wp G25 hInc hDec hCval hAx hCiAx hAdd
        hEr hCont hScal hGet hCnm hCty hNEq hStruct hLoose
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
          cs_xfree_triv hF10 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _]) cs_xfree_triv hF15 (by decide))
        hTag hLctxTy
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _]) cs_xfree_triv hF17 (by decide))
        hInst
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _]) cs_xfree_triv hF14 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _]) cs_xfree_triv hF16 (by decide))
        hGeq hNormZ
        (cs_ext_fn_many (fs := [_, _, _, _, _]) cs_xfree_triv hF20 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _, _, _, _]) cs_xfree_triv hF18 (by decide))
        (cs_ext_fn_many (fs := [_, _, _, _, _, _]) cs_xfree_triv hF19 (by decide)))
  refine ⟨
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _]) cs_xfree_triv hF5 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _]) cs_xfree_triv hF6 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _]) cs_xfree_triv hF7 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _]) cs_xfree_triv hF10 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _]) cs_xfree_triv hF13 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      cs_xfree_triv hF14 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      cs_xfree_triv hF15 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _])
      cs_xfree_triv hF16 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _, _])
      cs_xfree_triv hF17 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _, _, _])
      cs_xfree_triv hF18 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _, _, _, _, _])
      cs_xfree_triv hF20 (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := [_, _, _, _, _, _, _]) cs_xfree_triv hF24
      (by decide)),
    lift31 cs_xfree_triv (cs_ext_fn_many (fs := suf26) cs_xfree_triv hF26 (by decide))⟩

end

/-! ## 3. Private Restriction Lemmas for the `8` Soundness-CPS `v2Ind*Spec Γc` Specs -/

private theorem cs_preEnv_has_of_split {ro : RoState} {Γbase : Env} (hx : EnvXFree Γbase)
    {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hsp : sfV2IndPreFns = pre ++ f :: post)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro sfBotCodeSpec Γbase pre) f.body xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (sfV2IndPreEnv ro sfBotCodeSpec Γbase).Has f.name S := by
  have hnd31 : (sfV2IndPreFns.map Fn.name).Nodup := by
    have hnd := lkSfV2SimpleInd_names_nodup
    rw [sfV2Ind_split32_eq, List.map_append, List.nodup_append] at hnd; exact hnd.1
  have hnp : f.name ∉ post.map Fn.name := by
    rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd31
    exact (List.nodup_cons.mp hnd31.2.1).1
  unfold sfV2IndPreEnv; rw [hsp]
  exact foldFnEnv_has_of_funcWp_split (f := f) hx hnp hwp hxf

private theorem cs_ag_of_disj {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {pre post : List Fn} {f : Fn} {callees : List Sym}
    (hsp : sfV2IndPreFns = pre ++ f :: post)
    (hdisj : (callees.all fun g => !((f :: post).map Fn.name).contains g) = true) :
    ∀ g ∈ callees, ∀ as bs xs m P E,
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro g as bs xs m P E →
      foldFnEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) pre
        g as bs xs m P E := by
  have hx2 : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  intro g hg as bs xs m P E h
  have hnin : g ∉ (f :: post).map Fn.name := by
    have hc := List.all_eq_true.mp hdisj g hg; simp only [Bool.not_eq_true'] at hc
    intro hm; have ht := List.contains_iff_mem.mpr hm; rw [ht] at hc; cases hc
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv at h
  rw [hsp, foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h

private theorem cs_tcExprWrap_restrict {Γ1 Γ2 : Env} {as : List Ty} {tcFn : Sym}
    {mkArgs : BitVec 64 → Tup Val as} {errFallback : BitVec 32}
    (hAg : ∀ g ∈ (["lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc", "lk_sf_v2_tc_err_to_ad_err",
        "lk_dec", tcFn] : List Sym),
      ∀ a b xs m P E, Γ1 g a b xs m P E → Γ2 g a b xs m P E)
    {st : BitVec 64} {Q : Post [i64]} {m : Mem 64}
    (h : v2IndTcExprWrapSpec Γ1 tcFn mkArgs errFallback st Q m) :
    v2IndTcExprWrapSpec Γ2 tcFn mkArgs errFallback st Q m := by
  have cG : ∀ {fn a b xs m0 K}, fn ∈ (["lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
      "lk_sf_v2_tc_err_to_ad_err", "lk_dec", tcFn] : List Sym) →
      v2Call Γ1 fn a b xs K m0 → v2Call Γ2 fn a b xs K m0 :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c1 : ∀ {fn a r xs m0 K}, fn ∈ (["lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
      "lk_sf_v2_tc_err_to_ad_err", "lk_dec", tcFn] : List Sym) →
      v2Call1 Γ1 fn a r xs K m0 → v2Call1 Γ2 fn a r xs K m0 :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn a xs m0 K}, fn ∈ (["lk_sf_v2_alloc_tc", "lk_sf_v2_free_tc",
      "lk_sf_v2_tc_err_to_ad_err", "lk_dec", tcFn] : List Sym) →
      v2Call0 Γ1 fn a xs K m0 → v2Call0 Γ2 fn a xs K m0 :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  unfold v2IndTcExprWrapSpec at h ⊢
  refine v2Wr32_mono h fun _ h0 => v2Rd64_mono h0 fun _ _ h1 =>
    v2Call1_mono (c1 (by simp) h1) fun tc _ h2 => ?_
  by_cases htc : tc = 0#64
  · rw [ite_eq_left htc] at h2 ⊢; exact h2
  · rw [ite_eq_right htc] at h2 ⊢
    refine v2Call1_mono (c1 (by simp) h2) fun r _ h3 => v2Rd32_mono h3 fun te _ h4 =>
      cs_v2Call0_mono (c0 (by simp) h4) fun _ h5 => ?_
    unfold v2IndTcExprTail at h5 ⊢
    by_cases herr : r = 0#64 ∨ te ≠ 0#32
    · rw [ite_eq_left herr] at h5 ⊢
      have hTail : ∀ {m0},
          (if te ≠ 0#32 then v2Call1 Γ1 "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
            (fun ad => v2Wr32 (st + 164#64) ad (Q (0#64, ()))) m0
           else v2Wr32 (st + 164#64) errFallback (Q (0#64, ())) m0) →
          (if te ≠ 0#32 then v2Call1 Γ2 "lk_sf_v2_tc_err_to_ad_err" [i32] i32 (te, ())
            (fun ad => v2Wr32 (st + 164#64) ad (Q (0#64, ()))) m0
           else v2Wr32 (st + 164#64) errFallback (Q (0#64, ())) m0) := fun ht => by
        by_cases hte : te ≠ 0#32
        · rw [ite_eq_left hte] at ht ⊢; exact c1 (by simp) ht
        · rw [ite_eq_right hte] at ht ⊢; exact ht
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0] at h5 ⊢; exact hTail h5
      · rw [ite_eq_right hr0] at h5 ⊢
        exact v2Rd64_mono h5 fun _ _ h6 => v2Call_mono (cG (by simp) h6) fun _ _ h7 => hTail h7
    · rw [ite_eq_right herr] at h5 ⊢; exact h5

private def cs_posCallees : List Sym :=
  ["lk_inc", "lk_dec", "lk_v2_ind_tc_whnf", "lk_v2_ind_has_occ", "lk_obj_tag", "lk_ctor_get",
   "lk_v2_ind_mk_local_for", "lk_expr_instantiate1", "lk_v2_ind_is_valid_app"]

private theorem cs_posSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ cs_posCallees, ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndCheckPositivitySpec Γ1 xs m Q X → v2IndCheckPositivitySpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ cs_posCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c1 : ∀ {fn as r xs m K}, fn ∈ cs_posCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn as xs m K}, fn ∈ cs_posCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hTail : ∀ {st rt sh sn Q cur steps rc m},
      v2IndPosTail Γ1 st rt sh sn Q cur steps rc m →
      v2IndPosTail Γ2 st rt sh sn Q cur steps rc m := by
    intro st rt sh sn Q cur steps rc m h; unfold v2IndPosTail at h ⊢
    let rc1 : BitVec 32 := if ¬ (steps.ult 256#64 = true) ∧ rc = 0#32 then 13#32 else rc
    have hR : ∀ {m1}, v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
        (v2Wr64 (st + 176#64) sn (v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
          (fun _ => Q (rc1, ()))))) m1 →
        v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
        (v2Wr64 (st + 176#64) sn (v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
          (fun _ => Q (rc1, ()))))) m1 :=
      fun hr => v2Rd64_mono hr fun _ _ h1 => v2Wr64_mono h1 fun _ h2 =>
        v2Wr64_mono h2 fun _ h3 => cG (by decide) h3
    by_cases hc : cur ≠ 0#64
    · rw [ite_eq_left hc] at h ⊢; exact v2Call_mono (cG (by decide) h) fun _ _ h1 => hR h1
    · rw [ite_eq_right hc] at h ⊢; exact hR h
  have hLp : ∀ {st rt onD1 onD2 k cur steps rc m},
      (∀ c s r m', onD1 c s r m' → onD2 c s r m') →
      v2IndPosLoop Γ1 st rt onD1 k cur steps rc m →
      v2IndPosLoop Γ2 st rt onD2 k cur steps rc m := by
    intro st rt onD1 onD2 k; induction k with
    | zero => intro c s r m hD ⟨h1, h2⟩; exact ⟨h1, hD _ _ _ _ h2⟩
    | succ n ih =>
      intro cur steps rc m hD h; dsimp only [v2IndPosLoop] at h ⊢
      by_cases hu : steps.ult 256#64 = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Call1_mono (c1 (by decide) h) fun w _ h1 =>
          v2Call_mono (cG (by decide) h1) fun _ _ h2 => ?_
        by_cases hw : w = 0#64
        · rw [ite_eq_left hw] at h2 ⊢; exact v2Rd32_mono h2 fun _ _ h3 => hD _ _ _ _ h3
        · rw [ite_eq_right hw] at h2 ⊢
          refine v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
            v2Call1_mono (c1 (by decide) h4) fun ho _ h5 => ?_
          by_cases h2' : ho = 2#32
          · rw [ite_eq_left h2'] at h5 ⊢; exact hD _ _ _ _ h5
          · rw [ite_eq_right h2'] at h5 ⊢
            by_cases h0' : ho = 0#32
            · rw [ite_eq_left h0'] at h5 ⊢; exact hD _ _ _ _ h5
            · rw [ite_eq_right h0'] at h5 ⊢
              refine v2Call1_mono (c1 (by decide) h5) fun tag _ h6 => ?_
              by_cases ht7 : tag = 7#32
              · rw [ite_eq_left ht7] at h6 ⊢
                refine v2Rd64_mono h6 fun _ _ h7 => v2Rd64_mono h7 fun _ _ h8 =>
                  v2Call1_mono (c1 (by decide) h8) fun _ _ h9 =>
                    v2Call1_mono (c1 (by decide) h9) fun dho _ h10 => ?_
                by_cases hd2 : dho = 2#32
                · rw [ite_eq_left hd2] at h10 ⊢; exact hD _ _ _ _ h10
                · rw [ite_eq_right hd2] at h10 ⊢
                  by_cases hd0 : dho ≠ 0#32
                  · rw [ite_eq_left hd0] at h10 ⊢; exact hD _ _ _ _ h10
                  · rw [ite_eq_right hd0] at h10 ⊢
                    refine v2Call1_mono (c1 (by decide) h10) fun loc _ h11 => ?_
                    by_cases hl0 : loc = 0#64
                    · rw [ite_eq_left hl0] at h11 ⊢; exact hD _ _ _ _ h11
                    · rw [ite_eq_right hl0] at h11 ⊢
                      refine v2Call1_mono (c1 (by decide) h11) fun _ _ h12 =>
                        v2Call1_mono (c1 (by decide) h12) fun nxt _ h13 =>
                          v2Call_mono (cG (by decide) h13) fun _ _ h14 =>
                            v2Call_mono (cG (by decide) h14) fun _ _ h15 => ?_
                      by_cases hnx : nxt = 0#64
                      · rw [ite_eq_left hnx] at h15 ⊢; exact hD _ _ _ _ h15
                      · rw [ite_eq_right hnx] at h15 ⊢; exact ih hD h15
              · rw [ite_eq_right ht7] at h6 ⊢
                exact v2Call1_mono (c1 (by decide) h6) fun _ _ h7 => hD _ _ _ _ h7
      · rw [ite_eq_right hu] at h ⊢; exact hD _ _ _ _ h
  rintro ⟨st, t, ⟨⟩⟩ m Q _ h; dsimp only [v2IndCheckPositivitySpec] at h ⊢
  exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
    cs_v2Call0_mono (c0 (by decide) h3) fun _ h4 =>
      cs_v2Call0_mono (c0 (by decide) h4) fun _ ⟨k, hk⟩ => ⟨k, hLp (fun _ _ _ _ => hTail) hk⟩

private def cs_checkTypeCallees : List Sym :=
  ["lk_env_contains", "lk_mk_rec_name", "lk_expr_check_structural", "lk_expr_has_loose_bvars",
   "lk_v2_ind_check_no_mvar_fvar", "lk_v2_ind_tc_check", "lk_dec", "lk_level_lparams_to_levels",
   "lk_v2_ind_tc_whnf", "lk_obj_tag", "lk_v2_ind_mk_local_for", "lk_ctor_get",
   "lk_expr_instantiate1", "lk_inc", "lk_v2_ind_tc_ensure_sort", "lk_level_is_never_zero",
   "lk_expr_mk_const"]

private theorem cs_checkTypeSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ cs_checkTypeCallees, ∀ as bs xs m P E,
      Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndCheckTypeSpec Γ1 xs m Q X → v2IndCheckTypeSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ cs_checkTypeCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c1 : ∀ {fn as r xs m K}, fn ∈ cs_checkTypeCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn as xs m K}, fn ∈ cs_checkTypeCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hFin : ∀ {st rt nidx rc2 Q m},
      v2IndCheckTypeFinish Γ1 st rt nidx rc2 Q m → v2IndCheckTypeFinish Γ2 st rt nidx rc2 Q m := by
    intro st rt nidx rc2 Q m h; unfold v2IndCheckTypeFinish at h ⊢
    by_cases hr : rc2 ≠ 0#32
    · rw [ite_eq_left hr] at h ⊢; exact h
    · rw [ite_eq_right hr] at h ⊢
      refine v2Wr64_mono h fun _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        cs_v2Call0_mono (c0 (by decide) h2) fun _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
          cs_v2Call0_mono (c0 (by decide) h4) fun _ h5 => v2Rd64_mono h5 fun _ _ h6 =>
            v2Rd64_mono h6 fun _ _ h7 => v2Call1_mono (c1 (by decide) h7) fun ic _ h8 => ?_
      by_cases hic : ic = 0#64
      · rw [ite_eq_left hic] at h8 ⊢; exact h8
      · rw [ite_eq_right hic] at h8 ⊢; exact h8
  have hTail : ∀ {st rt Q cur i nidx sh sn hs rc0 m},
      v2IndCheckTypeTail Γ1 st rt Q cur i nidx sh sn hs rc0 m →
      v2IndCheckTypeTail Γ2 st rt Q cur i nidx sh sn hs rc0 m := by
    intro st rt Q cur i nidx sh sn hs rc0 m h; unfold v2IndCheckTypeTail at h ⊢
    let afterSort1 : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterDec : Mem 64 → Prop := fun m3 =>
        if hs ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
          (v2Wr64 (st + 176#64) sn (v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ => v2IndCheckTypeFinish Γ1 st rt nidx rc2 Q)))) m3
        else v2IndCheckTypeFinish Γ1 st rt nidx rc2 Q m3
      if cur ≠ 0#64 then v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    let afterSort2 : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterDec : Mem 64 → Prop := fun m3 =>
        if hs ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
          (v2Wr64 (st + 176#64) sn (v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ => v2IndCheckTypeFinish Γ2 st rt nidx rc2 Q)))) m3
        else v2IndCheckTypeFinish Γ2 st rt nidx rc2 Q m3
      if cur ≠ 0#64 then v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    have hAfterSort : ∀ {rc2 m2}, afterSort1 rc2 m2 → afterSort2 rc2 m2 := by
      intro rc2 m2 hs0
      have hDec : ∀ {m3}, (if hs ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64)
            sh (v2Wr64 (st + 176#64) sn (v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
              (fun _ => v2IndCheckTypeFinish Γ1 st rt nidx rc2 Q)))) m3
          else v2IndCheckTypeFinish Γ1 st rt nidx rc2 Q m3) →
          (if hs ≠ 0#32 then v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
            (v2Wr64 (st + 176#64) sn (v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
              (fun _ => v2IndCheckTypeFinish Γ2 st rt nidx rc2 Q)))) m3
          else v2IndCheckTypeFinish Γ2 st rt nidx rc2 Q m3) := fun hd => by
        by_cases hhs : hs ≠ 0#32
        · rw [ite_eq_left hhs] at hd ⊢
          exact v2Rd64_mono hd fun _ _ h1 => v2Wr64_mono h1 fun _ h2 => v2Wr64_mono h2 fun _ h3 =>
            v2Call_mono (cG (by decide) h3) fun _ _ h4 => hFin h4
        · rw [ite_eq_right hhs] at hd ⊢; exact hFin hd
      dsimp only [afterSort1, afterSort2] at hs0 ⊢
      by_cases hc : cur ≠ 0#64
      · rw [ite_eq_left hc] at hs0 ⊢; exact v2Call_mono (cG (by decide) hs0) fun _ _ h1 => hDec h1
      · rw [ite_eq_right hc] at hs0 ⊢; exact hDec hs0
    have hAfterRc : ∀ {rc1 m1},
        (if rc1 = 0#32 then
          v2Call1 Γ1 "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ()) (fun se m2 =>
            if se = 0#64 then v2Rd32 (st + 164#64) (fun te => afterSort1 te) m2
            else v2Call1 Γ1 "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl m3 =>
              v2Call0 Γ1 "lk_inc" [i64] (rl, ()) (fun m4 =>
                v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, se, ()) (fun _ m5 =>
                  v2Wr64 (st + 112#64) rl (fun m6 =>
                    v2Call1 Γ1 "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m7 =>
                      if nz = 2#32 then afterSort1 15#32 m7
                      else v2Wr32 (st + 136#64) nz (afterSort1 0#32) m7) m6) m5) m4) m3) m2) m1
        else afterSort1 rc1 m1) →
        (if rc1 = 0#32 then
          v2Call1 Γ2 "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, cur, ()) (fun se m2 =>
            if se = 0#64 then v2Rd32 (st + 164#64) (fun te => afterSort2 te) m2
            else v2Call1 Γ2 "lk_ctor_get" [i64, i32] i64 (se, 0#32, ()) (fun rl m3 =>
              v2Call0 Γ2 "lk_inc" [i64] (rl, ()) (fun m4 =>
                v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, se, ()) (fun _ m5 =>
                  v2Wr64 (st + 112#64) rl (fun m6 =>
                    v2Call1 Γ2 "lk_level_is_never_zero" [i64, i64] i32 (rt, rl, ()) (fun nz m7 =>
                      if nz = 2#32 then afterSort2 15#32 m7
                      else v2Wr32 (st + 136#64) nz (afterSort2 0#32) m7) m6) m5) m4) m3) m2) m1
        else afterSort2 rc1 m1) := fun {rc1 m1} hr => by
      by_cases h1 : rc1 = 0#32
      · rw [ite_eq_left h1] at hr ⊢
        refine v2Call1_mono (c1 (by decide) hr) fun se _ h2 => ?_
        by_cases hse : se = 0#64
        · rw [ite_eq_left hse] at h2 ⊢; exact v2Rd32_mono h2 fun _ _ h3 => hAfterSort h3
        · rw [ite_eq_right hse] at h2 ⊢
          refine v2Call1_mono (c1 (by decide) h2) fun _ _ h3 =>
            cs_v2Call0_mono (c0 (by decide) h3) fun _ h4 =>
              v2Call_mono (cG (by decide) h4) fun _ _ h5 =>
                v2Wr64_mono h5 fun _ h6 => v2Call1_mono (c1 (by decide) h6) fun nz _ h7 => ?_
          by_cases hnz : nz = 2#32
          · rw [ite_eq_left hnz] at h7 ⊢; exact hAfterSort h7
          · rw [ite_eq_right hnz] at h7 ⊢; exact v2Wr32_mono h7 fun _ h8 => hAfterSort h8
      · rw [ite_eq_right h1] at hr ⊢; exact hAfterSort hr
    by_cases h0 : rc0 = 0#32
    · rw [ite_eq_left h0] at h ⊢
      refine v2Rd64_mono h fun np _ h1 => ?_
      by_cases hne : i ≠ np
      · rw [ite_eq_left hne] at h1 ⊢; exact hAfterRc h1
      · rw [ite_eq_right hne] at h1 ⊢; exact hAfterRc h1
    · rw [ite_eq_right h0] at h ⊢; exact hAfterRc h
  have hLp : ∀ {st rt onD1 onD2 k cur i nidx sh sn hs m},
      (∀ c i' n' s1 s2 h' r' m', onD1 c i' n' s1 s2 h' r' m' → onD2 c i' n' s1 s2 h' r' m') →
      v2IndCheckTypeLoop Γ1 st rt onD1 k cur i nidx sh sn hs m →
      v2IndCheckTypeLoop Γ2 st rt onD2 k cur i nidx sh sn hs m := by
    intro st rt onD1 onD2 k; induction k with
    | zero =>
      intro cur i nidx sh sn hs m hD h; dsimp only [v2IndCheckTypeLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ _ _ _ _ _ _ h2⟩
    | succ n ih =>
      intro cur i nidx sh sn hs m hD h; dsimp only [v2IndCheckTypeLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun tag _ h1 => ?_
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7] at h1 ⊢
        refine v2Rd64_mono h1 fun np _ h2 => ?_
        by_cases hu : i.ult np = true
        · rw [ite_eq_left hu] at h2 ⊢
          refine v2Call1_mono (c1 (by decide) h2) fun pfv _ h3 => ?_
          by_cases hp0 : pfv = 0#64
          · rw [ite_eq_left hp0] at h3 ⊢; exact hD _ _ _ _ _ _ _ _ h3
          · rw [ite_eq_right hp0] at h3 ⊢
            refine v2Wr64_mono h3 fun _ h4 => v2Wr64_mono h4 fun _ h5 =>
              v2Call1_mono (c1 (by decide) h5) fun _ _ h6 =>
                v2Call1_mono (c1 (by decide) h6) fun inst _ h7 =>
                  v2Call_mono (cG (by decide) h7) fun _ _ h8 => ?_
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at h8 ⊢; exact hD _ _ _ _ _ _ _ _ h8
            · rw [ite_eq_right hi0] at h8 ⊢
              refine v2Call1_mono (c1 (by decide) h8) fun cur' _ h9 =>
                v2Call_mono (cG (by decide) h9) fun _ _ h10 => ?_
              by_cases hc0 : cur' = 0#64
              · rw [ite_eq_left hc0] at h10 ⊢; exact v2Rd32_mono h10 fun _ _ h11 =>
                  hD _ _ _ _ _ _ _ _ h11
              · rw [ite_eq_right hc0] at h10 ⊢; exact ih hD h10
        · rw [ite_eq_right hu] at h2 ⊢
          have hAS : ∀ {sh1 sn1 hs1 m3},
              (if ¬ (nidx.ult 16#64 = true) then onD1 cur i nidx sh1 sn1 hs1 13#32 m3
               else v2Call1 Γ1 "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun lfv m4 =>
                 if lfv = 0#64 then onD1 cur i nidx sh1 sn1 hs1 15#32 m4
                 else v2Call1 Γ1 "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
                   v2Call1 Γ1 "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
                     (fun inst m6 =>
                       v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
                         v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                           if inst = 0#64 then onD1 0#64 i nidx sh1 sn1 hs1 15#32 m8
                           else v2Call1 Γ1 "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                             (fun cur' m9 =>
                               v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                                 if cur' = 0#64 then
                                   v2Rd32 (st + 164#64) (fun te =>
                                     onD1 0#64 i nidx sh1 sn1 hs1 te) m10
                                 else v2IndCheckTypeLoop Γ1 st rt onD1 n cur' i (nidx + 1#64)
                                   sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) m3) →
              (if ¬ (nidx.ult 16#64 = true) then onD2 cur i nidx sh1 sn1 hs1 13#32 m3
               else v2Call1 Γ2 "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun lfv m4 =>
                 if lfv = 0#64 then onD2 cur i nidx sh1 sn1 hs1 15#32 m4
                 else v2Call1 Γ2 "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
                   v2Call1 Γ2 "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ())
                     (fun inst m6 =>
                       v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
                         v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
                           if inst = 0#64 then onD2 0#64 i nidx sh1 sn1 hs1 15#32 m8
                           else v2Call1 Γ2 "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                             (fun cur' m9 =>
                               v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                                 if cur' = 0#64 then
                                   v2Rd32 (st + 164#64) (fun te =>
                                     onD2 0#64 i nidx sh1 sn1 hs1 te) m10
                                 else v2IndCheckTypeLoop Γ2 st rt onD2 n cur' i (nidx + 1#64)
                                   sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) m3) :=
            fun {sh1 sn1 hs1 m3} h3 => by
            by_cases hlt : ¬ (nidx.ult 16#64 = true)
            · rw [ite_eq_left hlt] at h3 ⊢; exact hD _ _ _ _ _ _ _ _ h3
            · rw [ite_eq_right hlt] at h3 ⊢
              refine v2Call1_mono (c1 (by decide) h3) fun lfv _ h4 => ?_
              by_cases hl0 : lfv = 0#64
              · rw [ite_eq_left hl0] at h4 ⊢; exact hD _ _ _ _ _ _ _ _ h4
              · rw [ite_eq_right hl0] at h4 ⊢
                refine v2Call1_mono (c1 (by decide) h4) fun _ _ h5 =>
                  v2Call1_mono (c1 (by decide) h5) fun inst _ h6 =>
                    v2Call_mono (cG (by decide) h6) fun _ _ h7 =>
                      v2Call_mono (cG (by decide) h7) fun _ _ h8 => ?_
                by_cases hi0 : inst = 0#64
                · rw [ite_eq_left hi0] at h8 ⊢; exact hD _ _ _ _ _ _ _ _ h8
                · rw [ite_eq_right hi0] at h8 ⊢
                  refine v2Call1_mono (c1 (by decide) h8) fun cur' _ h9 =>
                    v2Call_mono (cG (by decide) h9) fun _ _ h10 => ?_
                  by_cases hc0 : cur' = 0#64
                  · rw [ite_eq_left hc0] at h10 ⊢; exact v2Rd32_mono h10 fun _ _ h11 =>
                      hD _ _ _ _ _ _ _ _ h11
                  · rw [ite_eq_right hc0] at h10 ⊢; exact ih hD h10
          by_cases hhs : hs = 0#32
          · rw [ite_eq_left hhs] at h2 ⊢
            exact v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
              cs_v2Call0_mono (c0 (by decide) h4) fun _ h5 => hAS h5
          · rw [ite_eq_right hhs] at h2 ⊢; exact hAS h2
      · rw [ite_eq_right ht7] at h1 ⊢; exact hD _ _ _ _ _ _ _ _ h1
  rintro ⟨st, ⟨⟩⟩ m Q _ h; dsimp only [v2IndCheckTypeSpec] at h ⊢
  refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
    v2Rd64_mono h3 fun _ _ h4 => v2Call1_mono (c1 (by decide) h4) fun c0' _ h5 => ?_
  by_cases hc0 : c0' ≠ 0#32
  · rw [ite_eq_left hc0] at h5 ⊢; exact h5
  · rw [ite_eq_right hc0] at h5 ⊢
    refine v2Rd64_mono h5 fun _ _ h6 => v2Call1_mono (c1 (by decide) h6) fun rnm _ h7 => ?_
    by_cases hr0 : rnm = 0#64
    · rw [ite_eq_left hr0] at h7 ⊢; exact h7
    · rw [ite_eq_right hr0] at h7 ⊢
      refine v2Wr64_mono h7 fun _ h8 => v2Rd64_mono h8 fun _ _ h9 => v2Rd64_mono h9 fun _ _ h10 =>
        v2Call1_mono (c1 (by decide) h10) fun c1' _ h11 => ?_
      by_cases hc1 : c1' ≠ 0#32
      · rw [ite_eq_left hc1] at h11 ⊢; exact h11
      · rw [ite_eq_right hc1] at h11 ⊢
        refine v2Rd64_mono h11 fun _ _ h12 => v2Call1_mono (c1 (by decide) h12) fun sr _ h13 => ?_
        by_cases hsr : sr ≠ 0#32
        · rw [ite_eq_left hsr] at h13 ⊢; exact h13
        · rw [ite_eq_right hsr] at h13 ⊢
          refine v2Rd64_mono h13 fun _ _ h14 => v2Call1_mono (c1 (by decide) h14) fun lb _ h15 => ?_
          by_cases hlb : lb ≠ 0#32
          · rw [ite_eq_left hlb] at h15 ⊢; exact h15
          · rw [ite_eq_right hlb] at h15 ⊢
            refine v2Rd64_mono h15 fun _ _ h16 =>
              v2Call1_mono (c1 (by decide) h16) fun nf _ h17 => ?_
            by_cases hnf : nf ≠ 0#32
            · rw [ite_eq_left hnf] at h17 ⊢; exact h17
            · rw [ite_eq_right hnf] at h17 ⊢
              refine v2Rd64_mono h17 fun _ _ h18 => v2Rd64_mono h18 fun _ _ h19 =>
                v2Call1_mono (c1 (by decide) h19) fun chk _ h20 => ?_
              by_cases hchk : chk = 0#64
              · rw [ite_eq_left hchk] at h20 ⊢; exact h20
              · rw [ite_eq_right hchk] at h20 ⊢
                refine v2Call_mono (cG (by decide) h20) fun _ _ h21 =>
                  v2Rd64_mono h21 fun _ _ h22 =>
                    v2Call1_mono (c1 (by decide) h22) fun lvls _ h23 => ?_
                by_cases hlv : lvls = 0#64
                · rw [ite_eq_left hlv] at h23 ⊢; exact h23
                · rw [ite_eq_right hlv] at h23 ⊢
                  refine v2Wr64_mono h23 fun _ h24 => v2Rd64_mono h24 fun _ _ h25 =>
                    v2Call1_mono (c1 (by decide) h25) fun cur0 _ h26 => ?_
                  by_cases hcu : cur0 = 0#64
                  · rw [ite_eq_left hcu] at h26 ⊢; exact h26
                  · rw [ite_eq_right hcu] at h26 ⊢
                    rcases h26 with ⟨k, hk⟩
                    exact ⟨k, hLp (fun _ _ _ _ _ _ _ _ => hTail) hk⟩

private def cs_checkCtorsCallees : List Sym :=
  ["lk_inc", "lk_dec", "lk_cval_mk", "lk_ax_val_mk", "lk_cinfo_mk_ax", "lk_env_add_const",
   "lk_env_erase", "lk_env_contains", "lk_is_scalar", "lk_ctor_get", "lk_ctor_decl_name",
   "lk_ctor_decl_type", "lk_name_eq", "lk_expr_check_structural", "lk_expr_has_loose_bvars",
   "lk_v2_ind_check_no_mvar_fvar", "lk_v2_ind_tc_check", "lk_obj_tag", "lk_lctx_get_type",
   "lk_v2_ind_tc_is_def_eq", "lk_expr_instantiate1", "lk_v2_ind_tc_infer",
   "lk_v2_ind_tc_ensure_sort", "lk_level_is_geq", "lk_level_normalizes_to_zero",
   "lk_v2_ind_check_positivity", "lk_v2_ind_mk_local_for", "lk_v2_ind_is_valid_app"]

private theorem cs_checkCtorsSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ cs_checkCtorsCallees, ∀ as bs xs m P E,
      Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndCheckCtorsSpec Γ1 xs m Q X → v2IndCheckCtorsSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ cs_checkCtorsCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c1 : ∀ {fn as r xs m K}, fn ∈ cs_checkCtorsCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn as xs m K}, fn ∈ cs_checkCtorsCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hDup : ∀ {st sn cnm onD1 onD2 k sj m}, (∀ r m', onD1 r m' → onD2 r m') →
      v2IndCtorDupLoop Γ1 st sn cnm onD1 k sj m → v2IndCtorDupLoop Γ2 st sn cnm onD2 k sj m := by
    intro st sn cnm onD1 onD2 k; induction k with
    | zero => intro sj m hD ⟨h1, h2⟩; exact ⟨h1, hD _ _ h2⟩
    | succ n ih =>
      intro sj m hD h; dsimp only [v2IndCtorDupLoop] at h ⊢
      by_cases hu : sj.ult sn = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
          v2Call1_mono (c1 (by decide) h2) fun eq _ h3 => ?_
        by_cases he : eq ≠ 0#32
        · rw [ite_eq_left he] at h3 ⊢; exact hD _ _ h3
        · rw [ite_eq_right he] at h3 ⊢; exact ih hD h3
      · rw [ite_eq_right hu] at h ⊢; exact hD _ _ h
  have hUniv : ∀ {st rt ds onO1 onO2 onE1 onE2 m},
      (∀ m', onO1 m' → onO2 m') → (∀ r m', onE1 r m' → onE2 r m') →
      v2IndCtorFieldUniv Γ1 st rt ds onO1 onE1 m →
      v2IndCtorFieldUniv Γ2 st rt ds onO2 onE2 m := by
    intro st rt ds onO1 onO2 onE1 onE2 m hO hE h; unfold v2IndCtorFieldUniv at h ⊢
    refine v2Rd32_mono h fun imp _ h1 => ?_
    by_cases hi : imp = 0#32
    · rw [ite_eq_left hi] at h1 ⊢
      refine v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ h3 =>
        v2Call1_mono (c1 (by decide) h3) fun _ _ h4 =>
          v2Call1_mono (c1 (by decide) h4) fun geq _ h5 => ?_
      by_cases hg2 : geq = 2#32
      · rw [ite_eq_left hg2] at h5 ⊢
        exact v2Call_mono (cG (by decide) h5) fun _ _ h6 => hE _ _ h6
      · rw [ite_eq_right hg2] at h5 ⊢
        by_cases hg0 : geq = 0#32
        · rw [ite_eq_left hg0] at h5 ⊢
          have hAP : ∀ {pok m4},
              (if pok = 0#32 then v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, ds, ())
                (fun _ => onE1 13#32) m4 else onO1 m4) →
              (if pok = 0#32 then v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, ds, ())
                (fun _ => onE2 13#32) m4 else onO2 m4) := fun {pok m4} hp => by
            by_cases h0 : pok = 0#32
            · rw [ite_eq_left h0] at hp ⊢
              exact v2Call_mono (cG (by decide) hp) fun _ _ h6 => hE _ _ h6
            · rw [ite_eq_right h0] at hp ⊢; exact hO _ hp
          refine v2Rd32_mono h5 fun hle _ h6 => ?_
          by_cases hl : hle = 0#32
          · rw [ite_eq_left hl] at h6 ⊢
            refine v2Rd32_mono h6 fun hp _ h7 => ?_
            by_cases hhp : hp = 0#32
            · rw [ite_eq_left hhp] at h7 ⊢
              refine v2Rd64_mono h7 fun _ _ h8 => v2Call1_mono (c1 (by decide) h8) fun z0 _ h9 => ?_
              by_cases hz : z0 = 2#32
              · rw [ite_eq_left hz] at h9 ⊢
                exact v2Call_mono (cG (by decide) h9) fun _ _ h10 => hE _ _ h10
              · rw [ite_eq_right hz] at h9 ⊢; exact hAP h9
            · rw [ite_eq_right hhp] at h7 ⊢; exact hAP h7
          · rw [ite_eq_right hl] at h6 ⊢; exact hAP h6
        · rw [ite_eq_right hg0] at h5 ⊢; exact hO _ h5
    · rw [ite_eq_right hi] at h1 ⊢; exact hO _ h1
  have hAfterU : ∀ {st rt cur i dom ds onD1 onD2 onN1 onN2 m},
      (∀ c i' r m', onD1 c i' r m' → onD2 c i' r m') → (∀ x m', onN1 x m' → onN2 x m') →
      v2IndCtorAfterUniv Γ1 st rt cur i dom ds onD1 onN1 m →
      v2IndCtorAfterUniv Γ2 st rt cur i dom ds onD2 onN2 m := by
    intro st rt cur i dom ds onD1 onD2 onN1 onN2 m hD hN h; unfold v2IndCtorAfterUniv at h ⊢
    refine v2Call_mono (cG (by decide) h) fun _ _ h1 =>
      v2Call1_mono (c1 (by decide) h1) fun prc _ h2 => ?_
    by_cases hp : prc ≠ 0#32
    · rw [ite_eq_left hp] at h2 ⊢; exact hD _ _ _ _ h2
    · rw [ite_eq_right hp] at h2 ⊢
      refine v2Call1_mono (c1 (by decide) h2) fun loc _ h3 => ?_
      by_cases hl : loc = 0#64
      · rw [ite_eq_left hl] at h3 ⊢; exact hD _ _ _ _ h3
      · rw [ite_eq_right hl] at h3 ⊢
        refine v2Call1_mono (c1 (by decide) h3) fun _ _ h4 =>
          v2Call1_mono (c1 (by decide) h4) fun nxt _ h5 =>
            v2Call_mono (cG (by decide) h5) fun _ _ h6 =>
              v2Call_mono (cG (by decide) h6) fun _ _ h7 => ?_
        by_cases hn : nxt = 0#64
        · rw [ite_eq_left hn] at h7 ⊢; exact hD _ _ _ _ h7
        · rw [ite_eq_right hn] at h7 ⊢; exact hN _ _ h7
  have hStep : ∀ {st rt cur i onD1 onD2 onN1 onN2 m},
      (∀ c i' r m', onD1 c i' r m' → onD2 c i' r m') → (∀ x m', onN1 x m' → onN2 x m') →
      v2IndCtorTeleStep Γ1 st rt cur i onD1 onN1 m →
      v2IndCtorTeleStep Γ2 st rt cur i onD2 onN2 m := by
    intro st rt cur i onD1 onD2 onN1 onN2 m hD hN h; unfold v2IndCtorTeleStep at h ⊢
    refine v2Call1_mono (c1 (by decide) h) fun _ _ h1 => v2Rd64_mono h1 fun np _ h2 => ?_
    by_cases hu : i.ult np = true
    · rw [ite_eq_left hu] at h2 ⊢
      refine v2Rd64_mono h2 fun _ _ h3 => v2Call1_mono (c1 (by decide) h3) fun _ _ h4 =>
        v2Call1_mono (c1 (by decide) h4) fun _ _ h5 =>
          v2Call1_mono (c1 (by decide) h5) fun deq _ h6 => v2Rd32_mono h6 fun te _ h7 => ?_
      by_cases hte : te ≠ 0#32
      · rw [ite_eq_left hte] at h7 ⊢; exact hD _ _ _ _ h7
      · rw [ite_eq_right hte] at h7 ⊢
        by_cases hd0 : deq = 0#32
        · rw [ite_eq_left hd0] at h7 ⊢; exact hD _ _ _ _ h7
        · rw [ite_eq_right hd0] at h7 ⊢
          refine v2Call1_mono (c1 (by decide) h7) fun _ _ h8 => v2Rd64_mono h8 fun _ _ h9 =>
            v2Call1_mono (c1 (by decide) h9) fun nxt _ h10 =>
              v2Call_mono (cG (by decide) h10) fun _ _ h11 => ?_
          by_cases hn : nxt = 0#64
          · rw [ite_eq_left hn] at h11 ⊢; exact hD _ _ _ _ h11
          · rw [ite_eq_right hn] at h11 ⊢; exact hN _ _ h11
    · rw [ite_eq_right hu] at h2 ⊢
      refine v2Rd64_mono h2 fun np2 _ h3 => ?_
      by_cases h64 : ¬ ((i - np2).ult 64#64 = true)
      · rw [ite_eq_left h64] at h3 ⊢; exact hD _ _ _ _ h3
      · rw [ite_eq_right h64] at h3 ⊢
        refine v2Call1_mono (c1 (by decide) h3) fun dty _ h4 => ?_
        by_cases hdt : dty = 0#64
        · rw [ite_eq_left hdt] at h4 ⊢; exact v2Rd32_mono h4 fun _ _ h5 => hD _ _ _ _ h5
        · rw [ite_eq_right hdt] at h4 ⊢
          refine v2Call1_mono (c1 (by decide) h4) fun ds _ h5 =>
            v2Call_mono (cG (by decide) h5) fun _ _ h6 => ?_
          by_cases hds : ds = 0#64
          · rw [ite_eq_left hds] at h6 ⊢; exact v2Rd32_mono h6 fun _ _ h7 => hD _ _ _ _ h7
          · rw [ite_eq_right hds] at h6 ⊢
            exact hUniv (fun _ => hAfterU hD hN) (fun _ _ => hD _ _ _ _) h6
  have hTele : ∀ {st rt onD1 onD2 k cur i m},
      (∀ c i' r m', onD1 c i' r m' → onD2 c i' r m') →
      v2IndCtorTeleLoop Γ1 st rt onD1 k cur i m → v2IndCtorTeleLoop Γ2 st rt onD2 k cur i m := by
    intro st rt onD1 onD2 k; induction k with
    | zero =>
      intro cur i m hD h; dsimp only [v2IndCtorTeleLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ _ _ h2⟩
    | succ n ih =>
      intro cur i m hD h; dsimp only [v2IndCtorTeleLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun tag _ h1 => ?_
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7] at h1 ⊢; exact hStep hD (fun _ _ => ih hD) h1
      · rw [ite_eq_right ht7] at h1 ⊢; exact hD _ _ _ _ h1
  have hAfterT : ∀ {st rt sh sn onC1 onC2 cur i rc0 m}, (∀ r m', onC1 r m' → onC2 r m') →
      v2IndCtorAfterTele Γ1 st rt sh sn onC1 cur i rc0 m →
      v2IndCtorAfterTele Γ2 st rt sh sn onC2 cur i rc0 m := by
    intro st rt sh sn onC1 onC2 cur i rc0 m hC h; unfold v2IndCtorAfterTele at h ⊢
    let afterVid1 : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterDec : Mem 64 → Prop := fun m3 =>
        v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onC1 rc2)))) m3
      if cur ≠ 0#64 then v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    let afterVid2 : BitVec 32 → Mem 64 → Prop := fun rc2 m2 =>
      let afterDec : Mem 64 → Prop := fun m3 =>
        v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, oldH, ()) (fun _ => onC2 rc2)))) m3
      if cur ≠ 0#64 then v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m2
      else afterDec m2
    have hAV : ∀ {rc2 m2}, afterVid1 rc2 m2 → afterVid2 rc2 m2 := by
      intro rc2 m2 hv
      have hRest : ∀ {m3}, v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
          (v2Wr64 (st + 176#64) sn (v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ => onC1 rc2)))) m3 →
          v2Rd64 (st + 168#64) (fun oldH => v2Wr64 (st + 168#64) sh
          (v2Wr64 (st + 176#64) sn (v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ => onC2 rc2)))) m3 := fun hr =>
        v2Rd64_mono hr fun _ _ h1 => v2Wr64_mono h1 fun _ h2 => v2Wr64_mono h2 fun _ h3 =>
          v2Call_mono (cG (by decide) h3) fun _ _ h4 => hC _ _ h4
      dsimp only [afterVid1, afterVid2] at hv ⊢
      by_cases hc : cur ≠ 0#64
      · rw [ite_eq_left hc] at hv ⊢; exact v2Call_mono (cG (by decide) hv) fun _ _ h1 => hRest h1
      · rw [ite_eq_right hc] at hv ⊢; exact hRest hv
    have hANp : ∀ {rc1 m1},
        (if rc1 = 0#32 then
          v2Call1 Γ1 "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
            afterVid1 (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m2) m1
        else afterVid1 rc1 m1) →
        (if rc1 = 0#32 then
          v2Call1 Γ2 "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, cur, 0#64, ()) (fun vid m2 =>
            afterVid2 (if vid = 2#32 then 15#32 else if vid = 0#32 then 13#32 else 0#32) m2) m1
        else afterVid2 rc1 m1) := fun {rc1 m1} hp => by
      by_cases h1 : rc1 = 0#32
      · rw [ite_eq_left h1] at hp ⊢; exact v2Call1_mono (c1 (by decide) hp) fun _ _ h2 => hAV h2
      · rw [ite_eq_right h1] at hp ⊢; exact hAV hp
    by_cases h0 : rc0 = 0#32
    · rw [ite_eq_left h0] at h ⊢
      refine v2Rd64_mono h fun np _ h1 => ?_
      by_cases hu : i.ult np = true
      · rw [ite_eq_left hu] at h1 ⊢; exact hANp h1
      · rw [ite_eq_right hu] at h1 ⊢; exact hANp h1
    · rw [ite_eq_right h0] at h ⊢; exact hANp h
  have hFresh : ∀ {st rt cs sn cnm t0 onD1 onD2 onN1 onN2 m},
      (∀ r m', onD1 r m' → onD2 r m') → (∀ tl r m', onN1 tl r m' → onN2 tl r m') →
      v2IndCtorOnFresh Γ1 st rt cs sn cnm t0 onD1 onN1 m →
      v2IndCtorOnFresh Γ2 st rt cs sn cnm t0 onD2 onN2 m := by
    intro st rt cs sn cnm t0 onD1 onD2 onN1 onN2 m hD hN h; unfold v2IndCtorOnFresh at h ⊢
    refine v2Wr64_mono h fun _ h1 => v2Call1_mono (c1 (by decide) h1) fun sr _ h2 => ?_
    by_cases hsr : sr ≠ 0#32
    · rw [ite_eq_left hsr] at h2 ⊢; exact hD _ _ h2
    · rw [ite_eq_right hsr] at h2 ⊢
      refine v2Call1_mono (c1 (by decide) h2) fun lb _ h3 => ?_
      by_cases hlb : lb ≠ 0#32
      · rw [ite_eq_left hlb] at h3 ⊢; exact hD _ _ h3
      · rw [ite_eq_right hlb] at h3 ⊢
        refine v2Call1_mono (c1 (by decide) h3) fun nf _ h4 => ?_
        by_cases hnf : nf ≠ 0#32
        · rw [ite_eq_left hnf] at h4 ⊢; exact hD _ _ h4
        · rw [ite_eq_right hnf] at h4 ⊢
          refine v2Rd64_mono h4 fun _ _ h5 => v2Call1_mono (c1 (by decide) h5) fun chk _ h6 => ?_
          by_cases hc : chk = 0#64
          · rw [ite_eq_left hc] at h6 ⊢; exact v2Rd32_mono h6 fun _ _ h7 => hD _ _ h7
          · rw [ite_eq_right hc] at h6 ⊢
            refine v2Call_mono (cG (by decide) h6) fun _ _ h7 => v2Rd64_mono h7 fun _ _ h8 =>
              v2Rd64_mono h8 fun _ _ h9 => cs_v2Call0_mono (c0 (by decide) h9) fun _ h10 =>
                cs_v2Call0_mono (c0 (by decide) h10) fun _ ⟨kt, hkt⟩ => ⟨kt, ?_⟩
            exact hTele (fun _ _ _ _ => hAfterT fun _ _ h11 =>
              v2Call1_mono (c1 (by decide) h11) fun _ _ h12 => hN _ _ _ h12) hkt
  have hAfterD : ∀ {st rt cs sn cnm t0 onD1 onD2 onN1 onN2 drc m},
      (∀ r m', onD1 r m' → onD2 r m') → (∀ tl r m', onN1 tl r m' → onN2 tl r m') →
      v2IndCtorAfterDup Γ1 st rt cs sn cnm t0 onD1 onN1 drc m →
      v2IndCtorAfterDup Γ2 st rt cs sn cnm t0 onD2 onN2 drc m := by
    intro st rt cs sn cnm t0 onD1 onD2 onN1 onN2 drc m hD hN h; unfold v2IndCtorAfterDup at h ⊢
    by_cases hd : drc ≠ 0#32
    · rw [ite_eq_left hd] at h ⊢; exact hD _ _ h
    · rw [ite_eq_right hd] at h ⊢
      refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call1_mono (c1 (by decide) h2) fun ec _ h3 => ?_
      by_cases hec : ec ≠ 0#32
      · rw [ite_eq_left hec] at h3 ⊢; exact hD _ _ h3
      · rw [ite_eq_right hec] at h3 ⊢
        refine v2Rd64_mono h3 fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
          v2Call1_mono (c1 (by decide) h5) fun eqr _ h6 => ?_
        by_cases heq : eqr ≠ 0#32
        · rw [ite_eq_left heq] at h6 ⊢; exact hD _ _ h6
        · rw [ite_eq_right heq] at h6 ⊢; exact hFresh hD hN h6
  have hOuter : ∀ {st rt onD1 onD2 k cs sn rc m}, (∀ r m', onD1 r m' → onD2 r m') →
      v2IndCheckCtorsLoop Γ1 st rt onD1 k cs sn rc m →
      v2IndCheckCtorsLoop Γ2 st rt onD2 k cs sn rc m := by
    intro st rt onD1 onD2 k; induction k with
    | zero =>
      intro cs sn rc m hD h; dsimp only [v2IndCheckCtorsLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ h2⟩
    | succ n ih =>
      intro cs sn rc m hD h; dsimp only [v2IndCheckCtorsLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc _ h1 => ?_
      by_cases hgo : sc = 0#32 ∧ rc = 0#32
      · rw [ite_eq_left hgo] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun _ _ h2 =>
          v2Call1_mono (c1 (by decide) h2) fun _ _ h3 =>
            v2Call1_mono (c1 (by decide) h3) fun _ _ ⟨kd, hkd⟩ => ⟨kd, ?_⟩
        exact hDup (fun _ _ => hAfterD hD (fun _ _ _ => ih hD)) hkd
      · rw [ite_eq_right hgo] at h1 ⊢; exact hD _ _ h1
  rintro ⟨st, ⟨⟩⟩ m Q _ h; dsimp only [v2IndCheckCtorsSpec] at h ⊢
  refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
    cs_v2Call0_mono (c0 (by decide) h2) fun _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
      cs_v2Call0_mono (c0 (by decide) h4) fun _ h5 => v2Rd64_mono h5 fun _ _ h6 =>
        cs_v2Call0_mono (c0 (by decide) h6) fun _ h7 => v2Rd64_mono h7 fun _ _ h8 =>
          v2Rd64_mono h8 fun _ _ h9 => v2Rd64_mono h9 fun _ _ h10 =>
            v2Call1_mono (c1 (by decide) h10) fun cval _ h11 => ?_
  by_cases hcv : cval = 0#64
  · rw [ite_eq_left hcv] at h11 ⊢; exact h11
  · rw [ite_eq_right hcv] at h11 ⊢
    refine v2Call1_mono (c1 (by decide) h11) fun aval _ h12 => ?_
    by_cases hav : aval = 0#64
    · rw [ite_eq_left hav] at h12 ⊢; exact h12
    · rw [ite_eq_right hav] at h12 ⊢
      refine v2Call1_mono (c1 (by decide) h12) fun aci _ h13 => ?_
      by_cases hac : aci = 0#64
      · rw [ite_eq_left hac] at h13 ⊢; exact h13
      · rw [ite_eq_right hac] at h13 ⊢
        refine v2Rd64_mono h13 fun _ _ h14 => v2Rd64_mono h14 fun _ _ h15 =>
          v2Call1_mono (c1 (by decide) h15) fun arc _ h16 =>
            v2Call_mono (cG (by decide) h16) fun _ _ h17 => ?_
        by_cases har : arc ≠ 0#32
        · rw [ite_eq_left har] at h17 ⊢; exact h17
        · rw [ite_eq_right har] at h17 ⊢
          refine v2Rd64_mono h17 fun _ _ ⟨k, hk⟩ => ⟨k, ?_⟩
          exact hOuter (fun _ _ he => v2Rd64_mono he fun _ _ he1 => v2Rd64_mono he1 fun _ _ he2 =>
            v2Rd64_mono he2 fun _ _ he3 => cG (by decide) he3) hk

private def cs_declareRecCallees : List Sym :=
  ["lk_is_scalar", "lk_obj_tag", "lk_ctor_get", "lk_inc", "lk_dec", "lk_v2_ind_dec_arr",
   "lk_v2_ind_mk_short_str", "lk_v2_ind_mk_short_name", "lk_list_nil", "lk_list_cons",
   "lk_v2_ind_mk_app_n", "lk_expr_mk_app", "lk_expr_mk_sort", "lk_lctx_mk_pi",
   "lk_lctx_mk_cdecl_fresh", "lk_expr_infer_implicit", "lk_v2_ind_build_minor",
   "lk_v2_ind_build_rule", "lk_cval_mk", "lk_box", "lk_rec_val_mk", "lk_rec_val_finish",
   "lk_cinfo_mk_rec", "lk_v2_ind_add_const", "lk_v2_ind_tc_whnf", "lk_v2_ind_mk_local_for",
   "lk_expr_instantiate1"]

private theorem cs_declareRecSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ cs_declareRecCallees, ∀ as bs xs m P E,
      Γ1 g as bs xs m P E → Γ2 g as bs xs m P E) :
    ∀ xs m Q X, v2IndDeclareRecSpec Γ1 xs m Q X → v2IndDeclareRecSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ cs_declareRecCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c1 : ∀ {fn as r xs m K}, fn ∈ cs_declareRecCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn as xs m K}, fn ∈ cs_declareRecCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hDecO : ∀ {rt p k1 k2 m}, (∀ m', k1 m' → k2 m') →
      v2IndDecOpt Γ1 rt p k1 m → v2IndDecOpt Γ2 rt p k2 m := fun {_ p _ _ _} hk h => by
    unfold v2IndDecOpt at h ⊢
    by_cases hp : p ≠ 0#64
    · rw [ite_eq_left hp] at h ⊢; exact v2Call_mono (cG (by decide) h) fun _ _ h1 => hk _ h1
    · rw [ite_eq_right hp] at h ⊢; exact hk _ h
  have hFin : ∀ {st rt rec_ty rec_lps Q rules m},
      v2IndDeclRecFinish Γ1 st rt rec_ty rec_lps Q rules m →
      v2IndDeclRecFinish Γ2 st rt rec_ty rec_lps Q rules m := by
    intro st rt rec_ty rec_lps Q rules m h; unfold v2IndDeclRecFinish at h ⊢
    refine v2Rd64_mono h fun _ _ h1 => cs_v2Call0_mono (c0 (by decide) h1) fun _ h2 =>
      v2Rd64_mono h2 fun _ _ h3 => v2Call1_mono (c1 (by decide) h3) fun _ _ h4 =>
        v2Call1_mono (c1 (by decide) h4) fun all _ h5 => ?_
    by_cases ha : all = 0#64
    · rw [ite_eq_left ha] at h5 ⊢
      exact v2Call_mono (cG (by decide) h5) fun _ _ h6 =>
        v2Call_mono (cG (by decide) h6) fun _ _ h7 => cG (by decide) h7
    · rw [ite_eq_right ha] at h5 ⊢
      refine v2Rd64_mono h5 fun _ _ h6 => cs_v2Call0_mono (c0 (by decide) h6) fun _ h7 =>
        v2Rd64_mono h7 fun _ _ h8 => v2Call1_mono (c1 (by decide) h8) fun rcv _ h9 => ?_
      by_cases hrc : rcv = 0#64
      · rw [ite_eq_left hrc] at h9 ⊢
        exact v2Call_mono (cG (by decide) h9) fun _ _ h10 => cG (by decide) h10
      · rw [ite_eq_right hrc] at h9 ⊢
        refine v2Rd64_mono h9 fun _ _ h10 => v2Call1_mono (c1 (by decide) h10) fun _ _ h11 =>
          v2Rd64_mono h11 fun _ _ h12 => v2Call1_mono (c1 (by decide) h12) fun _ _ h13 =>
            v2Call1_mono (c1 (by decide) h13) fun _ _ h14 =>
              v2Call1_mono (c1 (by decide) h14) fun _ _ h15 => v2Rd64_mono h15 fun _ _ h16 =>
                v2Call1_mono (c1 (by decide) h16) fun _ _ h17 => v2Rd32_mono h17 fun _ _ h18 =>
                  v2Call1_mono (c1 (by decide) h18) fun rv _ h19 => ?_
        by_cases hrv : rv = 0#64
        · rw [ite_eq_left hrv] at h19 ⊢; exact h19
        · rw [ite_eq_right hrv] at h19 ⊢
          refine v2Call1_mono (c1 (by decide) h19) fun rci _ h20 => ?_
          by_cases hci : rci = 0#64
          · rw [ite_eq_left hci] at h20 ⊢; exact h20
          · rw [ite_eq_right hci] at h20 ⊢
            exact v2Rd64_mono h20 fun _ _ h21 => v2Call1_mono (c1 (by decide) h21) fun _ _ h22 =>
              cG (by decide) h22
  have hRCons : ∀ {st rt rec_ty rec_lps onD1 onD2 Q k rj rules m},
      (∀ r m', onD1 r m' → onD2 r m') →
      v2IndDeclRecRulesConsLoop Γ1 st rt rec_ty rec_lps onD1 Q k rj rules m →
      v2IndDeclRecRulesConsLoop Γ2 st rt rec_ty rec_lps onD2 Q k rj rules m := by
    intro st rt rec_ty rec_lps onD1 onD2 Q k; induction k with
    | zero => intro rj rules m hD ⟨h1, h2⟩; exact ⟨h1, hD _ _ h2⟩
    | succ n ih =>
      intro rj rules m hD h; dsimp only [v2IndDeclRecRulesConsLoop] at h ⊢
      by_cases hu : (0#64 : BitVec 64).ult rj = true
      · rw [ite_eq_left hu] at h ⊢
        refine v2Rd64_mono h fun _ _ h1 => v2Call1_mono (c1 (by decide) h1) fun node _ h2 =>
          v2Wr64_mono h2 fun _ h3 => ?_
        by_cases hn : node = 0#64
        · rw [ite_eq_left hn] at h3 ⊢
          exact v2Call_mono (cG (by decide) h3) fun _ _ h4 =>
            v2Call_mono (cG (by decide) h4) fun _ _ h5 => cG (by decide) h5
        · rw [ite_eq_right hn] at h3 ⊢; exact ih hD h3
      · rw [ite_eq_right hu] at h ⊢; exact hD _ _ h
  have hRBld : ∀ {st rt rec_ty rec_lps rec_lvls onD1 onD2 Q k cs cidx m},
      (∀ c m', onD1 c m' → onD2 c m') →
      v2IndDeclRecRulesBuildLoop Γ1 st rt rec_ty rec_lps rec_lvls onD1 Q k cs cidx m →
      v2IndDeclRecRulesBuildLoop Γ2 st rt rec_ty rec_lps rec_lvls onD2 Q k cs cidx m := by
    intro st rt rec_ty rec_lps rec_lvls onD1 onD2 Q k; induction k with
    | zero =>
      intro cs cidx m hD h; dsimp only [v2IndDeclRecRulesBuildLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ h2⟩
    | succ n ih =>
      intro cs cidx m hD h; dsimp only [v2IndDeclRecRulesBuildLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc _ h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun _ _ h2 =>
          v2Call1_mono (c1 (by decide) h2) fun rule _ h3 => ?_
        by_cases hr : rule = 0#64
        · rw [ite_eq_left hr] at h3 ⊢
          exact v2Call_mono (cG (by decide) h3) fun _ _ h4 =>
            v2Call_mono (cG (by decide) h4) fun _ _ h5 =>
              v2Call_mono (cG (by decide) h5) fun _ _ h6 => cG (by decide) h6
        · rw [ite_eq_right hr] at h3 ⊢
          exact v2Wr64_mono h3 fun _ h4 => v2Call1_mono (c1 (by decide) h4) fun _ _ h5 => ih hD h5
  have hOnLps : ∀ {st rt rec_ty Q rlps rlvls m},
      v2IndDeclRecOnLps Γ1 st rt rec_ty Q rlps rlvls m →
      v2IndDeclRecOnLps Γ2 st rt rec_ty Q rlps rlvls m := by
    intro st rt rec_ty Q rlps rlvls m h; unfold v2IndDeclRecOnLps at h ⊢
    by_cases h0 : rlps = 0#64 ∨ rlvls = 0#64
    · rw [ite_eq_left h0] at h ⊢
      exact v2Call_mono (cG (by decide) h) fun _ _ h1 =>
        hDecO (fun _ h2 => hDecO (fun _ h3 => h3) h2) h1
    · rw [ite_eq_right h0] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun _ _ h1 => v2Rd32_mono h1 fun hle _ h2 => ?_
      by_cases hl : hle ≠ 0#32
      · rw [ite_eq_left hl] at h2 ⊢
        refine v2Rd64_mono h2 fun _ _ ⟨kb, hkb⟩ => ⟨kb, ?_⟩
        exact hRBld (fun _ _ h3 => v2Call_mono (cG (by decide) h3) fun _ _ ⟨kc, hkc⟩ =>
          ⟨kc, hRCons (fun _ _ => hFin) hkc⟩) hkb
      · rw [ite_eq_right hl] at h2 ⊢
        exact v2Call_mono (cG (by decide) h2) fun _ _ h3 => hFin h3
  have hAfterRT : ∀ {st rt Q rec_ty m},
      v2IndDeclRecAfterRecTy Γ1 st rt Q rec_ty m → v2IndDeclRecAfterRecTy Γ2 st rt Q rec_ty m := by
    intro st rt Q rec_ty m h; unfold v2IndDeclRecAfterRecTy at h ⊢
    have hNP : ∀ {mN},
        v2Rd64 (st + 40#64) (fun lps1 => v2Call0 Γ1 "lk_inc" [i64] (lps1, ()) fun m1 =>
          v2Rd64 (st + 40#64) (fun lps2 => v2Rd64 (st + 96#64) (fun lvls1 =>
            v2Call0 Γ1 "lk_inc" [i64] (lvls1, ()) fun m2 =>
              v2Rd64 (st + 96#64) (fun lvls2 => v2IndDeclRecOnLps Γ1 st rt rec_ty Q lps2 lvls2) m2))
            m1) mN →
        v2Rd64 (st + 40#64) (fun lps1 => v2Call0 Γ2 "lk_inc" [i64] (lps1, ()) fun m1 =>
          v2Rd64 (st + 40#64) (fun lps2 => v2Rd64 (st + 96#64) (fun lvls1 =>
            v2Call0 Γ2 "lk_inc" [i64] (lvls1, ()) fun m2 =>
              v2Rd64 (st + 96#64) (fun lvls2 => v2IndDeclRecOnLps Γ2 st rt rec_ty Q lps2 lvls2) m2))
            m1) mN := fun h0 =>
      v2Rd64_mono h0 fun _ _ h1 => cs_v2Call0_mono (c0 (by decide) h1) fun _ h2 =>
        v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
          cs_v2Call0_mono (c0 (by decide) h4) fun _ h5 => v2Rd64_mono h5 fun _ _ h6 => hOnLps h6
    refine v2Rd64_mono h fun _ _ h1 => v2Call1_mono (c1 (by decide) h1) fun sc _ h2 => ?_
    by_cases hsc : sc ≠ 0#32
    · rw [ite_eq_left hsc] at h2 ⊢; exact hNP h2
    · rw [ite_eq_right hsc] at h2 ⊢
      refine v2Rd64_mono h2 fun _ _ h3 => v2Call1_mono (c1 (by decide) h3) fun tag _ h4 => ?_
      by_cases ht : tag ≠ 4#32
      · rw [ite_eq_left ht] at h4 ⊢; exact hNP h4
      · rw [ite_eq_right ht] at h4 ⊢
        exact v2Rd64_mono h4 fun _ _ h5 => v2Call1_mono (c1 (by decide) h5) fun _ _ h6 =>
          cs_v2Call0_mono (c0 (by decide) h6) fun _ h7 => v2Rd64_mono h7 fun _ _ h8 =>
            cs_v2Call0_mono (c0 (by decide) h8) fun _ h9 => v2Rd64_mono h9 fun _ _ h10 =>
              v2Call1_mono (c1 (by decide) h10) fun _ _ h11 => v2Rd64_mono h11 fun _ _ h12 =>
                cs_v2Call0_mono (c0 (by decide) h12) fun _ h13 => v2Rd64_mono h13 fun _ _ h14 =>
                  cs_v2Call0_mono (c0 (by decide) h14) fun _ h15 => v2Rd64_mono h15 fun _ _ h16 =>
                    v2Rd64_mono h16 fun _ _ h17 => v2Call1_mono (c1 (by decide) h17) fun _ _ h18 =>
                      hOnLps h18
  have hPass5c : ∀ {st rt Q m},
      v2IndDeclRecPass5c Γ1 st rt Q m → v2IndDeclRecPass5c Γ2 st rt Q m := by
    intro st rt Q m h
    have hOnRT : ∀ {rt5 rec_ty m0}, v2IndDeclRecOnRecTy Γ1 st rt Q rt5 rec_ty m0 →
        v2IndDeclRecOnRecTy Γ2 st rt Q rt5 rec_ty m0 := fun {_ rec_ty _} h0 =>
      hDecO (fun _ h1 => by
        by_cases hrc : rec_ty = 0#64
        · rw [ite_eq_left hrc] at h1 ⊢; exact h1
        · rw [ite_eq_right hrc] at h1 ⊢; exact hAfterRT h1) h0
    have hOnRt5 : ∀ {rt4 rt5 m0}, v2IndDeclRecOnRt5 Γ1 st rt Q rt4 rt5 m0 →
        v2IndDeclRecOnRt5 Γ2 st rt Q rt4 rt5 m0 := fun {_ rt5 _} h0 =>
      hDecO (fun _ h1 => by
        by_cases hr5 : rt5 ≠ 0#64
        · rw [ite_eq_left hr5] at h1 ⊢; exact v2Call1_mono (c1 (by decide) h1) fun _ _ => hOnRT
        · rw [ite_eq_right hr5] at h1 ⊢; exact hOnRT h1) h0
    have hOnRt4 : ∀ {rt3 rt4 m0}, v2IndDeclRecOnRt4 Γ1 st rt Q rt3 rt4 m0 →
        v2IndDeclRecOnRt4 Γ2 st rt Q rt3 rt4 m0 := fun {_ rt4 _} h0 =>
      hDecO (fun _ h1 => by
        by_cases hr4 : rt4 ≠ 0#64
        · rw [ite_eq_left hr4] at h1 ⊢
          exact v2Rd64_mono h1 fun _ _ h2 => v2Call1_mono (c1 (by decide) h2) fun _ _ => hOnRt5
        · rw [ite_eq_right hr4] at h1 ⊢; exact hOnRt5 h1) h0
    have hOnRt3 : ∀ {rt2 rt3 m0}, v2IndDeclRecOnRt3 Γ1 st rt Q rt2 rt3 m0 →
        v2IndDeclRecOnRt3 Γ2 st rt Q rt2 rt3 m0 := fun {_ rt3 _} h0 =>
      hDecO (fun _ h1 => v2Rd64_mono h1 fun _ _ h2 => v2Wr64_mono h2 fun _ h3 => by
        by_cases hr3 : rt3 ≠ 0#64
        · rw [ite_eq_left hr3] at h3 ⊢; exact v2Call1_mono (c1 (by decide) h3) fun _ _ => hOnRt4
        · rw [ite_eq_right hr3] at h3 ⊢; exact hOnRt4 h3) h0
    have hOnRt2 : ∀ {rt1 rt2 m0}, v2IndDeclRecOnRt2 Γ1 st rt Q rt1 rt2 m0 →
        v2IndDeclRecOnRt2 Γ2 st rt Q rt1 rt2 m0 := fun {_ rt2 _} h0 =>
      hDecO (fun _ h1 => by
        by_cases hr2 : rt2 ≠ 0#64
        · rw [ite_eq_left hr2] at h1 ⊢
          exact v2Rd64_mono h1 fun _ _ h2 => v2Call1_mono (c1 (by decide) h2) fun _ _ => hOnRt3
        · rw [ite_eq_right hr2] at h1 ⊢; exact hOnRt3 h1) h0
    have hOnCapp : ∀ {ca0 capp m0}, v2IndDeclRecOnCapp Γ1 st rt ca0 Q capp m0 →
        v2IndDeclRecOnCapp Γ2 st rt ca0 Q capp m0 := fun {ca0 capp m0} h0 => by
      unfold v2IndDeclRecOnCapp at h0 ⊢
      by_cases hcp : capp = 0#64
      · rw [ite_eq_left hcp] at h0 ⊢
        by_cases hca : ca0 = 0#64
        · rw [ite_eq_left hca] at h0 ⊢; exact v2Rd64_mono h0 fun _ _ h1 => cG (by decide) h1
        · rw [ite_eq_right hca] at h0 ⊢; exact h0
      · rw [ite_eq_right hcp] at h0 ⊢
        refine v2Rd64_mono h0 fun _ _ h1 => v2Wr64_mono h1 fun _ h2 =>
          v2Call1_mono (c1 (by decide) h2) fun rt1 _ h3 =>
            v2Call_mono (cG (by decide) h3) fun _ _ h4 => ?_
        by_cases hr1 : rt1 ≠ 0#64
        · rw [ite_eq_left hr1] at h4 ⊢
          exact v2Rd64_mono h4 fun _ _ h5 => v2Call1_mono (c1 (by decide) h5) fun _ _ => hOnRt2
        · rw [ite_eq_right hr1] at h4 ⊢; exact hOnRt2 h4
    unfold v2IndDeclRecPass5c at h ⊢
    refine v2Rd64_mono h fun _ _ h1 => cs_v2Call0_mono (c0 (by decide) h1) fun _ h2 =>
      v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
        v2Call1_mono (c1 (by decide) h4) fun ca0 _ h5 => v2Rd64_mono h5 fun _ _ h6 =>
          cs_v2Call0_mono (c0 (by decide) h6) fun _ h7 => ?_
    by_cases hca : ca0 ≠ 0#64
    · rw [ite_eq_left hca] at h7 ⊢
      exact v2Rd64_mono h7 fun _ _ h8 => v2Call1_mono (c1 (by decide) h8) fun _ _ => hOnCapp
    · rw [ite_eq_right hca] at h7 ⊢; exact hOnCapp h7
  have hMinLp : ∀ {st rt ih_str onD1 onD2 Q k cs m}, (∀ m', onD1 m' → onD2 m') →
      v2IndDeclRecMinorsLoop Γ1 st rt ih_str onD1 Q k cs m →
      v2IndDeclRecMinorsLoop Γ2 st rt ih_str onD2 Q k cs m := by
    intro st rt ih_str onD1 onD2 Q k; induction k with
    | zero =>
      intro cs m hD h; dsimp only [v2IndDeclRecMinorsLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ h2⟩
    | succ n ih =>
      intro cs m hD h; dsimp only [v2IndDeclRecMinorsLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun sc _ h1 => ?_
      by_cases hsc : sc ≠ 0#32
      · rw [ite_eq_left hsc] at h1 ⊢; exact hD _ h1
      · rw [ite_eq_right hsc] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun _ _ h2 =>
          v2Call1_mono (c1 (by decide) h2) fun mfv _ h3 => ?_
        by_cases hm : mfv = 0#64
        · rw [ite_eq_left hm] at h3 ⊢; exact cG (by decide) h3
        · rw [ite_eq_right hm] at h3 ⊢
          exact v2Rd64_mono h3 fun _ _ h4 => v2Wr64_mono h4 fun _ h5 =>
            v2Rd64_mono h5 fun _ _ h6 => v2Wr64_mono h6 fun _ h7 =>
              v2Call1_mono (c1 (by decide) h7) fun _ _ h8 => ih hD h8
  have hOnCty2 : ∀ {st rt Q cty1 cty2 m},
      v2IndDeclRecOnCty2 Γ1 st rt Q cty1 cty2 m → v2IndDeclRecOnCty2 Γ2 st rt Q cty1 cty2 m := by
    intro st rt Q cty1 cty2 m h; unfold v2IndDeclRecOnCty2 at h ⊢
    refine hDecO (fun _ h1 => ?_) h
    by_cases hc2 : cty2 = 0#64
    · rw [ite_eq_left hc2] at h1 ⊢; exact h1
    · rw [ite_eq_right hc2] at h1 ⊢
      refine v2Call1_mono (c1 (by decide) h1) fun nmm _ h2 => ?_
      by_cases hn : nmm = 0#64
      · rw [ite_eq_left hn] at h2 ⊢; exact cG (by decide) h2
      · rw [ite_eq_right hn] at h2 ⊢
        refine v2Call1_mono (c1 (by decide) h2) fun cfv _ h3 =>
          v2Call_mono (cG (by decide) h3) fun _ _ h4 =>
            v2Call_mono (cG (by decide) h4) fun _ _ h5 => ?_
        by_cases hcf : cfv = 0#64
        · rw [ite_eq_left hcf] at h5 ⊢; exact h5
        · rw [ite_eq_right hcf] at h5 ⊢
          refine v2Wr64_mono h5 fun _ h6 => v2Call1_mono (c1 (by decide) h6) fun ihs _ h7 => ?_
          by_cases hih : ihs = 0#64
          · rw [ite_eq_left hih] at h7 ⊢; exact h7
          · rw [ite_eq_right hih] at h7 ⊢
            refine v2Rd64_mono h7 fun _ _ ⟨km, hkm⟩ => ⟨km, ?_⟩
            exact hMinLp (fun _ h8 => v2Call_mono (cG (by decide) h8) fun _ _ => hPass5c) hkm
  have hMot : ∀ {st rt Q mty m},
      v2IndDeclRecMotive Γ1 st rt Q mty m → v2IndDeclRecMotive Γ2 st rt Q mty m := by
    intro st rt Q mty m h; unfold v2IndDeclRecMotive at h ⊢
    by_cases hm : mty = 0#64
    · rw [ite_eq_left hm] at h ⊢; exact h
    · rw [ite_eq_right hm] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun nmt _ h1 => ?_
      by_cases hn : nmt = 0#64
      · rw [ite_eq_left hn] at h1 ⊢; exact cG (by decide) h1
      · rw [ite_eq_right hn] at h1 ⊢
        refine v2Call1_mono (c1 (by decide) h1) fun maj _ h2 =>
          v2Call_mono (cG (by decide) h2) fun _ _ h3 =>
            v2Call_mono (cG (by decide) h3) fun _ _ h4 => ?_
        by_cases hmj : maj = 0#64
        · rw [ite_eq_left hmj] at h4 ⊢; exact h4
        · rw [ite_eq_right hmj] at h4 ⊢
          refine v2Wr64_mono h4 fun _ h5 => v2Rd64_mono h5 fun _ _ h6 =>
            cs_v2Call0_mono (c0 (by decide) h6) fun _ h7 => v2Rd64_mono h7 fun _ _ h8 =>
              v2Call1_mono (c1 (by decide) h8) fun cty0 _ h9 => v2Rd64_mono h9 fun _ _ h10 =>
                v2Wr64_mono h10 fun _ h11 => ?_
          have hOnC1 : ∀ {cty1 m13},
              v2IndDecOpt Γ1 rt cty0 (fun m14 =>
                if cty1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
                  v2Call1 Γ1 "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
                    (rt, st + 168#64, ni, st + 400#64, cty1, 0#32, ())
                    (v2IndDeclRecOnCty2 Γ1 st rt Q cty1)) m14
                else v2IndDeclRecOnCty2 Γ1 st rt Q cty1 0#64 m14) m13 →
              v2IndDecOpt Γ2 rt cty0 (fun m14 =>
                if cty1 ≠ 0#64 then v2Rd64 (st + 216#64) (fun ni =>
                  v2Call1 Γ2 "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
                    (rt, st + 168#64, ni, st + 400#64, cty1, 0#32, ())
                    (v2IndDeclRecOnCty2 Γ2 st rt Q cty1)) m14
                else v2IndDeclRecOnCty2 Γ2 st rt Q cty1 0#64 m14) m13 := fun {cty1 m13} h13 =>
            hDecO (fun _ h14 => by
              by_cases hc1 : cty1 ≠ 0#64
              · rw [ite_eq_left hc1] at h14 ⊢
                exact v2Rd64_mono h14 fun _ _ h15 =>
                  v2Call1_mono (c1 (by decide) h15) fun _ _ => hOnCty2
              · rw [ite_eq_right hc1] at h14 ⊢; exact hOnCty2 h14) h13
          by_cases hc0 : cty0 ≠ 0#64
          · rw [ite_eq_left hc0] at h11 ⊢; exact v2Call1_mono (c1 (by decide) h11) fun _ _ => hOnC1
          · rw [ite_eq_right hc0] at h11 ⊢; exact hOnC1 h11
  have hAfterI : ∀ {st rt Q cur idx_k rc m},
      v2IndDeclRecAfterIdx Γ1 st rt Q cur idx_k rc m →
      v2IndDeclRecAfterIdx Γ2 st rt Q cur idx_k rc m := by
    intro st rt Q cur idx_k rc m h; unfold v2IndDeclRecAfterIdx at h ⊢
    refine hDecO (fun _ h1 => ?_) h
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at h1 ⊢; exact h1
    · rw [ite_eq_right hrc] at h1 ⊢
      refine v2Rd64_mono h1 fun ni _ h2 => ?_
      by_cases hne : idx_k ≠ ni
      · rw [ite_eq_left hne] at h2 ⊢; exact h2
      · rw [ite_eq_right hne] at h2 ⊢
        refine v2Rd64_mono h2 fun _ _ h3 => cs_v2Call0_mono (c0 (by decide) h3) fun _ h4 =>
          v2Rd64_mono h4 fun _ _ h5 => v2Rd64_mono h5 fun _ _ h6 =>
            v2Call1_mono (c1 (by decide) h6) fun mty0 _ h7 => ?_
        by_cases hm0 : mty0 ≠ 0#64
        · rw [ite_eq_left hm0] at h7 ⊢
          exact v2Rd64_mono h7 fun _ _ h8 => v2Call1_mono (c1 (by decide) h8) fun _ _ => hMot
        · rw [ite_eq_right hm0] at h7 ⊢; exact hMot h7
  have hIdxLp : ∀ {st rt onD1 onD2 k cur i idx_k m},
      (∀ c ik r m', onD1 c ik r m' → onD2 c ik r m') →
      v2IndDeclRecIdxLoop Γ1 st rt onD1 k cur i idx_k m →
      v2IndDeclRecIdxLoop Γ2 st rt onD2 k cur i idx_k m := by
    intro st rt onD1 onD2 k; induction k with
    | zero =>
      intro cur i idx_k m hD h; dsimp only [v2IndDeclRecIdxLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ _ _ h2⟩
    | succ n ih =>
      intro cur i idx_k m hD h; dsimp only [v2IndDeclRecIdxLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun tag _ h1 => ?_
      by_cases ht : tag ≠ 7#32
      · rw [ite_eq_left ht] at h1 ⊢; exact hD _ _ _ _ h1
      · rw [ite_eq_right ht] at h1 ⊢
        have hAA : ∀ {idx_k' arg_fv m2},
            v2Call1 Γ1 "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
              v2Call1 Γ1 "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, arg_fv, ())
                (fun inst m4 =>
                  v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                    if inst = 0#64 then onD1 0#64 idx_k' 15#32 m5
                    else v2Call1 Γ1 "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                      (fun cur2 m6 =>
                        v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                          if cur2 = 0#64 then
                            v2Rd32 (st + 164#64) (fun te => onD1 0#64 idx_k' te) m7
                          else v2IndDeclRecIdxLoop Γ1 st rt onD1 n cur2 (i + 1#64) idx_k' m7) m6)
                      m5) m4) m3) m2 →
            v2Call1 Γ2 "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m3 =>
              v2Call1 Γ2 "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, arg_fv, ())
                (fun inst m4 =>
                  v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m5 =>
                    if inst = 0#64 then onD2 0#64 idx_k' 15#32 m5
                    else v2Call1 Γ2 "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ())
                      (fun cur2 m6 =>
                        v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m7 =>
                          if cur2 = 0#64 then
                            v2Rd32 (st + 164#64) (fun te => onD2 0#64 idx_k' te) m7
                          else v2IndDeclRecIdxLoop Γ2 st rt onD2 n cur2 (i + 1#64) idx_k' m7) m6)
                      m5) m4) m3) m2 := fun {idx_k' arg_fv m2} h2 => by
          refine v2Call1_mono (c1 (by decide) h2) fun _ _ h3 =>
            v2Call1_mono (c1 (by decide) h3) fun inst _ h4 =>
              v2Call_mono (cG (by decide) h4) fun _ _ h5 => ?_
          by_cases hi0 : inst = 0#64
          · rw [ite_eq_left hi0] at h5 ⊢; exact hD _ _ _ _ h5
          · rw [ite_eq_right hi0] at h5 ⊢
            refine v2Call1_mono (c1 (by decide) h5) fun cur2 _ h6 =>
              v2Call_mono (cG (by decide) h6) fun _ _ h7 => ?_
            by_cases hc2 : cur2 = 0#64
            · rw [ite_eq_left hc2] at h7 ⊢; exact v2Rd32_mono h7 fun _ _ h8 => hD _ _ _ _ h8
            · rw [ite_eq_right hc2] at h7 ⊢; exact ih hD h7
        refine v2Rd64_mono h1 fun np _ h2 => ?_
        by_cases hu : i.ult np = true
        · rw [ite_eq_left hu] at h2 ⊢; exact v2Rd64_mono h2 fun _ _ h3 => hAA h3
        · rw [ite_eq_right hu] at h2 ⊢
          refine v2Rd64_mono h2 fun ni _ h3 => ?_
          by_cases hni : idx_k.ult ni = false
          · rw [ite_eq_left hni] at h3 ⊢; exact hD _ _ _ _ h3
          · rw [ite_eq_right hni] at h3 ⊢
            refine v2Call1_mono (c1 (by decide) h3) fun ifv _ h4 => ?_
            by_cases hif : ifv = 0#64
            · rw [ite_eq_left hif] at h4 ⊢; exact hD _ _ _ _ h4
            · rw [ite_eq_right hif] at h4 ⊢
              exact v2Wr64_mono h4 fun _ h5 => v2Wr64_mono h5 fun _ h6 => hAA h6
  rintro ⟨st, ⟨⟩⟩ m Q _ h; dsimp only [v2IndDeclareRecSpec] at h ⊢
  refine v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
    v2Call1_mono (c1 (by decide) h2) fun cur0 _ h3 => ?_
  by_cases hc0 : cur0 = 0#64
  · rw [ite_eq_left hc0] at h3 ⊢; exact h3
  · rw [ite_eq_right hc0] at h3 ⊢
    rcases h3 with ⟨ki, hki⟩; exact ⟨ki, hIdxLp (fun _ _ _ _ => hAfterI) hki⟩

/-! ## 4. All `8` Soundness-CPS `v2Ind*Spec Γc` Discharges (`0` Extern Hyps!) -/

public section

/-- **All `8` Compiled `SimpleInductV2` Soundness-CPS Specs (`v2Obs_canon_has_sound_preFns`,
`0` Extern Hyps!):**
discharges `v2IndTc{Whnf,Infer,Check,EnsureSort}Spec`, `v2IndCheckPositivitySpec`,
`v2IndCheckTypeSpec`, `v2IndCheckCtorsSpec`, and `v2IndDeclareRecSpec` directly inside
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`! -/
theorem v2Obs_canon_has_sound_preFns (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_v2_ind_tc_whnf" (v2IndTcWhnfSpec Γc) ∧
    Γc.Has "lk_v2_ind_tc_infer" (v2IndTcInferSpec Γc) ∧
    Γc.Has "lk_v2_ind_tc_check" (v2IndTcCheckSpec Γc) ∧
    Γc.Has "lk_v2_ind_tc_ensure_sort" (v2IndTcEnsureSortSpec Γc) ∧
    Γc.Has "lk_v2_ind_check_positivity" (v2IndCheckPositivitySpec Γc) ∧
    Γc.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec Γc) ∧
    Γc.Has "lk_v2_ind_check_ctors" (v2IndCheckCtorsSpec Γc) ∧
    Γc.Has "lk_v2_ind_declare_rec" (v2IndDeclareRecSpec Γc) := by
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  let p12 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ]
  let suf13 := [lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort,
    lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp13 : sfV2IndPreFns = p12 ++ lk_v2_ind_tc_whnf :: suf13 := rfl
  let p13 := p12 ++ [lk_v2_ind_tc_whnf]
  let suf14 := [lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq,
    lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity,
    lk_v2_ind_is_rec_arg] ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp14 : sfV2IndPreFns = p13 ++ lk_v2_ind_tc_infer :: suf14 := by
    dsimp only [sfV2IndPreFns, p13, p12, suf14, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let p14 := p13 ++ [lk_v2_ind_tc_infer]
  let suf15 := [lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
    lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp15 : sfV2IndPreFns = p14 ++ lk_v2_ind_tc_check :: suf15 := by
    dsimp only [sfV2IndPreFns, p14, p13, p12, suf15, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let p15 := p14 ++ [lk_v2_ind_tc_check]
  let suf16 := [lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app,
    lk_v2_ind_check_positivity, lk_v2_ind_is_rec_arg] ++
    lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp16 : sfV2IndPreFns = p15 ++ lk_v2_ind_tc_ensure_sort :: suf16 := by
    dsimp only [sfV2IndPreFns, p15, p14, p13, p12, suf16, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let p19 := p15 ++ [lk_v2_ind_tc_ensure_sort, lk_v2_ind_tc_is_def_eq, lk_v2_ind_mk_local_for,
    lk_v2_ind_is_valid_app]
  let suf20 := [lk_v2_ind_is_rec_arg] ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp20 : sfV2IndPreFns = p19 ++ lk_v2_ind_check_positivity :: suf20 := by
    dsimp only [sfV2IndPreFns, p19, p15, p14, p13, p12, suf20, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let p23 := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ [lk_v2_ind_destroy, lk_v2_ind_add_const]
  let suf24 := [lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors,
    lk_v2_ind_declare_ind_ctors] ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp24 : sfV2IndPreFns = p23 ++ lk_v2_ind_check_type :: suf24 := by
    dsimp only [sfV2IndPreFns, p23, suf24, lkSfV2IndCheckSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let p25 := p23 ++ [lk_v2_ind_check_type, lk_v2_ind_check_flags_and_elim]
  let suf26 := [lk_v2_ind_declare_ind_ctors] ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp26 : sfV2IndPreFns = p25 ++ lk_v2_ind_check_ctors :: suf26 := by
    dsimp only [sfV2IndPreFns, p25, p23, suf26, lkSfV2IndCheckSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  let p29 := lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++
    lkSfV2IndBuildSrc_fns
  let suf30 := [lk_v2_ind_check_rec]
  have hSp30 : sfV2IndPreFns = p29 ++ lk_v2_ind_declare_rec :: suf30 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
        (v2IndTcWhnfSpec (foldFnEnv ro sfBotCodeSpec Γ2 p12)) :=
      cs_preEnv_has_of_split hx2 hSp13 (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_tc_whnf_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs =>
      hP xs m Q X (cs_tcExprWrap_restrict (cs_ag_of_disj hSp13 (by decide)) hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_infer"
        (v2IndTcInferSpec (foldFnEnv ro sfBotCodeSpec Γ2 p13)) :=
      cs_preEnv_has_of_split hx2 hSp14 (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_tc_infer_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs =>
      hP xs m Q X (cs_tcExprWrap_restrict (cs_ag_of_disj hSp14 (by decide)) hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_check"
        (v2IndTcCheckSpec (foldFnEnv ro sfBotCodeSpec Γ2 p14)) :=
      cs_preEnv_has_of_split hx2 hSp15 (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_tc_check_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs =>
      hP xs m Q X (cs_tcExprWrap_restrict (cs_ag_of_disj hSp15 (by decide)) hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_ensure_sort"
        (v2IndTcEnsureSortSpec (foldFnEnv ro sfBotCodeSpec Γ2 p15)) :=
      cs_preEnv_has_of_split hx2 hSp16 (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_tc_ensure_sort_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs =>
      hP xs m Q X (cs_tcExprWrap_restrict (cs_ag_of_disj hSp16 (by decide)) hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_positivity"
        (v2IndCheckPositivitySpec (foldFnEnv ro sfBotCodeSpec Γ2 p19)) :=
      cs_preEnv_has_of_split hx2 hSp20 (fun xs m Q hs =>
        UnivV2SimpleIndSoundHelpers.lk_v2_ind_check_positivity_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs => hP xs m Q X
      (cs_posSpec_restrict (cs_ag_of_disj hSp20 (by decide)) xs m Q X hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_type"
        (v2IndCheckTypeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p23)) :=
      cs_preEnv_has_of_split hx2 hSp24 (fun xs m Q hs =>
        UnivV2SimpleIndSoundChecks.lk_v2_ind_check_type_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs => hP xs m Q X
      (cs_checkTypeSpec_restrict (cs_ag_of_disj hSp24 (by decide)) xs m Q X hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_check_ctors"
        (v2IndCheckCtorsSpec (foldFnEnv ro sfBotCodeSpec Γ2 p25)) :=
      cs_preEnv_has_of_split hx2 hSp26 (fun xs m Q hs =>
        UnivV2SimpleIndSoundCtors.lk_v2_ind_check_ctors_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs => hP xs m Q X
      (cs_checkCtorsSpec_restrict (cs_ag_of_disj hSp26 (by decide)) xs m Q X hs)
  · have hP : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_declare_rec"
        (v2IndDeclareRecSpec (foldFnEnv ro sfBotCodeSpec Γ2 p29)) :=
      cs_preEnv_has_of_split hx2 hSp30 (fun xs m Q hs =>
        UnivV2SimpleIndSoundRec.lk_v2_ind_declare_rec_wp (v2EnvSub_refl _) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
    exact fun xs m Q X hs => hP xs m Q X
      (cs_declareRecSpec_restrict (cs_ag_of_disj hSp30 (by decide)) xs m Q X hs)

end

#assert_std3 v2Obs_preEnv_wired86_le_canon
#assert_std3 v2Obs_canon_has_l12_wired86
#assert_std3 v2Obs_canon_has_safe_preFns
#assert_std3 v2Obs_canon_has_sound_preFns

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
