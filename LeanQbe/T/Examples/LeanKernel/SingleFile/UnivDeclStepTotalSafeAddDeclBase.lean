/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcAd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real-C0 `lkAddDecl_fns` Ext-Backed WPs & `sf3bEnvAt` Lifter
(`SingleFile/UnivDeclStepTotalSafeAddDeclBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` real-C0 WP & `sf3bEnvAt ... sf3bPreDeclHooks` lifting for the entire 29-function
`lkAddDecl_fns` admission layer (`lk_env_add_decl`), using:
- `lkDecExtOrDecodeSpec` (full-freeing `lk_dec` with coexisting live `ext` raw blocks),
- `lkSfEnvContainsLocalSpec` & `lkSfEnvAddConstLocalSpec` & `lkEnvEraseExtSpec` (local `LkEnv`),
- `lkCinfoMkDefnObjSpec` (`lkDecodeModel.inv`-native constructor for mutual definitions), and
- existentially-wrapped `callInd` specs (`lkTcExprCallExtSpec`, `lkTcIsPropExtSpec`,
  `lkTcIsDefEqExtSpec`, `lkTcAddInductiveExtSpec`) that are unconditionally `SpecMono` for ANY
  `Ψ : CodeSpecEnv` (in particular `Ψ := sf3bAdCode ... ro`)! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsNameLevel
open Env.Decl Env.Quot Env.QuotProofs Env.Spec Env.ProofsDecl Env.ProofsDeclCtors
open Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open Env.ProofsEnv hiding lkCinfoKindSpec_mono
open Env.AddDecl Env.AddDeclProofs
open Kernel Wp FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL3Plain
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpEnv
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc UnivDeclStepTotalSafeTcAd
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDeclStepTotalSafeAddDeclBase leaked arch imports: {arch.toList}"

private theorem list_sublist_of_filter_eq_ad {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem not_mem_of_contains_false_ad {a : Sym} {l : List Sym}
    (h : l.contains a = false) : a ∉ l := fun hm => by
  have ht : l.contains a = true := List.contains_iff_mem.mpr hm
  rw [ht] at h; cases h

private theorem lkQuot_sub_rtCoreEnv_ad {fs : List Fn} (h : List.Sublist fs lkQuot_fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (h.trans (List.sublist_append_right _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem lkCoreDecl_sub_rtCoreEnv_ad {fs1 fs2 : List Fn}
    (h1 : List.Sublist fs1 lkCoreFullMod.fns) (h2 : List.Sublist fs2 lkDecl_fns) :
    List.Sublist (fs1 ++ fs2) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact (h1.append h2).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))))))

private theorem ad_guard4_split_e {rt env decl : BitVec 64} {P Q G : Prop}
    (h : if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then P else Q)
    (h1 : rt = 0#64 → P → G)
    (h2 : rt ≠ 0#64 → env = 0#64 → P → G)
    (h3 : rt ≠ 0#64 → env ≠ 0#64 → decl = 0#64 → P → G)
    (h4 : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 ≠ 0#64 → P → G)
    (hok : rt ≠ 0#64 → env ≠ 0#64 → decl ≠ 0#64 → decl &&& 1#64 = 0#64 → Q → G) : G := by
  by_cases hr : rt = 0#64; · exact h1 hr (by rwa [ite_eq_left (Or.inl hr)] at h)
  by_cases he : env = 0#64; · exact h2 hr he (by rwa [ite_eq_left (Or.inr (.inl he))] at h)
  by_cases hd : decl = 0#64
  · exact h3 hr he hd (by rwa [ite_eq_left (Or.inr (.inr (.inl hd)))] at h)
  by_cases hs : isTaggedScalar decl = true
  · exact h4 hr he hd ((isTaggedScalar_iff_and1_ne decl).mp hs)
      (by rwa [ite_eq_left (Or.inr (.inr (.inr hs)))] at h)
  have hnot : ¬ (rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true) := by
    rintro (rfl | rfl | rfl | hs')
    · exact hr rfl
    · exact he rfl
    · exact hd rfl
    · exact hs hs'
  exact hok hr he hd ((isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hs))
    (by rwa [ite_eq_right hnot] at h)

local macro "ad_g4" h:ident : tactic =>
  `(tactic|
    (refine ad_guard4_split_e $h (fun hr hp => by subst hr; sym => fsteps)
       (fun h1 he hp => by subst he; sym => fsteps)
       (fun h1 h2 hd hp => by subst hd; sym => fsteps)
       (fun h1 h2 h3 hand hp => by sym => fsteps) ?_;
     clear $h; intro h1 h2 h3 h4 $h:ident))

local macro "astep" h:ident hm:term:max hs:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro _ _ $hs))

local macro "abind" h:ident hm:term:max hs:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $h $hm $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs;
             try dsimp only at $hs:ident))

local macro "atry_void" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

local macro "atry_val" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

local macro "atry_bool" hFn:ident hM:term:max h:ident b:ident : tactic =>
  `(tactic| (refine wpRoInd_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $b, _, ⟨⟩⟩ _ $h;
             cases ok_; · simp only [↓reduceIte] at $h:ident; sym => fsteps
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))

private theorem lkCtorGetSpec_mono_ad : SpecMono lkCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem lkListTailSpec_mono_ad : SpecMono lkListTailSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem lkScalarU8GetSpec_mono_ad (off : Nat) : SpecMono (lkScalarU8GetSpec off) :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩

private theorem lkObjTagSpec_mono_ad : SpecMono lkObjTagSpec := lkCinfoKindSpec_mono

private theorem lkSfEnvContainsLocalSpec_mono_ad : SpecMono lkSfEnvContainsLocalSpec := by
  rintro ⟨p, e, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfEnvContainsLocalSpec] at h ⊢
  exact lkSfEnvFindLocalSpec_mono _ _ _ _ _ _ h fun ⟨ci, ⟨⟩⟩ m' hq => hi _ _ hq

private theorem lkNameEqSpec_mono_ad : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ hi => ⟨a, b, ha, hb, hi _ _ hq⟩

private theorem lkNameListEqSpec_mono_ad : SpecMono lkNameListEqSpec :=
  fun _ _ _ _ _ _ ⟨a, b, ha, hb, hq⟩ hi => ⟨a, b, ha, hb, hi _ _ hq⟩

private theorem lkCheckDupUnivParamsSpec_mono_ad : SpecMono lkCheckDupUnivParamsSpec := by
  rintro ⟨p, l, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckDupUnivParamsSpec] at h ⊢
  by_cases h0 : l = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨xs, hxs, hq⟩; exact ⟨xs, hxs, hi _ _ hq⟩

private theorem lkCheckNoMVarNoFVarSpec_mono_ad : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht2 : hdr.tag.setWidth 32 = 2#32
    · rw [ite_eq_left ht2] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht2] at hbr ⊢
      by_cases hgt : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left hgt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hgt] at hbr ⊢
        by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
        · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
        · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
          exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem lkCheckNoLooseBVarsSpec_mono_ad : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
    · rw [ite_eq_left ht] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right ht] at hbr ⊢
      by_cases hlt : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hlt] at hbr ⊢; exact hi _ _ hbr
      · rw [ite_eq_right hlt] at hbr ⊢; rcases hbr with ⟨d, Rd, hmD, hq⟩
        exact ⟨d, Rd, hmD, hi _ _ hq⟩

private theorem lkExpectOkRcSpec_mono_ad : SpecMono lkExpectOkRcSpec := by
  rintro ⟨_, err, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkExpectOkRcSpec] at h ⊢
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right he] at h ⊢; exact hi _ _ h

private theorem lkEnvStoreConstSpec_mono_ad {S_add S_set S_upd : Spec [i64, i64, i64, i64] [i32]}
    (hAddM : SpecMono S_add) (hSetM : SpecMono S_set) (hUpdM : SpecMono S_upd) :
    SpecMono (lkEnvStoreConstSpec S_add S_set S_upd) := by
  rintro ⟨rt, pool, env, ci, check, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvStoreConstSpec] at h ⊢
  have hfin : ∀ (r : Tup Val [i32]) m',
      (if r.1 ≠ 0#32 then Q1 (false, lkQuotErrOfEnvRc r.1, ()) m'
       else if check ≠ 0#32 then
         lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q1 (true, 0#32, ()) m'') m'
       else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q1 (true, 0#32, ()) m2) m') →
      (if r.1 ≠ 0#32 then Q2 (false, lkQuotErrOfEnvRc r.1, ()) m'
       else if check ≠ 0#32 then
         lkCps S_upd (rt, pool, env, ci, ()) (fun _ m'' => Q2 (true, 0#32, ()) m'') m'
       else lkCps lkEnvInvalidateCleanSpec (env, ()) (fun _ m2 => Q2 (true, 0#32, ()) m2) m') := by
    rintro ⟨rc, ⟨⟩⟩ m' hr; by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hr ⊢; exact hi _ _ hr
    · rw [ite_eq_right hrc] at hr ⊢; by_cases hc : check ≠ 0#32
      · rw [ite_eq_left hc] at hr ⊢; exact lkCps_mono hUpdM hr fun _ _ => hi _ _
      · rw [ite_eq_right hc] at hr ⊢
        exact lkCps_mono lkEnvInvalidateCleanSpec_mono hr fun _ _ => hi _ _
  by_cases hc : check ≠ 0#32
  · rw [ite_eq_left hc] at h ⊢; exact lkCps_mono hAddM h fun ⟨rc, ⟨⟩⟩ m' hr => hfin (rc, ()) m' hr
  · rw [ite_eq_right hc] at h ⊢; exact lkCps_mono hSetM h fun ⟨rc, ⟨⟩⟩ m' hr => hfin (rc, ()) m' hr

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. Additional Layer-1 Lifters
(`lk_quot_err_of_env_rc`, `lk_cinfo_mk_defn` over `lkDecodeModel`) -/

theorem sfCanonΓL1_has_quot_err_of_env_rc (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_quot_err_of_env_rc)
    (lkQuot_sub_rtCoreEnv_ad (list_sublist_of_filter_eq_ad (·.name == "lk_quot_err_of_env_rc") rfl))
    (by t_kernel_rfl) lk_quot_err_of_env_rc_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_quot_err_of_env_rc_wp _ xs m Q _ hs)

/-- `lk_cinfo_mk_defn` spec directly over `lkDecodeModel.inv` (covering OOM + success!). -/
abbrev lkCinfoMkDefnObjSpec : Spec [i64, i64] [i64] :=
  lkCtor1ObjSpec lkDecodeModel (fun a out => ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v))

theorem lkCinfoMkDefnObjSpec_mono : SpecMono lkCinfoMkDefnObjSpec := by
  rintro ⟨rt, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, a, out, R, hrel, ha, hm, hoom, hok⟩ hi
  exact ⟨st, rest, a, out, R, hrel, ha, hm,
    fun st' ex' m' hp hm' => hi _ _ (hoom st' ex' m' hp hm'),
    fun res st' m' hr hp hd hm' => hi _ _ (hok res st' m' hr hp hd hm')⟩

theorem sfCanonΓL1_has_cinfo_mk_tag_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_tag" lkCinfoMkTagObjSpec := by
  have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkObj_fns :=
    list_sublist_of_filter_eq_ad (fun f =>
      f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set") rfl
  have hCore : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hDecl : List.Sublist [lk_cinfo_mk_tag] lkDecl_fns :=
    list_sublist_of_filter_eq_ad (·.name == "lk_cinfo_mk_tag") rfl
  have hDecObj : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" (lkDecObjSpec lkDecodeModel) :=
    fun xs m Q X hs => sfCanonΓL1_has_dec_ext_or_decode ro hnd xs m Q X (Or.inr hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set])
    (f := lk_cinfo_mk_tag)
    (by simpa [List.append_assoc] using lkCoreDecl_sub_rtCoreEnv_ad hCore hDecl)
    (by t_kernel_rfl) lk_cinfo_mk_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_cinfo_mk_tag_obj_wp _ hDecObj (sfCanonΓL1_has_alloc_ctor_region ro hnd)
        (sfCanonΓL1_has_ctor_set ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_cinfo_mk_defn_obj (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_cinfo_mk_defn" lkCinfoMkDefnObjSpec := by
  have hDecl : List.Sublist [lk_cinfo_mk_tag, lk_cinfo_mk_defn] lkDecl_fns :=
    list_sublist_of_filter_eq_ad (fun f =>
      f.name == "lk_cinfo_mk_tag" || f.name == "lk_cinfo_mk_defn") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_cinfo_mk_tag]) (f := lk_cinfo_mk_defn)
    (by simpa using lkCoreDecl_sub_rtCoreEnv_ad (List.nil_sublist _) hDecl)
    (by t_kernel_rfl) lk_cinfo_mk_defn_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_cinfo_mk_defn_obj_wp _ (sfCanonΓL1_has_cinfo_mk_tag_obj ro hnd) xs m Q _ hs)

/-! ## 2. Ext-Backed `lkAddDecl_fns` Specs & WPs (`lkDecExtOrDecodeSpec` + Local `LkEnv`) -/

/-- Local-`LkEnv` `lk_check_name` spec backed by `lkSfEnvContainsLocalSpec`. -/
@[expose] def lkCheckNameLocalSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, nm, ()) m Q _ =>
    if env = 0#64 ∨ nm = 0#64 then Q (13#32, ()) m
    else lkCps lkSfEnvContainsLocalSpec (pool, env, nm, ())
      (fun (c, ()) m1 => Q (if c ≠ 0#32 then 2#32 else 0#32, ()) m1) m

theorem lkCheckNameLocalSpec_mono : SpecMono lkCheckNameLocalSpec := by
  rintro ⟨p, e, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNameLocalSpec] at h ⊢
  by_cases hb : e = 0#64 ∨ n = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hb] at h ⊢
    exact lkCps_mono lkSfEnvContainsLocalSpec_mono_ad h
      fun _ _ => hi _ _

theorem lk_check_name_local_wp (Γ : Env)
    (hCont : Γ.Has "lk_env_contains" lkSfEnvContainsLocalSpec) :
    ∀ xs m Q X, lkCheckNameLocalSpec xs m Q X → Func.wp Γ lk_check_name.body xs m Q X := by
  dsimp [lk_check_name]; rintro ⟨pool, env, nm, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_check_name_body; dsimp only [lkCheckNameLocalSpec] at h
  by_cases hb : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have he : env ≠ 0#64 := fun hx => hb (Or.inl hx); have hn : nm ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  refine wp_call_m hCont lkSfEnvContainsLocalSpec_mono_ad h ?_
  clear h; rintro ⟨c, ⟨⟩⟩ _ h
  by_cases hc : c ≠ 0#32; · rw [ite_eq_left hc] at h; sym => fsteps
  rw [ite_eq_right hc] at h; have hc0 : c = 0#32 := Classical.not_not.mp hc
  subst hc0; sym => fsteps

/-- Full-freeing `lk_env_rollback_mutual` loop spec backed by `lkEnvEraseExtSpec`. -/
@[expose] def lkRollbackListSegExt (rt pool env stop : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [] → Prop
  | 0, cur, m, Q => (cur = stop ∨ isTaggedScalar cur = true) ∧ Q () m
  | n + 1, cur, m, Q =>
    cur ≠ stop ∧ isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cv, ()) =>
    lkCps (lkFieldGetSpec 0) (cv, ()) (fun (nm, ()) =>
    lkCps lkEnvEraseExtSpec (rt, pool, env, nm, ()) (fun _ =>
    lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) m' =>
      lkRollbackListSegExt rt pool env stop n nxt m' Q))))) m

@[expose] def lkEnvRollbackMutualExtSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (rt, pool, env, vs, stop, ()) m Q _ =>
    ∃ n : Nat, lkRollbackListSegExt rt pool env stop n vs m Q

theorem lkEnvRollbackMutualExtSpec_mono : SpecMono lkEnvRollbackMutualExtSpec := by
  have go : ∀ {rt p e stop : BitVec 64} {n : Nat} {cur : BitVec 64} {m : Mem 64}
      {Q1 Q2 : Post []}, lkRollbackListSegExt rt p e stop n cur m Q1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkRollbackListSegExt rt p e stop n cur m Q2 := by
    intro rt p e stop n; induction n with
    | zero => intro cur m Q1 Q2 h hi; exact ⟨h.1, hi _ _ h.2⟩
    | succ k ih =>
      intro cur m Q1 Q2 ⟨hne, hns, hb⟩ hi
      refine ⟨hne, hns, lkCps_mono lkListHeadSpec_mono hb fun _ _ h1 =>
        lkCps_mono lkCtorGetSpec_mono_ad h1 fun _ _ h2 =>
        lkCps_mono (lkFieldGetSpec_mono 0) h2 fun _ _ h3 =>
        lkCps_mono lkEnvEraseExtSpec_mono h3 fun _ _ h4 =>
        lkCps_mono lkListTailSpec_mono_ad h4 fun _ _ h5 => ih h5 hi⟩
  exact fun _ _ _ _ _ _ ⟨n, hn⟩ hi => ⟨n, go hn hi⟩

theorem lk_env_rollback_mutual_ext_wp (Γ : Env)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseExtSpec) :
    ∀ xs m Q X, lkEnvRollbackMutualExtSpec xs m Q X →
      Func.wp Γ lk_env_rollback_mutual.body xs m Q X := by
  dsimp [lk_env_rollback_mutual]; rintro ⟨rt, pool, env, vs, stop, ⟨⟩⟩ m Q X ⟨n0, hseg0⟩
  unfold Func.wp lk_env_rollback_mutual_body
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1)
    (fun s m1 => lkRollbackListSegExt rt pool env stop s.1 s.2 m1 Q)
    (fun _L hL => hL (n0, vs) m hseg0) fun _L ⟨n, cur⟩ m1 hseg ih => ?_
  dsimp only [Blocks.get] at hseg ⊢
  cases n with
  | zero =>
    rcases hseg with ⟨hdone, hQ⟩; clear ih
    rcases hdone with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne cur).mp hsc
      by_cases hst : cur = stop; · subst hst; sym => fsteps
      sym => fsteps
  | succ k =>
    rcases hseg with ⟨hne, hns, hbody⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym => fsteps; ftactic =>
    refine wp_call_m hHead lkListHeadSpec_mono hbody ?_; clear hbody; rintro ⟨v, ⟨⟩⟩ _ h1
    refine wp_call_m hGet lkCtorGetSpec_mono_ad h1 ?_; clear h1; rintro ⟨cv, ⟨⟩⟩ _ h2
    refine wp_call_m hNm (lkFieldGetSpec_mono 0) h2 ?_; clear h2; rintro ⟨nm, ⟨⟩⟩ _ h3
    refine wp_call_m hErase lkEnvEraseExtSpec_mono h3 ?_; clear h3; rintro _ _ h4
    refine wp_call_m hTail lkListTailSpec_mono_ad h4 ?_; clear h4; rintro ⟨nxt, ⟨⟩⟩ m2 hnext
    exact ih (k, nxt) m2 (Nat.lt_succ_self k) hnext

/-- Existentially-wrapped `callInd` contract for `lean__add_decl_tc_{check,ensure_sort}` using
`lkDecExtOrDecodeSpec` (unconditionally `SpecMono` for ANY `Ψ`, zero `CodeSpecMono Ψ` needed!). -/
@[expose] def lkTcExprCallExtSpec (Ψ : CodeSpecEnv) (off : BitVec 64) (fb : BitVec 32) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, i64, i32] :=
  fun (rt, ops, env, safety, e, a5, ()) m Q _ =>
    ∃ (fn tcCtx : BitVec 64) (oldE : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + off) fn ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldE ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + off) fn ⋆ cell64 (ops + 40#64) tcCtx ⋆
          cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        ∃ Q0 : Post [i64],
          Ψ fn [i64, i64, i32, i64, i64, i64] [i64]
            (tcCtx, env, safety, e, a5, ops + 48#64, ()) mw Q0 (fun _ _ _ _ => False) ∧
          ∀ (raw : BitVec 64) (m1 : Mem 64), Q0 (raw, ()) m1 →
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 ∨ raw = 0#64 then
                let outErr := if err ≠ 0#32 then err else fb
                if raw ≠ 0#64 then
                  lkCps lkDecReachSpec (rt, raw, ())
                    (fun _ m2 => Q (false, 0#64, outErr, ()) m2) m1
                else Q (false, 0#64, outErr, ()) m1
              else Q (true, raw, 0#32, ()) m1

theorem lkTcExprCallExtSpec_mono (Ψ : CodeSpecEnv) (off : BitVec 64) (fb : BitVec 32) :
    SpecMono (lkTcExprCallExtSpec Ψ off fb) := by
  rintro ⟨rt, ops, env, saf, e, a5, ⟨⟩⟩ m Q1 Q2 _ _ ⟨fn, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨fn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hΨ, hcont⟩
  refine ⟨Q0, hΨ, fun raw m1 hq0 => ?_⟩
  rcases hcont raw m1 hq0 with ⟨err, R2, hm2, hbr⟩
  refine ⟨err, R2, hm2, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢; exact lkCps_mono lkDecReachSpec_mono hbr fun _ _ => hi _ _
    · rw [ite_eq_right hr] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right hb] at hbr ⊢; exact hi _ _ hbr

theorem lean__add_decl_tc_check_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkTcExprCallExtSpec Ψ 0#64 13#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_check.body xs m Q X := by
  dsimp [lean__add_decl_tc_check]; rintro ⟨rt, ops, env, safety, e, lps, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_check_body
  rcases h with ⟨chkFn, tcCtx, oldE, R1, hm1, hk1⟩; rw [BitVec.add_zero] at hm1
  sym => fsteps; ftactic =>
  rename_i mw hmw
  rcases hk1 mw (by rw [BitVec.add_zero]; framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨raw, ⟨⟩⟩ m1 hq0
  rcases hcont raw m1 hq0 with ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

theorem lean__add_decl_tc_ensure_sort_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec) :
    ∀ xs m Q X, lkTcExprCallExtSpec Ψ 8#64 7#32 xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_ensure_sort.body xs m Q X := by
  dsimp [lean__add_decl_tc_ensure_sort]; rintro ⟨rt, ops, env, safety, se, oe, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_ensure_sort_body
  rcases h with ⟨esFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw
  rcases hk1 mw (by framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨raw, ⟨⟩⟩ m1 hq0
  rcases hcont raw m1 hq0 with ⟨err, R2, hm2, hbr⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr; rcases hb with he | rfl
    · by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at hbr; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ hq => by
            rw [ite_eq_left he] at hq; sym => fsteps
      rw [ite_eq_right hr] at hbr; have hr0 : raw = 0#64 := Classical.not_not.mp hr
      subst hr0; rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right (by simp : ¬ ((0#64 : BitVec 64) ≠ 0#64))] at hbr
      by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      rw [ite_eq_right he] at hbr; sym => fsteps
  rw [ite_eq_right hb] at hbr
  have he0 : err = 0#32 := Classical.not_not.mp fun hx => hb (Or.inl hx)
  have hrne : raw ≠ 0#64 := fun hx => hb (Or.inr hx)
  subst he0; sym => fsteps

/-- Existentially-wrapped `callInd` contract for `lean__add_decl_tc_is_prop` (unconditionally
`SpecMono` for ANY `Ψ`). -/
@[expose] def lkTcIsPropExtSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i32, i64] [.bool, .bool, i32] :=
  fun (_rt, ops, env, safety, ty, ()) m Q _ =>
    ∃ (pFn tcCtx : BitVec 64) (oldE : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + 16#64) pFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldE ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + 16#64) pFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
          cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        ∃ Q0 : Post [i32],
          Ψ pFn [i64, i64, i32, i64, i64] [i32] (tcCtx, env, safety, ty, ops + 48#64, ()) mw Q0
            (fun _ _ _ _ => False) ∧
          ∀ (r : BitVec 32) (m1 : Mem 64), Q0 (r, ()) m1 →
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 then Q (false, false, err, ()) m1
              else Q (true, decide (r ≠ 0#32), 0#32, ()) m1

theorem lkTcIsPropExtSpec_mono (Ψ : CodeSpecEnv) : SpecMono (lkTcIsPropExtSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, ty, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pFn, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨pFn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hΨ, hcont⟩
  refine ⟨Q0, hΨ, fun r m1 hq0 => ?_⟩
  rcases hcont r m1 hq0 with ⟨err, R2, hm2, hbr⟩
  refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

theorem lean__add_decl_tc_is_prop_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcIsPropExtSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_is_prop.body xs m Q X := by
  dsimp [lean__add_decl_tc_is_prop]; rintro ⟨rt, ops, env, safety, ty, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_is_prop_body
  rcases h with ⟨pFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw
  rcases hk1 mw (by framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨r, ⟨⟩⟩ m1 hq0
  rcases hcont r m1 hq0 with ⟨err, R2, hm2, hbr⟩
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
  rw [ite_eq_right he] at hbr; have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
  by_cases hr : r = 0#32; · subst hr; sym => fsteps
  sym => fsteps

/-- Existentially-wrapped `callInd` contract for `lean__add_decl_tc_is_def_eq` (unconditionally
`SpecMono` for ANY `Ψ`). -/
@[expose] def lkTcIsDefEqExtSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i32, i64, i64] [.bool, .bool, i32] :=
  fun (_rt, ops, env, safety, t, s, ()) m Q _ =>
    ∃ (dFn tcCtx : BitVec 64) (oldE : BitVec 32) (R1 : Mem 64 → Prop),
      (cell64 (ops + 24#64) dFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
       cell (t := i32) (ops + 48#64) oldE ⋆ R1) m ∧
      ∀ mw, (cell64 (ops + 24#64) dFn ⋆ cell64 (ops + 40#64) tcCtx ⋆
          cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        ∃ Q0 : Post [i32],
          Ψ dFn [i64, i64, i32, i64, i64, i64] [i32] (tcCtx, env, safety, t, s, ops + 48#64, ()) mw
            Q0 (fun _ _ _ _ => False) ∧
          ∀ (r : BitVec 32) (m1 : Mem 64), Q0 (r, ()) m1 →
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 then Q (false, false, err, ()) m1
              else Q (true, decide (r ≠ 0#32), 0#32, ()) m1

theorem lkTcIsDefEqExtSpec_mono (Ψ : CodeSpecEnv) : SpecMono (lkTcIsDefEqExtSpec Ψ) := by
  rintro ⟨rt, ops, env, saf, t, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨dFn, tc, oe, R1, hm1, hk1⟩ hi
  refine ⟨dFn, tc, oe, R1, hm1, fun mw hmw => ?_⟩
  rcases hk1 mw hmw with ⟨Q0, hΨ, hcont⟩
  refine ⟨Q0, hΨ, fun r m1 hq0 => ?_⟩
  rcases hcont r m1 hq0 with ⟨err, R2, hm2, hbr⟩
  refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; exact hi _ _ hbr
  · rw [ite_eq_right he] at hbr ⊢; exact hi _ _ hbr

theorem lean__add_decl_tc_is_def_eq_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcIsDefEqExtSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_is_def_eq.body xs m Q X := by
  dsimp [lean__add_decl_tc_is_def_eq]; rintro ⟨rt, ops, env, safety, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_is_def_eq_body
  rcases h with ⟨dFn, tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  rename_i mw hmw
  rcases hk1 mw (by framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨r, ⟨⟩⟩ m1 hq0
  rcases hcont r m1 hq0 with ⟨err, R2, hm2, hbr⟩
  by_cases he : err ≠ 0#32; · rw [ite_eq_left he] at hbr; sym => fsteps
  rw [ite_eq_right he] at hbr; have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
  by_cases hr : r = 0#32; · subst hr; sym => fsteps
  sym => fsteps

/-- Existentially-wrapped `callInd` contract for `lean__add_decl_tc_add_inductive` (unconditionally
`SpecMono` for ANY `Ψ`). -/
@[expose] def lkTcAddInductiveExtSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, ops, pool, env, decl, ()) m Q _ =>
    if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (indFn : BitVec 64) (Ri : Mem 64 → Prop), (cell64 (ops + 32#64) indFn ⋆ Ri) m ∧
      if indFn = 0#64 then Q (false, 13#32, ()) m
      else ∃ (tcCtx : BitVec 64) (oldE : BitVec 32) (R1 : Mem 64 → Prop),
        (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) oldE ⋆ R1) m ∧
        ∀ mw, (cell64 (ops + 40#64) tcCtx ⋆ cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
          ∃ Q0 : Post [i32],
            Ψ indFn [i64, i64, i64, i64, i64, i64] [i32]
              (tcCtx, rt, pool, env, decl, ops + 48#64, ()) mw Q0 (fun _ _ _ _ => False) ∧
            ∀ (rc : BitVec 32) (m1 : Mem 64), Q0 (rc, ()) m1 →
              if rc ≠ 0#32 then Q (false, rc, ()) m1
              else ∃ (eb : BitVec 32) (R2 : Mem 64 → Prop),
                (cell (t := i32) (ops + 48#64) eb ⋆ R2) m1 ∧
                if eb ≠ 0#32 then Q (false, eb, ()) m1 else Q (true, 0#32, ()) m1

theorem lkTcAddInductiveExtSpec_mono (Ψ : CodeSpecEnv) : SpecMono (lkTcAddInductiveExtSpec Ψ) := by
  rintro ⟨rt, ops, pool, env, decl, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkTcAddInductiveExtSpec] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right ho] at h ⊢; rcases h with ⟨indFn, Ri, hmi, hbr⟩
    refine ⟨indFn, Ri, hmi, ?_⟩
    by_cases hif : indFn = 0#64
    · rw [ite_eq_left hif] at hbr ⊢; exact hi _ _ hbr
    · rw [ite_eq_right hif] at hbr ⊢; rcases hbr with ⟨tc, oe, R1, hm1, hk1⟩
      refine ⟨tc, oe, R1, hm1, fun mw hmw => ?_⟩
      rcases hk1 mw hmw with ⟨Q0, hΨ, hcont⟩
      refine ⟨Q0, hΨ, fun rc m1 hq0 => ?_⟩
      have h1 := hcont rc m1 hq0
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc] at h1 ⊢; exact hi _ _ h1
      · rw [ite_eq_right hrc] at h1 ⊢; rcases h1 with ⟨eb, R2, hm2, h2⟩
        refine ⟨eb, R2, hm2, ?_⟩
        by_cases heb : eb ≠ 0#32
        · rw [ite_eq_left heb] at h2 ⊢; exact hi _ _ h2
        · rw [ite_eq_right heb] at h2 ⊢; exact hi _ _ h2

theorem lean__add_decl_tc_add_inductive_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcAddInductiveExtSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl_tc_add_inductive.body xs m Q X := by
  dsimp [lean__add_decl_tc_add_inductive]; rintro ⟨rt, ops, pool, env, decl, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_tc_add_inductive_body
  dsimp only [lkTcAddInductiveExtSpec] at h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨indFn, Ri, hmi, hbr⟩
  by_cases hi : indFn = 0#64; · rw [ite_eq_left hi] at hbr; subst hi; sym => fsteps
  rw [ite_eq_right hi] at hbr; rcases hbr with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  sym => fsteps; ftactic =>
  clear Ri hmi; rename_i mw hmw
  rcases hk1 mw (by framecalc using hmw) with ⟨Q0, hΨ, hcont⟩
  refine wpRoInd_callInd hΨ ?_
  clear hk1 hm1 hmw R1 oldE; rintro ⟨rc, ⟨⟩⟩ m1 hq0
  have h1 := hcont rc m1 hq0
  by_cases hrc : rc ≠ 0#32; · rw [ite_eq_left hrc] at h1; sym => fsteps
  rw [ite_eq_right hrc] at h1; have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
  subst hrc0; rcases h1 with ⟨eb, R2, hm2, h2⟩
  by_cases heb : eb ≠ 0#32; · rw [ite_eq_left heb] at h2; sym => fsteps
  rw [ite_eq_right heb] at h2; have heb0 : eb = 0#32 := Classical.not_not.mp heb
  subst heb0; sym => fsteps

/-- Ext-backed `lean::check_constant_val` spec (`lkCheckNameLocalSpec`, `lkTcExprCallExtSpec`,
`lkDecExtOrDecodeSpec`). -/
@[expose] def lkLeanCheckConstantValExtSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, cval, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn esFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 8#64) esFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ esFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
      lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkCps lkCheckNameLocalSpec (pool, env, nm, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckDupUnivParamsSpec (pool, lps, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps S_st (rt, ty, ()) (fun (e3s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (ty, ()) (fun (e3, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e3, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (ty, ()) (fun (e4, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e4, ()) errQ
      (lkExpValCps (lkTcExprCallExtSpec Ψ 0#64 13#32) (rt, ops, env, safety, ty, lps, ()) errQ
        fun sortE =>
      lkExpValCps (lkTcExprCallExtSpec Ψ 8#64 7#32) (rt, ops, env, safety, sortE, ty, ())
        (fun e m' => lkCps lkDecReachSpec (rt, sortE, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun ens =>
          lkCps lkDecReachSpec (rt, ens, ()) (fun _ =>
          lkCps lkDecReachSpec (rt, sortE, ()) (fun _ m'' => Q (true, 0#32, ()) m''))))))))))))))) m

theorem lkLeanCheckConstantValExtSpec_mono (Ψ : CodeSpecEnv) {S_st : Spec [i64, i64] [i32]}
    (hStM : SpecMono S_st) : SpecMono (lkLeanCheckConstantValExtSpec Ψ S_st) := by
  rintro ⟨rt, pool, env, cval, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckConstantValExtSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, eF, R0, hm0, hbr⟩
  refine ⟨cF, eF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ eF = 0#64
  · rw [ite_eq_left hf] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hf] at hbr ⊢
  exact lkCps_mono (lkFieldGetSpec_mono 0) hbr fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkCps_mono lkCheckNameLocalSpec_mono h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckDupUnivParamsSpec_mono_ad h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono hStM h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono_ad h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono_ad h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkExpValCps_mono (lkTcExprCallExtSpec_mono Ψ 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpValCps_mono (lkTcExprCallExtSpec_mono Ψ 8#64 7#32) h
      (fun _ _ h => lkCps_mono lkDecReachSpec_mono h fun _ _ => hi _ _)
      fun _ _ h => lkCps_mono lkDecReachSpec_mono h fun _ _ h =>
        lkCps_mono lkDecReachSpec_mono h fun _ _ => hi _ _

theorem lean__check_constant_val_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (hStM : SpecMono S_st)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec) (hNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hChkNm : Γ.Has "lk_check_name" lkCheckNameLocalSpec)
    (hDup : Γ.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec)
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" S_st)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (lkTcExprCallExtSpec Ψ 0#64 13#32))
    (hEs : Γ.Has "lean__add_decl_tc_ensure_sort" (lkTcExprCallExtSpec Ψ 8#64 7#32)) :
    ∀ xs m Q X, lkLeanCheckConstantValExtSpec Ψ S_st xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_constant_val.body xs m Q X := by
  dsimp [lean__check_constant_val]; rintro ⟨rt, pool, env, cval, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_constant_val_body; dsimp only [lkLeanCheckConstantValExtSpec] at h
  ad_g4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, esFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hef : esFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  astep hNm (lkFieldGetSpec_mono 0) hbr; astep hLps (lkFieldGetSpec_mono 1) hbr
  astep hTy (lkFieldGetSpec_mono 2) hbr
  astep hChkNm lkCheckNameLocalSpec_mono hbr
  atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hDup lkCheckDupUnivParamsSpec_mono_ad hbr
  atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hStruct hStM hbr; atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hMv lkCheckNoMVarNoFVarSpec_mono_ad hbr
  atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hLb lkCheckNoLooseBVarsSpec_mono_ad hbr
  atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  atry_val hChk (lkTcExprCallExtSpec_mono Ψ 0#64 13#32) hbr sortE; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEs (lkTcExprCallExtSpec_mono Ψ 8#64 7#32) hbr ?_; clear hbr
  rintro ⟨ok2, ens, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
  astep hDec lkDecReachSpec_mono hbr
  exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ _ => by sym => fsteps

/-- Ext-backed `lean::check_val_has_type` spec (`lkTcExprCallExtSpec`, `lkTcIsDefEqExtSpec`,
`lkDecExtOrDecodeSpec`). -/
@[expose] def lkLeanCheckValHasTypeExtSpec (Ψ : CodeSpecEnv) (S_st : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, env, cval, val, safety, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true then Q (false, 13#32, ()) m
    else if ops = 0#64 then Q (false, 13#32, ()) m
    else ∃ (chkFn deqFn : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 ops chkFn ⋆ cell64 (ops + 24#64) deqFn ⋆ R0) m ∧
      if chkFn = 0#64 ∨ deqFn = 0#64 then Q (false, 13#32, ()) m
      else lkCps S_st (rt, val, ()) (fun (e1s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1s, ()) errQ
      (lkCps lkCheckNoMVarNoFVarSpec (val, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) errQ
      (lkCps lkCheckNoLooseBVarsSpec (val, ()) (fun (e2, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e2, ()) errQ
      (lkCps (lkFieldGetSpec 1) (cval, ()) (fun (lps, ()) =>
      lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
      lkExpValCps (lkTcExprCallExtSpec Ψ 0#64 13#32) (rt, ops, env, safety, val, lps, ()) errQ
        fun valTy =>
      lkExpBoolCps (lkTcIsDefEqExtSpec Ψ) (rt, ops, env, safety, valTy, ty, ())
        (fun e m' => lkCps lkDecReachSpec (rt, valTy, ()) (fun _ m'' => Q (false, e, ()) m'') m')
        fun deq =>
          lkCps lkDecReachSpec (rt, valTy, ()) (fun _ m'' =>
            if deq = false then Q (false, 3#32, ()) m'' else Q (true, 0#32, ()) m''))))))))) m

theorem lkLeanCheckValHasTypeExtSpec_mono (Ψ : CodeSpecEnv) {S_st : Spec [i64, i64] [i32]}
    (hStM : SpecMono S_st) : SpecMono (lkLeanCheckValHasTypeExtSpec Ψ S_st) := by
  rintro ⟨rt, env, cval, val, saf, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanCheckValHasTypeExtSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ cval = 0#64 ∨ isTaggedScalar cval = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  by_cases ho : ops = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact hi _ _ h
  rw [ite_eq_right ho] at h ⊢; rcases h with ⟨cF, dF, R0, hm0, hbr⟩
  refine ⟨cF, dF, R0, hm0, ?_⟩
  by_cases hf : cF = 0#64 ∨ dF = 0#64
  · rw [ite_eq_left hf] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hf] at hbr ⊢
  exact lkCps_mono hStM hbr fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoMVarNoFVarSpec_mono_ad h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono lkCheckNoLooseBVarsSpec_mono_ad h fun _ _ h =>
    lkExpVoidCps_mono lkExpectOkRcSpec_mono_ad h (fun _ _ => hi _ _) fun _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
    lkExpValCps_mono (lkTcExprCallExtSpec_mono Ψ 0#64 13#32) h (fun _ _ => hi _ _) fun _ _ h =>
    lkExpBoolCps_mono (lkTcIsDefEqExtSpec_mono Ψ) h
      (fun _ _ h => lkCps_mono lkDecReachSpec_mono h fun _ _ => hi _ _)
      fun deq _ h => lkCps_mono lkDecReachSpec_mono h fun _ _ h => by
        cases deq
        · simp only [↓reduceIte] at h ⊢; exact hi _ _ h
        · simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢; exact hi _ _ h

theorem lean__check_val_has_type_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32]) (hStM : SpecMono S_st)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec) (hLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hMv : Γ.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec)
    (hStruct : Γ.Has "lk_expr_check_structural" S_st)
    (hLb : Γ.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec)
    (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hChk : Γ.Has "lean__add_decl_tc_check" (lkTcExprCallExtSpec Ψ 0#64 13#32))
    (hDeq : Γ.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ)) :
    ∀ xs m Q X, lkLeanCheckValHasTypeExtSpec Ψ S_st xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__check_val_has_type.body xs m Q X := by
  dsimp [lean__check_val_has_type]; rintro ⟨rt, env, cval, val, safety, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__check_val_has_type_body; dsimp only [lkLeanCheckValHasTypeExtSpec] at h
  ad_g4 h
  by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h; subst ho; sym => fsteps
  rw [ite_eq_right ho] at h; rcases h with ⟨chkFn, deqFn, R0, hm0, hbr⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr; rcases hfn with rfl | rfl
    · sym => fsteps
    · by_cases h1 : chkFn = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hfn] at hbr
  have hcf : chkFn ≠ 0#64 := fun hx => hfn (Or.inl hx)
  have hdf : deqFn ≠ 0#64 := fun hx => hfn (Or.inr hx)
  sym => fsteps; ftactic =>
  clear hfn R0 hm0
  astep hStruct hStM hbr; atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hMv lkCheckNoMVarNoFVarSpec_mono_ad hbr
  atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hLb lkCheckNoLooseBVarsSpec_mono_ad hbr
  atry_void hOk lkExpectOkRcSpec_mono_ad hbr; sym => fsteps; ftactic =>
  astep hLps (lkFieldGetSpec_mono 1) hbr; astep hTy (lkFieldGetSpec_mono 2) hbr
  atry_val hChk (lkTcExprCallExtSpec_mono Ψ 0#64 13#32) hbr valTy; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq (lkTcIsDefEqExtSpec_mono Ψ) hbr ?_; clear hbr
  rintro ⟨ok2, deq, e2, ⟨⟩⟩ _ hbr; cases ok2
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; cases deq
  · simp only [↓reduceIte] at hbr; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ _ => by sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec lkDecReachSpec_mono hbr fun _ _ _ => by sym => fsteps

/-- Generalized `lean::add_axiom` spec parameterized by `S_chkCv` and `S_store`. -/
@[expose] def lkLeanAddAxiomGenSpec
    (S_chkCv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 0#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkScalarU8GetSpec 8) (v, ()) (fun (iu, ()) =>
        lkExpVoidCps S_chkCv
          (rt, pool, env, cval, if iu ≠ 0#32 then 0#32 else 1#32, ops, ())
          (fun e m' => Q (false, e, ()) m') store)) m2
      else store m2) m1) m

theorem lkLeanAddAxiomGenSpec_mono
    {S_chkCv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hStM : SpecMono S_store) :
    SpecMono (lkLeanAddAxiomGenSpec S_chkCv S_store) := by
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddAxiomGenSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_ad h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 0) h1 fun ⟨v, ⟨⟩⟩ m2 h2 => ?_
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    exact lkCps_mono lkCtorGetSpec_mono_ad h2 fun _ _ h =>
      lkCps_mono (lkScalarU8GetSpec_mono_ad 8) h fun _ _ h =>
      lkExpVoidCps_mono hCvM h (fun _ _ => hi _ _) fun _ h => lkCps_mono hStM h hi
  · rw [ite_eq_right hc] at h2 ⊢; exact lkCps_mono hStM h2 hi

theorem lean__add_axiom_gen_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkCv : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hStM : SpecMono S_store)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAxU : Γ.Has "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv) :
    ∀ xs m Q X, lkLeanAddAxiomGenSpec S_chkCv S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_axiom.body xs m Q X := by
  dsimp [lean__add_axiom]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_axiom_body; dsimp only [lkLeanAddAxiomGenSpec] at h
  ad_g4 h; sym => fsteps; ftactic =>
  abind hKind lkObjTagSpec_mono_ad h k
  by_cases hk : k ≠ 0#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk0 : k = 0#32 := Classical.not_not.mp hk; subst hk0
  sym => fsteps; ftactic =>
  astep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    astep hGet lkCtorGetSpec_mono_ad h; sym => fsteps; ftactic =>
    abind hAxU (lkScalarU8GetSpec_mono_ad 8) h iu
    by_cases hiu : iu ≠ 0#32
    · rw [ite_eq_left hiu] at h; sym => fsteps; ftactic =>
      atry_void hChkCv hCvM h; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
    · rw [ite_eq_right hiu] at h; have hiu0 : iu = 0#32 := Classical.not_not.mp hiu; subst hiu0
      sym => fsteps; ftactic =>
      atry_void hChkCv hCvM h; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
  · rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
    sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

/-- Generalized `lean::add_defn` spec parameterized by
`S_chkCv`, `S_chkVal`, `S_store`, `S_erase`. -/
@[expose] def lkLeanAddDefnGenSpec
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (S_erase : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 1#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkCps (lkScalarU8GetSpec 32) (v, ()) (fun (safety, ()) m2 =>
      if safety = 0#32 then
        let postHdr := fun m3 =>
          lkExpVoidCps S_store (rt, pool, env, decl, check, ()) errQ
            (fun m4 => if check ≠ 0#32 then
              lkExpVoidCps S_chkVal (rt, env, cval, val, 0#32, ops, ())
                (fun e m5 => lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
                  lkCps S_erase (rt, pool, env, nm, ()) (fun _ m6 =>
                    Q (false, e, ()) m6)) m5)
                (fun m5 => Q (true, 0#32, ()) m5) m4
            else Q (true, 0#32, ()) m4) m3
        if check ≠ 0#32 then
          lkExpVoidCps S_chkCv (rt, pool, env, cval, 0#32, ops, ()) errQ postHdr m2
        else postHdr m2
      else
        let store := fun m3 => lkCps S_store (rt, pool, env, decl, check, ()) Q m3
        if check ≠ 0#32 then
          lkExpVoidCps S_chkCv (rt, pool, env, cval, 1#32, ops, ()) errQ
            (lkExpVoidCps S_chkVal (rt, env, cval, val, 1#32, ops, ()) errQ store) m2
        else store m2)))) m1) m

theorem lkLeanAddDefnGenSpec_mono
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    {S_erase : Spec [i64, i64, i64, i64] [i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hErM : SpecMono S_erase) :
    SpecMono (lkLeanAddDefnGenSpec S_chkCv S_chkVal S_store S_erase) := by
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddDefnGenSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_ad h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 0) h1 fun _ _ h =>
    lkCps_mono lkCtorGetSpec_mono_ad h fun ⟨cval, ⟨⟩⟩ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun ⟨val, ⟨⟩⟩ _ h =>
    lkCps_mono (lkScalarU8GetSpec_mono_ad 32) h fun ⟨saf, ⟨⟩⟩ m2 h2 => ?_
  by_cases hs : saf = 0#32
  · rw [ite_eq_left hs] at h2 ⊢
    have hPost : ∀ m3, lkExpVoidCps S_store (rt, pool, env, decl, chk, ())
        (fun e m' => Q1 (false, e, ()) m') (fun m4 => if chk ≠ 0#32 then
          lkExpVoidCps S_chkVal (rt, env, cval, val, 0#32, ops, ())
            (fun e m5 => lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
              lkCps S_erase (rt, pool, env, nm, ()) (fun _ m6 => Q1 (false, e, ()) m6)) m5)
            (fun m5 => Q1 (true, 0#32, ()) m5) m4
          else Q1 (true, 0#32, ()) m4) m3 →
        lkExpVoidCps S_store (rt, pool, env, decl, chk, ())
        (fun e m' => Q2 (false, e, ()) m') (fun m4 => if chk ≠ 0#32 then
          lkExpVoidCps S_chkVal (rt, env, cval, val, 0#32, ops, ())
            (fun e m5 => lkCps (lkFieldGetSpec 0) (cval, ()) (fun (nm, ()) =>
              lkCps S_erase (rt, pool, env, nm, ()) (fun _ m6 => Q2 (false, e, ()) m6)) m5)
            (fun m5 => Q2 (true, 0#32, ()) m5) m4
          else Q2 (true, 0#32, ()) m4) m3 := fun m3 hp =>
      lkExpVoidCps_mono hStM hp (fun _ _ => hi _ _) fun m4 h4 => by
        by_cases hc : chk ≠ 0#32
        · rw [ite_eq_left hc] at h4 ⊢
          exact lkExpVoidCps_mono hValM h4
            (fun _ _ h5 => lkCps_mono (lkFieldGetSpec_mono 0) h5 fun _ _ h6 =>
              lkCps_mono hErM h6 fun _ _ => hi _ _) fun _ => hi _ _
        · rw [ite_eq_right hc] at h4 ⊢; exact hi _ _ h4
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at h2 ⊢
      exact lkExpVoidCps_mono hCvM h2 (fun _ _ => hi _ _) fun m3 h3 => hPost m3 h3
    · rw [ite_eq_right hc] at h2 ⊢; exact hPost m2 h2
  · rw [ite_eq_right hs] at h2 ⊢
    by_cases hc : chk ≠ 0#32
    · rw [ite_eq_left hc] at h2 ⊢
      exact lkExpVoidCps_mono hCvM h2 (fun _ _ => hi _ _) fun _ h3 =>
        lkExpVoidCps_mono hValM h3 (fun _ _ => hi _ _) fun _ h4 => lkCps_mono hStM h4 hi
    · rw [ite_eq_right hc] at h2 ⊢; exact lkCps_mono hStM h2 hi

theorem lean__add_defn_gen_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    {S_erase : Spec [i64, i64, i64, i64] [i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hErM : SpecMono S_erase)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store) (hErase : Γ.Has "lk_env_erase" S_erase)
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lean__check_val_has_type" S_chkVal) :
    ∀ xs m Q X, lkLeanAddDefnGenSpec S_chkCv S_chkVal S_store S_erase xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_defn.body xs m Q X := by
  dsimp [lean__add_defn]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_defn_body; dsimp only [lkLeanAddDefnGenSpec] at h
  ad_g4 h; sym => fsteps; ftactic =>
  abind hKind lkObjTagSpec_mono_ad h k
  by_cases hk : k ≠ 1#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk1 : k = 1#32 := Classical.not_not.mp hk; subst hk1
  sym => fsteps; ftactic =>
  astep hVal (lkFieldGetSpec_mono 0) h; astep hGet lkCtorGetSpec_mono_ad h
  astep hDefV (lkFieldGetSpec_mono 1) h; abind hSaf (lkScalarU8GetSpec_mono_ad 32) h safety
  by_cases hs0 : safety = 0#32
  · rw [ite_eq_left hs0] at h; subst hs0
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      atry_void hChkCv hCvM h; sym => fsteps; ftactic =>
      atry_void hStore hStM h; rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hChkVal hValM h ?_; clear h
      rintro ⟨ok, e, ⟨⟩⟩ _ h; cases ok
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          astep hCvNm (lkFieldGetSpec_mono 0) h
          exact wpRoInd_call_m hErase hErM h fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps
    rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
    sym => fsteps; ftactic =>
    atry_void hStore hStM h; simp only [not_true_eq_false, ↓reduceIte] at h; sym => fsteps
  rw [ite_eq_right hs0] at h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    atry_void hChkCv hCvM h; sym => fsteps; ftactic =>
    atry_void hChkVal hValM h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

/-- Generalized `lean::add_thm` spec parameterized by `Ψ`, `S_chkCv`, `S_chkVal`, `S_store`. -/
@[expose] def lkLeanAddThmGenSpec (Ψ : CodeSpecEnv)
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 2#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        if ops = 0#64 then Q (false, 13#32, ()) m2
        else ∃ (propFn : BitVec 64) (Rp : Mem 64 → Prop),
          (cell64 (ops + 16#64) propFn ⋆ Rp) m2 ∧
          if propFn = 0#64 then Q (false, 13#32, ()) m2
          else lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
          lkCps (lkFieldGetSpec 2) (cval, ()) (fun (ty, ()) =>
          lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
          lkExpVoidCps S_chkCv (rt, pool, env, cval, 1#32, ops, ()) errQ
          (lkExpBoolCps (lkTcIsPropExtSpec Ψ) (rt, ops, env, 1#32, ty, ()) errQ fun isP m3 =>
            if isP = false then Q (false, 12#32, ()) m3
            else lkExpVoidCps S_chkVal (rt, env, cval, val, 1#32, ops, ()) errQ store m3)))) m2
      else store m2) m1) m

theorem lkLeanAddThmGenSpec_mono (Ψ : CodeSpecEnv)
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store) :
    SpecMono (lkLeanAddThmGenSpec Ψ S_chkCv S_chkVal S_store) := by
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddThmGenSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_ad h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 0) h1 fun ⟨v, ⟨⟩⟩ m2 h2 => ?_
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    by_cases ho : ops = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right ho] at h2 ⊢; rcases h2 with ⟨pF, Rp, hmp, hbr⟩; refine ⟨pF, Rp, hmp, ?_⟩
    by_cases hp : pF = 0#64; · rw [ite_eq_left hp] at hbr ⊢; exact hi _ _ hbr
    rw [ite_eq_right hp] at hbr ⊢
    exact lkCps_mono lkCtorGetSpec_mono_ad hbr fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 2) h fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
      lkExpVoidCps_mono hCvM h (fun _ _ => hi _ _) fun _ h =>
      lkExpBoolCps_mono (lkTcIsPropExtSpec_mono Ψ) h (fun _ _ => hi _ _) fun isP _ h => by
        cases isP
        · simp only [↓reduceIte] at h ⊢; exact hi _ _ h
        · simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢
          exact lkExpVoidCps_mono hValM h (fun _ _ => hi _ _) fun _ h => lkCps_mono hStM h hi
  · rw [ite_eq_right hc] at h2 ⊢; exact lkCps_mono hStM h2 hi

theorem lean__add_thm_gen_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hIsProp : Γ.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ))
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lean__check_val_has_type" S_chkVal) :
    ∀ xs m Q X, lkLeanAddThmGenSpec Ψ S_chkCv S_chkVal S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_thm.body xs m Q X := by
  dsimp [lean__add_thm]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_thm_body; dsimp only [lkLeanAddThmGenSpec] at h
  ad_g4 h; sym => fsteps; ftactic =>
  abind hKind lkObjTagSpec_mono_ad h k
  by_cases hk : k ≠ 2#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk2 : k = 2#32 := Classical.not_not.mp hk; subst hk2
  sym => fsteps; ftactic =>
  astep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h
    by_cases hops : ops = 0#64; · rw [ite_eq_left hops] at h; subst hops; sym => fsteps
    rw [ite_eq_right hops] at h; rcases h with ⟨propFn, Rp, hmp, hbr⟩
    by_cases hpf : propFn = 0#64; · rw [ite_eq_left hpf] at hbr; subst hpf; sym => fsteps
    rw [ite_eq_right hpf] at hbr; sym => fsteps; ftactic =>
    clear Rp hmp
    astep hGet lkCtorGetSpec_mono_ad hbr; astep hTy (lkFieldGetSpec_mono 2) hbr
    astep hThmV (lkFieldGetSpec_mono 1) hbr
    atry_void hChkCv hCvM hbr; sym => fsteps; ftactic =>
    atry_bool hIsProp (lkTcIsPropExtSpec_mono Ψ) hbr isP
    cases isP; · simp only [↓reduceIte] at hbr; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hbr; sym => fsteps; ftactic =>
    atry_void hChkVal hValM hbr; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM hbr fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

/-- Generalized `lean::add_opaque` spec parameterized by `S_chkCv`, `S_chkVal`, `S_store`. -/
@[expose] def lkLeanAddOpaqueGenSpec
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 3#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (v, ()) m2 =>
      let store := fun m' => lkCps S_store (rt, pool, env, decl, check, ()) Q m'
      if check ≠ 0#32 then
        lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
        lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
        lkExpVoidCps S_chkCv (rt, pool, env, cval, 1#32, ops, ()) errQ
        (lkExpVoidCps S_chkVal (rt, env, cval, val, 1#32, ops, ()) errQ store))) m2
      else store m2) m1) m

theorem lkLeanAddOpaqueGenSpec_mono
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store) :
    SpecMono (lkLeanAddOpaqueGenSpec S_chkCv S_chkVal S_store) := by
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddOpaqueGenSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_ad h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 0) h1 fun ⟨v, ⟨⟩⟩ m2 h2 => ?_
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢
    exact lkCps_mono lkCtorGetSpec_mono_ad h2 fun _ _ h =>
      lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
      lkExpVoidCps_mono hCvM h (fun _ _ => hi _ _) fun _ h =>
      lkExpVoidCps_mono hValM h (fun _ _ => hi _ _) fun _ h => lkCps_mono hStM h hi
  · rw [ite_eq_right hc] at h2 ⊢; exact lkCps_mono hStM h2 hi

theorem lean__add_opaque_gen_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hOpV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1))
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lean__check_val_has_type" S_chkVal) :
    ∀ xs m Q X, lkLeanAddOpaqueGenSpec S_chkCv S_chkVal S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_opaque.body xs m Q X := by
  dsimp [lean__add_opaque]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_opaque_body; dsimp only [lkLeanAddOpaqueGenSpec] at h
  ad_g4 h; sym => fsteps; ftactic =>
  abind hKind lkObjTagSpec_mono_ad h k
  by_cases hk : k ≠ 3#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk3 : k = 3#32 := Classical.not_not.mp hk; subst hk3
  sym => fsteps; ftactic =>
  astep hVal (lkFieldGetSpec_mono 0) h
  by_cases hchk : check ≠ 0#32
  · rw [ite_eq_left hchk] at h; sym => fsteps; ftactic =>
    astep hGet lkCtorGetSpec_mono_ad h; astep hOpV (lkFieldGetSpec_mono 1) h
    atry_void hChkCv hCvM h; sym => fsteps; ftactic =>
    atry_void hChkVal hValM h; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq
  rw [ite_eq_right hchk] at h; have hc0 : check = 0#32 := Classical.not_not.mp hchk; subst hc0
  sym => fsteps; ftactic => exact wpRoInd_call_m hStore hStM h fun _ _ hq => hq

/-- Ext-backed provisional insertion loop spec for `lean::add_mutual` (`lkCinfoMkDefnObjSpec`,
`lkEnvRollbackMutualExtSpec`, `lkDecExtOrDecodeSpec`). -/
@[expose] def lkMutualAddSegExt (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32])
    (rt pool env vs : BitVec 64) (check : BitVec 32) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → (Mem 64 → Prop) → Prop
  | 0, cur, m, _, K => isTaggedScalar cur = true ∧ K m
  | n + 1, cur, m, Q, K =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkIncSpec (v, ()) (fun () =>
    lkCps lkCinfoMkDefnReachSpec (rt, v, ()) (fun (ci, ()) m1 =>
      if ci = 0#64 then
        lkCps lkEnvRollbackMutualExtSpec (rt, pool, env, vs, cur, ())
          (fun () m2 => Q (false, 15#32, ()) m2) m1
      else lkExpVoidCps S_store (rt, pool, env, ci, check, ())
        (fun e m2 => lkCps lkEnvRollbackMutualExtSpec (rt, pool, env, vs, cur, ()) (fun () =>
          lkCps lkDecReachSpec (rt, ci, ()) (fun _ m3 => Q (false, e, ()) m3)) m2)
        (lkCps lkListTailSpec (cur, ()) (fun (nxt, ()) =>
          lkCps lkDecReachSpec (rt, ci, ()) (fun _ m3 =>
            lkMutualAddSegExt S_store rt pool env vs check n nxt m3 Q K))) m1))) m

/-- Ext-backed body-check loop spec for `lean::add_mutual` (`lkEnvRollbackMutualExtSpec`). -/
@[expose] def lkMutualBodySegExt (S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (rt pool env vs ops : BitVec 64) (safety : BitVec 32) :
    Nat → BitVec 64 → Mem 64 → Post [.bool, i32] → Prop
  | 0, cur, m, Q => isTaggedScalar cur = true ∧ Q (true, 0#32, ()) m
  | n + 1, cur, m, Q =>
    isTaggedScalar cur = false ∧
    lkCps lkListHeadSpec (cur, ()) (fun (v, ()) =>
    lkCps lkCtorGetSpec (v, 0#32, ()) (fun (cval, ()) =>
    lkCps (lkFieldGetSpec 1) (v, ()) (fun (val, ()) =>
    lkExpVoidCps S_chkVal (rt, env, cval, val, safety, ops, ())
      (fun e m1 => lkCps lkEnvRollbackMutualExtSpec (rt, pool, env, vs, 1#64, ())
        (fun () m2 => Q (false, e, ()) m2) m1)
      (lkCps lkListTailSpec (cur, ()) fun (nxt, ()) m2 =>
        lkMutualBodySegExt S_chkVal rt pool env vs ops safety n nxt m2 Q)))) m

/-- Ext-backed `lean::add_mutual` spec covering BOTH empty/safe rejection AND non-empty
unsafe/partial mutual definition loops + full rollback! -/
@[expose] def lkLeanAddMutualExtSpec
    (S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32])
    (S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true then
      Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m1 =>
    if k ≠ 5#32 then Q (false, 13#32, ()) m1
    else lkCps (lkFieldGetSpec 0) (decl, ()) (fun (vs, ()) m2 =>
    if vs = 0#64 ∨ isTaggedScalar vs = true then Q (false, 13#32, ()) m2
    else lkCps lkListHeadSpec (vs, ()) (fun (first, ()) =>
    lkCps (lkScalarU8GetSpec 32) (first, ()) (fun (safety, ()) m3 =>
    if safety = 1#32 then Q (false, 13#32, ()) m3
    else lkCps lkCtorGetSpec (first, 0#32, ()) (fun (fcv, ()) =>
    lkCps (lkFieldGetSpec 1) (fcv, ()) (fun (lparams, ()) m4 =>
      let addAndBody := fun m5 =>
        ∃ na : Nat, lkMutualAddSegExt S_store rt pool env vs check na vs m5 Q fun m6 =>
          if check ≠ 0#32 then
            ∃ nb : Nat, lkMutualBodySegExt S_chkVal rt pool env vs ops safety nb vs m6 Q
          else Q (true, 0#32, ()) m6
      if check ≠ 0#32 then
        ∃ nh : Nat, lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety nh vs m4 Q addAndBody
      else addAndBody m4)) m3)) m2) m1) m

theorem lkLeanAddMutualExtSpec_mono
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store) :
    SpecMono (lkLeanAddMutualExtSpec S_chkCv S_chkVal S_store) := by
  have hDupM : ∀ {pool cur vnm : BitVec 64} {d : Nat} {prev : BitVec 64} {m : Mem 64}
      {Q1 Q2 : Post [.bool, i32]} {K1 K2 : Mem 64 → Prop},
      lkMutualDupSeg pool cur vnm d prev m Q1 K1 →
      (∀ r m', Q1 r m' → Q2 r m') → (∀ m', K1 m' → K2 m') →
      lkMutualDupSeg pool cur vnm d prev m Q2 K2 := by
    intro pool cur vnm d; induction d with
    | zero => intro _ _ _ _ _ _ ⟨h1, h2⟩ _ hK; exact ⟨h1, hK _ h2⟩
    | succ k ih =>
      intro _ _ _ _ _ _ ⟨hne, h⟩ hQ hK
      refine ⟨hne, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
        lkCps_mono lkCtorGetSpec_mono_ad h fun _ _ h =>
        lkCps_mono (lkFieldGetSpec_mono 0) h fun ⟨pnm, ⟨⟩⟩ m1 h1 => ?_⟩
      dsimp only at h1 ⊢; by_cases hp : pnm = vnm
      · rw [ite_eq_left hp] at h1 ⊢; exact hQ _ _ h1
      · rw [ite_eq_right hp] at h1 ⊢
        refine lkCps_mono lkNameEqSpec_mono_ad h1 fun ⟨eq, ⟨⟩⟩ m2 h2 => ?_
        by_cases he : eq ≠ 0#32
        · rw [ite_eq_left he] at h2 ⊢; exact hQ _ _ h2
        · rw [ite_eq_right he] at h2 ⊢
          exact lkCps_mono lkListTailSpec_mono_ad h2 fun _ _ h3 => ih h3 hQ hK
  have hHdrM : ∀ {rt pool env vs lps ops : BitVec 64} {saf : BitVec 32} {n : Nat} {cur : BitVec 64}
      {m : Mem 64} {Q1 Q2 : Post [.bool, i32]} {K1 K2 : Mem 64 → Prop},
      lkMutualHdrSeg S_chkCv rt pool env vs lps ops saf n cur m Q1 K1 →
      (∀ r m', Q1 r m' → Q2 r m') → (∀ m', K1 m' → K2 m') →
      lkMutualHdrSeg S_chkCv rt pool env vs lps ops saf n cur m Q2 K2 := by
    intro rt pool env vs lps ops saf n; induction n with
    | zero => intro _ _ _ _ _ _ ⟨h1, h2⟩ _ hK; exact ⟨h1, hK _ h2⟩
    | succ k ih =>
      intro _ _ _ _ _ _ ⟨hns, h⟩ hQ hK
      refine ⟨hns, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
        lkCps_mono (lkScalarU8GetSpec_mono_ad 32) h fun ⟨vsaf, ⟨⟩⟩ m1 h1 => ?_⟩
      dsimp only at h1 ⊢; by_cases hs : vsaf ≠ saf
      · rw [ite_eq_left hs] at h1 ⊢; exact hQ _ _ h1
      · rw [ite_eq_right hs] at h1 ⊢
        refine lkCps_mono lkCtorGetSpec_mono_ad h1 fun _ _ h =>
          lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
          lkCps_mono lkNameListEqSpec_mono_ad h fun ⟨leq, ⟨⟩⟩ m2 h2 => ?_
        by_cases hl : leq = 0#32
        · rw [ite_eq_left hl] at h2 ⊢; exact hQ _ _ h2
        · rw [ite_eq_right hl] at h2 ⊢
          refine lkCps_mono (lkFieldGetSpec_mono 0) h2 fun _ _ ⟨d, hd⟩ =>
            ⟨d, hDupM hd hQ fun _ h4 =>
            lkExpVoidCps_mono hCvM h4 (fun _ _ => hQ _ _)
              (fun _ h5 => lkCps_mono lkListTailSpec_mono_ad h5 fun _ _ h6 => ih h6 hQ hK)⟩
  have hBodyM : ∀ {rt pool env vs ops : BitVec 64} {saf : BitVec 32} {n : Nat} {cur : BitVec 64}
      {m : Mem 64} {Q1 Q2 : Post [.bool, i32]},
      lkMutualBodySegExt S_chkVal rt pool env vs ops saf n cur m Q1 →
      (∀ r m', Q1 r m' → Q2 r m') →
      lkMutualBodySegExt S_chkVal rt pool env vs ops saf n cur m Q2 := by
    intro rt pool env vs ops saf n; induction n with
    | zero => intro _ _ _ _ ⟨h1, h2⟩ hQ; exact ⟨h1, hQ _ _ h2⟩
    | succ k ih =>
      intro _ _ _ _ ⟨hns, h⟩ hQ
      exact ⟨hns, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
        lkCps_mono lkCtorGetSpec_mono_ad h fun _ _ h =>
        lkCps_mono (lkFieldGetSpec_mono 1) h fun _ _ h =>
        lkExpVoidCps_mono hValM h
          (fun _ _ h1 => lkCps_mono lkEnvRollbackMutualExtSpec_mono h1 fun _ _ => hQ _ _)
          fun _ h1 => lkCps_mono lkListTailSpec_mono_ad h1 fun _ _ h2 => ih h2 hQ⟩
  have hAddM : ∀ {rt pool env vs : BitVec 64} {chk : BitVec 32} {n : Nat} {cur : BitVec 64}
      {m : Mem 64} {Q1 Q2 : Post [.bool, i32]} {K1 K2 : Mem 64 → Prop},
      lkMutualAddSegExt S_store rt pool env vs chk n cur m Q1 K1 →
      (∀ r m', Q1 r m' → Q2 r m') → (∀ m', K1 m' → K2 m') →
      lkMutualAddSegExt S_store rt pool env vs chk n cur m Q2 K2 := by
    intro rt pool env vs chk n; induction n with
    | zero => intro _ _ _ _ _ _ ⟨h1, h2⟩ _ hK; exact ⟨h1, hK _ h2⟩
    | succ k ih =>
      intro _ _ _ _ _ _ ⟨hns, h⟩ hQ hK
      refine ⟨hns, lkCps_mono lkListHeadSpec_mono h fun _ _ h =>
        lkCps_mono lkIncSpec_mono h fun _ _ h =>
        lkCps_mono lkCinfoMkDefnReachSpec_mono h fun ⟨ci, ⟨⟩⟩ m1 h1 => ?_⟩
      dsimp only at h1 ⊢; by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h1 ⊢
        exact lkCps_mono lkEnvRollbackMutualExtSpec_mono h1 fun _ _ => hQ _ _
      · rw [ite_eq_right hci] at h1 ⊢
        exact lkExpVoidCps_mono hStM h1
          (fun _ _ h2 => lkCps_mono lkEnvRollbackMutualExtSpec_mono h2 fun _ _ h3 =>
            lkCps_mono lkDecReachSpec_mono h3 fun _ _ => hQ _ _)
          fun _ h2 => lkCps_mono lkListTailSpec_mono_ad h2 fun _ _ h3 =>
            lkCps_mono lkDecReachSpec_mono h3 fun _ _ h4 => ih h4 hQ hK
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddMutualExtSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 ∨ isTaggedScalar decl = true
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_ad h fun ⟨k, ⟨⟩⟩ m1 h1 => ?_
  by_cases hk : k ≠ 5#32; · rw [ite_eq_left hk] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk] at h1 ⊢
  refine lkCps_mono (lkFieldGetSpec_mono 0) h1 fun ⟨vs, ⟨⟩⟩ m2 h2 => ?_
  by_cases hvs : vs = 0#64 ∨ isTaggedScalar vs = true
  · rw [ite_eq_left hvs] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hvs] at h2 ⊢
  refine lkCps_mono lkListHeadSpec_mono h2 fun _ _ h =>
    lkCps_mono (lkScalarU8GetSpec_mono_ad 32) h fun ⟨saf, ⟨⟩⟩ m3 h3 => ?_
  by_cases hs : saf = 1#32; · rw [ite_eq_left hs] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hs] at h3 ⊢
  refine lkCps_mono lkCtorGetSpec_mono_ad h3 fun _ _ h =>
    lkCps_mono (lkFieldGetSpec_mono 1) h fun ⟨lps, ⟨⟩⟩ m4 h4 => ?_
  have hAB : ∀ m5, (∃ na, lkMutualAddSegExt S_store rt pool env vs chk na vs m5 Q1 fun m6 =>
      if chk ≠ 0#32 then ∃ nb, lkMutualBodySegExt S_chkVal rt pool env vs ops saf nb vs m6 Q1
      else Q1 (true, 0#32, ()) m6) →
      (∃ na, lkMutualAddSegExt S_store rt pool env vs chk na vs m5 Q2 fun m6 =>
        if chk ≠ 0#32 then ∃ nb, lkMutualBodySegExt S_chkVal rt pool env vs ops saf nb vs m6 Q2
        else Q2 (true, 0#32, ()) m6) := fun _ ⟨na, hna⟩ =>
    ⟨na, hAddM hna hi fun m6 h6 => by
      by_cases hc : chk ≠ 0#32
      · rw [ite_eq_left hc] at h6 ⊢; rcases h6 with ⟨nb, hnb⟩; exact ⟨nb, hBodyM hnb hi⟩
      · rw [ite_eq_right hc] at h6 ⊢; exact hi _ _ h6⟩
  by_cases hc : chk ≠ 0#32
  · rw [ite_eq_left hc] at h4 ⊢; rcases h4 with ⟨nh, hnh⟩; exact ⟨nh, hHdrM hnh hi hAB⟩
  · rw [ite_eq_right hc] at h4 ⊢; exact hAB m4 h4

theorem lean__add_mutual_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_chkCv S_chkVal : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    {S_store : Spec [i64, i64, i64, i64, i32] [.bool, i32]}
    (hCvM : SpecMono S_chkCv) (hValM : SpecMono S_chkVal) (hStM : SpecMono S_store)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNeq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hCvLp : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32))
    (hMkDef : Γ.Has "lk_cinfo_mk_defn" lkCinfoMkDefnReachSpec)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hVal : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hStore : Γ.Has "lean__env_store_const" S_store)
    (hLpsEq : Γ.Has "lk_name_list_eq" lkNameListEqSpec)
    (hRb : Γ.Has "lk_env_rollback_mutual" lkEnvRollbackMutualExtSpec)
    (hChkCv : Γ.Has "lean__check_constant_val" S_chkCv)
    (hChkVal : Γ.Has "lean__check_val_has_type" S_chkVal) :
    ∀ xs m Q X, lkLeanAddMutualExtSpec S_chkCv S_chkVal S_store xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_mutual.body xs m Q X := by
  dsimp [lean__add_mutual]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_mutual_body; dsimp only [lkLeanAddMutualExtSpec] at h
  ad_g4 h; sym => fsteps; ftactic =>
  abind hKind lkObjTagSpec_mono_ad h k
  by_cases hk : k ≠ 5#32; · rw [ite_eq_left hk] at h; sym => fsteps
  rw [ite_eq_right hk] at h; have hk5 : k = 5#32 := Classical.not_not.mp hk; subst hk5
  sym => fsteps; ftactic =>
  abind hVal (lkFieldGetSpec_mono 0) h vs
  by_cases hvs : vs = 0#64 ∨ isTaggedScalar vs = true
  · rw [ite_eq_left hvs] at h; rcases hvs with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne vs).mp hsc
      by_cases h1 : vs = 0#64; · subst h1; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hvs] at h
  have hvs0 : vs ≠ 0#64 := fun hx => hvs (Or.inl hx)
  have hvsNs := (isTaggedScalar_false_iff_and1_eq vs).mp
    (Bool.eq_false_iff.mpr fun hx => hvs (Or.inr hx))
  sym => fsteps; ftactic =>
  astep hHead lkListHeadSpec_mono h; abind hSaf (lkScalarU8GetSpec_mono_ad 32) h safety
  by_cases hs1 : safety = 1#32; · rw [ite_eq_left hs1] at h; subst hs1; sym => fsteps
  rw [ite_eq_right hs1] at h; sym => fsteps; ftactic =>
  astep hGet lkCtorGetSpec_mono_ad h; abind hCvLp (lkFieldGetSpec_mono 1) h lparams
  refine FC.Head.wpRoInd_join_group (ts := [])
    (fun _ m5 => ∃ na : Nat, lkMutualAddSegExt S_store rt pool env vs check na vs m5 Q fun m6 =>
      if check ≠ 0#32 then
        ∃ nb : Nat, lkMutualBodySegExt S_chkVal rt pool env vs ops safety nb vs m6 Q
      else Q (true, 0#32, ()) m6) ?_ ?_
  · rintro _J ⟨⟩ m5 ⟨na0, hadd0⟩
    clear h hKind hVal hLpsEq hSaf hCvLp hNeq hCvNm hChkCv hCvM
    sym => fsteps_nogrp; ftactic =>
    refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1)
      (fun s ma => lkMutualAddSegExt S_store rt pool env vs check s.1 s.2 ma Q fun m6 =>
        if check ≠ 0#32 then
          ∃ nb : Nat, lkMutualBodySegExt S_chkVal rt pool env vs ops safety nb vs m6 Q
        else Q (true, 0#32, ()) m6)
      (fun _L hL => hL (na0, vs) m5 hadd0) fun _L ⟨na, curA⟩ ma haSeg ihA => ?_
    dsimp only [Blocks.get] at haSeg ⊢
    cases na with
    | zero =>
      rcases haSeg with ⟨hsc, hK⟩; clear ihA
      have hand := (isTaggedScalar_iff_and1_ne curA).mp hsc
      by_cases hchk2 : check ≠ 0#32
      · rw [ite_eq_left hchk2] at hK; rcases hK with ⟨nb0, hbod0⟩
        sym => fsteps_nogrp; ftactic =>
        refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
          (fun s => (s.2, ())) (fun s => s.1)
          (fun s mb => lkMutualBodySegExt S_chkVal rt pool env vs ops safety s.1 s.2 mb Q)
          (fun _LB hLB => hLB (nb0, vs) ma hbod0) fun _LB ⟨nb, curB⟩ mb hbSeg ihB => ?_
        dsimp only [Blocks.get] at hbSeg ⊢
        cases nb with
        | zero =>
          rcases hbSeg with ⟨hscB, hqB⟩; clear ihB
          have handB := (isTaggedScalar_iff_and1_ne curB).mp hscB; sym => fsteps
        | succ kb =>
          rcases hbSeg with ⟨hnsB, hbod⟩
          have handB0 := (isTaggedScalar_false_iff_and1_eq curB).mp hnsB
          sym => fsteps; ftactic =>
          astep hHead lkListHeadSpec_mono hbod; astep hGet lkCtorGetSpec_mono_ad hbod
          astep hDefV (lkFieldGetSpec_mono 1) hbod; dsimp only [lkExpVoidCps] at hbod
          refine wpRoInd_call_m hChkVal hValM hbod ?_; clear hbod
          rintro ⟨okB, eB, ⟨⟩⟩ _ hbod; cases okB
          · simp only [↓reduceIte] at hbod; sym => fsteps; ftactic =>
              exact wpRoInd_call_m hRb lkEnvRollbackMutualExtSpec_mono hbod
                fun () _ _ => by sym => fsteps
          simp only [Bool.true_eq_false, ↓reduceIte] at hbod; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono_ad hbod ?_; clear hbod
          rintro ⟨nxtB, ⟨⟩⟩ mb2 hnxtB; exact ihB (kb, nxtB) mb2 (Nat.lt_succ_self kb) hnxtB
      rw [ite_eq_right hchk2] at hK; have hc0' : check = 0#32 := Classical.not_not.mp hchk2
      subst hc0'; sym => fsteps
    | succ ka =>
      rcases haSeg with ⟨hnsA, hadd⟩
      have handA0 := (isTaggedScalar_false_iff_and1_eq curA).mp hnsA
      sym => fsteps; ftactic =>
      astep hHead lkListHeadSpec_mono hadd; astep hInc lkIncSpec_mono hadd
      abind hMkDef lkCinfoMkDefnReachSpec_mono hadd ci
      by_cases hci0 : ci = 0#64
      · rw [ite_eq_left hci0] at hadd; subst hci0; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hRb lkEnvRollbackMutualExtSpec_mono hadd
            fun () _ _ => by sym => fsteps
      rw [ite_eq_right hci0] at hadd; dsimp only [lkExpVoidCps] at hadd; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hStore hStM hadd ?_; clear hadd
      rintro ⟨okA, eA, ⟨⟩⟩ _ hadd; cases okA
      · simp only [↓reduceIte] at hadd; sym => fsteps; ftactic =>
          astep hRb lkEnvRollbackMutualExtSpec_mono hadd; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec lkDecReachSpec_mono hadd fun _ _ _ => by sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at hadd; sym => fsteps; ftactic =>
      abind hTail lkListTailSpec_mono_ad hadd nxtA; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec lkDecReachSpec_mono hadd ?_; clear hadd
      rintro _ ma2 hnxtA; exact ihA (ka, nxtA) ma2 (Nat.lt_succ_self ka) hnxtA
  · intro J hJ
    clear hKind hVal hInc hDec hDefV hMkDef hStore hStM hRb hChkVal hValM
    by_cases hchk : check ≠ 0#32
    · rw [ite_eq_left hchk] at h; rcases h with ⟨nh0, hhdr0⟩
      sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1)
        (fun s mh => lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety s.1 s.2 mh Q
          fun m5 => ∃ na : Nat, lkMutualAddSegExt S_store rt pool env vs check na vs m5 Q fun m6 =>
            if check ≠ 0#32 then
              ∃ nb : Nat, lkMutualBodySegExt S_chkVal rt pool env vs ops safety nb vs m6 Q
            else Q (true, 0#32, ()) m6)
        (fun _LH hLH => hLH (nh0, vs) _ hhdr0) fun _LH ⟨nh, curH⟩ mh hhSeg ihH => ?_
      dsimp only [Blocks.get] at hhSeg ⊢
      cases nh with
      | zero =>
        rcases hhSeg with ⟨hscH, hPost⟩; clear ihH
        have handH := (isTaggedScalar_iff_and1_ne curH).mp hscH
        sym => fsteps; ftactic => exact hPost
      | succ kh =>
        rcases hhSeg with ⟨hnsH, hhdr⟩
        have handH0 := (isTaggedScalar_false_iff_and1_eq curH).mp hnsH
        sym => fsteps; ftactic =>
        astep hHead lkListHeadSpec_mono hhdr; abind hSaf (lkScalarU8GetSpec_mono_ad 32) hhdr vsaf
        by_cases hvsaf : vsaf ≠ safety; · rw [ite_eq_left hvsaf] at hhdr; sym => fsteps
        rw [ite_eq_right hvsaf] at hhdr; have hvsafE : vsaf = safety := Classical.not_not.mp hvsaf
        subst vsaf; sym => fsteps; ftactic =>
        abind hGet lkCtorGetSpec_mono_ad hhdr cval; astep hCvLp (lkFieldGetSpec_mono 1) hhdr
        abind hLpsEq lkNameListEqSpec_mono_ad hhdr leq
        by_cases hleq : leq = 0#32; · rw [ite_eq_left hleq] at hhdr; subst hleq; sym => fsteps
        rw [ite_eq_right hleq] at hhdr; sym => fsteps; ftactic =>
        abind hCvNm (lkFieldGetSpec_mono 0) hhdr vnm; rcases hhdr with ⟨d0, hdup0⟩
        sym => fsteps_nogrp; ftactic =>
        refine wpRoInd_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
          (fun s => (s.2, ())) (fun s => s.1)
          (fun s md => lkMutualDupSeg pool curH vnm s.1 s.2 md Q fun m4 =>
            @lkExpVoidCps [i64, i64, i64, i64, i32, i64] S_chkCv
              (rt, pool, env, cval, safety, ops, ()) (fun e m5 => Q (false, e, ()) m5)
              (@lkCps [i64] [i64] lkListTailSpec (curH, ()) fun (nxt, ()) m6 =>
                lkMutualHdrSeg S_chkCv rt pool env vs lparams ops safety kh nxt m6 Q fun m5' =>
                  ∃ na : Nat, lkMutualAddSegExt S_store rt pool env vs check na vs m5' Q fun m6' =>
                    if check ≠ 0#32 then
                      ∃ nb : Nat, lkMutualBodySegExt S_chkVal rt pool env vs ops safety nb vs m6' Q
                    else Q (true, 0#32, ()) m6') m4)
          (fun _LD hLD => hLD (d0, vs) _ hdup0) fun _LD ⟨d, prev⟩ md hdSeg ihD => ?_
        dsimp only [Blocks.get] at hdSeg ⊢
        cases d with
        | zero =>
          rcases hdSeg with ⟨rfl, hCv⟩; clear ihD; dsimp only [lkExpVoidCps] at hCv
          sym => fsteps; ftactic =>
          atry_void hChkCv hCvM hCv; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono_ad hCv ?_; clear hCv
          rintro ⟨nxtH, ⟨⟩⟩ mh2 hnxtH; exact ihH (kh, nxtH) mh2 (Nat.lt_succ_self kh) hnxtH
        | succ kd =>
          rcases hdSeg with ⟨hneP, hdp⟩; sym => fsteps; ftactic =>
          astep hHead lkListHeadSpec_mono hdp; astep hGet lkCtorGetSpec_mono_ad hdp
          abind hCvNm (lkFieldGetSpec_mono 0) hdp pnm
          by_cases hpeq : pnm = vnm; · rw [ite_eq_left hpeq] at hdp; subst hpeq; sym => fsteps
          rw [ite_eq_right hpeq] at hdp; sym => fsteps; ftactic =>
          abind hNeq lkNameEqSpec_mono_ad hdp eq
          by_cases heq : eq ≠ 0#32; · rw [ite_eq_left heq] at hdp; sym => fsteps
          rw [ite_eq_right heq] at hdp; have heq0 : eq = 0#32 := Classical.not_not.mp heq
          subst heq0; sym => fsteps; ftactic =>
          refine wpRoInd_call_m hTail lkListTailSpec_mono_ad hdp ?_; clear hdp
          rintro ⟨nxtP, ⟨⟩⟩ md2 hnxtP; exact ihD (kd, nxtP) md2 (Nat.lt_succ_self kd) hnxtP
    rw [ite_eq_right hchk] at h; have hchk0 : check = 0#32 := Classical.not_not.mp hchk
    subst hchk0; sym => fsteps_nogrp; ftactic => exact h

/-- Ext-backed `lean::add_decl` 7-tag dispatcher spec (`lkTcAddInductiveExtSpec`, unconditionally
`SpecMono` for ANY `Ψ`, ZERO `CodeSpecMono Ψ` needed!). -/
@[expose] def lkLeanAddDeclExtSpec (Ψ : CodeSpecEnv)
    (S_quot : Spec [i64, i64, i64] [i32])
    (S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [.bool, i32] :=
  fun (rt, pool, env, decl, check, ops, ()) m Q _ =>
    if rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then Q (false, 13#32, ()) m
    else lkCps lkObjTagSpec (decl, ()) (fun (k, ()) m2 =>
      if k = 4#32 then
        if decl ≠ 9#64 then Q (false, 13#32, ()) m2
        else lkCps S_quot (rt, pool, env, ()) (fun (rc, ()) =>
          lkCps lkExpectOkRcSpec (rt, rc, ()) Q) m2
      else if isTaggedScalar decl = true then Q (false, 13#32, ()) m2
      else if k = 0#32 then lkCps S_ax (rt, pool, env, decl, check, ops, ()) Q m2
      else if k = 1#32 then lkCps S_def (rt, pool, env, decl, check, ops, ()) Q m2
      else if k = 2#32 then lkCps S_thm (rt, pool, env, decl, check, ops, ()) Q m2
      else if k = 3#32 then lkCps S_opq (rt, pool, env, decl, check, ops, ()) Q m2
      else if k = 5#32 then lkCps S_mut (rt, pool, env, decl, check, ops, ()) Q m2
      else if k = 6#32 then lkCps (lkTcAddInductiveExtSpec Ψ) (rt, ops, pool, env, decl, ()) Q m2
      else Q (false, 13#32, ()) m2) m

theorem lkLeanAddDeclExtSpec_mono (Ψ : CodeSpecEnv)
    {S_quot : Spec [i64, i64, i64] [i32]}
    {S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    (hQM : SpecMono S_quot) (hAM : SpecMono S_ax) (hDM : SpecMono S_def) (hTM : SpecMono S_thm)
    (hOM : SpecMono S_opq) (hMM : SpecMono S_mut) :
    SpecMono (lkLeanAddDeclExtSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut) := by
  rintro ⟨rt, pool, env, decl, chk, ops, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkLeanAddDeclExtSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hb] at h ⊢
  refine lkCps_mono lkObjTagSpec_mono_ad h fun ⟨k, ⟨⟩⟩ m2 h2 => ?_
  by_cases h4 : k = 4#32
  · rw [ite_eq_left h4] at h2 ⊢
    by_cases h9 : decl ≠ 9#64; · rw [ite_eq_left h9] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right h9] at h2 ⊢
    exact lkCps_mono hQM h2 fun _ _ h3 => lkCps_mono lkExpectOkRcSpec_mono_ad h3 hi
  rw [ite_eq_right h4] at h2 ⊢
  by_cases hsc : isTaggedScalar decl = true; · rw [ite_eq_left hsc] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hsc] at h2 ⊢
  by_cases h0 : k = 0#32; · rw [ite_eq_left h0] at h2 ⊢; exact lkCps_mono hAM h2 hi
  rw [ite_eq_right h0] at h2 ⊢
  by_cases h1 : k = 1#32; · rw [ite_eq_left h1] at h2 ⊢; exact lkCps_mono hDM h2 hi
  rw [ite_eq_right h1] at h2 ⊢
  by_cases h2' : k = 2#32; · rw [ite_eq_left h2'] at h2 ⊢; exact lkCps_mono hTM h2 hi
  rw [ite_eq_right h2'] at h2 ⊢
  by_cases h3 : k = 3#32; · rw [ite_eq_left h3] at h2 ⊢; exact lkCps_mono hOM h2 hi
  rw [ite_eq_right h3] at h2 ⊢
  by_cases h5 : k = 5#32; · rw [ite_eq_left h5] at h2 ⊢; exact lkCps_mono hMM h2 hi
  rw [ite_eq_right h5] at h2 ⊢
  by_cases h6 : k = 6#32
  · rw [ite_eq_left h6] at h2 ⊢; exact lkCps_mono (lkTcAddInductiveExtSpec_mono Ψ) h2 hi
  · rw [ite_eq_right h6] at h2 ⊢; exact hi _ _ h2

theorem lean__add_decl_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_quot : Spec [i64, i64, i64] [i32]}
    {S_ax S_def S_thm S_opq S_mut : Spec [i64, i64, i64, i64, i32, i64] [.bool, i32]}
    (hQM : SpecMono S_quot) (hAM : SpecMono S_ax) (hDM : SpecMono S_def) (hTM : SpecMono S_thm)
    (hOM : SpecMono S_opq) (hMM : SpecMono S_mut)
    (hKind : Γ.Has "lk_decl_kind" lkObjTagSpec) (hOk : Γ.Has "lean__expect_ok_rc" lkExpectOkRcSpec)
    (hQuot : Γ.Has "lk_env_add_quot" S_quot) (hAx : Γ.Has "lean__add_axiom" S_ax)
    (hDef : Γ.Has "lean__add_defn" S_def) (hThm : Γ.Has "lean__add_thm" S_thm)
    (hOpq : Γ.Has "lean__add_opaque" S_opq) (hMut : Γ.Has "lean__add_mutual" S_mut)
    (hInd : Γ.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveExtSpec Ψ)) :
    ∀ xs m Q X, lkLeanAddDeclExtSpec Ψ S_quot S_ax S_def S_thm S_opq S_mut xs m Q X →
      Func.wpRoInd ro Γ Ψ lean__add_decl.body xs m Q X := by
  dsimp [lean__add_decl]; rintro ⟨rt, pool, env, decl, check, ops, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lean__add_decl_body; dsimp only [lkLeanAddDeclExtSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      sym => fsteps
    · by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
      by_cases h2 : env = 0#64; · subst h2; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hrt : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have henv : env ≠ 0#64 := fun hx => hb (Or.inr (.inl hx))
  have hd0 : decl ≠ 0#64 := fun hx => hb (Or.inr (.inr hx))
  sym => fsteps; ftactic =>
  abind hKind lkObjTagSpec_mono_ad h k
  by_cases hk4 : k = 4#32
  · rw [ite_eq_left hk4] at h; subst hk4; by_cases hd9 : decl ≠ 9#64
    · rw [ite_eq_left hd9] at h; sym => fsteps
    rw [ite_eq_right hd9] at h; have hd9e : decl = 9#64 := Classical.not_not.mp hd9; subst hd9e
    sym => fsteps; ftactic =>
    astep hQuot hQM h; exact wpRoInd_call_m hOk lkExpectOkRcSpec_mono_ad h fun _ _ hq => hq
  rw [ite_eq_right hk4] at h
  by_cases hsc : isTaggedScalar decl = true
  · rw [ite_eq_left hsc] at h; have hand := (isTaggedScalar_iff_and1_ne decl).mp hsc; sym => fsteps
  rw [ite_eq_right hsc] at h
  have hand0 := (isTaggedScalar_false_iff_and1_eq decl).mp (Bool.eq_false_iff.mpr hsc)
  by_cases hk0 : k = 0#32
  · rw [ite_eq_left hk0] at h; subst hk0; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hAx hAM h fun _ _ hq => hq
  rw [ite_eq_right hk0] at h; by_cases hk1 : k = 1#32
  · rw [ite_eq_left hk1] at h; subst hk1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDef hDM h fun _ _ hq => hq
  rw [ite_eq_right hk1] at h; by_cases hk2 : k = 2#32
  · rw [ite_eq_left hk2] at h; subst hk2; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hThm hTM h fun _ _ hq => hq
  rw [ite_eq_right hk2] at h; by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h; subst hk3; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hOpq hOM h fun _ _ hq => hq
  rw [ite_eq_right hk3] at h; by_cases hk5 : k = 5#32
  · rw [ite_eq_left hk5] at h; subst hk5; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hMut hMM h fun _ _ hq => hq
  rw [ite_eq_right hk5] at h; by_cases hk6 : k = 6#32
  · rw [ite_eq_left hk6] at h; subst hk6; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hInd (lkTcAddInductiveExtSpec_mono Ψ) h fun _ _ hq => hq
  rw [ite_eq_right hk6] at h; sym => fsteps

/-- Combined top-level `lk_env_add_decl` ext-backed spec over `lkSfEnvAddConstLocalSpec`,
`lkEnvEraseExtSpec`, `lkDecExtOrDecodeSpec`, `lkCinfoMkDefnObjSpec`, and parameterized leaf specs
`(S_st, S_upd, S_quot)`! -/
@[expose] def lkEnvAddDeclExtSpec (Ψ : CodeSpecEnv)
    (S_st : Spec [i64, i64] [i32])
    (S_upd : Spec [i64, i64, i64, i64] [i32])
    (S_quot : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  let S_store := lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
  let S_cv := lkLeanCheckConstantValExtSpec Ψ S_st
  let S_vt := lkLeanCheckValHasTypeExtSpec Ψ S_st
  lkCWrapVoidSpec (lkLeanAddDeclExtSpec Ψ S_quot
    (lkLeanAddAxiomGenSpec S_cv S_store)
    (lkLeanAddDefnGenSpec S_cv S_vt S_store lkEnvEraseExtSpec)
    (lkLeanAddThmGenSpec Ψ S_cv S_vt S_store)
    (lkLeanAddOpaqueGenSpec S_cv S_vt S_store)
    (lkLeanAddMutualExtSpec S_cv S_vt S_store))

theorem lkEnvAddDeclExtSpec_mono (Ψ : CodeSpecEnv)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot) :
    SpecMono (lkEnvAddDeclExtSpec Ψ S_st S_upd S_quot) := by
  have hStoreM : SpecMono
      (lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd) :=
    lkEnvStoreConstSpec_mono_ad lkSfEnvAddConstLocalSpec_mono
      (fun _ _ _ _ _ _ h _ => False.elim h) hUpdM
  have hCvM := lkLeanCheckConstantValExtSpec_mono Ψ hStM
  have hVtM := lkLeanCheckValHasTypeExtSpec_mono Ψ hStM
  have hLdM := lkLeanAddDeclExtSpec_mono Ψ hQM
    (lkLeanAddAxiomGenSpec_mono hCvM hStoreM)
    (lkLeanAddDefnGenSpec_mono hCvM hVtM hStoreM lkEnvEraseExtSpec_mono)
    (lkLeanAddThmGenSpec_mono Ψ hCvM hVtM hStoreM)
    (lkLeanAddOpaqueGenSpec_mono hCvM hVtM hStoreM)
    (lkLeanAddMutualExtSpec_mono hCvM hVtM hStoreM)
  exact fun _ _ _ _ _ _ h hi => lkCps_mono hLdM h fun ⟨ok, err, ⟨⟩⟩ _ h' => hi _ _ h'

/-! ## 3. Full 29-Function `sf3bEnvAt ... sf3bPreDeclHooks` Lifter (`lk_env_add_decl`) -/

attribute [local irreducible] lkEnvStoreConstSpec lkLeanCheckConstantValExtSpec
  lkLeanCheckValHasTypeExtSpec lkLeanAddAxiomGenSpec lkLeanAddDefnGenSpec lkLeanAddThmGenSpec
  lkLeanAddOpaqueGenSpec lkLeanAddMutualExtSpec lkLeanAddDeclExtSpec lkEnvAddDeclExtSpec

private theorem extendFnEnv_has_self_ad {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {f : Fn} {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro Γ Ψ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S := fun xs m Q _ hs => by
  dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
  exact ⟨rfl, rfl, hwp xs m Q (hxf xs m Q _ (fun _ _ _ _ => False) hs)⟩

private theorem extendFnEnv_has_self_wp_ad {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {f : Fn} {S : Spec f.as f.rs} (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ f.body xs m Q (fun _ _ _ _ => False)) :
    (extendFnEnv ro Ψ Γ f).Has f.name S :=
  extendFnEnv_has_self_ad hxf fun xs m Q hs => func_wp_to_wpRoInd (hwp xs m Q hs)

private theorem extendFnEnv_has_prev_ad {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {f : Fn} {g : Sym} {as rs : List Ty} {S : Spec as rs}
    (hx : EnvXFree Γ) (h : Γ.Has g S) (hne : g ≠ f.name) :
    (extendFnEnv ro Ψ Γ f).Has g S := fun xs m Q X hs =>
  (extendFnEnv_eq_of_ne hne).mpr (hx g as rs xs m Q X _ (h xs m Q X hs))

private theorem foldFnEnv_has_prev_ad {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as rs : List Ty} {S : Spec as rs}
    (hx : EnvXFree Γ) (h : Γ.Has g S) (hnot : (fs.map Fn.name).contains g = false) :
    (foldFnEnv ro Ψ Γ fs).Has g S := fun xs m Q X hs =>
  (foldFnEnv_eq_of_not_mem (not_mem_of_contains_false_ad hnot)).mpr
    (hx g as rs xs m Q X _ (h xs m Q X hs))

private theorem specMono_xFree_ad {as bs : List Ty} {S : Spec as bs} (hM : SpecMono S) :
    S.XFree := fun _ _ _ _ _ h => hM _ _ _ _ _ _ h fun _ _ hr => hr

/-- Lift real compiled `lk_env_add_decl` (`lkEnvAddDeclExtSpec`) directly into
`sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks` for ANY `SpecMono`
leaf specs `S_st`, `S_upd`, `S_quot` held by `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sf3b_has_env_add_decl_ext {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_st : Spec [i64, i64] [i32]} {S_upd : Spec [i64, i64, i64, i64] [i32]}
    {S_quot : Spec [i64, i64, i64] [i32]}
    (hStM : SpecMono S_st) (hUpdM : SpecMono S_upd) (hQM : SpecMono S_quot)
    (hSt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" S_st)
    (hUpd : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_update_clean_single" S_upd)
    (hQuot : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" S_quot) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "lk_env_add_decl"
      (lkEnvAddDeclExtSpec
        (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) S_st S_upd S_quot) := by
  let Ψ3b := sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  let Γ0 := sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
  have hxb : EnvXFree Γ0 := by unfold Γ0 sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  -- Lift any Layer-1 spec disjoint from `lkAddDecl_fns` into `Γ0` and preserve across steps!
  let L1Ok (Γ : Env) : Prop :=
    EnvXFree Γ ∧
    ∀ {g : Sym} {a b : List Ty} {S : Spec a b},
      (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      (lkSfIndHelperSrc_fns.map Fn.name).contains g = false →
      (sf3aPostFns.map Fn.name).contains g = false →
      (lkSfAdCbSrc_fns.map Fn.name).contains g = false →
      (lkAddDecl_fns.map Fn.name).contains g = false → Γ.Has g S
  have hL0 : L1Ok Γ0 := ⟨hxb, fun h1 c1 c2 c3 _ => by
    intro xs m Q X hs
    have h := sf3b_prefix_of_L1 (pre := []) deps modeV ro hL1Le h1
      (not_mem_of_contains_false_ad c1) (not_mem_of_contains_false_ad c2)
      (not_mem_of_contains_false_ad c3) (fun h => nomatch h) xs m Q X hs
    exact hxb _ _ _ xs m Q _ X h⟩
  have hStepL1 : ∀ {Γ : Env} {f : Fn}, L1Ok Γ →
      (lkAddDecl_fns.map Fn.name).contains f.name = true →
      L1Ok (extendFnEnv ro Ψ3b Γ f) := fun {_ _} hΓ hf =>
    ⟨extendFnEnv_xFree _ _ _ _, fun {_ _ _ _} h1 c1 c2 c3 c4 =>
      extendFnEnv_has_prev_ad hΓ.1 (hΓ.2 h1 c1 c2 c3 c4)
        (fun heq => by subst heq; rw [hf] at c4; cases c4)⟩
  have hL : ∀ {Γ : Env} {g : Sym} {a b : List Ty} {S : Spec a b},
      L1Ok Γ → (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      (((lkSfIndHelperSrc_fns.map Fn.name).contains g ||
        (sf3aPostFns.map Fn.name).contains g ||
        (lkSfAdCbSrc_fns.map Fn.name).contains g ||
        (lkAddDecl_fns.map Fn.name).contains g) = false) → Γ.Has g S :=
    fun hΓ hg h => by
      simp only [Bool.or_eq_false_iff] at h
      exact hΓ.2 hg h.1.1.1 h.1.1.2 h.1.2 h.2
  let hP := @extendFnEnv_has_prev_ad ro Ψ3b
  let S_store := lkEnvStoreConstSpec lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
  let S_cv := lkLeanCheckConstantValExtSpec Ψ3b S_st
  let S_vt := lkLeanCheckValHasTypeExtSpec Ψ3b S_st
  let S_ax := lkLeanAddAxiomGenSpec S_cv S_store
  let S_df := lkLeanAddDefnGenSpec S_cv S_vt S_store lkEnvEraseExtSpec
  let S_th := lkLeanAddThmGenSpec Ψ3b S_cv S_vt S_store
  let S_op := lkLeanAddOpaqueGenSpec S_cv S_vt S_store
  let S_mu := lkLeanAddMutualExtSpec S_cv S_vt S_store
  let S_ad := lkLeanAddDeclExtSpec Ψ3b S_quot S_ax S_df S_th S_op S_mu
  have hStoreM : SpecMono S_store :=
    lkEnvStoreConstSpec_mono_ad lkSfEnvAddConstLocalSpec_mono
      (fun _ _ _ _ _ _ h _ => False.elim h) hUpdM
  have hCvM : SpecMono S_cv := lkLeanCheckConstantValExtSpec_mono Ψ3b hStM
  have hVtM : SpecMono S_vt := lkLeanCheckValHasTypeExtSpec_mono Ψ3b hStM
  have hAxM : SpecMono S_ax := lkLeanAddAxiomGenSpec_mono hCvM hStoreM
  have hDfM : SpecMono S_df := lkLeanAddDefnGenSpec_mono hCvM hVtM hStoreM lkEnvEraseExtSpec_mono
  have hThM : SpecMono S_th := lkLeanAddThmGenSpec_mono Ψ3b hCvM hVtM hStoreM
  have hOpM : SpecMono S_op := lkLeanAddOpaqueGenSpec_mono hCvM hVtM hStoreM
  have hMuM : SpecMono S_mu := lkLeanAddMutualExtSpec_mono hCvM hVtM hStoreM
  have hAdM : SpecMono S_ad := lkLeanAddDeclExtSpec_mono Ψ3b hQM hAxM hDfM hThM hOpM hMuM
  -- Step 1..6: `lkAddDeclChecks_fns`
  let Γ1 := extendFnEnv ro Ψ3b Γ0 lk_check_name
  have hL1 : L1Ok Γ1 := hStepL1 hL0 (by t_kernel_rfl)
  have hChkNm1 : Γ1.Has "lk_check_name" lkCheckNameLocalSpec :=
    extendFnEnv_has_self_wp_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_check_name_local_wp Γ0
        (hL hL0 (sfCanonΓL1_has_env_contains_local ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ2 := extendFnEnv ro Ψ3b Γ1 lk_check_dup_univ_params
  have hL2 : L1Ok Γ2 := hStepL1 hL1 (by t_kernel_rfl)
  have hDup2 : Γ2.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec :=
    extendFnEnv_has_self_wp_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_check_dup_univ_params_wp Γ1
        (hL hL1 (sfCanonΓL1_has_list_head ro hndRt) (by t_kernel_rfl))
        (hL hL1 (sfCanonΓL1_has_list_tail ro hndRt) (by t_kernel_rfl))
        (hL hL1 (sfCanonΓL1_has_name_eq_ro ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ3 := extendFnEnv ro Ψ3b Γ2 lk_check_no_mvar_no_fvar
  have hL3 : L1Ok Γ3 := hStepL1 hL2 (by t_kernel_rfl)
  have hMv3 : Γ3.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
    extendFnEnv_has_self_wp_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_check_no_mvar_no_fvar_wp Γ2
        (hL hL2 (sfCanonΓL1_has_expr_has_mvar ro hndRt) (by t_kernel_rfl))
        (hL hL2 (sfCanonΓL1_has_expr_has_fvar ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ4 := extendFnEnv ro Ψ3b Γ3 lk_check_no_loose_bvars
  have hL4 : L1Ok Γ4 := hStepL1 hL3 (by t_kernel_rfl)
  have hLb4 : Γ4.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
    extendFnEnv_has_self_wp_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_check_no_loose_bvars_wp Γ3
        (hL hL3 (sfCanonΓL1_has_expr_has_loose_bvars ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ5 := extendFnEnv ro Ψ3b Γ4 lk_name_list_eq
  have hL5 : L1Ok Γ5 := hStepL1 hL4 (by t_kernel_rfl)
  have hLpsEq5 : Γ5.Has "lk_name_list_eq" lkNameListEqSpec :=
    extendFnEnv_has_self_wp_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_name_list_eq_wp Γ4
        (hL hL4 (sfCanonΓL1_has_list_head ro hndRt) (by t_kernel_rfl))
        (hL hL4 (sfCanonΓL1_has_list_tail ro hndRt) (by t_kernel_rfl))
        (hL hL4 (sfCanonΓL1_has_name_eq_ro ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ6 := extendFnEnv ro Ψ3b Γ5 lk_env_rollback_mutual
  have hL6 : L1Ok Γ6 := hStepL1 hL5 (by t_kernel_rfl)
  have hRb6 : Γ6.Has "lk_env_rollback_mutual" lkEnvRollbackMutualExtSpec :=
    extendFnEnv_has_self_wp_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lk_env_rollback_mutual_ext_wp Γ5
        (hL hL5 (sfCanonΓL1_has_list_head ro hndRt) (by t_kernel_rfl))
        (hL hL5 (sfCanonΓL1_has_list_tail ro hndRt) (by t_kernel_rfl))
        (hL hL5 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by t_kernel_rfl))
        (hL hL5 (sfCanonΓL1_has_cval_name ro hndRt) (by t_kernel_rfl))
        (hL hL5 (sfCanonΓL1_has_env_erase_ext ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  -- Step 7..13: `lean__add_decl_tc_*`, `lean__expect_ok_rc`, `lean__env_store_const`
  let Γ7 := extendFnEnv ro Ψ3b Γ6 lean__add_decl_tc_check
  have hL7 : L1Ok Γ7 := hStepL1 hL6 (by t_kernel_rfl)
  have hTcChk7 : Γ7.Has "lean__add_decl_tc_check" (lkTcExprCallExtSpec Ψ3b 0#64 13#32) :=
    extendFnEnv_has_self_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_check_ext_wp ro Γ6 Ψ3b
        (hL hL6 (sfCanonΓL1_has_dec_reach ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ8 := extendFnEnv ro Ψ3b Γ7 lean__add_decl_tc_ensure_sort
  have hL8 : L1Ok Γ8 := hStepL1 hL7 (by t_kernel_rfl)
  have hTcEs8 : Γ8.Has "lean__add_decl_tc_ensure_sort" (lkTcExprCallExtSpec Ψ3b 8#64 7#32) :=
    extendFnEnv_has_self_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_ensure_sort_ext_wp ro Γ7 Ψ3b
        (hL hL7 (sfCanonΓL1_has_dec_reach ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  let Γ9 := extendFnEnv ro Ψ3b Γ8 lean__add_decl_tc_is_prop
  have hL9 : L1Ok Γ9 := hStepL1 hL8 (by t_kernel_rfl)
  have hTcIp9 : Γ9.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ3b) :=
    extendFnEnv_has_self_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_prop_ext_wp ro Γ8 Ψ3b xs m Q _ hs
  let Γ10 := extendFnEnv ro Ψ3b Γ9 lean__add_decl_tc_is_def_eq
  have hL10 : L1Ok Γ10 := hStepL1 hL9 (by t_kernel_rfl)
  have hTcDeq10 : Γ10.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ3b) :=
    extendFnEnv_has_self_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_is_def_eq_ext_wp ro Γ9 Ψ3b xs m Q _ hs
  let Γ11 := extendFnEnv ro Ψ3b Γ10 lean__add_decl_tc_add_inductive
  have hL11 : L1Ok Γ11 := hStepL1 hL10 (by t_kernel_rfl)
  have hTcInd11 : Γ11.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveExtSpec Ψ3b) :=
    extendFnEnv_has_self_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__add_decl_tc_add_inductive_ext_wp ro Γ10 Ψ3b xs m Q _ hs
  let Γ12 := extendFnEnv ro Ψ3b Γ11 lean__expect_ok_rc
  have hL12 : L1Ok Γ12 := hStepL1 hL11 (by t_kernel_rfl)
  have hOk12 : Γ12.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    extendFnEnv_has_self_ad (fun _ _ _ _ _ h => h) fun xs m Q hs =>
      lean__expect_ok_rc_wp ro Γ11 Ψ3b xs m Q _ hs
  let Γ13 := extendFnEnv ro Ψ3b Γ12 lean__env_store_const
  have hL13 : L1Ok Γ13 := hStepL1 hL12 (by t_kernel_rfl)
  have hSto13 : Γ13.Has "lean__env_store_const" S_store :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hStoreM) fun xs m Q hs =>
      lean__env_store_const_wp ro Γ12 Ψ3b
        lkSfEnvAddConstLocalSpec (fun _ _ _ _ => False) S_upd
        lkSfEnvAddConstLocalSpec_mono (fun _ _ _ _ _ _ h _ => False.elim h) hUpdM
        (hL hL12 (sfCanonΓL1_has_env_add_const_local ro hndRt) (by t_kernel_rfl))
        (fun _ _ _ _ h => False.elim h) (hL hL12 hUpd (by t_kernel_rfl))
        (hL hL12 (sfCanonΓL1_has_env_invalidate_clean ro hndRt) (by t_kernel_rfl))
        (hL hL12 (sfCanonΓL1_has_quot_err_of_env_rc ro hndRt) (by t_kernel_rfl)) xs m Q _ hs
  -- Step 14: `lean__check_constant_val`
  have hChkNm13 : Γ13.Has "lk_check_name" lkCheckNameLocalSpec :=
    foldFnEnv_has_prev_ad (fs := [lk_check_dup_univ_params, lk_check_no_mvar_no_fvar,
      lk_check_no_loose_bvars, lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
      lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
      lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
      hL1.1 hChkNm1 (by t_kernel_rfl)
  have hDup13 : Γ13.Has "lk_check_dup_univ_params" lkCheckDupUnivParamsSpec :=
    foldFnEnv_has_prev_ad (fs := [lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
      lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
      lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
      lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
      hL2.1 hDup2 (by t_kernel_rfl)
  have hMv13 : Γ13.Has "lk_check_no_mvar_no_fvar" lkCheckNoMVarNoFVarSpec :=
    foldFnEnv_has_prev_ad (fs := [lk_check_no_loose_bvars, lk_name_list_eq, lk_env_rollback_mutual,
      lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
      lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
      lean__env_store_const]) hL3.1 hMv3 (by t_kernel_rfl)
  have hLb13 : Γ13.Has "lk_check_no_loose_bvars" lkCheckNoLooseBVarsSpec :=
    foldFnEnv_has_prev_ad (fs := [lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
      lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
      lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
      hL4.1 hLb4 (by t_kernel_rfl)
  have hTcChk13 : Γ13.Has "lean__add_decl_tc_check" (lkTcExprCallExtSpec Ψ3b 0#64 13#32) :=
    foldFnEnv_has_prev_ad (fs := [lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop,
      lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
      lean__env_store_const]) hL7.1 hTcChk7 (by t_kernel_rfl)
  have hTcEs13 : Γ13.Has "lean__add_decl_tc_ensure_sort" (lkTcExprCallExtSpec Ψ3b 8#64 7#32) :=
    foldFnEnv_has_prev_ad (fs := [lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
      lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const])
      hL8.1 hTcEs8 (by t_kernel_rfl)
  have hOk13 : Γ13.Has "lean__expect_ok_rc" lkExpectOkRcSpec := hP hL12.1 hOk12 (by decide)
  let Γ14 := extendFnEnv ro Ψ3b Γ13 lean__check_constant_val
  have hL14 : L1Ok Γ14 := hStepL1 hL13 (by t_kernel_rfl)
  have hCv14 : Γ14.Has "lean__check_constant_val" S_cv :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hCvM) fun xs m Q hs =>
      lean__check_constant_val_ext_wp ro Γ13 Ψ3b S_st hStM
        (hL hL13 (sfCanonΓL1_has_dec_reach ro hndRt) (by t_kernel_rfl))
        (hL hL13 (sfCanonΓL1_has_cval_name ro hndRt) (by t_kernel_rfl))
        (hL hL13 (sfCanonΓL1_has_cval_lparams ro hndRt) (by t_kernel_rfl))
        (hL hL13 (sfCanonΓL1_has_cval_type ro hndRt) (by t_kernel_rfl))
        hChkNm13 hDup13 hMv13 (hL hL13 hSt (by t_kernel_rfl))
        hLb13 hOk13 hTcChk13 hTcEs13 xs m Q _ hs
  -- Step 15: `lean__check_val_has_type`
  have hTcDeq14 : Γ14.Has "lean__add_decl_tc_is_def_eq" (lkTcIsDefEqExtSpec Ψ3b) :=
    foldFnEnv_has_prev_ad (fs := [lean__add_decl_tc_add_inductive, lean__expect_ok_rc,
      lean__env_store_const, lean__check_constant_val]) hL10.1 hTcDeq10 (by t_kernel_rfl)
  let Γ15 := extendFnEnv ro Ψ3b Γ14 lean__check_val_has_type
  have hL15 : L1Ok Γ15 := hStepL1 hL14 (by t_kernel_rfl)
  have hVt15 : Γ15.Has "lean__check_val_has_type" S_vt :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hVtM) fun xs m Q hs =>
      lean__check_val_has_type_ext_wp ro Γ14 Ψ3b S_st hStM
        (hL hL14 (sfCanonΓL1_has_dec_reach ro hndRt) (by t_kernel_rfl))
        (hL hL14 (sfCanonΓL1_has_cval_lparams ro hndRt) (by t_kernel_rfl))
        (hL hL14 (sfCanonΓL1_has_cval_type ro hndRt) (by t_kernel_rfl))
        (hP hL13.1 hMv13 (by decide)) (hL hL14 hSt (by t_kernel_rfl))
        (hP hL13.1 hLb13 (by decide)) (hP hL13.1 hOk13 (by decide))
        (hP hL13.1 hTcChk13 (by decide)) hTcDeq14 xs m Q _ hs
  -- Step 16: `lean__add_axiom`
  have hSto15 : Γ15.Has "lean__env_store_const" S_store :=
    foldFnEnv_has_prev_ad (fs := [lean__check_constant_val, lean__check_val_has_type])
      hL13.1 hSto13 (by t_kernel_rfl)
  have hCv15 : Γ15.Has "lean__check_constant_val" S_cv := hP hL14.1 hCv14 (by decide)
  let Γ16 := extendFnEnv ro Ψ3b Γ15 lean__add_axiom
  have hL16 : L1Ok Γ16 := hStepL1 hL15 (by t_kernel_rfl)
  have hAx16 : Γ16.Has "lean__add_axiom" S_ax :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hAxM) fun xs m Q hs =>
      lean__add_axiom_gen_wp ro Γ15 Ψ3b hCvM hStoreM
        (hL hL15 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by t_kernel_rfl))
        (hL hL15 (sfCanonΓL1_has_ax_val_is_unsafe ro hndRt) (by t_kernel_rfl))
        (hL hL15 (sfCanonΓL1_has_decl_kind ro hndRt) (by t_kernel_rfl))
        (hL hL15 (sfCanonΓL1_has_decl_val ro hndRt) (by t_kernel_rfl)) hSto15 hCv15 xs m Q _ hs
  -- Step 17: `lean__add_defn`
  have hSto16 : Γ16.Has "lean__env_store_const" S_store := hP hL15.1 hSto15 (by decide)
  have hCv16 : Γ16.Has "lean__check_constant_val" S_cv := hP hL15.1 hCv15 (by decide)
  have hVt16 : Γ16.Has "lean__check_val_has_type" S_vt := hP hL15.1 hVt15 (by decide)
  let Γ17 := extendFnEnv ro Ψ3b Γ16 lean__add_defn
  have hL17 : L1Ok Γ17 := hStepL1 hL16 (by t_kernel_rfl)
  have hDf17 : Γ17.Has "lean__add_defn" S_df :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hDfM) fun xs m Q hs =>
      lean__add_defn_gen_wp ro Γ16 Ψ3b hCvM hVtM hStoreM lkEnvEraseExtSpec_mono
        (hL hL16 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by t_kernel_rfl))
        (hL hL16 (sfCanonΓL1_has_cval_name ro hndRt) (by t_kernel_rfl))
        (hL hL16 (sfCanonΓL1_has_defn_val_value ro hndRt) (by t_kernel_rfl))
        (hL hL16 (sfCanonΓL1_has_defn_val_safety ro hndRt) (by t_kernel_rfl))
        (hL hL16 (sfCanonΓL1_has_decl_kind ro hndRt) (by t_kernel_rfl))
        (hL hL16 (sfCanonΓL1_has_decl_val ro hndRt) (by t_kernel_rfl)) hSto16
        (hL hL16 (sfCanonΓL1_has_env_erase_ext ro hndRt) (by t_kernel_rfl))
        hCv16 hVt16 xs m Q _ hs
  -- Step 18: `lean__add_thm`
  have hSto17 : Γ17.Has "lean__env_store_const" S_store := hP hL16.1 hSto16 (by decide)
  have hCv17 : Γ17.Has "lean__check_constant_val" S_cv := hP hL16.1 hCv16 (by decide)
  have hVt17 : Γ17.Has "lean__check_val_has_type" S_vt := hP hL16.1 hVt16 (by decide)
  have hTcIp17 : Γ17.Has "lean__add_decl_tc_is_prop" (lkTcIsPropExtSpec Ψ3b) :=
    foldFnEnv_has_prev_ad (fs := [lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
      lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val,
      lean__check_val_has_type, lean__add_axiom, lean__add_defn]) hL9.1 hTcIp9 (by t_kernel_rfl)
  let Γ18 := extendFnEnv ro Ψ3b Γ17 lean__add_thm
  have hL18 : L1Ok Γ18 := hStepL1 hL17 (by t_kernel_rfl)
  have hTh18 : Γ18.Has "lean__add_thm" S_th :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hThM) fun xs m Q hs =>
      lean__add_thm_gen_wp ro Γ17 Ψ3b hCvM hVtM hStoreM
        (hL hL17 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by t_kernel_rfl))
        (hL hL17 (sfCanonΓL1_has_cval_type ro hndRt) (by t_kernel_rfl))
        (hL hL17 (sfCanonΓL1_has_thm_val_value ro hndRt) (by t_kernel_rfl))
        (hL hL17 (sfCanonΓL1_has_decl_kind ro hndRt) (by t_kernel_rfl))
        (hL hL17 (sfCanonΓL1_has_decl_val ro hndRt) (by t_kernel_rfl))
        hSto17 hTcIp17 hCv17 hVt17 xs m Q _ hs
  -- Step 19: `lean__add_opaque`
  have hSto18 : Γ18.Has "lean__env_store_const" S_store := hP hL17.1 hSto17 (by decide)
  have hCv18 : Γ18.Has "lean__check_constant_val" S_cv := hP hL17.1 hCv17 (by decide)
  have hVt18 : Γ18.Has "lean__check_val_has_type" S_vt := hP hL17.1 hVt17 (by decide)
  let Γ19 := extendFnEnv ro Ψ3b Γ18 lean__add_opaque
  have hL19 : L1Ok Γ19 := hStepL1 hL18 (by t_kernel_rfl)
  have hOp19 : Γ19.Has "lean__add_opaque" S_op :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hOpM) fun xs m Q hs =>
      lean__add_opaque_gen_wp ro Γ18 Ψ3b hCvM hVtM hStoreM
        (hL hL18 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by t_kernel_rfl))
        (hL hL18 (sfCanonΓL1_has_opaque_val_value ro hndRt) (by t_kernel_rfl))
        (hL hL18 (sfCanonΓL1_has_decl_kind ro hndRt) (by t_kernel_rfl))
        (hL hL18 (sfCanonΓL1_has_decl_val ro hndRt) (by t_kernel_rfl))
        hSto18 hCv18 hVt18 xs m Q _ hs
  -- Step 20: `lean__add_mutual`
  have hSto19 : Γ19.Has "lean__env_store_const" S_store := hP hL18.1 hSto18 (by decide)
  have hCv19 : Γ19.Has "lean__check_constant_val" S_cv := hP hL18.1 hCv18 (by decide)
  have hVt19 : Γ19.Has "lean__check_val_has_type" S_vt := hP hL18.1 hVt18 (by decide)
  have hLpsEq19 : Γ19.Has "lk_name_list_eq" lkNameListEqSpec :=
    foldFnEnv_has_prev_ad (fs := [lk_env_rollback_mutual, lean__add_decl_tc_check,
      lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
      lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
      lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
      lean__add_thm, lean__add_opaque]) hL5.1 hLpsEq5 (by t_kernel_rfl)
  have hRb19 : Γ19.Has "lk_env_rollback_mutual" lkEnvRollbackMutualExtSpec :=
    foldFnEnv_has_prev_ad (fs := [lean__add_decl_tc_check, lean__add_decl_tc_ensure_sort,
      lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq, lean__add_decl_tc_add_inductive,
      lean__expect_ok_rc, lean__env_store_const, lean__check_constant_val, lean__check_val_has_type,
      lean__add_axiom, lean__add_defn, lean__add_thm, lean__add_opaque])
      hL6.1 hRb6 (by t_kernel_rfl)
  let Γ20 := extendFnEnv ro Ψ3b Γ19 lean__add_mutual
  have hL20 : L1Ok Γ20 := hStepL1 hL19 (by t_kernel_rfl)
  have hMu20 : Γ20.Has "lean__add_mutual" S_mu :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hMuM) fun xs m Q hs =>
      lean__add_mutual_ext_wp ro Γ19 Ψ3b hCvM hVtM hStoreM
        (hL hL19 (sfCanonΓL1_has_inc ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_dec_reach ro hndRt) (by t_kernel_rfl))
        (hL hL19 (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_name_eq_ro ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_list_head ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_list_tail ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_cval_name ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_cval_lparams ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_defn_val_value ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_defn_val_safety ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_cinfo_mk_defn_reach ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_decl_kind ro hndRt) (by t_kernel_rfl))
        (hL hL19 (sfCanonΓL1_has_decl_val ro hndRt) (by t_kernel_rfl))
        hSto19 hLpsEq19 hRb19 hCv19 hVt19 xs m Q _ hs
  -- Step 21: `lean__add_decl`
  have hOk20 : Γ20.Has "lean__expect_ok_rc" lkExpectOkRcSpec :=
    foldFnEnv_has_prev_ad (fs := [lean__env_store_const, lean__check_constant_val,
      lean__check_val_has_type, lean__add_axiom, lean__add_defn, lean__add_thm, lean__add_opaque,
      lean__add_mutual]) hL12.1 hOk12 (by t_kernel_rfl)
  have hAx20 : Γ20.Has "lean__add_axiom" S_ax :=
    foldFnEnv_has_prev_ad
      (fs := [lean__add_defn, lean__add_thm, lean__add_opaque, lean__add_mutual])
      hL16.1 hAx16 (by t_kernel_rfl)
  have hDf20 : Γ20.Has "lean__add_defn" S_df :=
    foldFnEnv_has_prev_ad (fs := [lean__add_thm, lean__add_opaque, lean__add_mutual])
      hL17.1 hDf17 (by t_kernel_rfl)
  have hTh20 : Γ20.Has "lean__add_thm" S_th :=
    foldFnEnv_has_prev_ad (fs := [lean__add_opaque, lean__add_mutual])
      hL18.1 hTh18 (by t_kernel_rfl)
  have hOp20 : Γ20.Has "lean__add_opaque" S_op := hP hL19.1 hOp19 (by decide)
  have hTcInd20 : Γ20.Has "lean__add_decl_tc_add_inductive" (lkTcAddInductiveExtSpec Ψ3b) :=
    foldFnEnv_has_prev_ad (fs := [lean__expect_ok_rc, lean__env_store_const,
      lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
      lean__add_thm, lean__add_opaque, lean__add_mutual]) hL11.1 hTcInd11 (by t_kernel_rfl)
  let Γ21 := extendFnEnv ro Ψ3b Γ20 lean__add_decl
  have hAd21 : Γ21.Has "lean__add_decl" S_ad :=
    extendFnEnv_has_self_ad (specMono_xFree_ad hAdM) fun xs m Q hs =>
      lean__add_decl_ext_wp ro Γ20 Ψ3b hQM hAxM hDfM hThM hOpM hMuM
        (hL hL20 (sfCanonΓL1_has_decl_kind ro hndRt) (by t_kernel_rfl))
        hOk20 (hL hL20 hQuot (by t_kernel_rfl)) hAx20 hDf20 hTh20 hOp20 hMu20 hTcInd20 xs m Q _ hs
  -- Step 22..29: skip 7 C wrappers, step `lk_env_add_decl`, skip `lkSfModeVSrc_fns`
  let skip7 : List Fn := [lk_check_constant_val, lk_check_val_has_type, lk_env_add_axiom,
    lk_env_add_defn, lk_env_add_thm, lk_env_add_opaque, lk_env_add_mutual]
  let Γ28 := foldFnEnv ro Ψ3b Γ21 skip7
  have hAd28 : Γ28.Has "lean__add_decl" S_ad :=
    foldFnEnv_has_prev_ad (extendFnEnv_xFree _ _ _ _) hAd21 (by t_kernel_rfl)
  let Γ29 := extendFnEnv ro Ψ3b Γ28 lk_env_add_decl
  have hEnvAd29 : Γ29.Has "lk_env_add_decl" (lkEnvAddDeclExtSpec Ψ3b S_st S_upd S_quot) :=
    extendFnEnv_has_self_ad (specMono_xFree_ad (lkEnvAddDeclExtSpec_mono Ψ3b hStM hUpdM hQM))
      fun xs m Q hs => lk_env_add_decl_wp ro Γ28 Ψ3b S_ad hAdM hAd28 xs m Q _
        (by unfold lkEnvAddDeclExtSpec at hs; exact hs)
  have hFin : (foldFnEnv ro Ψ3b Γ29 lkSfModeVSrc_fns).Has "lk_env_add_decl"
      (lkEnvAddDeclExtSpec Ψ3b S_st S_upd S_quot) :=
    foldFnEnv_has_prev_ad (extendFnEnv_xFree _ _ _ _) hEnvAd29 (by t_kernel_rfl)
  have hList : sf3bPreDeclHooks =
      [lk_check_name, lk_check_dup_univ_params, lk_check_no_mvar_no_fvar, lk_check_no_loose_bvars,
       lk_name_list_eq, lk_env_rollback_mutual, lean__add_decl_tc_check,
       lean__add_decl_tc_ensure_sort, lean__add_decl_tc_is_prop, lean__add_decl_tc_is_def_eq,
       lean__add_decl_tc_add_inductive, lean__expect_ok_rc, lean__env_store_const,
       lean__check_constant_val, lean__check_val_has_type, lean__add_axiom, lean__add_defn,
       lean__add_thm, lean__add_opaque, lean__add_mutual, lean__add_decl] ++
      skip7 ++ lk_env_add_decl :: lkSfModeVSrc_fns := by t_kernel_rfl
  unfold sf3bEnvAt
  have hFoldEq : foldFnEnv ro Ψ3b Γ0 sf3bPreDeclHooks = foldFnEnv ro Ψ3b Γ29 lkSfModeVSrc_fns := by
    rw [hList, foldFnEnv_append ro Ψ3b hxb, foldFnEnv_append ro Ψ3b hxb]
    rfl
  change (foldFnEnv ro Ψ3b Γ0 sf3bPreDeclHooks).Has "lk_env_add_decl"
    (lkEnvAddDeclExtSpec Ψ3b S_st S_upd S_quot)
  rw [hFoldEq]; exact hFin

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 sfCanonΓL1_has_quot_err_of_env_rc
#assert_std3 lkCinfoMkDefnObjSpec
#assert_std3 lkCinfoMkDefnObjSpec_mono
#assert_std3 sfCanonΓL1_has_cinfo_mk_tag_obj
#assert_std3 sfCanonΓL1_has_cinfo_mk_defn_obj
#assert_std3 lkCheckNameLocalSpec
#assert_std3 lkCheckNameLocalSpec_mono
#assert_std3 lk_check_name_local_wp
#assert_std3 lkRollbackListSegExt
#assert_std3 lkEnvRollbackMutualExtSpec
#assert_std3 lkEnvRollbackMutualExtSpec_mono
#assert_std3 lk_env_rollback_mutual_ext_wp
#assert_std3 lkTcExprCallExtSpec
#assert_std3 lkTcExprCallExtSpec_mono
#assert_std3 lean__add_decl_tc_check_ext_wp
#assert_std3 lean__add_decl_tc_ensure_sort_ext_wp
#assert_std3 lkTcIsPropExtSpec
#assert_std3 lkTcIsPropExtSpec_mono
#assert_std3 lean__add_decl_tc_is_prop_ext_wp
#assert_std3 lkTcIsDefEqExtSpec
#assert_std3 lkTcIsDefEqExtSpec_mono
#assert_std3 lean__add_decl_tc_is_def_eq_ext_wp
#assert_std3 lkTcAddInductiveExtSpec
#assert_std3 lkTcAddInductiveExtSpec_mono
#assert_std3 lean__add_decl_tc_add_inductive_ext_wp
#assert_std3 lkLeanCheckConstantValExtSpec
#assert_std3 lkLeanCheckConstantValExtSpec_mono
#assert_std3 lean__check_constant_val_ext_wp
#assert_std3 lkLeanCheckValHasTypeExtSpec
#assert_std3 lkLeanCheckValHasTypeExtSpec_mono
#assert_std3 lean__check_val_has_type_ext_wp
#assert_std3 lkLeanAddAxiomGenSpec
#assert_std3 lkLeanAddAxiomGenSpec_mono
#assert_std3 lean__add_axiom_gen_wp
#assert_std3 lkLeanAddDefnGenSpec
#assert_std3 lkLeanAddDefnGenSpec_mono
#assert_std3 lean__add_defn_gen_wp
#assert_std3 lkLeanAddThmGenSpec
#assert_std3 lkLeanAddThmGenSpec_mono
#assert_std3 lean__add_thm_gen_wp
#assert_std3 lkLeanAddOpaqueGenSpec
#assert_std3 lkLeanAddOpaqueGenSpec_mono
#assert_std3 lean__add_opaque_gen_wp
#assert_std3 lkMutualAddSegExt
#assert_std3 lkMutualBodySegExt
#assert_std3 lkLeanAddMutualExtSpec
#assert_std3 lkLeanAddMutualExtSpec_mono
#assert_std3 lean__add_mutual_ext_wp
#assert_std3 lkLeanAddDeclExtSpec
#assert_std3 lkLeanAddDeclExtSpec_mono
#assert_std3 lean__add_decl_ext_wp
#assert_std3 lkEnvAddDeclExtSpec
#assert_std3 lkEnvAddDeclExtSpec_mono
#assert_std3 sf3b_has_env_add_decl_ext

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
