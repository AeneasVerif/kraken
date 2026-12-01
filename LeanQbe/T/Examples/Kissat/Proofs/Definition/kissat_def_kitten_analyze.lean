/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzePost
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_analyze` (`Proofs.Definition.kissat_def_kitten_analyze`)

Provides both:
- `kissat_def_kitten_analyze_wp_framed` over any `Fr : Fa1Frame` (used by `ShimFa1`)
- `kissat_def_kitten_analyze_wp` against `defKittenAnalyzeSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem anaPost_to_ret {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scrd : List (BitVec 32)} {mv : BitVec 32} (_h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hokd : FidK6BufOk scrd) (hpd : FidAnaPost scr0 mv.toNat scrd)
    {Q : Post [Ty.bool]} {ok : Bool} {md : Mem 64}
    (hmd : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md)
    (hK : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      FidK6BufOk scr' → scr'.length = scr0.length →
      (∀ i < 4193, scr'[i]? = scr0[i]?) →
      scr'[fkhOrigNc]? = scr0[fkhOrigNc]? →
      (scr0[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
      (∀ cid < (scr0[fkhNc]?.getD 0#32).toNat,
        scr'[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? =
          scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]?) →
      scr'[fkhIncons]? = scr0[fkhIncons]? → scr'[fkhTickLim]? = scr0[fkhTickLim]? →
      scr'[fkhAcap]? = scr0[fkhAcap]? → scr'[fkhNunits]? = scr0[fkhNunits]? →
      scr'[fkhPhase]? = scr0[fkhPhase]? → scr'[fkhMaxV]? = scr0[fkhMaxV]? →
      scr'[fkhMaxCl]? = scr0[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr0[fkhMaxOrig]? →
      (∀ i, 4224 + 41 * (scr0[fkhMaxV]?.getD 0#32).toNat ≤ i →
        i < 4224 + 43 * (scr0[fkhMaxV]?.getD 0#32).toNat → scr'[i]? = scr0[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) md := by
  have hmv_nat : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hmv_eq]
  rw [hmv_nat] at hK
  exact hK ok scrd md hokd hpd.1 hpd.2.1 hpd.2.2.1 hpd.2.2.2.1 hpd.2.2.2.2.1
    hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.1
    hpd.2.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.2.2.1
    hpd.2.2.2.2.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.2.2.2.2 hmd

/-- Framed FrameCalc WP soundness proof of `kissat_def_kitten_analyze` parameterized by
`Fr : Fa1Frame`. -/
public theorem kissat_def_kitten_analyze_wp_framed (Γ : Env) (Fr : Fa1Frame)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr)) :
    ∀ a m Q X, fa1KittenAnalyzeSpecWith Fr a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X := by
  rintro ⟨hp, confl_cid, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok, hFr, hm0, hK⟩
  dsimp only [Func.wp, kissat_def_kitten_analyze_body]
  have hmv_lo : 256 ≤ (scr0[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi' : (scr0[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 45 * (scr0[fkhMaxV]?.getD 0#32).toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤
      scr0.length := fidK6BufOk_fit hok
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have h4214 : 4214 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have h4192 : 4192 < scr0.length := by omega
  let mv := scr0[4214]'h4214
  let nv := scr0[4192]'h4192
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmv_lo' : 256 ≤ mv.toNat := by unfold fkhMaxV at hmv_lo; rwa [hmv_eq] at hmv_lo
  have hmv_hi : mv.toNat ≤ 8192 := by unfold fkhMaxV at hmv_hi'; rwa [hmv_eq] at hmv_hi'
  have hlen_scr : 4224 + 45 * mv.toNat ≤ scr0.length := by
    unfold fkhMaxV at hfit; rw [hmv_eq] at hfit; omega
  have h4209_lt : 4209 < scr0.length := by omega
  have h4208_lt : 4208 < (scr0.set 4209 1#32).length := by simp only [List.length_set]; omega
  have h4210_lt : 4210 < ((scr0.set 4209 1#32).set 4208 0#32).length := by
    simp only [List.length_set]; omega
  have h4212_lt : 4212 < (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).length := by
    simp only [List.length_set]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        obtain ⟨hp0, _⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi (fidAnaInv_refl _ _)
        exact anaPost_to_ret h4214 hmv_eq hok hp0 hm0 hK
    · ftactic =>
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ (scr0[16856 / 4]'h4214).toNat <
              (scr0[16768 / 4]'h4192).toNat := by assumption
          change ¬ mv.toNat < nv.toNat at hnot
          omega
        let scr4 := (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32
        have hk4 : FidAnaInv scr0 mv.toNat scr4 :=
          fidAnaInv_eq_set rfl (Or.inr (Or.inl rfl))
            (fidAnaInv_eq_set rfl (Or.inl ⟨by omega, by omega⟩)
              (fidAnaInv_eq_set rfl (Or.inl ⟨by omega, by omega⟩)
                (fidAnaInv_eq_set rfl (Or.inl ⟨by omega, by omega⟩) (fidAnaInv_refl _ _))))
        have hm_4 : ∀ (x : List (BitVec 32)) (mx : Mem 64),
            x = scr4 → (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf x ⋆ R) mx →
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) mx := by
          intro x mx rfl hmx; exact hmx
        refine fidAna_call_ana_cl hAnaCl hFr hok h4214 hmv_eq hmv_hi ?_ hk4 ?_
        · exact hm_4 _ _ (by subst_vars; rfl) (by framecalc)
        · intro scra ma hka hma
          have hla : scra.length = scr0.length := hka.1
          have h4195_lt : 4195 < scra.length := by omega
          have h4197_lt : 4197 < scra.length := by omega
          let clvl := scra[4195]'h4195_lt
          let trail_end := scra[4197]'h4197_lt
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (fun x : Val i32 => x)
                (fun max_b mb => max_b.toNat ≤ mv.toNat ∧ mb = ma) ?_ ?_
              · rintro J0 max_b m' ⟨hmax_le, rfl⟩
                refine wp_join_state (ts := [i32, i32])
                  (fun st : BitVec 32 × BitVec 32 × List (BitVec 32) => (st.1, st.2.1, ()))
                  (fun st mc => FidAnaInv scr0 mv.toNat st.2.2 ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mc) ?_ ?_
                · rintro _ ⟨_, uip, scrc⟩ mc ⟨hkc, hmc⟩
                  exact fidAna_post_res_wp Γ Fr h hp R Q X scr0 scrc (scr0[16768 / 4]'h4192) uip mc
                    hBt hMtf hWatch hAssign hFr hok h4214 hnv_le hkc hmc
                    (fun ok scrd md hokd hpd hmd =>
                      anaPost_to_ret h4214 hmv_eq hokd hpd hmd hK)
                · intro J hJ
                  refine wp_loop_group (ts := [i32])
                    (fun rem (i, ()) mc => ∃ scrc, FidAnaInv scr0 mv.toNat scrc ∧
                      i.toNat ≤ mv.toNat ∧ rem = i.toNat ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
                    ?_ (fun L1 hL1 => by
                      sym =>
                        fsteps
                        ftactic =>
                          exact hL1 max_b.toNat (max_b, ()) m' ⟨scra, hka, hmax_le, rfl, hma⟩)
                  rintro L1 rem1 ⟨i, ⟨⟩⟩ mc hL1 ⟨scrc, hkc, hi_le, hrem1, hmc⟩
                  subst hrem1
                  have hlc : scrc.length = scr0.length := hkc.1
                  have h4212_ltc : 4212 < scrc.length := by omega
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hJ (i, 4294967295#32, scrc) mc ⟨hkc, hmc⟩
                    · ftactic =>
                        have hi1 : (i - 1#32).toNat = i.toNat - 1 := by
                          have hc' : i ≠ 0#32 := by assumption
                          exact fa1_bv32_sub1
                            (Nat.pos_of_ne_zero
                              (fun h0 => hc' (BitVec.eq_of_toNat_eq (by simpa using h0))))
                        have hi_pos : 1 ≤ i.toNat := by
                          have hc' : i ≠ 0#32 := by assumption
                          exact Nat.pos_of_ne_zero
                            (fun h0 => hc' (BitVec.eq_of_toNat_eq (by simpa using h0)))
                        have hana_e : (4224#32 + 5#32 * mv + (i - 1#32)).toNat =
                            4224 + 5 * mv.toNat + (i - 1#32).toNat :=
                          fa1_k6_off_add mv (i - 1#32) (k := 5) hmv_hi (by decide) (by omega)
                        have hana_lt : (4224#32 + 5#32 * mv + (i - 1#32)).toNat < scrc.length := by
                          rw [hlc, hana_e]; omega
                        let slit := scrc[(4224#32 + 5#32 * mv + (i - 1#32)).toNat]'hana_lt
                        let invJ2 : Tup Val [i32] → Mem 64 → Prop := fun _ md => ∃ scrd,
                          FidAnaInv scr0 mv.toNat scrd ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [i32]) invJ2 ?_ ?_
                            · rintro _ _ md ⟨scrd, hkd, hmd⟩
                              change wp Γ Q X
                                (Expr.jump (V := Val) (L := Cont) (ts := [i32]) (rs := [Ty.bool])
                                  L1 (Arg.var (t := i32) (i - 1#32), PUnit.unit)) md
                              sym =>
                                fsteps
                                ftactic =>
                                  exact hL1 (i.toNat - 1) (i - 1#32, ()) md (by omega)
                                    ⟨scrd, hkd, by omega, hi1.symm, hmd⟩
                            · intro J2 hJ2
                              let scrd := scrc.set 4212 (scrc[4212]'h4212_ltc - 1#32)
                              have hkd : FidAnaInv scr0 mv.toNat scrd :=
                                fidAnaInv_eq_set rfl (Or.inr (Or.inl rfl)) hkc
                              have hm_d : ∀ (x : List (BitVec 32)) (mx : Mem 64),
                                  x = scrd →
                                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf x ⋆ R) mx →
                                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) mx := by
                                intro x mx rfl hmx; exact hmx
                              sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hJ (i - 1#32, slit ^^^ 1#32, scrd) _
                                    ⟨hkd, hm_d _ _ (by subst_vars; rfl) (by framecalc)⟩
                              · ftactic =>
                                  exact hJ (i - 1#32, slit ^^^ 1#32, scrd) _
                                    ⟨hkd, hm_d _ _ (by subst_vars; rfl) (by framecalc)⟩
                              · ftactic =>
                                  refine fidAna_call_ana_cl hAnaCl hFr hok h4214 hmv_eq hmv_hi
                                    (hm_d _ _ (by subst_vars; rfl) (by framecalc)) hkd ?_
                                  intro scre me hke hme
                                  sym =>
                                    fsteps
                                    ftactic => exact ⟨scre, hke, hme⟩
                              · ftactic => exact ⟨scrc, hkc, hmc⟩
                              · ftactic => exact ⟨scrc, hkc, hmc⟩
                              · ftactic => exact ⟨scrc, hkc, hmc⟩
                    · ftactic => exact hJ (i, 4294967295#32, scrc) mc ⟨hkc, hmc⟩
              · intro J0 hJ0
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨Nat.le_refl _, rfl⟩
                  · ftactic =>
                      have hc' : trail_end.toNat ≤ mv.toNat := by
                        have hnot : ¬ mv.toNat < trail_end.toNat := by assumption
                        omega
                      exact ⟨hc', rfl⟩

/-- FrameCalc WP soundness proof of `kissat_def_kitten_analyze` against `defKittenAnalyzeSpec`. -/
public theorem kissat_def_kitten_analyze_wp (Γ : Env)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" defKittenAnalyzeClauseSpec)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf" defKittenMtfSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec) :
    ∀ a m Q X, defKittenAnalyzeSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X :=
  fun a m Q X hs =>
    kissat_def_kitten_analyze_wp_framed Γ (fun _ _ _ _ => True)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hAnaCl a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hBt a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hMtf a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hWatch a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hAssign a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      a m Q X (defKittenAnalyzeSpec_le_with a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
