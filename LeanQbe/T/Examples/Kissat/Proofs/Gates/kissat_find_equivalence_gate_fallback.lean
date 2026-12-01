/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_fallback
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_find_equivalence_gate_fallback`
(`Proofs.Gates.kissat_find_equivalence_gate_fallback`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem kissat_find_equivalence_gate_fallback_wp (Γ : Env) :
    ∀ a m Q X, findEquivGateFallbackSpec a m Q X →
      Func.wp Γ kissat_find_equivalence_gate_fallback_body a m Q X := by
  intro (hp, np, nn, ()) m0 Q X
    ⟨h, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  have hQw : False ∨
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 1024 1058 →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm' ⋆
          array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m' := Or.inr hQ
  clear hQ
  unfold Func.wp kissat_find_equivalence_gate_fallback_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_group (ts := [i32, i32])
        (fun rem1 (bin_p, i, ()) m1 => ∃ lm1 : List (BitVec 8),
          lm1.length = lm.length ∧ i.toNat ≤ np.toNat ∧ rem1 = np.toNat - i.toNat ∧
          bin_p.toNat ≤ i.toNat ∧ (bin_p = 0#32 → LitMarkClear lm1) ∧
          (∀ x < lm1.length, lm1[x]?.getD 0#8 ≠ 0#8 →
            ∃ u < i.toNat, let w := scr[u]?.getD 0#32;
              (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm1 ⋆
            array (t := i32) h.scratch_buf scr ⋆ R) m1)
        ?_ ?_
      · rintro L1 rem1 ⟨bin_p, i, ⟨⟩⟩ m1 hL1 ⟨lm1, hlm1, hi_le, rfl, hbp_le, hbp0, hmark1, hm1⟩
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hi_lt : i.toNat < np.toNat := by assumption
              have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hi_norm : i.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i.toNat := by omega
              have hsc_i : i.toNat < scr.length := by omega
              let wp_i := scr[i.toNat]'hsc_i
              have hwp_get : scr[i.toNat]?.getD 0#32 = wp_i := by
                rw [List.getElem?_eq_getElem hsc_i, Option.getD_some]
              refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                (fun x => (x.1, ()))
                (fun x mj => x.2.length = lm.length ∧ x.1.toNat ≤ i.toNat + 1 ∧
                  (x.1 = 0#32 → LitMarkClear x.2) ∧
                  (∀ z < x.2.length, x.2[z]?.getD 0#8 ≠ 0#8 →
                    ∃ u < i.toNat + 1, let w := scr[u]?.getD 0#32;
                      (w &&& 0x80000000#32) ≠ 0#32 ∧ z = (w &&& 0x7FFFFFFF#32).toNat) ∧
                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark x.2 ⋆
                    array (t := i32) h.scratch_buf scr ⋆ R) mj)
                ?_ ?_
              · rintro _ ⟨bp', lm'⟩ mj ⟨hlm', hbp', hbp0', hmk', hmj⟩
                rw [Blocks.get_here]; dsimp only at hbp' hbp0' hmk' hmj ⊢
                sym =>
                  fsteps
                  ftactic => (
                    exact hL1 (np.toNat - (i + 1#32).toNat) (bp', i + 1#32, ()) mj (by omega)
                      ⟨lm', hlm', by omega, rfl, by omega, hbp0', fun z hz hnz => by
                        obtain ⟨u, hu, hw⟩ := hmk' z hz hnz; exact ⟨u, by omega, hw⟩, hmj⟩)
              · intro J1 hJ1
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hwp_bin : (wp_i &&& 0x80000000#32) ≠ 0#32 := by
                        simpa only [wp_i, hi_norm] using (by assumption : _)
                      have hot_lt : (wp_i &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                        have h1 := hp_ok i.toNat hi_lt
                        unfold GateBinEntryOk at h1
                        rw [hwp_get] at h1
                        exact h1 hwp_bin
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                            (fun x => (x.1, ()))
                            (fun x mj => x.2.length = lm.length ∧ x.1.toNat ≤ i.toNat + 1 ∧
                              (x.1 = 0#32 → LitMarkClear x.2) ∧
                              (∀ z < x.2.length, x.2[z]?.getD 0#8 ≠ 0#8 →
                                ∃ u < i.toNat + 1, let w := scr[u]?.getD 0#32;
                                  (w &&& 0x80000000#32) ≠ 0#32 ∧
                                  z = (w &&& 0x7FFFFFFF#32).toNat) ∧
                              (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                array (t := i8) h.lit_mark x.2 ⋆
                                array (t := i32) h.scratch_buf scr ⋆ R) mj)
                            ?_ ?_
                          · rintro _ ⟨bp', lm'⟩ mj hst
                            rw [Blocks.get_here]; dsimp only
                            simp only [wp_jump]
                            exact hJ1 (bp', lm') mj hst
                          · intro _ hJ1i
                            sym =>
                              fsteps_nogrp
                              · ftactic => (
                                  have hbp1 : (bin_p + 1#32).toNat = bin_p.toNat + 1 := by
                                    rw [BitVec.toNat_add,
                                      show (1#32 : BitVec 32).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  refine hJ1i (bin_p + 1#32, _) _
                                    ⟨?_, by dsimp only; rw [hbp1]; omega, ?_, ?_,
                                      by simp only [sep_assoc]; assumption⟩
                                  · subst_vars; simp [hlm1]
                                  · intro h0
                                    have h0n : (bin_p + 1#32).toNat = 0 := by
                                      simpa using congrArg BitVec.toNat h0
                                    rw [hbp1] at h0n; omega
                                  · subst_vars
                                    refine lm_set_at
                                      (fun z hz hnz => by
                                        obtain ⟨u, hu, hw⟩ := hmark1 z hz hnz
                                        exact ⟨u, by omega, hw⟩)
                                      ⟨i.toNat, by omega, ?_⟩
                                    rw [hwp_get]
                                    refine ⟨hwp_bin, ?_⟩
                                    simp only [wp_i])
                              · ftactic => (
                                  refine hJ1i (bin_p, lm1) m1
                                    ⟨hlm1, by dsimp only; omega, hbp0, fun z hz hnz => by
                                      obtain ⟨u, hu, hw⟩ := hmark1 z hz hnz
                                      exact ⟨u, by omega, hw⟩, hm1⟩)))
                  · ftactic => (
                      refine hJ1 (bin_p, lm1) m1
                        ⟨hlm1, by dsimp only; omega, hbp0, fun z hz hnz => by
                          obtain ⟨u, hu, hw⟩ := hmark1 z hz hnz
                          exact ⟨u, by omega, hw⟩, hm1⟩))
          · ftactic => (
              rcases hQw with hF | hQ
              · exact hF.elim
              exact hQ false lm1 scr m1 hlm1 (hbp0 (by assumption)) (scrFrame_refl scr _ _) hm1)
          · ftactic => (
              have hi_eq : i.toNat = np.toNat := by
                have hge : ¬ i.toNat < np.toNat := by assumption
                omega
              refine wp_loop_break_group (brkTs := [i32, i32, i32]) (lpTs := [i32])
                (fun (ml_b, mj_b, _, ()) mb => mb = m1 ∧
                  (ml_b = 0xFFFFFFFF#32 ∨ mj_b.toNat < nn.toNat))
                (fun rem2 (j, ()) m2 => m2 = m1 ∧ j.toNat ≤ nn.toNat ∧ rem2 = nn.toNat - j.toNat)
                ?_ ?_ ?_
              · rintro _ ⟨ml_b, mj_b, _, ⟨⟩⟩ mb ⟨rfl, hmb_ok⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic => (
                    refine wp_loop_group (ts := [i32])
                      (fun rem3 (ic, ()) m3 => ∃ lm3 : List (BitVec 8),
                        lm3.length = lm.length ∧ ic.toNat ≤ np.toNat ∧
                        rem3 = np.toNat - ic.toNat ∧
                        (∀ x < lm3.length, lm3[x]?.getD 0#8 ≠ 0#8 →
                          ∃ u, ic.toNat ≤ u ∧ u < np.toNat ∧
                            let w := scr[u]?.getD 0#32;
                            (w &&& 0x80000000#32) ≠ 0#32 ∧ x = (w &&& 0x7FFFFFFF#32).toNat) ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                          array (t := i8) h.lit_mark lm3 ⋆
                          array (t := i32) h.scratch_buf scr ⋆ R) m3)
                      ?_ ?_
                    · rintro L3 rem3 ⟨ic, ⟨⟩⟩ m3 hL3 ⟨lm3, hlm3, hic_le, rfl, hrem3, hm3⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            have hic_lt : ic.toNat < np.toNat := by assumption
                            have hic1 : (ic + 1#32).toNat = ic.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hic_norm : ic.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = ic.toNat := by
                              omega
                            have hsc_ic : ic.toNat < scr.length := by omega
                            let wc := scr[ic.toNat]'hsc_ic
                            have hwc_get : scr[ic.toNat]?.getD 0#32 = wc := by
                              rw [List.getElem?_eq_getElem hsc_ic, Option.getD_some]
                            refine wp_join_group (ts := [])
                              (fun _ m3' => ∃ lm3' : List (BitVec 8),
                                lm3'.length = lm.length ∧
                                (∀ x < lm3'.length, lm3'[x]?.getD 0#8 ≠ 0#8 →
                                  ∃ u, ic.toNat + 1 ≤ u ∧ u < np.toNat ∧
                                    let w := scr[u]?.getD 0#32;
                                    (w &&& 0x80000000#32) ≠ 0#32 ∧
                                    x = (w &&& 0x7FFFFFFF#32).toNat) ∧
                                (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                  array (t := i8) h.lit_mark lm3' ⋆
                                  array (t := i32) h.scratch_buf scr ⋆ R) m3')
                              ?_ ?_
                            · rintro _ ⟨⟩ m3' ⟨lm3', hlm3', hrem3', hm3'⟩
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps
                                ftactic => (
                                  exact hL3 (np.toNat - (ic + 1#32).toNat) (ic + 1#32, ()) m3'
                                    (by omega) ⟨lm3', hlm3', by omega, rfl, fun y hy hnz => by
                                      obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem3' y hy hnz
                                      exact ⟨u, by omega, hu2, hwu, hyeq⟩, hm3'⟩)
                            · intro _ hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic => (
                                    have hwc_bin : (wc &&& 0x80000000#32) ≠ 0#32 := by
                                      simpa only [wc, hic_norm] using (by assumption : _)
                                    have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                                      have h1 := hp_ok ic.toNat hic_lt
                                      unfold GateBinEntryOk at h1
                                      rw [hwc_get] at h1
                                      exact h1 hwc_bin
                                    sym =>
                                      fsteps
                                      ftactic => (
                                        refine ⟨_, ?_, ?_,
                                          by simp only [sep_assoc]; assumption⟩
                                        · subst_vars; simp [hlm3]
                                        · subst_vars
                                          refine lm_clear_step
                                            (by dsimp only [wc] at hot_lt; omega)
                                            (fun y hy hnz => ?_)
                                          obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem3 y hy hnz
                                          rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                                          · left; rw [hyeq, hwc_get]
                                          · right; exact ⟨u, by omega, hu2, hwu, hyeq⟩))
                                · ftactic => (
                                    have hwc_nb : (wc &&& 0x80000000#32) = 0#32 := by
                                      simpa only [wc, hic_norm] using (by assumption : _)
                                    refine ⟨lm3, hlm3, fun y hy hnz => ?_, hm3⟩
                                    obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem3 y hy hnz
                                    rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                                    · rw [hwc_get] at hwu; exact absurd hwc_nb hwu
                                    · exact ⟨u, by omega, hu2, hwu, hyeq⟩))
                        · ftactic => (
                            have hic_eq : ic.toNat = np.toNat := by
                              have hge : ¬ ic.toNat < np.toNat := by assumption
                              omega
                            have hclr3 : LitMarkClear lm3 := fun x hx =>
                              Classical.byContradiction fun hnz => by
                                obtain ⟨u, hu1, hu2, _⟩ := hrem3 x hx hnz; omega
                            rcases hQw with hF | hQ
                            · exact hF.elim
                            exact hQ false lm3 scr m3 hlm3 hclr3 (scrFrame_refl scr _ _) hm3)
                        · ftactic => (
                            have hic_eq : ic.toNat = np.toNat := by
                              have hge : ¬ ic.toNat < np.toNat := by assumption
                              omega
                            have hclr3 : LitMarkClear lm3 := fun x hx =>
                              Classical.byContradiction fun hnz => by
                                obtain ⟨u, hu1, hu2, _⟩ := hrem3 x hx hnz; omega
                            have hml_ne : ml_b ≠ 0xFFFFFFFF#32 := by assumption
                            have hmj_lt : mj_b.toNat < nn.toNat := hmb_ok.resolve_left hml_ne
                            have hmj_bd := m7_mask_idx_lo 1040#32 mj_b (Or.inr rfl) (by omega)
                            refine wp_loop_group (ts := [i32])
                              (fun rem4 (im, ()) m4 => m4 = m3 ∧ im.toNat ≤ np.toNat ∧
                                rem4 = np.toNat - im.toNat)
                              ?_ ?_
                            · rintro L4 rem4 ⟨im, ⟨⟩⟩ m4 hL4 ⟨rfl, him_le, rfl⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic => (
                                    have him_lt : im.toNat < np.toNat := by assumption
                                    have him1 : (im + 1#32).toNat = im.toNat + 1 := by
                                      rw [BitVec.toNat_add,
                                        show (1#32 : BitVec 32).toNat = 1 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                    refine wp_join_group (ts := []) (fun _ m4' => m4' = m4) ?_ ?_
                                    · rintro _ ⟨⟩ m4' rfl
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps
                                        ftactic => (
                                          exact hL4 (np.toNat - (im + 1#32).toNat)
                                            (im + 1#32, ()) m4' (by omega) ⟨rfl, by omega, rfl⟩)
                                    · intro _ hJ4
                                      have him_bd :=
                                        m7_mask_idx_lo 1024#32 im (Or.inl rfl) (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => (
                                            rcases hQw with hF | hQ
                                            · exact hF.elim
                                            refine hQ true lm3 _ _ hlm3 hclr3 ?_
                                              (by simp only [sep_assoc]; assumption)
                                            subst_vars
                                            exact scrFrame_set_trans
                                              (scrFrame_set_trans
                                                (scrFrame_set_trans
                                                  (scrFrame_set (by omega) (by omega))
                                                  (by omega) (by omega))
                                                (by omega) (by omega))
                                              (by omega) (by omega))
                                        · ftactic => exact rfl
                                        · ftactic => exact rfl)
                                · ftactic => (
                                    rcases hQw with hF | hQ
                                    · exact hF.elim
                                    exact hQ false lm3 scr m4 hlm3 hclr3
                                      (scrFrame_refl scr _ _) hm3)
                            · intro L4 hL4
                              simp only [wp_jump]
                              exact hL4 np.toNat (0#32, ()) m3 ⟨rfl, Nat.zero_le _, by simp⟩)
                    · intro L3 hL3
                      simp only [wp_jump]
                      exact hL3 np.toNat (0#32, ()) mb
                        ⟨lm1, hlm1, Nat.zero_le _, by simp, fun x hx hnz => by
                          obtain ⟨u, hu, hw⟩ := hmark1 x hx hnz
                          exact ⟨u, Nat.zero_le _, by omega, hw⟩, hm1⟩)
              · rintro B2 L2 rem2 ⟨j, ⟨⟩⟩ m2 hB2 hL2 ⟨rfl, hj_le, rfl⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => (
                      have hj_lt : j.toNat < nn.toNat := by assumption
                      have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have h512j_eq : (512#32 + j).toNat = 512 + j.toNat := by
                        rw [BitVec.toNat_add, show (512#32 : BitVec 32).toNat = 512 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have h512j_norm :
                          (512 + j.toNat) % 2 ^ 32 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 512 + j.toNat := by
                        omega
                      have hsc_j : 512 + j.toNat < scr.length := by omega
                      let wn := scr[512 + j.toNat]'hsc_j
                      have hwn_get : scr[512 + j.toNat]?.getD 0#32 = wn := by
                        rw [List.getElem?_eq_getElem hsc_j, Option.getD_some]
                      refine wp_join_group (fun _ m2' => m2' = m2) ?_ ?_
                      · rintro _ _ m2' rfl
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps
                          ftactic => (
                            exact hL2 (nn.toNat - (j + 1#32).toNat) (j + 1#32, ()) m2'
                              (by omega) ⟨rfl, by omega, rfl⟩)
                      · intro _ hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic => (
                              have hwn_bin : (wn &&& 0x80000000#32) ≠ 0#32 := by
                                have hmod : (512 + j.toNat) % 2 ^ 32 = 512 + j.toNat :=
                                  Nat.mod_eq_of_lt (by omega)
                                have hraw :
                                    ¬ scr[(512 + j.toNat) % 2 ^ 32]'(by omega) &&&
                                      0x80000000#32 = 0#32 := by assumption
                                rwa [getElem_congr hmod _ hsc_j] at hraw
                              have hot_lt : (wn &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                                have h1 := hn_ok j.toNat hj_lt
                                unfold GateBinEntryOk at h1
                                rw [hwn_get] at h1
                                exact h1 hwn_bin
                              have hotn_lt : ((wn &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < 2 * nv :=
                                xor1_lt _ hot_lt
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨rfl, Or.inr hj_lt⟩
                                · ftactic => exact rfl
                                · ftactic => exact rfl)
                          · ftactic => exact rfl)
                  · ftactic => exact ⟨rfl, Or.inl rfl⟩
              · intro _ L2 _ hL2
                simp only [wp_jump]
                exact hL2 nn.toNat (0#32, ()) m1 ⟨rfl, Nat.zero_le _, by simp⟩)
      · intro L1 hL1
        simp only [wp_jump]
        exact hL1 np.toNat (0#32, 0#32, ()) m0
          ⟨lm, rfl, Nat.zero_le _, by simp, Nat.zero_le _, fun _ => hlm_clr,
            fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Gates
