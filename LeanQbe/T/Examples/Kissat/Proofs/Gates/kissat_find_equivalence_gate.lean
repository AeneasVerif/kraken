/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_find_equivalence_gate`
(`Proofs.Gates.kissat_find_equivalence_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv32_idx_mul4 (i : BitVec 32) :
    ((i.setWidth 64) * 4#64).toNat / 4 = i.toNat := by
  have hi : i.toNat < 2 ^ 32 := i.isLt
  bv_omega

private theorem bv32_add2001_idx_mul4 (j : BitVec 32) (hj : j.toNat ≤ 2001) :
    (((2001#32 + j).setWidth 64) * 4#64).toNat / 4 = 2001 + j.toNat := by
  bv_omega

private theorem bv32_mask_idx_mul4 (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by
  have hbd := m8_mask_idx_lo base idx hb hi
  rw [bv32_idx_mul4, hbd.1]

private theorem bv64_imm_mul4 (k : Nat) (hk : k < 16384) :
    (BitVec.ofNat 64 k * 4#64).toNat / 4 = k := by
  bv_omega

private theorem equiv_hit_scrFrame (scr : List (BitVec 32)) (im mj_b : BitVec 32)
    (him : 4002 ≤ (4002#32 + im >>> 5).toNat ∧ (4002#32 + im >>> 5).toNat < 4130)
    (hmj : 4002 ≤ (4066#32 + mj_b >>> 5).toNat ∧ (4066#32 + mj_b >>> 5).toNat < 4130) :
    let s1 := scr.set (4002#32 + im >>> 5).toNat (1#32 <<< ((im &&& 31#32).toNat % 32))
    let s2 := s1.set (4066#32 + mj_b >>> 5).toNat (1#32 <<< ((mj_b &&& 31#32).toNat % 32))
    let s3 := s2.set (16520 / 4) 1#32
    let s4 := s3.set (16524 / 4) 0#32
    ScrFrame scr s4 4002 4132 := by
  have h1 := scrFrame_set (scr := scr) (lo := 4002) (hi := 4132)
    (v := 1#32 <<< ((im &&& 31#32).toNat % 32)) him.1 (by omega)
  have h2 := scrFrame_set (lo := 4002) (hi := 4132)
    (scr := scr.set (4002#32 + im >>> 5).toNat (1#32 <<< ((im &&& 31#32).toNat % 32)))
    (v := 1#32 <<< ((mj_b &&& 31#32).toNat % 32)) hmj.1 (by omega)
  have h3 := scrFrame_set (lo := 4002) (hi := 4132)
    (scr := (scr.set (4002#32 + im >>> 5).toNat
      (1#32 <<< ((im &&& 31#32).toNat % 32))).set
        (4066#32 + mj_b >>> 5).toNat (1#32 <<< ((mj_b &&& 31#32).toNat % 32)))
    (idx := 16520 / 4) (v := 1#32) (by omega) (by omega)
  have h4 := scrFrame_set (lo := 4002) (hi := 4132)
    (scr := ((scr.set (4002#32 + im >>> 5).toNat
      (1#32 <<< ((im &&& 31#32).toNat % 32))).set
        (4066#32 + mj_b >>> 5).toNat
        (1#32 <<< ((mj_b &&& 31#32).toNat % 32))).set (16520 / 4) 1#32)
    (idx := 16524 / 4) (v := 0#32) (by omega) (by omega)
  exact scrFrame_trans (scrFrame_trans h1 h2) (scrFrame_trans h3 h4)

/-- Canonical FrameCalc WP proof for `kissat_find_equivalence_gate`. -/
public theorem kissat_find_equivalence_gate_wp (Γ : Env) :
    ∀ a m Q X, findEquivalenceGateSpec a m Q X →
      Func.wp Γ kissat_find_equivalence_gate_body a m Q X := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  have hnp_le : np.toNat ≤ 2001 := hnp
  have hnn_le : nn.toNat ≤ 2001 := hnn
  have hscr_ge : 16384 ≤ scr.length := hscr
  unfold Func.wp kissat_find_equivalence_gate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i32, i32])
        (α := BitVec 32 × BitVec 32 × List (BitVec 8))
        (fun st => (st.1, st.2.1, ()))
        (fun st => np.toNat - st.2.1.toNat)
        (fun (bin_p, i, lm1) m1 =>
          lm1.length = lm.length ∧ i.toNat ≤ np.toNat ∧ bin_p.toNat ≤ i.toNat ∧
          (bin_p = 0#32 → LitMarkClear lm1) ∧
          (∀ x < lm.length, lm1[x]?.getD 0#8 ≠ 0#8 →
            ∃ u < i.toNat, let wu := scr[u]?.getD 0#32
              (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
          (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm1 ⋆
            array (t := i32) h.scratch_buf scr ⋆ R) m1)
        ?_ ?_
      · intro L1 hL1
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hL1 (0#32, 0#32, lm) m0 ⟨rfl, Nat.zero_le _, Nat.zero_le _,
              fun _ => hlm_clr, fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0⟩
      · rintro L1 ⟨bin_p, i, lm1⟩ m1 ⟨hlm1, hi_le, hbp_le, hbp0, hmark1, hm1⟩ hRec1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < np.toNat := by assumption
              have hidx := bv32_idx_mul4 i
              have hi_sc : i.toNat < scr.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state (ts := [i32])
                    (α := BitVec 32 × List (BitVec 8)) (fun x => (x.1, ()))
                    (fun (bp', lm1') mj =>
                      lm1'.length = lm.length ∧ bp'.toNat ≤ i.toNat + 1 ∧
                      (bp' = 0#32 → LitMarkClear lm1') ∧
                      (∀ y < lm.length, lm1'[y]?.getD 0#8 ≠ 0#8 →
                        ∃ u < i.toNat + 1, let wu := scr[u]?.getD 0#32
                          (wu &&& 0x80000000#32) ≠ 0#32 ∧ y = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                        array (t := i8) h.lit_mark lm1' ⋆
                        array (t := i32) h.scratch_buf scr ⋆ R) mj)
                    ?_ ?_
                  · rintro J1 ⟨bp', lm1'⟩ mj ⟨hlm1', hbp_le', hbp0', hmk1', hmj⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
                        refine hRec1 (bp', i + 1#32, lm1') mj (by dsimp only; rw [hi1]; omega)
                          ⟨hlm1', by omega, by rw [hi1]; exact hbp_le', hbp0', ?_, hmj⟩
                        simpa only [hi1] using hmk1'
                  · intro J1 hJ1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          let wp0 := scr[i.toNat]
                          have hwp_get : scr[i.toNat]?.getD 0#32 = wp0 :=
                            getElem?_getD_eq scr hi_sc 0#32
                          have hwp_bin : (wp0 &&& 0x80000000#32) ≠ 0#32 := by assumption
                          have hot_lt : (wp0 &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                            have h1 := hp_ok i.toNat hi_lt
                            rw [hwp_get] at h1; exact h1 hwp_bin
                          have hot_vals : ((wp0 &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                              vals.length := by
                            rw [bv32_setWidth64_toNat]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state (ts := [i32])
                                (α := BitVec 32 × List (BitVec 8)) (fun x => (x.1, ()))
                                (fun (bp', lm1') mj =>
                                  lm1'.length = lm.length ∧ bp'.toNat ≤ i.toNat + 1 ∧
                                  (bp' = 0#32 → LitMarkClear lm1') ∧
                                  (∀ y < lm.length, lm1'[y]?.getD 0#8 ≠ 0#8 →
                                    ∃ u < i.toNat + 1, let wu := scr[u]?.getD 0#32
                                      (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                      y = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                    array (t := i8) h.lit_mark lm1' ⋆
                                    array (t := i32) h.scratch_buf scr ⋆ R) mj)
                                ?_ ?_
                              · rintro J_in ⟨bp', lm1'⟩ mj ⟨hlm1', hbp_le', hbp0', hmk1', hmj⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hJ1 (bp', lm1') mj ⟨hlm1', hbp_le', hbp0', hmk1', hmj⟩
                              · intro J_in hJ_in
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hot_lm :
                                          ((wp0 &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                                            lm1.length := by
                                        rw [hlm1, bv32_setWidth64_toNat]; omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have hbp1 : (bin_p + 1#32).toNat = bin_p.toNat + 1 := by
                                            bv_omega
                                          refine hJ_in (bin_p + 1#32,
                                            lm1.set
                                              ((wp0 &&& 0x7FFFFFFF#32).setWidth 64).toNat 1#8)
                                            _ ⟨by simp [hlm1], by rw [hbp1]; omega,
                                            fun h0 => absurd (congrArg BitVec.toNat h0)
                                              (by rw [hbp1]; simp),
                                            ?_, by framecalc⟩
                                          have hset := lm_set_at (lm := lm1) (v := 1#8)
                                            (l := ((wp0 &&& 0x7FFFFFFF#32).setWidth 64).toNat)
                                            (P := fun y => ∃ u < i.toNat + 1,
                                              let wu := scr[u]?.getD 0#32
                                              (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                              y = (wu &&& 0x7FFFFFFF#32).toNat)
                                            (fun y hy hnz => by
                                              obtain ⟨u, hu, hw⟩ := hmark1 y (hlm1 ▸ hy) hnz
                                              exact ⟨u, by omega, hw⟩)
                                            ⟨i.toNat, Nat.lt_succ_self _,
                                              by rw [hwp_get]; exact hwp_bin,
                                              by rw [bv32_setWidth64_toNat, hwp_get]⟩
                                          intro y hy hnz
                                          exact hset y (by simp [hlm1, hy]) hnz
                                  · ftactic =>
                                      exact hJ_in (bin_p, lm1) m1
                                        ⟨hlm1, by omega, hbp0, fun y hy hnz => by
                                          obtain ⟨u, hu, hw⟩ := hmark1 y hy hnz
                                          exact ⟨u, by omega, hw⟩, hm1⟩
                      · ftactic =>
                          exact hJ1 (bin_p, lm1) m1
                            ⟨hlm1, by omega, hbp0, fun y hy hnz => by
                              obtain ⟨u, hu, hw⟩ := hmark1 y hy hnz
                              exact ⟨u, by omega, hw⟩, hm1⟩
          · ftactic =>
              exact hQ false lm1 scr m1 hlm1 (hbp0 (by assumption)) (scrFrame_refl scr _ _) hm1
          · ftactic =>
              have hi_eq : i.toNat = np.toNat := by omega
              refine wp_while_break_state (brkTs := [i32, i32, i32]) (lpTs := [i32])
                (β := BitVec 32 × BitVec 32 × BitVec 32) (α := BitVec 32)
                (fun st => (st.1, st.2.1, st.2.2, ()))
                (fun (ml_b, mj_b, _) mb =>
                  mb = m1 ∧ (ml_b = 0xFFFFFFFF#32 ∨ mj_b.toNat < nn.toNat))
                (fun j => (j, ()))
                (fun j => nn.toNat - j.toNat)
                (fun j m2 => m2 = m1 ∧ j.toNat ≤ nn.toNat)
                ?_ ?_ ?_
              · rintro B2 ⟨ml_b, mj_b, jb⟩ mb ⟨hmb_eq, hmb_ok⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
                      (fun st => (st.1, ()))
                      (fun st => np.toNat - st.1.toNat)
                      (fun (ic, lm3) m3 =>
                        lm3.length = lm.length ∧ ic.toNat ≤ np.toNat ∧
                        (∀ x < lm.length, lm3[x]?.getD 0#8 ≠ 0#8 →
                          ∃ u, ic.toNat ≤ u ∧ u < np.toNat ∧
                            let wu := scr[u]?.getD 0#32
                            (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                          array (t := i8) h.lit_mark lm3 ⋆
                          array (t := i32) h.scratch_buf scr ⋆ R) m3)
                      ?_ ?_
                    · intro L3 hL3
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hL3 (0#32, lm1) mb ⟨hlm1, Nat.zero_le _, ?_, hmb_eq ▸ hm1⟩
                          intro x hx hnz
                          obtain ⟨u, hu, hwu⟩ := hmark1 x hx hnz
                          exact ⟨u, Nat.zero_le _, by omega, hwu⟩
                    · rintro L3 ⟨ic, lm3⟩ m3 ⟨hlm3, hic_le, hrem3, hm3⟩ hRec3
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hic_lt : ic.toNat < np.toNat := by assumption
                            have hidx := bv32_idx_mul4 ic
                            have hic_sc : ic.toNat < scr.length := by omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join0 (fun m3' => ∃ lm3' : List (BitVec 8),
                                  lm3'.length = lm.length ∧
                                  (∀ x < lm.length, lm3'[x]?.getD 0#8 ≠ 0#8 →
                                    ∃ u, ic.toNat + 1 ≤ u ∧ u < np.toNat ∧
                                      let wu := scr[u]?.getD 0#32
                                      (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                      x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
                                  (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
                                    array (t := i8) h.lit_mark lm3' ⋆
                                    array (t := i32) h.scratch_buf scr ⋆ R) m3')
                                  ?_ ?_
                                · rintro J3 m3' ⟨lm3', hlm3', hrem3', hm3'⟩
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      have hic1 : (ic + 1#32).toNat = ic.toNat + 1 := by bv_omega
                                      refine hRec3 (ic + 1#32, lm3') m3'
                                        (by dsimp only; rw [hic1]; omega)
                                        ⟨hlm3', by omega, ?_, hm3'⟩
                                      simpa only [hic1] using hrem3'
                                · intro J3 hJ3
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        let wc := scr[ic.toNat]
                                        have hwc_get : scr[ic.toNat]?.getD 0#32 = wc :=
                                          getElem?_getD_eq scr hic_sc 0#32
                                        have hwc_bin :
                                            (wc &&& 0x80000000#32) ≠ 0#32 := by assumption
                                        have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                                          have h1 := hp_ok ic.toNat hic_lt
                                          rw [hwc_get] at h1; exact h1 hwc_bin
                                        have hot_lm :
                                            ((wc &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                                              lm3.length := by
                                          rw [hlm3, bv32_setWidth64_toNat]; omega
                                        have hhot : (wc &&& 0x7FFFFFFF#32).toNat < lm3.length := by
                                          rw [← bv32_setWidth64_toNat]; exact hot_lm
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine ⟨lm3.set (wc &&& 0x7FFFFFFF#32).toNat 0#8,
                                              by simp [hlm3], ?_, by framecalc⟩
                                            have hclr := lm_clear_step hhot
                                              (P := fun x => ∃ u, ic.toNat + 1 ≤ u ∧ u < np.toNat ∧
                                                let wu := scr[u]?.getD 0#32
                                                (wu &&& 0x80000000#32) ≠ 0#32 ∧
                                                x = (wu &&& 0x7FFFFFFF#32).toNat)
                                              (fun x hx hnz => by
                                                obtain ⟨u, hu1, hu2, hwu, hxe⟩ :=
                                                  hrem3 x (hlm3 ▸ hx) hnz
                                                rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                                                · left; rw [hxe, hwc_get]
                                                · right; exact ⟨u, by omega, hu2, hwu, hxe⟩)
                                            intro x hx hnz
                                            exact hclr x (by simp [hlm3, hx]) hnz
                                    · ftactic =>
                                        refine ⟨lm3, hlm3, ?_, hm3⟩
                                        intro y hy hnz
                                        obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem3 y hy hnz
                                        rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                                        · have hwc_c0 :
                                              (scr[ic.toNat]'hic_sc &&& 0x80000000#32) = 0#32 := by
                                            assumption
                                          rw [getElem?_getD_eq scr hic_sc 0#32] at hwu
                                          exact absurd hwc_c0 hwu
                                        · exact ⟨u, by omega, hu2, hwu, hyeq⟩
                        · ftactic =>
                            exact hQ false lm3 scr m3 hlm3
                              (fun x hx => Classical.byContradiction fun hnz => by
                                obtain ⟨u, hu1, hu2, _⟩ := hrem3 x (hlm3 ▸ hx) hnz; omega)
                              (scrFrame_refl scr _ _) hm3
                        · ftactic =>
                            have hic_eq : ic.toNat = np.toNat := by omega
                            have hclr3 : LitMarkClear lm3 := fun x hx =>
                              Classical.byContradiction fun hnz => by
                                obtain ⟨u, hu1, hu2, _⟩ := hrem3 x (hlm3 ▸ hx) hnz; omega
                            have hml_ne : ml_b ≠ 0xFFFFFFFF#32 := by assumption
                            have hmj_lt : mj_b.toNat < nn.toNat := hmb_ok.resolve_left hml_ne
                            refine wp_while_state (ts := [i32]) (α := BitVec 32)
                              (fun im => (im, ()))
                              (fun im => np.toNat - im.toNat)
                              (fun im m4 => m4 = m3 ∧ im.toNat ≤ np.toNat) ?_ ?_
                            · intro L4 hL4
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨rfl, Nat.zero_le _⟩
                            · rintro L4 im m4 ⟨hm4_eq, him_le⟩ hRec4
                              rw [hm4_eq] at *
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have him_lt : im.toNat < np.toNat := by assumption
                                    have hidx := bv32_idx_mul4 im
                                    have him_sc : im.toNat < scr.length := by omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join0 (fun m4' => m4' = m3) ?_ ?_
                                        · rintro J4 m4' hm4'
                                          rw [hm4'] at *
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => bv_omega
                                            · ftactic => exact ⟨rfl, by bv_omega⟩
                                        · intro J4 hJ4
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i m4_f pk0 pk_h0 hpk0 hm0_f
                                                have hm_im := bv32_mask_idx_mul4 4002#32 im
                                                  (Or.inl rfl) (by omega)
                                                have hbd_im := m8_mask_idx_lo 4002#32 im
                                                  (Or.inl rfl) (by omega)
                                                have hm_mj := bv32_mask_idx_mul4 4066#32 mj_b
                                                  (Or.inr rfl) (by omega)
                                                have hbd_mj := m8_mask_idx_lo 4066#32 mj_b
                                                  (Or.inr rfl) (by omega)
                                                have h4130 := bv64_imm_mul4 4130 (by omega)
                                                have h4131 := bv64_imm_mul4 4131 (by omega)
                                                have h4130_lt : 4130 < scr.length := by omega
                                                have h4131_lt : 4131 < scr.length := by omega
                                                have hret : ∀ p3 p2 p1 p0 : List (BitVec 32),
                                                    p3 = scr.set (4002#32 + im >>> 5).toNat
                                                      (1#32 <<< ((im &&& 31#32).toNat % 32)) →
                                                    p2 = p3.set (4066#32 + mj_b >>> 5).toNat
                                                      (1#32 <<< ((mj_b &&& 31#32).toNat % 32)) →
                                                    p1 = p2.set (16520 / 4) 1#32 →
                                                    p0 = p1.set (16524 / 4) 0#32 →
                                                    ∀ m4' : Mem 64,
                                                      (Eq (h.toBytes.At hp) ⋆
                                                        (array (t := i8) h.values vals ⋆
                                                          (array (t := i8) h.lit_mark lm3 ⋆
                                                            (array (t := i32) h.scratch_buf p0 ⋆
                                                              R)))) m4' →
                                                      Q (true, ()) m4' := by
                                                  rintro p3 p2 p1 p0 rfl rfl rfl rfl m4' hm4'
                                                  exact hQ true lm3 _ m4' hlm3 hclr3
                                                    (equiv_hit_scrFrame scr im mj_b
                                                      ⟨hbd_im.2.1, hbd_im.2.2⟩
                                                      ⟨hbd_mj.2.1, hbd_mj.2.2⟩)
                                                    (by framecalc)
                                                exact hret _ _ _ pk0 (by assumption) (by assumption)
                                                  (by assumption) pk_h0 m4_f hm0_f
                                            · ftactic => rfl
                                            · ftactic => rfl
                                · ftactic =>
                                    exact hQ false lm3 scr m3 hlm3 hclr3
                                      (scrFrame_refl scr _ _) hm3
              · rintro B2 L2 j m2 hB2 hL2 ⟨hm2, hj_le⟩
                rw [hm2] at *
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j.toNat < nn.toNat := by assumption
                      have hidx := bv32_add2001_idx_mul4 j (by omega)
                      have hj_sc : 2001 + j.toNat < scr.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i32, i32]) (fun _ m2' => m2' = m1) ?_ ?_
                          · rintro J2 _ m2' hm2'
                            rw [hm2'] at *
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic => bv_omega
                              · ftactic => exact ⟨rfl, by bv_omega⟩
                          · intro J2 hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have h2001_mod : (2001 + j.toNat) % 2 ^ 32 = 2001 + j.toNat :=
                                    Nat.mod_eq_of_lt (by omega)
                                  have h2001_bv : (2001#32 + j).toNat = 2001 + j.toNat := by
                                    bv_omega
                                  let wn := scr[2001 + j.toNat]
                                  have hwn_get : scr[2001 + j.toNat]?.getD 0#32 = wn :=
                                    getElem?_getD_eq scr hj_sc 0#32
                                  have hwn_eq_mod :
                                      scr[(2001 + j.toNat) % 2 ^ 32]'(by
                                        rw [h2001_mod]; exact hj_sc) = wn := by
                                    simp only [h2001_mod]; rfl
                                  have hwn_eq_bv :
                                      scr[(2001#32 + j).toNat]'(by
                                        rw [h2001_bv]; exact hj_sc) = wn := by
                                    simp only [h2001_bv]; rfl
                                  have hwn_bin : (wn &&& 0x80000000#32) ≠ 0#32 := by
                                    have h0 : (scr[(2001 + j.toNat) % 2 ^ 32] &&& 0x80000000#32) ≠
                                        0#32 := by assumption
                                    rwa [hwn_eq_mod] at h0
                                  have hot_lt : (wn &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
                                    have h1 := hn_ok j.toNat hj_lt
                                    change GateBinEntryOk nv (scr[2001 + j.toNat]?.getD 0#32) at h1
                                    rw [hwn_get] at h1; exact h1 hwn_bin
                                  have hot_vals :
                                      (scr[(2001 + j.toNat) % 2 ^ 32] &&& 0x7FFFFFFF#32).toNat <
                                        vals.length := by
                                    rw [hwn_eq_mod]; omega
                                  have hotn_lm :
                                      ((scr[(2001#32 + j).toNat] &&& 0x7FFFFFFF#32) ^^^
                                          1#32).toNat <
                                        lm1.length := by
                                    rw [hwn_eq_bv]
                                    have := (bv32_xor1_lt (wn &&& 0x7FFFFFFF#32) hot_lt).2
                                    rw [hlm1]; omega
                                  have hotn_lm' :
                                      (BitVec.setWidth 64
                                        ((scr[(2001#32 + j).toNat] &&& 0x7FFFFFFF#32) ^^^
                                          1#32)).toNat <
                                        lm1.length := by
                                    rw [bv32_setWidth64_toNat]; exact hotn_lm
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rw [hwn_eq_bv]
                                        exact hB2 (((wn &&& 0x7FFFFFFF#32) ^^^ 1#32), j, j) m1
                                          ⟨rfl, Or.inr hj_lt⟩
                                    · ftactic => rfl
                                    · ftactic => rfl
                              · ftactic => rfl
                  · ftactic => exact hB2 (0xFFFFFFFF#32, 0#32, j) m1 ⟨rfl, Or.inl rfl⟩
              · intro B2 L2 hB2 hL2
                sym =>
                  fsteps_nogrp
                  ftactic => exact ⟨rfl, Nat.zero_le _⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates
