/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap_sift
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_heap_sift` (`Proofs.Compact.kissat_compact_heap_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure SiftHSt (hp ps : List (BitVec 32)) (n : Nat) where
  root : BitVec 64
  hpL : List (BitVec 32)
  psL : List (BitVec 32)
  hr : root.toNat < n
  hlen_hp : hpL.length = hp.length
  hlen_ps : psL.length = ps.length
  hhi : ∀ k, n ≤ k → hpL[k]? = hp[k]?
  hlo : ∀ k, k < n → ∃ j, j < n ∧ hpL[k]? = hp[j]?

private structure ChHSt (hp : List (BitVec 32)) (n root : Nat) where
  ch : BitVec 64
  cv : BitVec 32
  cs : BitVec 64
  hgt : root < ch.toNat
  hlt : ch.toNat < n
  hcv_in : ∃ j, j < n ∧ some cv = hp[j]?

/-- Canonical FrameCalc WP proof for `kissat_compact_heap_sift`. -/
public theorem kissat_compact_heap_sift_wp (Γ : Env) :
    ∀ a m Q X, compactSiftHSpec a m Q X →
      Func.wp Γ kissat_compact_heap_sift_body a m Q X := by
  rintro ⟨scp, hpp, psp, start, n, ⟨⟩⟩ m Q X
    ⟨sc, hp, ps, R, hst_lt, hn_hp, hn_ps, hn_bd, hsc_lt, hm, hQ⟩
  have hst_hp : start.toNat < hp.length := by omega
  have hst4_div : (start * 4#64).toNat / 4 = start.toNat := bv64_mul4_div4 (by omega)
  have hst4_mod : (start * 4#64).toNat % 4 = 0 := bv64_mul4_mod4 (by omega)
  have hrvs_sc : (hp[start.toNat]'hst_hp).toNat < sc.length := by
    simpa [List.getElem?_eq_getElem hst_hp] using (hsc_lt start.toNat hst_lt).1
  have hrvs_ps : (hp[start.toNat]'hst_hp).toNat < ps.length := by
    simpa [List.getElem?_eq_getElem hst_hp] using (hsc_lt start.toNat hst_lt).2
  have hst_sc_bd : (hp[start.toNat]'hst_hp).toNat < 2 ^ 61 := by
    have := (hp[start.toNat]'hst_hp).isLt; omega
  have hrv8_div : ((hp[start.toNat]'hst_hp).setWidth 64 * 8#64).toNat / 8 =
      (hp[start.toNat]'hst_hp).toNat := by
    rw [← bv32_setWidth64_toNat]
    exact bv64_mul8_div8 (by rw [bv32_setWidth64_toNat]; exact hst_sc_bd)
  have hrv8_mod : ((hp[start.toNat]'hst_hp).setWidth 64 * 8#64).toNat % 8 = 0 :=
    bv64_mul8_mod8 (by rw [bv32_setWidth64_toNat]; exact hst_sc_bd)
  have hst_idx : (start * 4#64).toNat / 4 < hp.length := by rw [hst4_div]; exact hst_hp
  let rv := hp[(start * 4#64).toNat / 4]'hst_idx
  have hrv_eq : rv = hp[start.toNat]'hst_hp := by dsimp only [rv]; congr 1
  have hrv_in : ∃ j, j < n.toNat ∧ some rv = hp[j]? := by
    rw [hrv_eq]; exact ⟨start.toNat, hst_lt, (List.getElem?_eq_getElem hst_hp).symm⟩
  have hrv_bd : (rv.setWidth 64).toNat < 2 ^ 61 := by
    rw [hrv_eq, bv32_setWidth64_toNat]; exact hst_sc_bd
  have hrv4_div : (rv.setWidth 64 * 4#64).toNat / 4 = (rv.setWidth 64).toNat :=
    bv64_mul4_div4 (by omega)
  have hrv4_mod : (rv.setWidth 64 * 4#64).toNat % 4 = 0 :=
    bv64_mul4_mod4 (by omega)
  have hrv_ps : (rv.setWidth 64).toNat < ps.length := by
    rw [hrv_eq, bv32_setWidth64_toNat]; exact hrvs_ps
  unfold Func.wp kissat_compact_heap_sift_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state
        (fun st : SiftHSt hp ps n.toNat => (st.root, ()))
        (fun st m1 => (array64 scp sc ⋆ array (t := i32) hpp st.hpL ⋆
          array (t := i32) psp st.psL ⋆ R) m1)
        (fun st : SiftHSt hp ps n.toNat => (st.root, ()))
        (fun st => n.toNat - st.root.toNat)
        (fun st m1 => (array64 scp sc ⋆ array (t := i32) hpp st.hpL ⋆
          array (t := i32) psp st.psL ⋆ R) m1)
        ?_ ?_ ?_
      · rintro _ st m1 hm1
        rw [Blocks.get_here]
        dsimp only
        have hr_hp : st.root.toNat < st.hpL.length := by
          rw [st.hlen_hp]; have := st.hr; omega
        have hr4_div : (st.root * 4#64).toNat / 4 = st.root.toNat :=
          bv64_mul4_div4 (by have := st.hr; omega)
        have hr4_mod : (st.root * 4#64).toNat % 4 = 0 :=
          bv64_mul4_mod4 (by have := st.hr; omega)
        have hrv_psL : (rv.setWidth 64).toNat < st.psL.length := by
          rw [st.hlen_ps]; exact hrv_ps
        have hrv4_div' : (rv.setWidth 64 * 4#64).toNat / 4 = rv.toNat := by
          rw [hrv4_div, bv32_setWidth64_toNat]
        have hps_idx : (rv.setWidth 64 * 4#64).toNat / 4 < st.psL.length := by
          rw [hrv4_div]; exact hrv_psL
        sym =>
          fsteps
          ftactic =>
            rename_i hp1 hhp1 hlen_hp1 hm_hp1 m2 ps1 hps1 hlen_ps1 hm_ps1
            have h1 := slice_set_lo_pres (dst := (st.root * 4#64).toNat / 4) (v := rv)
              (by rw [hr4_div]; exact st.hr) (by rw [st.hlen_hp]; exact hn_hp) hrv_in
              st.hlen_hp st.hhi st.hlo
            have hhp_eq : hp1 = st.hpL.set ((st.root * 4#64).toNat / 4) rv := hhp1
            rw [← hhp_eq] at h1
            have hps_len : ps1.length = ps.length := by rw [hps1, List.length_set, st.hlen_ps]
            exact hQ hp1 ps1 m2 h1.1 hps_len h1.2.1 h1.2.2
              (by simp only [Std.ExtHashMap.sep_assoc] at hm_ps1 ⊢; exact hm_ps1)
      · rintro B L st m1 hB hL hm1
        rw [Blocks.get_here]
        dsimp only
        have hch_eq : (st.root <<< 1#64 + 1#64).toNat = 2 * st.root.toNat + 1 :=
          bv64_shl1_add1_toNat (have := st.hr; by omega)
        have hsc_lt_hp : ∀ k, k < n.toNat →
            (st.hpL[k]?.getD 0#32).toNat < sc.length ∧
            (st.hpL[k]?.getD 0#32).toNat < ps.length := by
          intro k hk
          obtain ⟨j, hj, hj_eq⟩ := st.hlo k hk
          rw [hj_eq]
          exact hsc_lt j hj
        sym =>
          fsteps_nogrp
          · ftactic => exact hm1
          · ftactic =>
              change (n.toNat ≤ ((st.root <<< 1#64).toNat + (1#64).toNat) % 2 ^ 64) → False at hc
              rw [← BitVec.toNat_add] at hc
              have hch_lt : (st.root <<< 1#64 + 1#64).toNat < n.toNat := Nat.lt_of_not_le hc
              have hch_hp : (st.root <<< 1#64 + 1#64).toNat < st.hpL.length := by
                rw [st.hlen_hp]; exact Nat.lt_of_lt_of_le hch_lt hn_hp
              have hch4_div : ((st.root <<< 1#64 + 1#64) * 4#64).toNat / 4 =
                  (st.root <<< 1#64 + 1#64).toNat := bv64_mul4_div4 (by omega)
              have hch4_mod : ((st.root <<< 1#64 + 1#64) * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 (by omega)
              have hcv_lt : ((st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp).setWidth 64).toNat <
                  sc.length := by
                rw [bv32_setWidth64_toNat]
                have htmp := (hsc_lt_hp _ hch_lt).1
                rwa [List.getElem?_eq_getElem hch_hp, Option.getD_some] at htmp
              have hcv_bd : ((st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp).setWidth 64).toNat <
                  2 ^ 61 := by
                rw [bv32_setWidth64_toNat]
                exact Nat.lt_trans (st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp).isLt
                  (by decide)
              have hsc8_div :
                  ((st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp).setWidth 64 * 8#64).toNat /
                      8 =
                    ((st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp).setWidth 64).toNat :=
                bv64_mul8_div8 hcv_bd
              have hsc8_mod :
                  ((st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp).setWidth 64 * 8#64).toNat %
                      8 = 0 :=
                bv64_mul8_mod8 hcv_bd
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state
                    (fun cst : ChHSt hp n.toNat st.root.toNat =>
                      (cst.ch, cst.cv, cst.cs, ()))
                    (fun _ m' => m' = m1) ?_ ?_
                  · rintro J cst m' rfl
                    rw [Blocks.get_here]; dsimp only
                    have hcv_ps : (cst.cv.setWidth 64).toNat < st.psL.length := by
                      rw [bv32_setWidth64_toNat, st.hlen_ps]
                      obtain ⟨j, hj, hj_eq⟩ := cst.hcv_in
                      have htmp := (hsc_lt j hj).2
                      rwa [← hj_eq, Option.getD_some] at htmp
                    have hcv_bd' : (cst.cv.setWidth 64).toNat < 2 ^ 62 := by
                      rw [bv32_setWidth64_toNat]
                      exact Nat.lt_trans cst.cv.isLt (by decide)
                    have hcv4_div : (cst.cv.setWidth 64 * 4#64).toNat / 4 =
                        (cst.cv.setWidth 64).toNat := bv64_mul4_div4 hcv_bd'
                    have hcv4_mod : (cst.cv.setWidth 64 * 4#64).toNat % 4 = 0 :=
                      bv64_mul4_mod4 hcv_bd'
                    have hr_hp : st.root.toNat < st.hpL.length := by
                      rw [st.hlen_hp]; exact Nat.lt_of_lt_of_le st.hr hn_hp
                    have hr4_div : (st.root * 4#64).toNat / 4 = st.root.toNat :=
                      bv64_mul4_div4 (by have := st.hr; omega)
                    have hr4_mod : (st.root * 4#64).toNat % 4 = 0 :=
                      bv64_mul4_mod4 (by have := st.hr; omega)
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hm1
                      · ftactic =>
                          rename_i hp1 hhp1 hlen_hp1 hm_hp1 m2 ps1 hps1 hlen_ps1 hm_ps1
                          have h1 := slice_set_lo_pres (dst := (st.root * 4#64).toNat / 4)
                            (v := cst.cv) (by rw [hr4_div]; exact st.hr)
                            (by rw [st.hlen_hp]; exact hn_hp) cst.hcv_in
                            st.hlen_hp st.hhi st.hlo
                          rw [← hhp1] at h1
                          have hps_len : ps1.length = ps.length := by
                            rw [hps1, List.length_set, st.hlen_ps]
                          refine hL ⟨cst.ch, hp1, ps1, cst.hlt, h1.1, hps_len, h1.2.1, h1.2.2⟩ m2
                            ?_ ?_
                          · dsimp only; have := cst.hgt; have := cst.hlt; omega
                          · dsimp only
                            simp only [Std.ExtHashMap.sep_assoc] at hm_ps1 ⊢
                            exact hm_ps1
                  · intro J hJ
                    have hch_gt : st.root.toNat < (st.root <<< 1#64 + 1#64).toNat := by
                      rw [hch_eq]; omega
                    let ch := st.root <<< 1#64 + 1#64
                    have hch_idx : (ch * 4#64).toNat / 4 < st.hpL.length := by
                      dsimp only [ch]; rw [hch4_div]; exact hch_hp
                    let cv := st.hpL[(ch * 4#64).toNat / 4]'hch_idx
                    have hcv_sc : cv.toNat < sc.length := by
                      dsimp only [cv, ch]
                      have htmp := hcv_lt; rw [bv32_setWidth64_toNat] at htmp
                      have hget : st.hpL[((st.root <<< 1#64 + 1#64) * 4#64).toNat / 4]'hch_idx =
                          st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp := by congr 1
                      rwa [hget]
                    let cs := sc[cv.toNat]'hcv_sc
                    have hcv_in : ∃ j, j < n.toNat ∧ some cv = hp[j]? := by
                      obtain ⟨j, hj, hj_eq⟩ := st.hlo (st.root <<< 1#64 + 1#64).toNat hch_lt
                      refine ⟨j, hj, ?_⟩
                      dsimp only [cv, ch]
                      have hget : st.hpL[((st.root <<< 1#64 + 1#64) * 4#64).toNat / 4]'hch_idx =
                          st.hpL[(st.root <<< 1#64 + 1#64).toNat]'hch_hp := by congr 1
                      rw [hget, ← hj_eq, List.getElem?_eq_getElem hch_hp]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hch1_eq : (st.root <<< 1#64 + 1#64 + 1#64).toNat =
                              2 * st.root.toNat + 2 := bv64_shl1_add2_toNat (by omega)
                          have hshl : (st.root <<< 1#64).toNat = 2 * st.root.toNat :=
                            bv64_shl1_toNat (by have := st.hr; omega)
                          have hc2_lt : (st.root <<< 1#64 + 1#64 + 1#64).toNat < n.toNat := by
                            change ((st.root <<< 1#64).toNat + (1#64).toNat + (1#64).toNat) %
                                2 ^ 64 < n.toNat at hc
                            rw [hshl] at hc
                            have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                            omega
                          have hc2_hp : (st.root <<< 1#64 + 1#64 + 1#64).toNat < st.hpL.length := by
                            rw [st.hlen_hp]; exact Nat.lt_of_lt_of_le hc2_lt hn_hp
                          have hc2_4_div : ((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4 =
                              (st.root <<< 1#64 + 1#64 + 1#64).toNat := bv64_mul4_div4 (by omega)
                          have hc2_4_mod : ((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat % 4 =
                              0 := bv64_mul4_mod4 (by omega)
                          have hc2_idx : ((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4 <
                              st.hpL.length := by
                            rw [hc2_4_div]; exact hc2_hp
                          have hsv_lt :
                              ((st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64).toNat < sc.length := by
                            rw [bv32_setWidth64_toNat]
                            have htmp := (hsc_lt_hp _ hc2_lt).1
                            have h1 :
                                st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]? =
                                  st.hpL[(st.root <<< 1#64 + 1#64 + 1#64).toNat]? := by
                              rw [hc2_4_div]
                            rw [List.getElem?_eq_getElem hc2_idx] at h1
                            rw [← h1, Option.getD_some] at htmp
                            exact htmp
                          have hsv_bd :
                              ((st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64).toNat < 2 ^ 61 := by
                            rw [bv32_setWidth64_toNat]
                            exact Nat.lt_trans
                              (st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                hc2_idx).isLt
                              (by decide)
                          have hs8_div :
                              ((st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64 * 8#64).toNat / 8 =
                                ((st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                    hc2_idx).setWidth 64).toNat :=
                            bv64_mul8_div8 hsv_bd
                          have hs8_mod :
                              ((st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64 * 8#64).toNat % 8 = 0 :=
                            bv64_mul8_mod8 hsv_bd
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state
                                (fun cst : ChHSt hp n.toNat st.root.toNat =>
                                  (cst.ch, cst.cv, cst.cs, ()))
                                (fun _ m' => m' = m1) ?_ ?_
                              · rintro _ cst m' rfl
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fstep
                                  ftactic => exact hJ cst m' rfl
                              · intro J1 hJ1
                                have hc2_gt : st.root.toNat <
                                    (st.root <<< 1#64 + 1#64 + 1#64).toNat := by
                                  rw [hch1_eq]; omega
                                let ch2 := st.root <<< 1#64 + 1#64 + 1#64
                                let sv := st.hpL[(ch2 * 4#64).toNat / 4]'hc2_idx
                                have hsv_sc : sv.toNat < sc.length := by
                                  dsimp only [sv, ch2]
                                  have htmp := hsv_lt; rwa [bv32_setWidth64_toNat] at htmp
                                let ss := sc[sv.toNat]'hsv_sc
                                have hsv_in : ∃ j, j < n.toNat ∧ some sv = hp[j]? := by
                                  obtain ⟨j, hj, hj_eq⟩ := st.hlo _ hc2_lt
                                  refine ⟨j, hj, ?_⟩
                                  dsimp only [sv, ch2]
                                  have hget :
                                      st.hpL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                        hc2_idx =
                                        st.hpL[(st.root <<< 1#64 + 1#64 + 1#64).toNat]'hc2_hp := by
                                    congr 1
                                  rw [hget, ← hj_eq, List.getElem?_eq_getElem hc2_hp]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJ1 ⟨ch2, sv, ss, hc2_gt, hc2_lt, hsv_in⟩ m1 rfl
                                  · ftactic =>
                                      exact hJ1 ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
                      · ftactic =>
                          exact hJ ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
      · intro _ L _ hL
        exact hL ⟨start, hp, ps, hst_lt, rfl, rfl, fun _ _ => rfl, fun k hk => ⟨k, hk, rfl⟩⟩ m hm

end LeanQbe.T.Examples.Kissat.Proofs.Compact
