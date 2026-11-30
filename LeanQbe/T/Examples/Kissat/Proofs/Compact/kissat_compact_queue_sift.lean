/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue_sift
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_queue_sift` (`Proofs.Compact.kissat_compact_queue_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private structure SiftQSt (qs ws : List (BitVec 32)) (n : Nat) where
  root : BitVec 64
  wsL : List (BitVec 32)
  hr : root.toNat < n
  hlen : wsL.length = ws.length
  hhi : ∀ k, n ≤ k → wsL[k]? = ws[k]?
  hlo : ∀ k, k < n → ∃ j, j < n ∧ wsL[k]? = ws[j]?

private structure ChQSt (ws : List (BitVec 32)) (n root : Nat) where
  ch : BitVec 64
  cv : BitVec 32
  cs : BitVec 32
  hgt : root < ch.toNat
  hlt : ch.toNat < n
  hcv_in : ∃ j, j < n ∧ some cv = ws[j]?

/-- Canonical FrameCalc WP proof for `kissat_compact_queue_sift`. -/
public theorem kissat_compact_queue_sift_wp (Γ : Env) :
    ∀ a m Q X, compactSiftQSpec a m Q X →
      Func.wp Γ kissat_compact_queue_sift_body a m Q X := by
  rintro ⟨qsp, wsp, start, n, ⟨⟩⟩ m Q X ⟨qs, ws, R, hst_lt, hn_le, hn_bd, hq_lt, hm, hQ⟩
  unfold Func.wp kissat_compact_queue_sift_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_break_state
        (fun st : SiftQSt qs ws n.toNat => (st.root, ()))
        (fun st m1 => (array (t := i32) qsp qs ⋆ array (t := i32) wsp st.wsL ⋆ R) m1)
        (fun st : SiftQSt qs ws n.toNat => (st.root, ())) (fun st => n.toNat - st.root.toNat)
        (fun st m1 => (array (t := i32) qsp qs ⋆ array (t := i32) wsp st.wsL ⋆ R) m1)
        ?_ ?_ ?_
      · rintro _ st m1 hm1
        rw [Blocks.get_here]
        sym =>
          fsteps
          ftactic => exact hQ st.wsL m1 st.hlen st.hhi st.hlo hm1
      · rintro B L st m1 hB hL hm1
        rw [Blocks.get_here]
        dsimp only
        have hch_eq : (st.root <<< 1#64 + 1#64).toNat = 2 * st.root.toNat + 1 :=
          bv64_shl1_add1_toNat (have := st.hr; by omega)
        sym =>
          fsteps_nogrp
          · ftactic => exact hm1
          · ftactic =>
              have hq_lt_ws : ∀ k, k < n.toNat → (st.wsL[k]?.getD 0#32).toNat < qs.length := by
                intro k hk
                obtain ⟨j, hj, hj_eq⟩ := st.hlo k hk
                rw [hj_eq]
                exact hq_lt j hj
              change (n.toNat ≤ ((st.root <<< 1#64).toNat + (1#64).toNat) % 2 ^ 64) → False at hc
              rw [← BitVec.toNat_add] at hc
              have hch_lt : (st.root <<< 1#64 + 1#64).toNat < n.toNat := Nat.lt_of_not_le hc
              have hch_ws : (st.root <<< 1#64 + 1#64).toNat < st.wsL.length := by
                rw [st.hlen]; exact Nat.lt_of_lt_of_le hch_lt hn_le
              have hch4_div : ((st.root <<< 1#64 + 1#64) * 4#64).toNat / 4 =
                  (st.root <<< 1#64 + 1#64).toNat := bv64_mul4_div4 (by omega)
              have hch4_mod : ((st.root <<< 1#64 + 1#64) * 4#64).toNat % 4 = 0 :=
                bv64_mul4_mod4 (by omega)
              have hcv_lt : ((st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws).setWidth 64).toNat <
                  qs.length := by
                rw [bv32_setWidth64_toNat]
                have htmp := hq_lt_ws _ hch_lt
                rwa [List.getElem?_eq_getElem hch_ws, Option.getD_some] at htmp
              have hcv_bd : ((st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws).setWidth 64).toNat <
                  2 ^ 62 := by
                rw [bv32_setWidth64_toNat]
                exact Nat.lt_trans (st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws).isLt (by decide)
              have hq4_div :
                  ((st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws).setWidth 64 * 4#64).toNat / 4 =
                    ((st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws).setWidth 64).toNat :=
                bv64_mul4_div4 hcv_bd
              have hq4_mod :
                  ((st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws).setWidth 64 * 4#64).toNat
                    % 4 = 0 :=
                bv64_mul4_mod4 hcv_bd
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state
                    (fun cst : ChQSt ws n.toNat st.root.toNat =>
                      (cst.ch, cst.cv, cst.cs, ()))
                    (fun _ m' => m' = m1) ?_ ?_
                  · rintro J cst m' rfl
                    rw [Blocks.get_here]
                    dsimp only
                    have hr_lt : st.root.toNat < n.toNat := st.hr
                    have hr_ws : st.root.toNat < st.wsL.length := by
                      rw [st.hlen]; exact Nat.lt_of_lt_of_le hr_lt hn_le
                    have hr4_div : (st.root * 4#64).toNat / 4 = st.root.toNat :=
                      bv64_mul4_div4 (by omega)
                    have hr4_mod : (st.root * 4#64).toNat % 4 = 0 := bv64_mul4_mod4 (by omega)
                    have hr_idx : (st.root * 4#64).toNat / 4 < st.wsL.length := by
                      rw [hr4_div]; exact hr_ws
                    have hrv_bd : ((st.wsL[(st.root * 4#64).toNat / 4]'hr_idx).setWidth 64).toNat <
                        2 ^ 62 := by
                      rw [bv32_setWidth64_toNat]
                      exact Nat.lt_trans (st.wsL[(st.root * 4#64).toNat / 4]'hr_idx).isLt
                        (by decide)
                    have hrv_lt : ((st.wsL[(st.root * 4#64).toNat / 4]'hr_idx).setWidth 64).toNat <
                        qs.length := by
                      rw [bv32_setWidth64_toNat]
                      have htmp := hq_lt_ws st.root.toNat hr_lt
                      have h1 : st.wsL[(st.root * 4#64).toNat / 4]? = st.wsL[st.root.toNat]? := by
                        rw [hr4_div]
                      rw [List.getElem?_eq_getElem hr_idx] at h1
                      rw [← h1, Option.getD_some] at htmp
                      exact htmp
                    have hq_rv_div :
                        ((st.wsL[(st.root * 4#64).toNat / 4]'hr_idx).setWidth 64 * 4#64).toNat /
                            4 =
                          ((st.wsL[(st.root * 4#64).toNat / 4]'hr_idx).setWidth 64).toNat :=
                      bv64_mul4_div4 hrv_bd
                    have hq_rv_mod :
                        ((st.wsL[(st.root * 4#64).toNat / 4]'hr_idx).setWidth 64 * 4#64).toNat %
                            4 = 0 :=
                      bv64_mul4_mod4 hrv_bd
                    have hch_ws' :
                        cst.ch.toNat <
                          (st.wsL.set ((st.root * 4#64).toNat / 4) cst.cv).length := by
                      rw [List.length_set, st.hlen]; exact Nat.lt_of_lt_of_le cst.hlt hn_le
                    have hc4_div : (cst.ch * 4#64).toNat / 4 = cst.ch.toNat :=
                      bv64_mul4_div4 (by have := cst.hlt; omega)
                    have hc4_mod : (cst.ch * 4#64).toNat % 4 = 0 :=
                      bv64_mul4_mod4 (by have := cst.hlt; omega)
                    have hc_idx : (cst.ch * 4#64).toNat / 4 <
                        (st.wsL.set ((st.root * 4#64).toNat / 4) cst.cv).length := by
                      rw [hc4_div]; exact hch_ws'
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hm1
                      · ftactic =>
                          rename_i pk1 hpk1 hlen1 hm1' m2 pk2 hpk2 hlen2 hm2
                          let rv := st.wsL[(st.root * 4#64).toNat / 4]'hr_idx
                          have hrv_in : ∃ j, j < n.toNat ∧ some rv = ws[j]? := by
                            obtain ⟨j, hj, hj_eq⟩ := st.hlo st.root.toNat hr_lt
                            refine ⟨j, hj, ?_⟩
                            rw [← hj_eq, ← hr4_div, List.getElem?_eq_getElem hr_idx]
                          have hws_n : n.toNat ≤ st.wsL.length := by rw [st.hlen]; exact hn_le
                          have h1 := slice_set_lo_pres (dst := (st.root * 4#64).toNat / 4)
                            (v := cst.cv) (by rw [hr4_div]; exact hr_lt) hws_n cst.hcv_in
                            st.hlen st.hhi st.hlo
                          have hws1_n : n.toNat ≤
                              (st.wsL.set ((st.root * 4#64).toNat / 4) cst.cv).length := by
                            rw [List.length_set]; exact hws_n
                          have h2 := slice_set_lo_pres (dst := (cst.ch * 4#64).toNat / 4)
                            (v := rv) (by rw [hc4_div]; exact cst.hlt) hws1_n hrv_in
                            h1.1 h1.2.1 h1.2.2
                          have hpk_eq : pk2 = (st.wsL.set ((st.root * 4#64).toNat / 4) cst.cv).set
                              ((cst.ch * 4#64).toNat / 4) rv := by
                            rw [hpk2, hpk1]
                          rw [← hpk_eq] at h2
                          refine hL ⟨cst.ch, pk2, cst.hlt, h2.1, h2.2.1, h2.2.2⟩ m2 ?_ ?_
                          · dsimp only; have := cst.hgt; have := cst.hlt; omega
                          · dsimp only; rw [Std.ExtHashMap.sep_assoc]; exact hm2
                  · intro J hJ
                    have hch_gt : st.root.toNat < (st.root <<< 1#64 + 1#64).toNat := by
                      rw [hch_eq]; omega
                    let ch := st.root <<< 1#64 + 1#64
                    have hch_idx : (ch * 4#64).toNat / 4 < st.wsL.length := by
                      dsimp only [ch]; rw [hch4_div]; exact hch_ws
                    let cv := st.wsL[(ch * 4#64).toNat / 4]'hch_idx
                    have hcv_qs : cv.toNat < qs.length := by
                      dsimp only [cv, ch]
                      have htmp := hcv_lt
                      rw [bv32_setWidth64_toNat] at htmp
                      have hget : st.wsL[((st.root <<< 1#64 + 1#64) * 4#64).toNat / 4]'hch_idx =
                          st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws := by
                        congr 1
                      rwa [hget]
                    let cs := qs[cv.toNat]'hcv_qs
                    have hcv_in : ∃ j, j < n.toNat ∧ some cv = ws[j]? := by
                      obtain ⟨j, hj, hj_eq⟩ := st.hlo (st.root <<< 1#64 + 1#64).toNat hch_lt
                      refine ⟨j, hj, ?_⟩
                      dsimp only [cv, ch]
                      have hget : st.wsL[((st.root <<< 1#64 + 1#64) * 4#64).toNat / 4]'hch_idx =
                          st.wsL[(st.root <<< 1#64 + 1#64).toNat]'hch_ws := by
                        congr 1
                      rw [hget, ← hj_eq, List.getElem?_eq_getElem hch_ws]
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
                          have hc2_ws : (st.root <<< 1#64 + 1#64 + 1#64).toNat < st.wsL.length := by
                            rw [st.hlen]; exact Nat.lt_of_lt_of_le hc2_lt hn_le
                          have hc2_4_div : ((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4 =
                              (st.root <<< 1#64 + 1#64 + 1#64).toNat := bv64_mul4_div4 (by omega)
                          have hc2_4_mod : ((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat % 4 =
                              0 := bv64_mul4_mod4 (by omega)
                          have hc2_idx : ((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4 <
                              st.wsL.length := by
                            rw [hc2_4_div]; exact hc2_ws
                          have hsv_lt :
                              ((st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64).toNat < qs.length := by
                            rw [bv32_setWidth64_toNat]
                            have htmp := hq_lt_ws _ hc2_lt
                            have h1 :
                                st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]? =
                                  st.wsL[(st.root <<< 1#64 + 1#64 + 1#64).toNat]? := by
                              rw [hc2_4_div]
                            rw [List.getElem?_eq_getElem hc2_idx] at h1
                            rw [← h1, Option.getD_some] at htmp
                            exact htmp
                          have hsv_bd :
                              ((st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64).toNat < 2 ^ 62 := by
                            rw [bv32_setWidth64_toNat]
                            exact Nat.lt_trans
                              (st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                hc2_idx).isLt
                              (by decide)
                          have hs4_div :
                              ((st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64 * 4#64).toNat / 4 =
                                ((st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                    hc2_idx).setWidth 64).toNat :=
                            bv64_mul4_div4 hsv_bd
                          have hs4_mod :
                              ((st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                  hc2_idx).setWidth 64 * 4#64).toNat % 4 = 0 :=
                            bv64_mul4_mod4 hsv_bd
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state
                                (fun cst : ChQSt ws n.toNat st.root.toNat =>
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
                                let sv := st.wsL[(ch2 * 4#64).toNat / 4]'hc2_idx
                                have hsv_qs : sv.toNat < qs.length := by
                                  dsimp only [sv, ch2]
                                  have htmp := hsv_lt
                                  rwa [bv32_setWidth64_toNat] at htmp
                                let ss := qs[sv.toNat]'hsv_qs
                                have hsv_in : ∃ j, j < n.toNat ∧ some sv = ws[j]? := by
                                  obtain ⟨j, hj, hj_eq⟩ := st.hlo _ hc2_lt
                                  refine ⟨j, hj, ?_⟩
                                  dsimp only [sv, ch2]
                                  have hget :
                                      st.wsL[((st.root <<< 1#64 + 1#64 + 1#64) * 4#64).toNat / 4]'
                                        hc2_idx =
                                        st.wsL[(st.root <<< 1#64 + 1#64 + 1#64).toNat]'hc2_ws := by
                                    congr 1
                                  rw [hget, ← hj_eq, List.getElem?_eq_getElem hc2_ws]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJ1 ⟨ch2, sv, ss, hc2_gt, hc2_lt, hsv_in⟩ m1 rfl
                                  · ftactic =>
                                      exact hJ1 ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
                      · ftactic =>
                          exact hJ ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
      · intro _ L _ hL
        exact hL ⟨start, ws, hst_lt, rfl, fun _ _ => rfl, fun k hk => ⟨k, hk, rfl⟩⟩ m hm

end LeanQbe.T.Examples.Kissat.Proofs.Compact
