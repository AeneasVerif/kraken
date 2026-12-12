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
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_compact_queue_sift` (`Proofs.Compact.kissat_compact_queue_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact

private theorem bv32_zext_toNat (v : BitVec 32) : (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64))

private theorem shl1_toNat {r : BitVec 64} (hr : r.toNat < 2 ^ 62) :
    (r <<< 1#64).toNat = 2 * r.toNat := by
  change (r.toNat <<< 1) % 2 ^ 64 = 2 * r.toNat
  rw [Nat.shiftLeft_eq]
  change (r.toNat * 2) % 2 ^ 64 = 2 * r.toNat
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hr (by decide : 0 < 2))
    (by decide : 2 ^ 62 * 2 < 2 ^ 64))]
  exact Nat.mul_comm _ _

private theorem shl1_add1_toNat {r : BitVec 64} (hr : r.toNat < 2 ^ 62) :
    (r <<< 1#64 + 1#64).toNat = 2 * r.toNat + 1 := by
  rw [BitVec.toNat_add, shl1_toNat hr]
  change (2 * r.toNat + 1) % 2 ^ 64 = 2 * r.toNat + 1
  have hlt : 2 * r.toNat + 1 < 2 * 2 ^ 62 + 1 :=
    Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2))
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 * 2 ^ 62 + 1 < 2 ^ 64))

private theorem shl1_add1_add1_mod {r : BitVec 64} (hr : r.toNat < 2 ^ 62) :
    ((r <<< 1#64).toNat + (1#64).toNat + (1#64).toNat) % 2 ^ 64 = 2 * r.toNat + 2 := by
  rw [shl1_toNat hr]
  change (2 * r.toNat + 1 + 1) % 2 ^ 64 = 2 * r.toNat + 2
  have hlt : 2 * r.toNat + 1 + 1 < 2 * 2 ^ 62 + 2 :=
    Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2)))
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 * 2 ^ 62 + 2 < 2 ^ 64))

private theorem shl1_add1_add1_toNat {r : BitVec 64} (hr : r.toNat < 2 ^ 62) :
    (r <<< 1#64 + 1#64 + 1#64).toNat = 2 * r.toNat + 2 := by
  rw [BitVec.toNat_add, shl1_add1_toNat hr]
  change (2 * r.toNat + 1 + 1) % 2 ^ 64 = 2 * r.toNat + 2
  have hlt : 2 * r.toNat + 1 + 1 < 2 * 2 ^ 62 + 2 :=
    Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hr (by decide : 0 < 2)))
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 * 2 ^ 62 + 2 < 2 ^ 64))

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
        have hr_bd : st.root.toNat < 2 ^ 62 := Nat.lt_trans st.hr hn_bd
        have hch_eq : (st.root <<< 1#64 + 1#64).toNat = 2 * st.root.toNat + 1 :=
          shl1_add1_toNat hr_bd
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
              have hch_bd : (st.root <<< 1#64 + 1#64).toNat < 2 ^ 62 :=
                Nat.lt_trans hch_lt hn_bd
              have hch_ws : 2 * st.root.toNat + 1 < st.wsL.length := by
                rw [← hch_eq, st.hlen]; exact Nat.lt_of_lt_of_le hch_lt hn_le
              have hcv_qs : (st.wsL[2 * st.root.toNat + 1]'hch_ws).toNat < qs.length := by
                have htmp := hq_lt_ws _ hch_lt
                rw [hch_eq] at htmp
                rwa [List.getElem?_eq_getElem hch_ws, Option.getD_some] at htmp
              have hcv_lt : ((st.wsL[2 * st.root.toNat + 1]'hch_ws).setWidth 64).toNat <
                  qs.length := by
                rwa [bv32_zext_toNat]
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
                    have hrv_qs : (st.wsL[st.root.toNat]'hr_ws).toNat < qs.length := by
                      have htmp := hq_lt_ws st.root.toNat hr_lt
                      rwa [List.getElem?_eq_getElem hr_ws, Option.getD_some] at htmp
                    have hrv_lt :
                        ((st.wsL[st.root.toNat]'hr_ws).setWidth 64).toNat < qs.length := by
                      rwa [bv32_zext_toNat]
                    have hch_ws' : cst.ch.toNat < (st.wsL.set st.root.toNat cst.cv).length := by
                      rw [List.length_set, st.hlen]; exact Nat.lt_of_lt_of_le cst.hlt hn_le
                    have hcst_bd : cst.ch.toNat < 2 ^ 62 := Nat.lt_trans cst.hlt hn_bd
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hm1
                      · ftactic =>
                          refine wp_join0 (fun m2 => m2 = m') ?_ ?_
                          · rintro _ m2 rfl
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
                                let rv := st.wsL[st.root.toNat]'hr_ws
                                have hrv_in : ∃ j, j < n.toNat ∧ some rv = ws[j]? := by
                                  obtain ⟨j, hj, hj_eq⟩ := st.hlo st.root.toNat hr_lt
                                  refine ⟨j, hj, ?_⟩
                                  rw [← hj_eq, List.getElem?_eq_getElem hr_ws]
                                have hws_n : n.toNat ≤ st.wsL.length := by rw [st.hlen]; exact hn_le
                                have h1 := slice_set_lo_pres (dst := st.root.toNat)
                                  (v := cst.cv) hr_lt hws_n cst.hcv_in st.hlen st.hhi st.hlo
                                have hws1_n : n.toNat ≤
                                    (st.wsL.set st.root.toNat cst.cv).length := by
                                  rw [List.length_set]; exact hws_n
                                have h2 := slice_set_lo_pres (dst := cst.ch.toNat)
                                  (v := rv) cst.hlt hws1_n hrv_in h1.1 h1.2.1 h1.2.2
                                have hpk_eq : pk2 =
                                    (st.wsL.set st.root.toNat cst.cv).set cst.ch.toNat rv := by
                                  rw [hpk2, hpk1]
                                rw [← hpk_eq] at h2
                                refine hL ⟨cst.ch, pk2, cst.hlt, h2.1, h2.2.1, h2.2.2⟩ m2 ?_ ?_
                                · dsimp only
                                  exact Nat.sub_lt_sub_left hr_lt cst.hgt
                                · dsimp only; rw [Std.ExtHashMap.sep_assoc]; exact hm2
                          · intro _ _
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hm1
                              · ftactic => rfl
                              · ftactic => rfl
                  · intro J hJ
                    have hch_gt : st.root.toNat < (st.root <<< 1#64 + 1#64).toNat := by
                      rw [hch_eq]
                      exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
                    let ch := st.root <<< 1#64 + 1#64
                    let cv := st.wsL[2 * st.root.toNat + 1]'hch_ws
                    let cs := qs[cv.toNat]'hcv_qs
                    have hcv_in : ∃ j, j < n.toNat ∧ some cv = ws[j]? := by
                      obtain ⟨j, hj, hj_eq⟩ := st.hlo ch.toNat hch_lt
                      refine ⟨j, hj, ?_⟩
                      dsimp only [cv, ch] at hj_eq ⊢
                      rw [hch_eq] at hj_eq
                      rw [← hj_eq, List.getElem?_eq_getElem hch_ws]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hch1_eq : (st.root <<< 1#64 + 1#64 + 1#64).toNat =
                              2 * st.root.toNat + 2 := shl1_add1_add1_toNat hr_bd
                          have hc2_lt : (st.root <<< 1#64 + 1#64 + 1#64).toNat < n.toNat := by
                            change ((st.root <<< 1#64).toNat + (1#64).toNat + (1#64).toNat) %
                                2 ^ 64 < n.toNat at hc
                            rwa [shl1_add1_add1_mod hr_bd, ← hch1_eq] at hc
                          have hc2_bd : (st.root <<< 1#64 + 1#64 + 1#64).toNat < 2 ^ 62 :=
                            Nat.lt_trans hc2_lt hn_bd
                          have hc2_ws : 2 * st.root.toNat + 2 < st.wsL.length := by
                            rw [← hch1_eq, st.hlen]; exact Nat.lt_of_lt_of_le hc2_lt hn_le
                          have hsv_qs :
                              (st.wsL[2 * st.root.toNat + 2]'hc2_ws).toNat < qs.length := by
                            have htmp := hq_lt_ws _ hc2_lt
                            rw [hch1_eq] at htmp
                            rwa [List.getElem?_eq_getElem hc2_ws, Option.getD_some] at htmp
                          have hsv_lt :
                              ((st.wsL[2 * st.root.toNat + 2]'hc2_ws).setWidth 64).toNat <
                                qs.length := by
                            rwa [bv32_zext_toNat]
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
                                  rw [hch1_eq]
                                  exact Nat.lt_succ_of_lt
                                    (Nat.lt_succ_of_le
                                      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
                                let ch2 := st.root <<< 1#64 + 1#64 + 1#64
                                let sv := st.wsL[2 * st.root.toNat + 2]'hc2_ws
                                let ss := qs[sv.toNat]'hsv_qs
                                have hsv_in : ∃ j, j < n.toNat ∧ some sv = ws[j]? := by
                                  obtain ⟨j, hj, hj_eq⟩ := st.hlo _ hc2_lt
                                  refine ⟨j, hj, ?_⟩
                                  dsimp only [sv]
                                  rw [hch1_eq] at hj_eq
                                  rw [← hj_eq, List.getElem?_eq_getElem hc2_ws]
                                refine wp_join0 (fun m2 => m2 = m1) ?_ ?_
                                · rintro _ m2 rfl
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact hJ1 ⟨ch2, sv, ss, hc2_gt, hc2_lt, hsv_in⟩ m2 rfl
                                · intro _ _
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => rfl
                                    · ftactic => rfl
                                    · ftactic =>
                                        exact hJ1 ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
                                    · ftactic =>
                                        exact hJ1 ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
                      · ftactic =>
                          exact hJ ⟨ch, cv, cs, hch_gt, hch_lt, hcv_in⟩ m1 rfl
      · intro _ L _ hL
        exact hL ⟨start, ws, hst_lt, rfl, fun _ _ => rfl, fun k hk => ⟨k, hk, rfl⟩⟩ m hm

end LeanQbe.T.Examples.Kissat.Proofs.Compact
