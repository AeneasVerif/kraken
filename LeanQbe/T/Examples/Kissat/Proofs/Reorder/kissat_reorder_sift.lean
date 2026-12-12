/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reorder.kissat_reorder_sift
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_reorder_sift` (`Proofs.Reorder.kissat_reorder_sift`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reorder
open LeanQbe.T.Examples.Kissat.Src.Reorder
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex hiding
  bv64_add_toNat bv64_add1_toNat bv64_mul4_div4 bv64_sub1_toNat bv64_lshr1_toNat
  bv32_lshr1_toNat bv32_zext64_toNat bv64_shl1_toNat bv64_shl1_add1_toNat
  bv32_add1_toNat bv32_sub1_toNat bv32_shl1_toNat

/-- Soundness proof for `kissat_reorder_sift` against `reorderSiftSpec`. -/
public theorem kissat_reorder_sift_wp (Γ : Env) :
    ∀ a m Q X, reorderSiftSpec a m Q X → Func.wp Γ kissat_reorder_sift_body a m Q X := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X ⟨h, ws, wl, qs, R, hok, hwb, hm, hQ⟩
  obtain ⟨hcv_lt, hws_len, hwl_len, hqs_len⟩ := hok
  dsimp only [SiftMem] at hm
  unfold Func.wp kissat_reorder_sift_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws m rfl hwb (fun _ _ => rfl) hm
    · ftactic => exact hQ ws m rfl hwb (fun _ _ => rfl) hm
    · ftactic => exact hQ ws m rfl hwb (fun _ _ => rfl) hm
    · ftactic =>
        have hn_le_cv : n.toNat ≤ h.cur_vars.toNat := by pruned_omega
        have hst_lt : start.toNat < n.toNat := by pruned_omega
        let InvB : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
          fun (_, ws1) m1 =>
            ws1.length = ws.length ∧ WsortBounded ws1 n.toNat h.cur_vars.toNat ∧
            (∀ j, n.toNat ≤ j → ws1[j]? = ws[j]?) ∧ (SiftMem hp h ws1 wl qs ⋆ R) m1
        let InvL : (BitVec 64 × List (BitVec 32)) → Mem 64 → Prop :=
          fun (root, ws1) m1 => root.toNat < n.toNat ∧ InvB (root, ws1) m1
        refine wp_while_break_state
          (fun st => (st.1, ())) InvB
          (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat) InvL
          ?_ ?_ ?_
        · rintro B ⟨_, ws1⟩ m1 ⟨hlen1, hwb1, hpres1, hm1⟩
          rw [Blocks.get_here]
          sym =>
            fsteps
            ftactic => exact hQ ws1 m1 hlen1 hwb1 hpres1 hm1
        · rintro B L ⟨root, ws1⟩ m1 hB hL ⟨hroot, hlen1, hwb1, hpres1, hm1⟩
          rw [Blocks.get_here]
          dsimp only [SiftMem] at hm1
          have hch_eq : ((root <<< (1 : Nat)) + 1#64).toNat = 2 * root.toNat + 1 :=
            Lib.BvIndex.bv64_shl1_nat_add1_toNat (by pruned_omega)
          have hrch_eq : ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat = 2 * root.toNat + 2 := by
            rw [Lib.BvIndex.bv64_add1_toNat (by rw [hch_eq]; pruned_omega), hch_eq]
          have hroot_ws : root.toNat < ws1.length := by pruned_omega
          have hroot_idx : (root * 4#64).toNat / 4 = root.toNat :=
            Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
          have hbv_lt : (ws1[(root * 4#64).toNat / 4]'(by rw [hroot_idx]; exact hroot_ws)).toNat <
              h.cur_vars.toNat := by
            simp only [hroot_idx]; exact wb_get hwb1 hroot hroot_ws
          sym =>
            fsteps_nogrp
            · ftactic => exact hB ⟨root, ws1⟩ m1 ⟨hlen1, hwb1, hpres1, hm1⟩
            · ftactic =>
                have hch_lt : ((root <<< (1 : Nat)) + 1#64).toNat < n.toNat :=
                  Nat.lt_of_not_le (by assumption : ¬ n.toNat ≤ ((root <<< (1 : Nat)) + 1#64).toNat)
                have hch_ws : ((root <<< (1 : Nat)) + 1#64).toNat < ws1.length := by
                  rw [hch_eq] at hch_lt ⊢; pruned_omega
                have hch_idx : (((root <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4 =
                    ((root <<< (1 : Nat)) + 1#64).toNat :=
                  Lib.BvIndex.bv64_mul4_div4 (by rw [hch_eq]; pruned_omega)
                have hcv_lt1 :
                    (ws1[(((root <<< (1 : Nat)) + 1#64) * 4#64).toNat / 4]'(
                      by rw [hch_idx]; exact hch_ws)).toNat <
                      h.cur_vars.toNat := by
                  simp only [hch_idx]; exact wb_get hwb1 hch_lt hch_ws
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i64, i32, i64, i32])
                      (fun xs m' => m1 = m' ∧
                        (xs.1 = root ∨ xs.1 = (root <<< (1 : Nat)) + 1#64) ∧
                        xs.1.toNat < n.toNat ∧ xs.2.1.toNat < h.cur_vars.toNat) ?_ ?_
                    · rintro J1 ⟨best1, bv1, bw1, bs1, ⟨⟩⟩ m' ⟨rfl, hx_eq, hx_lt, hxv_lt⟩
                      rw [Blocks.get_here]
                      dsimp only at hx_eq hx_lt hxv_lt
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i64, i32])
                            (fun ys m'' => m1 = m'' ∧
                              (ys.1 = root ∨ ys.1 = (root <<< (1 : Nat)) + 1#64 ∨
                                ys.1 = (root <<< (1 : Nat)) + 1#64 + 1#64) ∧
                              ys.1.toNat < n.toNat ∧ ys.2.1.toNat < h.cur_vars.toNat) ?_ ?_
                          · rintro J2 ⟨best2, bv2, ⟨⟩⟩ m'' ⟨rfl, hy_eq, hy_lt, hyv_lt⟩
                            rw [Blocks.get_here]
                            dsimp only at hy_eq hy_lt hyv_lt
                            have hbest2_ws : best2.toNat < ws1.length := by omega
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hB ⟨root, ws1⟩ m1 ⟨hlen1, hwb1, hpres1, hm1⟩
                              · ftactic =>
                                  have hne : best2 ≠ root := by assumption
                                  have hgt : root.toNat < best2.toNat := by
                                    rcases hy_eq with h0 | h1 | h2
                                    · exact absurd h0 hne
                                    · rw [h1, hch_eq]; pruned_omega
                                    · rw [h2, hrch_eq]; pruned_omega
                                  have hbest2_idx : (best2 * 4#64).toNat / 4 = best2.toNat :=
                                    Lib.BvIndex.bv64_mul4_div4 (by pruned_omega)
                                  have hws2_len :
                                      ((ws1.set root.toNat bv2).set best2.toNat
                                        (ws1[root.toNat]'hroot_ws)).length = ws.length := by
                                    simp [hlen1]
                                  refine hL ⟨best2, (ws1.set root.toNat bv2).set best2.toNat
                                    (ws1[root.toNat]'hroot_ws)⟩ _ (by dsimp only; omega)
                                    ⟨hy_lt, hws2_len, wb_swap hwb1 hyv_lt
                                      (wb_get hwb1 hroot hroot_ws),
                                     fun j hj => by
                                       rw [List.getElem?_set_ne (by omega),
                                         List.getElem?_set_ne (by omega)]
                                       exact hpres1 j hj, ?_⟩
                                  simp only [hroot_idx, hbest2_idx] at *
                                  framecalc
                          · intro J2 hJ2
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hrch_lt :
                                      ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat < n.toNat := by
                                    have hsh : (root <<< (1 : Nat)).toNat = 2 * root.toNat :=
                                      Lib.BvIndex.bv64_shl1_nat_toNat (by pruned_omega)
                                    have hc : ((root <<< (1 : Nat)).toNat + 1 + 1) % 2 ^ 64 <
                                        n.toNat := by
                                      assumption
                                    rw [hsh, Nat.mod_eq_of_lt (by pruned_omega)] at hc
                                    rw [hrch_eq]; exact hc
                                  have hrch_ws :
                                      ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat < ws1.length := by
                                    rw [hrch_eq] at hrch_lt ⊢; pruned_omega
                                  have hrch_idx :
                                      (((root <<< (1 : Nat)) + 1#64 + 1#64) * 4#64).toNat / 4 =
                                        ((root <<< (1 : Nat)) + 1#64 + 1#64).toNat :=
                                    Lib.BvIndex.bv64_mul4_div4 (by rw [hrch_eq]; pruned_omega)
                                  have hrv_lt :
                                      (ws1[(((root <<< (1 : Nat)) + 1#64 + 1#64) *
                                        4#64).toNat / 4]'(by rw [hrch_idx]; exact hrch_ws)).toNat <
                                        h.cur_vars.toNat := by
                                    simp only [hrch_idx]; exact wb_get hwb1 hrch_lt hrch_ws
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group (ts := [i64, i32])
                                        (fun zs m'' => m1 = m'' ∧
                                          (zs.1 = root ∨ zs.1 = (root <<< (1 : Nat)) + 1#64 ∨
                                            zs.1 = (root <<< (1 : Nat)) + 1#64 + 1#64) ∧
                                          zs.1.toNat < n.toNat ∧
                                          zs.2.1.toNat < h.cur_vars.toNat)
                                        (fun _ zs m'' ⟨rfl, hz⟩ => by
                                          rw [Blocks.get_here]
                                          exact hJ2 zs m1 ⟨rfl, hz⟩)
                                        (fun J3 hJ3 => by
                                          sym =>
                                            fsteps_nogrp
                                            all_goals ftactic =>
                                              refine ⟨rfl, ?_, ?_, ?_⟩
                                              · first
                                                | exact Or.inr (Or.inr rfl)
                                                | exact hx_eq.imp_right Or.inl
                                              · first | exact hrch_lt | exact hx_lt
                                              · first | exact hrv_lt | exact hxv_lt)
                              · ftactic =>
                                  exact ⟨rfl, hx_eq.imp_right Or.inl, hx_lt, hxv_lt⟩
                    · intro J1 hJ1
                      sym =>
                        fsteps_nogrp
                        all_goals ftactic =>
                          refine ⟨rfl, ?_, ?_, ?_⟩
                          · first | exact Or.inl rfl | exact Or.inr rfl
                          · first | exact hroot | exact hch_lt
                          · first | exact hbv_lt | exact hcv_lt1
        · intro B L _ hL
          exact hL ⟨start, ws⟩ m ⟨hst_lt, rfl, hwb, fun _ _ => rfl, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder
