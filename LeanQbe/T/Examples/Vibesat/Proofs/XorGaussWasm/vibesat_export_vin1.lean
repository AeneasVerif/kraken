/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_export_vin1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.ExportVin1Loops
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `vibesat_export_vin1`
(`Vibesat.Proofs.XorGaussWasm.vibesat_export_vin1`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

c0_subexpr! exportLoop2Sub from Part1.vibesat_export_vin1_body at
  [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 8, jnzF,
   letSkip 6, loadSkip 1, letSkip 1, body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, entry]

c0_subexpr! exportLoop3Sub from Part1.vibesat_export_vin1_body at
  [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 8, jnzF,
   letSkip 6, loadSkip 1, letSkip 1, body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0]

private theorem bv64_add_nat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by wnf_omega

private theorem bv64_add_c (a b : BitVec 64) (n : Nat)
    (hbn : b.toNat = n := by decide) (h : a.toNat + n < 2 ^ 64 := by omega) :
    (a + b).toNat = a.toNat + n := by subst hbn; wnf_omega

private theorem bv64_mul2_nat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a * 2).toNat = 2 * a.toNat := by wnf_omega

private theorem bv64_mul4_nat (a : BitVec 64) (h : a.toNat < 2 ^ 61) :
    (a * 4).toNat = a.toNat * 4 := by wnf_omega

private theorem bv64_mul4_div4 (a : BitVec 64) (h : a.toNat < 2 ^ 61) :
    (a * 4).toNat / 4 = a.toNat := by wnf_omega

private theorem bv_sw32_nat (a : BitVec 64) (h : a.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 a).toNat = a.toNat := by wnf_omega

private theorem bv_sw64_nat (a : BitVec 32) :
    (BitVec.setWidth 64 a).toNat = a.toNat := by wnf_omega

private theorem export_loop3_epilogue_wp (Γ : Env)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {F0 : CNF Nat} {hp memBase memBytes : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memCap : BitVec 64} {R : Mem 64 → Prop}
    {pos n_cls unused : BitVec 64} {w2 : List UInt8} {ml2 : Mem 64}
    {Q : Post [.bool, i32, i32]} {X : XPost}
    (_hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hsp : SearchSparseInv F0 h vs)
    (hMin : 524288 ≤ memBytes.toNat) (hLe : memBytes.toNat ≤ memCap.toNat)
    (hLt32 : memBytes.toNat < 2 ^ 32)
    (hcv_pos : 0 < h.cur_vars.toNat) (hcv_le2m : h.cur_vars.toNat ≤ 2000000)
    (hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hws_len : vs.watch_stk.length = h.wcap.toNat)
    (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hwstk_lt : h.wcap.toNat < 2 ^ 30)
    (_hv12_lt :
      (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3)).toNat + 8192 < memBytes.toNat)
    (hv19_lo : (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3)).toNat ≤
      (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
        (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64).toNat)
    (hv19_hi : (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
        (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64).toNat ≤
      memBytes.toNat)
    (hp_lo : (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3)).toNat ≤ pos.toNat)
    (hp_hi : pos.toNat ≤
      (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
        (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64).toNat)
    (_hn_le : n_cls.toNat ≤ pos.toNat)
    (hw2 : ExportMemInv hp h ext vs memBase memCap R w2 ml2)
    (hQ : ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
      (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
        outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m' →
      Q (ok, outOff, outMax, ()) m') :
    wp Γ Q X
      (exportLoop3Sub hp memBase memBytes h.cur_vars (h.cur_vars * 2) (16384 + 32)
        (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))
        (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
          (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64)
        h.values pos n_cls unused)
      ml2 := by
  let v11 : BitVec 64 := h.cur_vars * 2 + 3 &&& ~~~3
  let v12 : BitVec 64 := 16384#64 + 32#64 + v11
  let v19 : BitVec 64 := v12 + (memBytes - v12) / 3#64 &&& ~~~7#64
  have hv19_lo' : v12.toNat ≤ v19.toNat := hv19_lo
  have hv19_hi' : v19.toNat ≤ memBytes.toNat := hv19_hi
  have hv11_b := vin1_align4_bounds h.cur_vars.toNat (by omega)
  rw [BitVec.ofNat_toNat] at hv11_b
  have hv11_lo : 2 * h.cur_vars.toNat ≤ v11.toNat := hv11_b.1
  have hv11_hi : v11.toNat ≤ 2 * h.cur_vars.toNat + 3 := hv11_b.2
  have hv12_eq : v12.toNat = 16416 + v11.toNat := by dsimp only [v12]; wnf_omega
  unfold exportLoop3Sub
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  let pos3 := pos
  have hp3_lo : v12.toNat ≤ pos3.toNat := hp_lo
  have hp3_hi : pos3.toNat ≤ v19.toNat := hp_hi
  have hm2_c := hw2.2; dsimp only [ExportCarvedMem] at hm2_c
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (pos3, n_bins, l0, ()) ml3 =>
          ∃ w3, v12.toNat ≤ pos3.toNat ∧ pos3.toNat ≤ v19.toNat ∧
            n_bins.toNat ≤ pos3.toNat ∧ l0.toNat ≤ 2 * h.cur_vars.toNat ∧
            MemInv w3 ml3)
        (fun (_, _, l0, ()) _ => 2 * h.cur_vars.toNat - l0.toNat) ?_ ?_
      · intro _ hLoop3
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨w2, hp_lo, hp_hi, Nat.zero_le _, Nat.zero_le _, hw2⟩
      · rintro _ ⟨pos3, n_bins, l0, ⟨⟩⟩ ml3
          ⟨w3, hp3_lo, hp3_hi, hnb_le, hl0_le, hw3⟩ hLoop3
        peel_blocks
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := by
                have hlt := BitVec.lt_def.mp (by assumption : l0 < h.cur_vars * 2)
                rw [bv64_mul2_nat h.cur_vars (by omega)] at hlt; exact hlt
              have hl0_vals : l0.toNat < vs.values.length := by omega
              refine wp_join_group (ts := [i64, i64])
                (fun (pos', n_bins', ()) ml4 =>
                  ∃ w4, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                    n_bins'.toNat ≤ pos'.toNat ∧ MemInv w4 ml4) ?_ ?_
              · rintro _ ⟨pos', n_bins', ⟨⟩⟩ ml4
                  ⟨w4, hp4_lo, hp4_hi, hnb4_le, hw4⟩
                peel_blocks
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [bv64_add_c l0 1 1]; omega
                  · ftactic =>
                      exact ⟨w4, hp4_lo, hp4_hi, hnb4_le,
                        by rw [bv64_add_c l0 1 1]; omega, hw4⟩
              · intro _ hJoinL0
                have hm3_c := hw3.2
                dsimp only [ExportCarvedMem] at hm3_c
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h2l_lt : 2 * l0.toNat < vs.watch_vec.length := by
                        omega
                      have h2l1_lt : 2 * l0.toNat + 1 < vs.watch_vec.length := by
                        omega
                      have hl2_0 : (l0 * 2 * 4).toNat / 4 = 2 * l0.toNat := by
                        rw [bv64_mul4_div4 (l0 * 2) (by
                          rw [bv64_mul2_nat l0 (by omega)]; omega), bv64_mul2_nat l0 (by omega)]
                      have hwb := vin1_watch_bounds hl hsp
                        hl0_lt h2l_lt h2l1_lt
                      let woff := (vs.watch_vec[2 * l0.toNat]'h2l_lt).toNat
                      let wsz := (vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt).toNat
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_loop_inv (ts := [i64, i64, i64])
                            (fun (pos_p, nb_p, p, ()) ml_p =>
                              ∃ wp', v12.toNat ≤ pos_p.toNat ∧
                                pos_p.toNat ≤ v19.toNat ∧
                                nb_p.toNat ≤ pos_p.toNat ∧
                                p.toNat ≤ woff + wsz + 1 ∧ MemInv wp' ml_p)
                            (fun (_, _, p, ()) _ => woff + wsz + 1 - p.toNat)
                            ?_ ?_
                          · intro _ hLoopP
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hw0_64 :
                                    (BitVec.setWidth 64
                                      (vs.watch_vec[(l0 * 2 * 4).toNat / 4]'(by
                                        rw [hl2_0]; exact h2l_lt))).toNat = woff := by
                                  simp only [hl2_0, bv_sw64_nat]; rfl
                                have hw0_64' :
                                    (BitVec.setWidth 64
                                      (vs.watch_vec[(l0 * 2#64 * 4#64).toNat / 4]'(by
                                        have : (l0 * 2#64 * 4#64).toNat / 4 = 2 * l0.toNat := hl2_0
                                        rw [this]; exact h2l_lt))).toNat = woff := hw0_64
                                refine ⟨w3, hp3_lo, hp3_hi, hnb_le, ?_, hw3⟩
                                first | (rw [hw0_64]; omega) | (rw [hw0_64']; omega)
                          · rintro _ ⟨pos_p, nb_p, p, ⟨⟩⟩ ml_p
                              ⟨wp', hpp_lo, hpp_hi, hnbp_le, hp_le, hwp'⟩
                              hLoopP
                            peel_blocks
                            have hmp' := hwp'.2
                            dsimp only [ExportCarvedMem] at hmp'
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hidx0 :
                                      l0.toNat * (2 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) %
                                          2 ^ 64 / 4 = 2 * l0.toNat := by omega
                                  have hidx1 :
                                      (l0.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 * (4 % 2 ^ 64) %
                                          2 ^ 64 / 4 = 2 * l0.toNat + 1 := by omega
                                  have hlt_raw : p.toNat <
                                      (vs.watch_vec[l0.toNat * (2 % 2 ^ 64) % 2 ^ 64 *
                                          (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat +
                                        vs.watch_vec[(l0.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                                          (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) % 2 ^ 64 := by
                                    assumption
                                  simp only [hidx0, hidx1] at hlt_raw
                                  rw [Nat.mod_eq_of_lt (by omega)] at hlt_raw
                                  have hp_lt : p.toNat < woff + wsz := hlt_raw
                                  have hp_ws : p.toNat < vs.watch_stk.length := by
                                    omega
                                  refine wp_join_group (ts := [i64, i64, i64])
                                    (fun (pos_j, nb_j, p_j, ()) ml_j =>
                                      ∃ wj, v12.toNat ≤ pos_j.toNat ∧
                                        pos_j.toNat ≤ v19.toNat ∧
                                        nb_j.toNat ≤ pos_j.toNat ∧
                                        p.toNat < p_j.toNat ∧
                                        p_j.toNat ≤ woff + wsz + 1 ∧
                                        MemInv wj ml_j) ?_ ?_
                                  · rintro _ ⟨pos_j, nb_j, p_j, ⟨⟩⟩ ml_j
                                      ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_gt,
                                        hpj_le, hwj⟩
                                    peel_blocks
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => omega
                                      · ftactic =>
                                          exact ⟨wj, hpj_lo, hpj_hi,
                                            hnbj_le, hpj_le, hwj⟩
                                  · intro _ hJoinP
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          refine wp_join_group (ts := [i64, i64])
                                            (fun (pos_b, nb_b, ()) ml_b =>
                                              ∃ wb, v12.toNat ≤ pos_b.toNat ∧
                                                pos_b.toNat ≤ v19.toNat ∧
                                                nb_b.toNat ≤ pos_b.toNat ∧
                                                MemInv wb ml_b) ?_ ?_
                                          · rintro _ ⟨pos_b, nb_b, ⟨⟩⟩ ml_b
                                              ⟨wb, hpb_lo, hpb_hi, hnbb_le, hwb⟩
                                            peel_blocks
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                have hp1 := bv64_add_c p 1 1
                                                exact ⟨wb, hpb_lo, hpb_hi, hnbb_le,
                                                  by omega, by omega, hwb⟩
                                          · intro _ hJoinB
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => intro h; cases h
                                              · ftactic =>
                                                  exact exportMemInv_to_region hwp'
                                              · ftactic =>
                                                  have hnlt : ¬ v19.toNat < (pos_p + 8).toNat := by
                                                    have hb_nlt : ¬ (16384 + 32 +
                                                        (h.cur_vars * 2 + 3 &&& ~~~3) +
                                                        (memBytes - (16384 + 32 +
                                                          (h.cur_vars * 2 + 3 &&& ~~~3))) / 3 &&&
                                                        ~~~7 : BitVec 64) < pos_p + 8 := by
                                                      assumption
                                                    intro hlt
                                                    exact hb_nlt (BitVec.lt_def.mpr hlt)
                                                  have hpp8 : (pos_p + 8).toNat =
                                                      pos_p.toNat + 8 :=
                                                    bv64_add_c pos_p 8 8
                                                  rw [hpp8] at hnlt
                                                  have hpp4 : (pos_p + 4).toNat + 4 ≤
                                                      memCap.toNat := by
                                                    rw [bv64_add_c pos_p 4 4]; omega
                                                  refine export_vg_wr32 hWr32 (by omega) hwp' ?_
                                                  intro wb1 mb1 hwb1
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine export_vg_wr32 hWr32 hpp4 hwb1 ?_
                                                      intro wb2 mb2 hwb2
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          have hnb1 := bv64_add_c nb_p 1 1
                                                          exact ⟨wb2, by omega, by omega,
                                                            by omega, hwb2⟩
                                              · ftactic =>
                                                  exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                              · ftactic =>
                                                  exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                              · ftactic =>
                                                  exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                      · ftactic =>
                                          have hp2 := bv64_add_c p 2 2
                                          exact ⟨wp', hpp_lo, hpp_hi, hnbp_le,
                                            by omega, by omega, hwp'⟩
                              · ftactic =>
                                  exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                  · ftactic =>
                      exact ⟨w3, hp3_lo, hp3_hi, hnb_le, hw3⟩
          · ftactic =>
              refine wp_join0
                (fun ml_e => ∃ we, v12.toNat ≤ pos3.toNat ∧
                  pos3.toNat ≤ v19.toNat ∧ MemInv we ml_e) ?_ ?_
              · intro _ ml_e ⟨we, he_lo, he_hi, hwe⟩
                peel_blocks
                have h16_cap : 16384 + 32 ≤ memCap.toNat := by omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hwe ?_
                    intro w_0 m_0 hw_0; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr16 hWr16
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_0 ?_
                    intro w_1 m_1 hw_1; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr16 hWr16
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_1 ?_
                    intro w_2 m_2 hw_2; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_2 ?_
                    intro w_3 m_3 hw_3; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_3 ?_
                    intro w_4 m_4 hw_4; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_4 ?_
                    intro w_5 m_5 hw_5; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_5 ?_
                    intro w_6 m_6 hw_6; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_6 ?_
                    intro w_7 m_7 hw_7; sym => fsteps_nogrp; ftactic =>
                    refine export_vg_wr32 hWr32
                      (by dsimp only; exact Nat.le_trans (by decide) h16_cap) hw_7 ?_
                    intro w_8 m_8 hw_8
                    have ho_b := vin1_v559_bounds pos3.toNat (by omega) (by omega)
                    rw [BitVec.ofNat_toNat] at ho_b
                    let ooff : BitVec 64 := pos3 + 15 &&& ~~~15
                    have ho_lo : 16384 ≤ ooff.toNat := ho_b.1
                    have ho_hi : ooff.toNat ≤ pos3.toNat + 15 := ho_b.2
                    sym =>
                      fsteps_nogrp
                      · ftactic => intro h; cases h
                      · ftactic => exact exportMemInv_to_region hw_8
                      · ftactic =>
                          have ho4k : ooff.toNat + 4096 < memBytes.toNat := by
                            have hn := Nat.not_le.mp (fun hle =>
                              (by assumption : ¬ memBytes ≤ ooff + 4096)
                                (BitVec.le_def.mpr hle))
                            rw [bv64_add_c ooff 4096 4096] at hn
                            exact hn
                          refine wp_join_group (ts := [i64])
                            (fun (omax0, ()) ml_o => ml_o = m_8 ∧
                              omax0.toNat ≤ 4194304) ?_ ?_
                          · rintro _ ⟨omax0, ⟨⟩⟩ ml_o ⟨rfl, hom_le⟩
                            peel_blocks
                            have hom_b := bv64_mask_bounds omax0 15#64 (by
                              rw [show (15#64 : BitVec 64).toNat = 15 from rfl]; omega)
                            sym =>
                              fsteps_nogrp
                              · ftactic => intro h; cases h
                              · ftactic => exact exportMemInv_to_region hw_8
                              · ftactic => intro h; cases h
                              · ftactic => exact exportMemInv_to_region hw_8
                              · ftactic =>
                                  intro _
                                  have h64 : 64 ≤ (omax0 &&& ~~~15).toNat :=
                                    Nat.not_lt.mp (fun hlt =>
                                      (by assumption : ¬ (omax0 &&& ~~~15) < 64)
                                        (BitVec.lt_def.mpr hlt))
                                  have hle_mb : ooff.toNat + (omax0 &&& ~~~15).toNat ≤
                                      memBytes.toNat := by
                                    have hn := Nat.not_lt.mp (fun hlt =>
                                      (by assumption : ¬ memBytes < ooff + (omax0 &&& ~~~15))
                                        (BitVec.lt_def.mpr hlt))
                                    have hm_le4m : (omax0 &&& ~~~15).toNat ≤ 4194304 :=
                                      Nat.le_trans hom_b.1 hom_le
                                    rw [bv64_add_nat ooff (omax0 &&& ~~~15) (by omega)] at hn
                                    exact hn
                                  rw [bv_sw32_nat ooff (by omega),
                                    bv_sw32_nat (omax0 &&& ~~~15)
                                      (by have := hom_b.1; omega)]
                                  exact ⟨ho_lo, h64, hle_mb⟩
                              · ftactic => exact exportMemInv_to_region hw_8
                          · intro _ hJoinOmax
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine ⟨rfl, ?_⟩
                                  rw [show (4194304 : BitVec 64).toNat = 4194304 from rfl]
                                  omega
                              · ftactic =>
                                  refine ⟨rfl, ?_⟩
                                  have hnl := Nat.not_lt.mp (fun hlt =>
                                    (by assumption : ¬ 4194304 < (memBytes - ooff) >>> 2)
                                      (BitVec.lt_def.mpr hlt))
                                  exact Nat.le_trans hnl (by decide)
              · intro _ hJoinEpi
                sym =>
                  fsteps_nogrp
                  · ftactic => intro h; cases h
                  · ftactic => exact exportMemInv_to_region hw3
                  · ftactic => exact ⟨w3, hp3_lo, hp3_hi, hw3⟩
                  · ftactic => exact ⟨w3, hp3_lo, hp3_hi, hw3⟩
private theorem export_loop2_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    {hp memBase memBytes : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memCap : BitVec 64} {R : Mem 64 → Prop}
    {w1 : List UInt8} {ml1 : Mem 64}
    {outJ : Cont [i64, i64, i64]} {Q : Post [.bool, i32, i32]} {X : XPost}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hLe : memBytes.toNat ≤ memCap.toNat) (hLt32 : memBytes.toNat < 2 ^ 32)
    (_hcv_pos : 0 < h.cur_vars.toNat) (hcv_le2m : h.cur_vars.toNat ≤ 2000000)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (_hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (haren_cap : vs.arena.length = h.arena_cap.toNat)
    (haren_len : h.arena_len.toNat ≤ vs.arena.length)
    (haren_lt : vs.arena.length < 2 ^ 30)
    (_hv12_lt :
      (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3)).toNat + 8192 < memBytes.toNat)
    (hv19_lo : (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3)).toNat ≤
      (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
        (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64).toNat)
    (hv19_hi : (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
        (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64).toNat ≤
      memBytes.toNat)
    (hw1_m : ExportMemInv hp h ext vs memBase memCap R w1 ml1)
    (hQ : ∀ (ok : Bool) (outOff outMax : BitVec 32) m',
      (ok = true → 16384 ≤ outOff.toNat ∧ 64 ≤ outMax.toNat ∧
        outOff.toNat + outMax.toNat ≤ memBytes.toNat) →
      (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m' →
      Q (ok, outOff, outMax, ()) m')
    (hJoinLoop2 : ∀ (xs : Tup Val [i64, i64, i64]) ml2,
      (match xs with
      | (pos, n_cls, _, ()) =>
        ∃ w2, (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3)).toNat ≤ pos.toNat ∧
          pos.toNat ≤ (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
            (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&&
            ~~~7#64).toNat ∧
          n_cls.toNat ≤ pos.toNat ∧ ExportMemInv hp h ext vs memBase memCap R w2 ml2) →
      outJ xs ml2) :
    wp Γ Q X
      (exportLoop2Sub hp memBase memBytes (h.cur_vars * 2)
        (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))
        (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
          (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64)
        h.values h.arena h.arena_len (outJ, ()))
      ml1 := by
  let v11 : BitVec 64 := h.cur_vars * 2 + 3 &&& ~~~3
  let v12 : BitVec 64 := 16384#64 + 32#64 + v11
  let v19 : BitVec 64 := v12 + (memBytes - v12) / 3#64 &&& ~~~7#64
  have hv11_b := vin1_align4_bounds h.cur_vars.toNat (by omega)
  rw [BitVec.ofNat_toNat] at hv11_b
  have hv11_lo : 2 * h.cur_vars.toNat ≤ v11.toNat := hv11_b.1
  have hv11_hi : v11.toNat ≤ 2 * h.cur_vars.toNat + 3 := hv11_b.2
  have hv12_eq : v12.toNat = 16416 + v11.toNat := by dsimp only [v12]; wnf_omega
  have hv19_lo' : v12.toNat ≤ v19.toNat := hv19_lo
  have hv19_hi' : v19.toNat ≤ memBytes.toNat := hv19_hi
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  have hm1_carved := hw1_m.2
  dsimp only [ExportCarvedMem] at hm1_carved
  unfold exportLoop2Sub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (pos, n_cls, cref, ()) ml2 =>
          ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
            n_cls.toNat ≤ pos.toNat ∧ cref.toNat ≤ h.arena_len.toNat ∧
            MemInv w2 ml2)
        (fun (_, _, cref, ()) _ => h.arena_len.toNat - cref.toNat) ?_ ?_
      · intro _ hLoop2
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨w1, Nat.le_refl _, hv19_lo, Nat.zero_le _,
              Nat.zero_le _, hw1_m⟩
      · rintro _ ⟨pos, n_cls, cref, ⟨⟩⟩ ml2
          ⟨w2, hpos_lo, hpos_hi, hn_le, hcref_le, hw2⟩ hLoop2
        peel_blocks
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcref3 : cref.toNat + 3 ≤ h.arena_len.toNat := by
                have hle := BitVec.le_def.mp (by assumption : cref + 3 ≤ h.arena_len)
                rw [bv64_add_c cref 3 3] at hle; exact hle
              have hidx0 := bv64_mul4_div4 cref (by omega)
              have hidx2 : ((cref + 2) * 4).toNat / 4 = cref.toNat + 2 := by
                rw [bv64_mul4_div4 (cref + 2) (by rw [bv64_add_c cref 2 2]; omega),
                  bv64_add_c cref 2 2]
              have hm2_carved := hw2.2
              dsimp only [ExportCarvedMem] at hm2_carved
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine export_arena_next hNext hb hl hw2 ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i64, i64])
                        (fun (pos', n_cls', ()) ml3 =>
                          ∃ w3, v12.toNat ≤ pos'.toNat ∧
                            pos'.toNat ≤ v19.toNat ∧
                            n_cls'.toNat ≤ pos'.toNat ∧
                            MemInv w3 ml3) ?_ ?_
                      · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml3
                          ⟨w3, hp_lo, hp_hi, hn'_le, hw3⟩
                        peel_blocks
                        have hcr32 := bv_sw32_nat cref (by omega)
                        have hnxt := vin1_next_off_cast vs.arena
                          h.arena_len.toNat
                          (BitVec.setWidth 32 cref).toNat
                          (by omega) (by omega)
                        have hnxt64 :
                            (BitVec.setWidth 64 (BitVec.ofNat 32
                              (arenaNextOff vs.arena h.arena_len.toNat
                                (BitVec.setWidth 32 cref).toNat))).toNat
                              = arenaNextOff vs.arena h.arena_len.toNat
                                  (BitVec.setWidth 32 cref).toNat := by
                          rw [hnxt.2.2.2, BitVec.toNat_ofNat]
                          exact Nat.mod_eq_of_lt (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic => rw [hnxt64]; omega
                          · ftactic =>
                              exact ⟨w3, hp_lo, hp_hi, hn'_le,
                                by omega, hw3⟩
                      · intro _ hAfterClause
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hidx2' :
                                  (cref.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                    cref.toNat + 2 := by
                                rw [show (4 % 2 ^ 64 : Nat) = 4 from rfl,
                                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                omega
                              let szv := vs.arena[cref.toNat + 2]
                              have hsz3 : 3 ≤ szv.toNat := by
                                have h3 : (3 : BitVec 32).toNat ≤
                                    vs.arena[(cref.toNat + 2) % 2 ^ 64 *
                                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat := by
                                  assumption
                                simp only [hidx2'] at h3; exact h3
                              have hsz16 : szv.toNat ≤ 16 := by
                                have h16 : vs.arena[(cref.toNat + 2) %
                                      2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                      4].toNat ≤ (16 : BitVec 32).toNat := by
                                  assumption
                                simp only [hidx2'] at h16; exact h16
                              have hsz64 := bv_sw64_nat szv
                              have hcr_sz : cref.toNat + 3 + szv.toNat ≤
                                  h.arena_len.toNat := by
                                have hle : (cref.toNat +
                                    (3 : BitVec 64).toNat +
                                    vs.arena[(cref.toNat + 2) % 2 ^ 64 *
                                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) %
                                    2 ^ 64 ≤ h.arena_len.toNat := by
                                  assumption
                                simp only [hidx2'] at hle
                                rw [show (3 : BitVec 64).toNat = 3
                                  from rfl, Nat.mod_eq_of_lt (by omega)]
                                  at hle
                                exact hle
                              refine wp_join_group
                                (ts := [.bool, i64, i64])
                                (fun _ ml_j => ml_j = ml2) ?_ ?_
                              · rintro _ ⟨sat, ucnt, _, ⟨⟩⟩ ml_j rfl
                                peel_blocks
                                refine wp_join_group (ts := [i64, i64])
                                  (fun (pos', n_cls', ()) ml_a =>
                                    ∃ w3, v12.toNat ≤ pos'.toNat ∧
                                      pos'.toNat ≤ v19.toNat ∧
                                      n_cls'.toNat ≤ pos'.toNat ∧
                                      MemInv w3 ml_a) ?_ ?_
                                · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml_a h_a
                                  peel_blocks
                                  sym => fsteps_nogrp; ftactic => exact h_a
                                · intro _ hJoinSat
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact ⟨w2, hpos_lo, hpos_hi,
                                          hn_le, hw2⟩
                                    · ftactic => intro h; cases h
                                    · ftactic =>
                                        exact exportMemInv_to_region hw2
                                    · ftactic =>
                                        let need : BitVec 64 :=
                                          (2 + BitVec.setWidth 64 szv) * 4
                                        have hneed_eq : need.toNat = (2 + szv.toNat) * 4 := by
                                          dsimp only [need]
                                          have ha2 : (2 + BitVec.setWidth 64 szv).toNat =
                                              szv.toNat + 2 := by
                                            rw [BitVec.add_comm 2 _, bv64_add_c _ 2 2
                                              (h := by rw [hsz64]; omega), hsz64]
                                          rw [bv64_mul4_nat _ (by rw [ha2]; omega), ha2]; omega
                                        have hvin_le :
                                            pos.toNat +
                                              (2 + szv.toNat) * 4 ≤
                                              v19.toNat := by
                                          have hnlt : ¬ v19.toNat <
                                              (pos.toNat +
                                                ((2 : BitVec 64).toNat +
                                                  vs.arena[(cref.toNat + 2) % 2 ^ 64 *
                                                        (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat) %
                                                      2 ^ 64 *
                                                  (4 : BitVec 64).toNat) % 2 ^ 64 := by
                                            assumption
                                          simp only [hidx2'] at hnlt
                                          rw [show (2 : BitVec 64).toNat = 2 from rfl,
                                            show (4 : BitVec 64).toNat = 4 from rfl,
                                            Nat.mod_eq_of_lt (by omega),
                                            Nat.mod_eq_of_lt (by omega)] at hnlt
                                          change ¬ v19.toNat <
                                            pos.toNat + (2 + szv.toNat) * 4
                                            at hnlt
                                          omega
                                        refine export_vg_wr32 hWr32
                                          (by omega) hw2 ?_
                                        intro w2a m2a hw2a
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hpos4 :
                                                (pos + 4).toNat + 4 ≤
                                                  memCap.toNat := by
                                              rw [bv64_add_c pos 4 4]; omega
                                            refine export_vg_wr32 hWr32
                                              hpos4 hw2a ?_
                                            intro w2b m2b hw2b
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_loop_inv
                                                  (ts := [i64])
                                                  (fun (k, ()) ml_k =>
                                                    ∃ wk, k.toNat ≤ szv.toNat ∧
                                                      MemInv wk ml_k)
                                                  (fun (k, ()) _ => szv.toNat - k.toNat)
                                                  ?_ ?_
                                                · intro _ hLoopK
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      exact ⟨w2b, Nat.zero_le _, hw2b⟩
                                                · rintro _ ⟨k, ⟨⟩⟩ ml_k
                                                    ⟨wk, hk_le, hwk⟩ hLoopK
                                                  peel_blocks
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have hk_lt : k.toNat < szv.toNat := by
                                                          have hlt : k.toNat <
                                                              vs.arena[((cref + 2) *
                                                                4).toNat / 4].toNat % 2 ^ 64 := by
                                                            assumption
                                                          simp only [hidx2] at hlt
                                                          rw [Nat.mod_eq_of_lt (by omega)] at hlt
                                                          exact hlt
                                                        have hk_ar :
                                                            ((cref + 3 + k) * 4).toNat / 4 =
                                                              cref.toNat + 3 + k.toNat := by
                                                          have hc3 := bv64_add_c cref 3 3
                                                          have hc3k := bv64_add_nat (cref + 3) k
                                                            (by omega)
                                                          rw [bv64_mul4_div4 _ (by omega),
                                                            hc3k, hc3]
                                                        have hmk := hwk.2
                                                        dsimp only [ExportCarvedMem] at hmk
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            have hpos8 := bv64_add_c pos 8 8
                                                            have hk4 :=
                                                              bv64_mul4_nat k (by omega)
                                                            have hoff :
                                                              (pos + 8 + k * 4).toNat + 4 ≤
                                                              memCap.toNat := by
                                                              rw [bv64_add_nat (pos + 8) (k * 4)
                                                                (by omega), hpos8, hk4]
                                                              omega
                                                            refine export_vg_wr32 hWr32 hoff hwk ?_
                                                            intro wk' mk' hwk'
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  rw [bv64_add_c k 1 1]
                                                                  omega
                                                              · ftactic =>
                                                                  refine ⟨wk', ?_, hwk'⟩
                                                                  rw [bv64_add_c k 1 1]
                                                                  omega
                                                    · ftactic =>
                                                        have hk_nlt : ¬ k.toNat <
                                                            vs.arena[((cref + 2) *
                                                              4).toNat / 4].toNat % 2 ^ 64 := by
                                                          assumption
                                                        simp only [hidx2] at hk_nlt
                                                        rw [Nat.mod_eq_of_lt (by omega)] at hk_nlt
                                                        change ¬ k.toNat < szv.toNat at hk_nlt
                                                        have hk_eq : k.toNat = szv.toNat := by omega
                                                        have hpn := bv64_add_nat pos need
                                                          (by rw [hneed_eq]; omega)
                                                        rw [hneed_eq] at hpn
                                                        dsimp only [need, szv] at hpn
                                                        have hn1 := bv64_add_c n_cls 1 1
                                                        have hidx2_64 :
                                                            ((cref + 2#64) * 4#64).toNat / 4 =
                                                              cref.toNat + 2 := hidx2
                                                        simp only [hidx2_64]
                                                        exact ⟨wk, by rw [hpn]; omega,
                                                          by rw [hpn]; omega,
                                                          by rw [hpn, hn1]; omega, hwk⟩
                                    · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                                    · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                              · intro _ hJoinJ
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_loop_inv (ts := [i64, i64])
                                      (fun (_, j, ()) ml_j => ml_j = ml2 ∧ j.toNat ≤ szv.toNat)
                                      (fun (_, j, ()) _ => szv.toNat - j.toNat) ?_ ?_
                                    · intro _ hLoopJ
                                      sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _⟩
                                    · rintro _ ⟨ucnt, j, ⟨⟩⟩ ml_j ⟨rfl, hj_le⟩ hLoopJ
                                      peel_blocks
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rfl
                                        · ftactic => rfl
                                        · ftactic =>
                                            have hj_lt : j.toNat < szv.toNat := by
                                              have hlt : j.toNat <
                                                  vs.arena[(cref.toNat + 2) % 2 ^ 64 *
                                                    (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                                                    2 ^ 64 := by
                                                assumption
                                              simp only [hidx2'] at hlt
                                              rw [Nat.mod_eq_of_lt (by omega)] at hlt
                                              exact hlt
                                            refine wp_join_group (ts := [i64])
                                              (fun _ ml_u => ml_u = ml_j) ?_ ?_
                                            · rintro _ ⟨uc', ⟨⟩⟩ ml_u rfl
                                              peel_blocks
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    rw [bv64_add_c j 1 1]; omega
                                                · ftactic =>
                                                    refine ⟨rfl, ?_⟩
                                                    rw [bv64_add_c j 1 1]; omega
                                            · intro _ hJoinU
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => rfl
                                                · ftactic => rfl
                                        · ftactic => rfl
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
          · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩


/-- WP soundness proof for `vibesat_export_vin1` against `vibesatExportVin1Spec`. -/
public theorem vibesat_export_vin1_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec) :
    ∀ a m Q X, vibesatExportVin1Spec a m Q X →
      Func.wp Γ Part1.vibesat_export_vin1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, memCap, R, hm6, hb, hl, hsp, hMin, hLe, hLt32, hm, hQ⟩
  rw [exportCarvedMem_eq] at hm
  unfold Func.wp Part1.vibesat_export_vin1_body
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic =>
        change (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m
        rw [exportCarvedMem_eq]; dsimp only [ExportCarvedMem]; framecalc
    · ftactic => intro h; cases h
    · ftactic =>
        change (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m
        rw [exportCarvedMem_eq]; dsimp only [ExportCarvedMem]; framecalc
    · ftactic => intro h; cases h
    · ftactic =>
        change (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m
        rw [exportCarvedMem_eq]; dsimp only [ExportCarvedMem]; framecalc
    · ftactic =>
        have hcv_ne0 : h.cur_vars ≠ 0#64 := by assumption
        have hcv_pos : 0 < h.cur_vars.toNat := by
          by_cases h0 : h.cur_vars.toNat = 0
          · exact absurd (BitVec.eq_of_toNat_eq h0) hcv_ne0
          · omega
        have hcv_le2m : h.cur_vars.toNat ≤ 2000000 :=
          Nat.not_lt.mp (by assumption : ¬(2000000#64).toNat < h.cur_vars.toNat)
        have hv11_b := vin1_align4_bounds h.cur_vars.toNat (by omega)
        rw [BitVec.ofNat_toNat] at hv11_b
        let v11 : BitVec 64 := h.cur_vars * 2 + 3 &&& ~~~3
        have hv11_lo : 2 * h.cur_vars.toNat ≤ v11.toNat := hv11_b.1
        have hv11_hi : v11.toNat ≤ 2 * h.cur_vars.toNat + 3 := hv11_b.2
        let v12 : BitVec 64 := 16384#64 + 32#64 + v11
        let v19 : BitVec 64 := v12 + (memBytes - v12) / 3#64 &&& ~~~7#64
        have hv12_eq : v12.toNat = 16416 + v11.toNat := by
          dsimp only [v12]
          rw [BitVec.toNat_add, show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hv12_lt : v12.toNat + 8192 < memBytes.toNat := by
          have h_hc : ¬BitVec.toNat memBytes ≤
              ((16384#64).toNat + (32#64).toNat + v11.toNat + (8192#64).toNat) % 2 ^ 64 := by
            assumption
          rw [show (16384#64).toNat = 16384 from rfl, show (32#64).toNat = 32 from rfl,
            show (8192#64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)] at h_hc
          omega
        have hv19_b := vin1_v19_bounds v12 memBytes (by omega) (by omega)
        have hv19_lo : v12.toNat ≤ v19.toNat := hv19_b.1
        have hv19_hi : v19.toNat ≤ memBytes.toNat := hv19_b.2
        obtain ⟨wmem0, hw0⟩ := exportMemInv_of_region
          (by rw [exportCarvedMem_eq]; exact hm :
            (SearchPrepMem hp h ext vs ⋆ region memBase memCap.toNat ⋆ R) m)
        clear hm
        have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
        have hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
        let MemInv := ExportMemInv hp h ext vs memBase memCap R
        refine wp_loop_inv (ts := [i64])
          (fun (vi, _) ml => ∃ w, vi.toNat ≤ 2 * h.cur_vars.toNat ∧ MemInv w ml)
          (fun (vi, _) _ => 2 * h.cur_vars.toNat - vi.toNat) ?_ ?_
        · intro _ hLoop1a
          sym => fsteps_nogrp; ftactic => exact ⟨wmem0, Nat.zero_le _, hw0⟩
        · rintro _ ⟨vi, ⟨⟩⟩ ml ⟨w, hvi_le, hw_m⟩ hLoop1a
          peel_blocks
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvi_lt : vi.toNat < 2 * h.cur_vars.toNat := by
                  have : vi < h.cur_vars * 2 := by assumption
                  wnf_omega
                have hvi_vals : vi.toNat < vs.values.length := by omega
                have hvi_mem : (16384#64 + 32#64).toNat + vi.toNat < w.length := by
                  rw [show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl, hw_m.1]; omega
                have hm_carved := hw_m.2; have hw_len := hw_m.1
                dsimp only [ExportCarvedMem] at hm_carved; clear hw_m
                sym =>
                  fsteps_nogrp
                  · ftactic => wnf_omega
                  · ftactic =>
                      rename_i m' pk hpk_eq hpk_len hm'
                      refine ⟨pk, by wnf_omega, hpk_len.trans hw_len, ?_⟩
                      dsimp only [ExportCarvedMem]; framecalc
            · ftactic =>
                have hvi_nlt : ¬ vi < h.cur_vars * 2 := by assumption
                have hvi_eq : vi.toNat = 2 * h.cur_vars.toNat := by wnf_omega
                refine wp_loop_inv (ts := [i64])
                  (fun (vi1, _) ml1 => ∃ w1, vi1.toNat ≤ v11.toNat ∧ MemInv w1 ml1)
                  (fun (vi1, _) _ => v11.toNat - vi1.toNat) ?_ ?_
                · intro _ hLoop1b
                  sym => fsteps_nogrp; ftactic => exact ⟨w, by omega, hw_m⟩
                · rintro _ ⟨vi1, ⟨⟩⟩ ml1 ⟨w1, hvi1_le, hw1_m⟩ hLoop1b
                  peel_blocks
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hvi1_lt : vi1.toNat < v11.toNat := BitVec.lt_def.mp (by assumption)
                        have hvi1_mem : (16384#64 + 32#64).toNat + vi1.toNat < w1.length := by
                          rw [show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl, hw1_m.1]
                          omega
                        have hm_carved := hw1_m.2; have hw1_len := hw1_m.1
                        dsimp only [ExportCarvedMem] at hm_carved; clear hw1_m
                        sym =>
                          fsteps_nogrp
                          · ftactic => wnf_omega
                          · ftactic =>
                              rename_i m' pk hpk_eq hpk_len hm'
                              refine ⟨pk, by wnf_omega, hpk_len.trans hw1_len, ?_⟩
                              dsimp only [ExportCarvedMem]; framecalc
                    · ftactic =>
                        have haren_cap : vs.arena.length = h.arena_cap.toNat :=
                          hl .arena (by decide)
                        have haren_len : h.arena_len.toNat ≤ vs.arena.length := by
                          have := hb.dense.arena_len_le; omega
                        have haren_lt : vs.arena.length < 2 ^ 30 := by
                          have := hb.dense.arena_cap_lt; unfold dimacsBound at this; omega
                        have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat :=
                          hl .watch_vec (by decide)
                        have hws_len : vs.watch_stk.length = h.wcap.toNat :=
                          hl .watch_stk (by decide)
                        have hwlen_le : h.wlen.toNat ≤ h.wcap.toNat := hb.dense.wlen_le
                        have hwstk_lt : h.wcap.toNat < 2 ^ 30 := by
                          have := hb.dense.wcap_lt; unfold dimacsBound at this; omega
                        have hm1_carved := hw1_m.2
                        dsimp only [ExportCarvedMem] at hm1_carved
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [i64, i64, i64])
                              (fun (pos, n_cls, _, ()) ml2 =>
                                ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
                                  n_cls.toNat ≤ pos.toNat ∧ MemInv w2 ml2) ?_ ?_
                            · rintro _ ⟨pos, n_cls, unused, ⟨⟩⟩ ml2 ⟨w2, hp_lo, hp_hi, hn_le, hw2⟩
                              peel_blocks
                              exact export_loop3_epilogue_wp Γ hWr32 hWr16 hb hl hsp hMin hLe hLt32
                                hcv_pos hcv_le2m hcv_le_max hvals_len hwv_len hws_len hwlen_le
                                hwstk_lt hv12_lt hv19_lo hv19_hi hp_lo hp_hi hn_le hw2 hQ
                                (unused := unused)
                            · intro _ hJoinLoop2
                              exact export_loop2_wp Γ hNext hWr32 hb hl hLe hLt32 hcv_pos
                                hcv_le2m hvals_len hcv_le_max haren_cap haren_len haren_lt
                                hv12_lt hv19_lo hv19_hi hw1_m hQ hJoinLoop2

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
