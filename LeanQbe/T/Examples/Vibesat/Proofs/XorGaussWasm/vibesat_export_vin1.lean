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

private theorem export_ooff_4096_lt {pos3 memBytes : BitVec 64}
    (hhi : pos3.toNat ≤ memBytes.toNat) (hlt32 : memBytes.toNat < 2 ^ 32)
    (ho_hi : (pos3 + 15#64 &&& ~~~15#64).toNat ≤ pos3.toNat + 15)
    (hfb : memBytes.ule ((pos3 + 15#64 &&& ~~~15#64) + 4096#64) = false) :
    (pos3 + 15#64 &&& ~~~15#64).toNat + 4096 < memBytes.toNat := by
  have hlt : (pos3 + 15#64 &&& ~~~15#64).toNat + 4096 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_trans ho_hi (Nat.add_le_add_right hhi 15)) 4096)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_right hlt32 15) 4096) (by decide))
  rw [BitVec.ule, decide_eq_false_iff_not, bv64_add_c _ 4096#64 4096 rfl hlt] at hfb
  exact Nat.lt_of_not_le hfb

private theorem export_omax_add_le {pos3 omax0 memBytes : BitVec 64}
    (hhi : pos3.toNat ≤ memBytes.toNat) (hlt32 : memBytes.toNat < 2 ^ 32)
    (ho_hi : (pos3 + 15#64 &&& ~~~15#64).toNat ≤ pos3.toNat + 15)
    (hom_le : (omax0 &&& ~~~15#64).toNat ≤ 4194304)
    (hfb : memBytes.ult ((pos3 + 15#64 &&& ~~~15#64) + (omax0 &&& ~~~15#64)) = false) :
    (pos3 + 15#64 &&& ~~~15#64).toNat + (omax0 &&& ~~~15#64).toNat ≤ memBytes.toNat := by
  have hlt : (pos3 + 15#64 &&& ~~~15#64).toNat + (omax0 &&& ~~~15#64).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans ho_hi (Nat.add_le_add_right hhi 15)) hom_le)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_right hlt32 15) 4194304)
        (by decide))
  rw [BitVec.ult, decide_eq_false_iff_not, bv64_add_nat _ _ hlt] at hfb
  exact Nat.not_lt.mp hfb

private theorem export_loop3_epilogue_wp (Γ : Env)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {F0 : CNF Nat} {hp memBase memBytes : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memCap : BitVec 64} {R : Mem 64 → Prop}
    {pos n_cls : BitVec 64} {w2 : List UInt8} {ml2 : Mem 64}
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
        h.values pos n_cls)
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
  have hcur_lt_wcap : 2 * h.cur_vars.toNat < 2 ^ 61 := by omega
  have hwcap_lt64 : h.wcap.toNat < 2 ^ 61 := by omega
  unfold exportLoop3Sub
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  let pos3 := pos
  have hp3_lo : v12.toNat ≤ pos3.toNat := hp_lo
  have hp3_hi : pos3.toNat ≤ v19.toNat := hp_hi
  have hm2_c := hw2.2; dsimp only [ExportCarvedMem] at hm2_c
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm2_c
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (pos3, n_bins, l0, ()) ml3 =>
          ∃ w3, v12.toNat ≤ pos3.toNat ∧ pos3.toNat ≤ v19.toNat ∧
            n_bins.toNat ≤ pos3.toNat ∧ l0.toNat ≤ 2 * h.cur_vars.toNat ∧
            MemInv w3 ml3)
        (fun (_, _, l0, ()) _ => 2 * h.cur_vars.toNat - l0.toNat) ?_ ?_
      · intro _ hLoop3
        t_wp_unfold
        exact hLoop3 (pos3, 0#64, 0#64, ()) ml2
          ⟨w2, hp_lo, hp_hi, Nat.zero_le _, Nat.zero_le _, hw2⟩
      · rintro _ ⟨pos3, n_bins, l0, ⟨⟩⟩ ml3
          ⟨w3, hp3_lo, hp3_hi, hnb_le, hl0_le, hw3⟩ hLoop3
        peel_blocks
        t_wp_unfold
        refine ⟨fun hl0_b => ?_, fun _ => ?_⟩
        · have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := by
            have hlt := lt_of_ult_true hl0_b
            rwa [bv64_mul2_nat h.cur_vars (by omega)] at hlt
          have hl0_vals : l0.toNat < vs.values.length :=
            Nat.lt_of_lt_of_le hl0_lt (by rw [hvals_len]; exact Nat.mul_le_mul_left 2 hcv_le_max)
          have hl01_eq : (l0 + 1#64).toNat = l0.toNat + 1 :=
            bv64_add_c_le (Nat.lt_trans (Nat.succ_lt_succ hl0_lt) (by omega))
          refine wp_join_group (ts := [i64, i64])
            (fun (pos', n_bins', ()) ml4 =>
              ∃ w4, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                n_bins'.toNat ≤ pos'.toNat ∧ MemInv w4 ml4) ?_ ?_
          · rintro _ ⟨pos', n_bins', ⟨⟩⟩ ml4 ⟨w4, hp4_lo, hp4_hi, hnb4_le, hw4⟩
            peel_blocks; t_wp_unfold
            exact hLoop3 (pos', n_bins', l0 + 1#64, ()) ml4
              (by dsimp only; rw [hl01_eq]; exact Nat.sub_succ_lt_self _ _ hl0_lt)
              ⟨w4, hp4_lo, hp4_hi, hnb4_le, by rw [hl01_eq]; exact hl0_lt, hw4⟩
          · intro _ hJoinL0
            t_wp_unfold
            refine export_load_values_step l0.toNat hl0_vals hw3 (by rw [bv64_ofNat_toNat]) ?_
            refine ⟨fun _ => ?_,
              fun _ => hJoinL0 (pos3, n_bins, ()) ml3 ⟨w3, hp3_lo, hp3_hi, hnb_le, hw3⟩⟩
            have h2l_lt : 2 * l0.toNat < vs.watch_vec.length := by
              rw [hwv_len]
              exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl0_lt (by decide))
                (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hcv_le_max)
            have h2l1_lt : 2 * l0.toNat + 1 < vs.watch_vec.length := by
              rw [hwv_len]
              have h4lt : 2 * l0.toNat + 1 < 4 * h.cur_vars.toNat := by
                have := hl0_lt; omega
              exact Nat.lt_of_lt_of_le h4lt (Nat.mul_le_mul_left 4 hcv_le_max)
            have h2l_fit : 2 * l0.toNat + 1 < 2 ^ 61 :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by have := hl0_lt; omega)
                (Nat.mul_le_mul_left 4 hcv_le2m)) (by decide)
            refine export_load_watch_vec_step (2 * l0.toNat) h2l_lt hw3
              (bv64_mul2_mul4_addr h.watch_vec l0 h2l_fit) ?_
            refine export_load_watch_vec_step (2 * l0.toNat + 1) h2l1_lt hw3
              (bv64_mul2_add1_mul4_addr h.watch_vec l0 h2l_fit) ?_
            have hwb := vin1_watch_bounds hl hsp hl0_lt h2l_lt h2l1_lt
            let woff := (vs.watch_vec[2 * l0.toNat]'h2l_lt).toNat
            let wsz := (vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt).toNat
            have hw0_64 : (BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat]'h2l_lt)).toNat = woff :=
              bv_sw64_nat _
            have hw1_64 :
                (BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt)).toNat = wsz :=
              bv_sw64_nat _
            have hwend_eq : (BitVec.setWidth 64 vs.watch_vec[2 * l0.toNat] +
                BitVec.setWidth 64 vs.watch_vec[2 * l0.toNat + 1]).toNat = woff + wsz := by
              rw [bv64_add_nat _ _
                  (by rw [hw0_64, hw1_64]; exact Nat.lt_of_le_of_lt hwb (by omega)),
                hw0_64, hw1_64]
            refine wp_loop_inv (ts := [i64, i64, i64])
              (fun (pos_p, nb_p, p, ()) ml_p =>
                ∃ wp', v12.toNat ≤ pos_p.toNat ∧ pos_p.toNat ≤ v19.toNat ∧
                  nb_p.toNat ≤ pos_p.toNat ∧ p.toNat ≤ woff + wsz + 1 ∧ MemInv wp' ml_p)
              (fun (_, _, p, ()) _ => woff + wsz + 1 - p.toNat) ?_ ?_
            · intro _ hLoopP
              t_wp_unfold
              exact hLoopP (pos3, n_bins, BitVec.setWidth 64 vs.watch_vec[2 * l0.toNat], ()) ml3
                ⟨w3, hp3_lo, hp3_hi, hnb_le,
                  by rw [hw0_64]; exact Nat.le_add_right_of_le (Nat.le_add_right _ _), hw3⟩
            · rintro _ ⟨pos_p, nb_p, p, ⟨⟩⟩ ml_p
                ⟨wp', hpp_lo, hpp_hi, hnbp_le, hp_le, hwp'⟩ hLoopP
              peel_blocks; t_wp_unfold
              refine ⟨fun hp_b => ?_,
                fun _ => hJoinL0 (pos_p, nb_p, ()) ml_p ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩⟩
              have hp_lt : p.toNat < woff + wsz := by
                have hlt := lt_of_ult_true hp_b; rwa [hwend_eq] at hlt
              have hp_ws : p.toNat < vs.watch_stk.length := by
                rw [hws_len]; exact Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hwb hwlen_le)
              refine export_load_watch_stk_step p.toNat hp_ws hwp'
                (bv64_mul4_addr h.watch_stk p) ?_
              refine wp_join_group (ts := [i64, i64, i64])
                (fun (pos_j, nb_j, p_j, ()) ml_j =>
                  ∃ wj, v12.toNat ≤ pos_j.toNat ∧ pos_j.toNat ≤ v19.toNat ∧
                    nb_j.toNat ≤ pos_j.toNat ∧ p.toNat < p_j.toNat ∧
                    p_j.toNat ≤ woff + wsz + 1 ∧ MemInv wj ml_j) ?_ ?_
              · rintro _ ⟨pos_j, nb_j, p_j, ⟨⟩⟩ ml_j
                  ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_gt, hpj_le, hwj⟩
                peel_blocks; t_wp_unfold
                exact hLoopP (pos_j, nb_j, p_j, ()) ml_j
                  (by dsimp only; omega)
                  ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_le, hwj⟩
              · intro _ hJoinP
                t_wp_unfold
                have hp2_eq : (p + 2#64).toNat = p.toNat + 2 :=
                  bv64_add_c_le (Nat.lt_trans (by omega) (by decide : 2 ^ 30 + 2 < 2 ^ 64))
                refine ⟨fun _ => ?_, fun _ => hJoinP (pos_p, nb_p, p + 2#64, ()) ml_p
                  ⟨wp', hpp_lo, hpp_hi, hnbp_le,
                    by rw [hp2_eq]; exact Nat.lt_add_of_pos_right (by decide),
                    by rw [hp2_eq]; exact Nat.add_le_add_right hp_lt 1, hwp'⟩⟩
                have hp1_eq : (p + 1#64).toNat = p.toNat + 1 :=
                  bv64_add_c_le (Nat.lt_trans (by omega) (by decide : 2 ^ 30 + 1 < 2 ^ 64))
                refine wp_join_group (ts := [i64, i64])
                  (fun (pos_b, nb_b, ()) ml_b =>
                    ∃ wb, v12.toNat ≤ pos_b.toNat ∧ pos_b.toNat ≤ v19.toNat ∧
                      nb_b.toNat ≤ pos_b.toNat ∧ MemInv wb ml_b) ?_ ?_
                · rintro _ ⟨pos_b, nb_b, ⟨⟩⟩ ml_b ⟨wb, hpb_lo, hpb_hi, hnbb_le, hwb⟩
                  peel_blocks; t_wp_unfold
                  exact hJoinP (pos_b, nb_b, p + 1#64, ()) ml_b
                    ⟨wb, hpb_lo, hpb_hi, hnbb_le,
                      by rw [hp1_eq]; exact Nat.lt_succ_self _,
                      by rw [hp1_eq]; exact Nat.le_succ_of_le hp_lt, hwb⟩
                · intro _ hJoinB
                  t_wp_unfold
                  let l1 := BitVec.setWidth 64 (vs.watch_stk[p.toNat] &&& 0x7fffffff#32)
                  refine ⟨fun hlt_l01 => ?_,
                    fun _ => hJoinB (pos_p, nb_p, ()) ml_p ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩⟩
                  refine ⟨fun hlt_l1 => ?_,
                    fun _ => hJoinB (pos_p, nb_p, ()) ml_p ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩⟩
                  have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := by
                    have hlt := lt_of_ult_true hlt_l1
                    rwa [bv64_mul2_nat h.cur_vars (by omega)] at hlt
                  have hl1_vals : l1.toNat < vs.values.length :=
                    Nat.lt_of_lt_of_le hl1_lt
                      (by rw [hvals_len]; exact Nat.mul_le_mul_left 2 hcv_le_max)
                  refine export_load_values_step l1.toNat hl1_vals hwp'
                    (by rw [bv64_ofNat_toNat]; rfl) ?_
                  refine ⟨fun _ => ?_,
                    fun _ => hJoinB (pos_p, nb_p, ()) ml_p ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩⟩
                  refine ⟨fun _ => hQ false 0#32 0#32 ml_p (fun h => by cases h)
                      (exportMemInv_to_region hwp'), fun hnlt_8 => ?_⟩
                  have hpp8_fit : pos_p.toNat + 8 < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hpp_hi hv19_hi') 8)
                      (Nat.lt_trans (Nat.add_lt_add_right hLt32 8) (by decide))
                  have hpp8_eq : (pos_p + 8#64).toNat = pos_p.toNat + 8 := bv64_add_c_le hpp8_fit
                  have hpp4_eq : (pos_p + 4#64).toNat = pos_p.toNat + 4 :=
                    bv64_add_c_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hpp8_fit)
                  have hpp8_le : pos_p.toNat + 8 ≤ v19.toNat := by
                    have hle : (pos_p + 8#64).toNat ≤ v19.toNat := le_of_ult_false hnlt_8
                    rwa [hpp8_eq] at hle
                  have hpp0_cap : pos_p.toNat + 4 ≤ memCap.toNat :=
                    Nat.le_trans (by have := hpp8_le; omega) (Nat.le_trans hv19_hi' hLe)
                  have hpp4_cap : (pos_p + 4#64).toNat + 4 ≤ memCap.toNat := by
                    rw [hpp4_eq]; exact Nat.le_trans hpp8_le (Nat.le_trans hv19_hi' hLe)
                  refine export_vg_wr32 hWr32 hpp0_cap hwp' ?_
                  intro wb1 mb1 hwb1; t_wp_unfold
                  refine export_vg_wr32 hWr32 hpp4_cap hwb1 ?_
                  clear hwb1
                  intro wb2 mb2 hwb2; t_wp_unfold
                  have hnb1_eq : (nb_p + 1#64).toNat = nb_p.toNat + 1 :=
                    bv64_add_c_le (Nat.lt_of_le_of_lt (Nat.add_le_add hnbp_le (by decide)) hpp8_fit)
                  exact hJoinB (pos_p + 8#64, nb_p + 1#64, ()) mb2
                    ⟨wb2, by rw [hpp8_eq]; omega, by rw [hpp8_eq]; exact hpp8_le,
                      by rw [hpp8_eq, hnb1_eq]; omega, hwb2⟩
        · refine wp_join0
            (fun ml_e => ∃ we, v12.toNat ≤ pos3.toNat ∧
              pos3.toNat ≤ v19.toNat ∧ MemInv we ml_e) ?_ ?_
          · intro _ ml_e ⟨we, he_lo, he_hi, hwe⟩
            peel_blocks
            have h16_cap : 16384 + 32 ≤ memCap.toNat := by omega
            t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hwe ?_
            clear hwe
            intro w_0 m_0 hw_0; t_wp_unfold
            refine export_vg_wr16 hWr16 (Nat.le_trans (by decide) h16_cap) hw_0 ?_
            clear hw_0
            intro w_1 m_1 hw_1; t_wp_unfold
            refine export_vg_wr16 hWr16 (Nat.le_trans (by decide) h16_cap) hw_1 ?_
            clear hw_1
            intro w_2 m_2 hw_2; t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_2 ?_
            clear hw_2
            intro w_3 m_3 hw_3; t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_3 ?_
            clear hw_3
            intro w_4 m_4 hw_4; t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_4 ?_
            clear hw_4
            intro w_5 m_5 hw_5; t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_5 ?_
            clear hw_5
            intro w_6 m_6 hw_6; t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_6 ?_
            clear hw_6
            intro w_7 m_7 hw_7; t_wp_unfold
            refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_7 ?_
            clear hw_7
            intro w_8 m_8 hw_8
            have ho_b := vin1_v559_bounds pos3.toNat (by omega) (by omega)
            rw [BitVec.ofNat_toNat] at ho_b
            let ooff : BitVec 64 := pos3 + 15 &&& ~~~15
            have ho_lo : 16384 ≤ ooff.toNat := ho_b.1
            have ho_hi : ooff.toNat ≤ pos3.toNat + 15 := ho_b.2
            t_wp_unfold
            refine ⟨fun _ => hQ false 0#32 0#32 m_8 (fun h => by cases h)
                (exportMemInv_to_region hw_8), fun ho4k_b => ?_⟩
            have ho4k : ooff.toNat + 4096 < memBytes.toNat :=
              export_ooff_4096_lt (Nat.le_trans he_hi hv19_hi) hLt32 ho_hi ho4k_b
            refine wp_join_group (ts := [i64])
              (fun (omax0, ()) ml_o => ml_o = m_8 ∧ omax0.toNat ≤ 4194304) ?_ ?_
            · rintro _ ⟨omax0, ⟨⟩⟩ ml_o ⟨rfl, hom_le⟩
              peel_blocks
              have hom_b := bv64_mask_bounds omax0 15#64 (by
                rw [show (15#64 : BitVec 64).toNat = 15 from rfl]; omega)
              t_wp_unfold
              refine ⟨fun _ => hQ false 0#32 0#32 ml_o (fun h => by cases h)
                  (exportMemInv_to_region hw_8), fun h64_b => ?_⟩
              refine ⟨fun _ => hQ false 0#32 0#32 ml_o (fun h => by cases h)
                  (exportMemInv_to_region hw_8), fun hmb_b => ?_⟩
              have h64 : 64 ≤ (omax0 &&& ~~~15).toNat := by
                rw [BitVec.ult, decide_eq_false_iff_not] at h64_b
                exact Nat.not_lt.mp h64_b
              have hle_mb : ooff.toNat + (omax0 &&& ~~~15).toNat ≤ memBytes.toNat :=
                export_omax_add_le (Nat.le_trans he_hi hv19_hi) hLt32 ho_hi
                  (Nat.le_trans hom_b.1 hom_le) hmb_b
              refine hQ true (BitVec.setWidth 32 ooff)
                (BitVec.setWidth 32 (omax0 &&& ~~~15)) ml_o ?_
                (exportMemInv_to_region hw_8)
              intro _
              rw [bv_sw32_nat ooff (Nat.lt_trans
                  (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4096))
                    (Nat.le_of_lt ho4k))
                  hLt32),
                bv_sw32_nat (omax0 &&& ~~~15)
                  (Nat.lt_of_le_of_lt (Nat.le_trans hom_b.1 hom_le) (by decide))]
              exact ⟨ho_lo, h64, hle_mb⟩
            · intro _ hJoinOmax
              t_wp_unfold
              refine ⟨fun _ => hJoinOmax (4194304, ()) m_8 ⟨rfl, by decide⟩, fun hnl_b => ?_⟩
              have hnl : ((memBytes - ooff) >>> 2).toNat ≤ 4194304 := by
                rw [BitVec.ult, decide_eq_false_iff_not] at hnl_b
                exact Nat.not_lt.mp hnl_b
              exact hJoinOmax _ m_8 ⟨rfl, hnl⟩
          · intro _ hJoinEpi
            t_wp_unfold
            refine ⟨fun _ => ⟨fun _ => hQ false 0#32 0#32 ml3 (fun h => by cases h)
                (exportMemInv_to_region hw3), fun _ =>
                hJoinEpi ml3 ⟨w3, hp3_lo, hp3_hi, hw3⟩⟩,
              fun _ => hJoinEpi ml3 ⟨w3, hp3_lo, hp3_hi, hw3⟩⟩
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
    (hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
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
      (exportLoop2Sub hp memBase (h.cur_vars * 2)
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
  t_wp_unfold
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (pos, n_cls, cref, ()) ml2 =>
      ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
        n_cls.toNat ≤ pos.toNat ∧ cref.toNat ≤ h.arena_len.toNat ∧
        MemInv w2 ml2)
    (fun (_, _, cref, ()) _ => h.arena_len.toNat - cref.toNat) ?_ ?_
  · intro _ hLoop2
    t_wp_unfold
    exact hLoop2 (v12, 0#64, 0#64, ()) ml1
      ⟨w1, Nat.le_refl _, hv19_lo, Nat.zero_le _, Nat.zero_le _, hw1_m⟩
  · rintro _ ⟨pos, n_cls, cref, ⟨⟩⟩ ml2
      ⟨w2, hpos_lo, hpos_hi, hn_le, hcref_le, hw2⟩ hLoop2
    peel_blocks
    t_wp_unfold
    refine ⟨fun hcr_b => ?_,
      fun _ => hJoinLoop2 (pos, n_cls, cref, ()) ml2 ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
    have hcr3_fit : cref.toNat + 3 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt
        (Nat.le_trans hcref_le haren_len) haren_lt) 3) (by decide)
    have hcr3 : cref.toNat + 3 ≤ h.arena_len.toNat := by
      have hle : (cref + 3#64).toNat ≤ h.arena_len.toNat := le_of_ule_true hcr_b
      rwa [bv64_add_c_le hcr3_fit] at hle
    have hcr_len : cref.toNat < vs.arena.length := by omega
    have hcr2_len : cref.toNat + 2 < vs.arena.length := by omega
    have hcr2_addr : h.arena + (cref + 2#64) * 4#64 =
        h.arena + BitVec.ofNat 64 (4 * (cref.toNat + 2)) := by
      rw [bv64_mul4_addr, bv64_add_c_le (by omega)]
    refine export_load_arena_step cref.toNat hcr_len hw2 (bv64_mul4_addr h.arena cref) ?_
    refine export_load_arena_step (cref.toNat + 2) hcr2_len hw2 hcr2_addr ?_
    refine export_arena_next hNext hb hl hw2 ?_
    t_wp_unfold
    refine wp_join_group (ts := [i64, i64])
      (fun (pos', n_cls', ()) ml3 =>
        ∃ w3, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
          n_cls'.toNat ≤ pos'.toNat ∧ MemInv w3 ml3) ?_ ?_
    · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml3 ⟨w3, hp_lo, hp_hi, hn'_le, hw3⟩
      peel_blocks
      t_wp_unfold
      have hcr32 := bv_sw32_nat cref (Nat.lt_of_le_of_lt hcref_le
        (Nat.lt_trans (Nat.lt_of_le_of_lt haren_len haren_lt) (by decide)))
      have hnxt := vin1_next_off_cast vs.arena h.arena_len.toNat
        (BitVec.setWidth 32 cref).toNat (by rw [hcr32]; exact hcr3)
        (Nat.lt_of_le_of_lt haren_len (Nat.lt_trans haren_lt (by decide)))
      have hnxt64 : (BitVec.setWidth 64 (BitVec.ofNat 32
          (arenaNextOff vs.arena h.arena_len.toNat (BitVec.setWidth 32 cref).toNat))).toNat =
          arenaNextOff vs.arena h.arena_len.toNat (BitVec.setWidth 32 cref).toNat := by
        rw [hnxt.2.2.2, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hnxt.2.2.1
          (Nat.lt_of_le_of_lt haren_len haren_lt)) (by decide))
      refine ⟨fun _ => hJoinLoop2 (pos', n_cls', cref, ()) ml3 ⟨w3, hp_lo, hp_hi, hn'_le, hw3⟩,
        fun _ => hLoop2 (pos', n_cls', _, ()) ml3
          (by dsimp only; rw [hnxt64, hcr32] at *; omega)
          ⟨w3, hp_lo, hp_hi, hn'_le, by rw [hnxt64]; exact hnxt.2.2.1, hw3⟩⟩
    · intro _ hAfterClause
      t_wp_unfold
      refine ⟨fun _ => ?_,
        fun _ => hAfterClause (pos, n_cls, ()) ml2 ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
      refine ⟨fun hsz3_b => ?_,
        fun _ => hAfterClause (pos, n_cls, ()) ml2 ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
      refine ⟨fun hsz16_b => ?_,
        fun _ => hAfterClause (pos, n_cls, ()) ml2 ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
      refine ⟨fun hcr_sz_b => ?_,
        fun _ => hAfterClause (pos, n_cls, ()) ml2 ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
      let szv := vs.arena[cref.toNat + 2]
      have hsz3 : 3 ≤ szv.toNat := by
        rw [BitVec.ule, decide_eq_true_eq] at hsz3_b; exact hsz3_b
      have hsz16 : szv.toNat ≤ 16 := by
        rw [BitVec.ule, decide_eq_true_eq] at hsz16_b; exact hsz16_b
      have hsz64 := bv_sw64_nat szv
      have hcr_sz : cref.toNat + 3 + szv.toNat ≤ h.arena_len.toNat := by
        have hle : (cref + 3#64 + BitVec.setWidth 64 szv).toNat ≤ h.arena_len.toNat :=
          le_of_ule_true hcr_sz_b
        have h3s : (cref + 3#64 + BitVec.setWidth 64 szv).toNat =
            cref.toNat + 3 + szv.toNat := by
          rw [bv64_add_nat _ _ (by rw [bv64_add_c_le hcr3_fit, hsz64]; omega),
            bv64_add_c_le hcr3_fit, hsz64]
        rwa [h3s] at hle
      refine wp_join_group (ts := [.bool, i64, i64])
        (fun _ ml_j => ml_j = ml2) ?_ ?_
      · rintro _ ⟨sat, ucnt, _, ⟨⟩⟩ ml_j rfl
        peel_blocks
        t_wp_unfold
        refine wp_join_group (ts := [i64, i64])
          (fun (pos', n_cls', ()) ml_a =>
            ∃ w3, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
              n_cls'.toNat ≤ pos'.toNat ∧ MemInv w3 ml_a) ?_ ?_
        · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml_a h_a
          peel_blocks; t_wp_unfold; exact hAfterClause _ ml_a h_a
        · intro _ hJoinSat
          t_wp_unfold
          refine ⟨fun _ => hJoinSat (pos, n_cls, ()) ml_j ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩,
            fun _ => ?_⟩
          refine ⟨fun _ => ?_,
            fun _ => hJoinSat (pos, n_cls, ()) ml_j ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
          refine ⟨fun _ => ?_,
            fun _ => hJoinSat (pos, n_cls, ()) ml_j ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩⟩
          let need : BitVec 64 := (2#64 + BitVec.setWidth 64 szv) * 4#64
          have hneed_eq : need.toNat = (2 + szv.toNat) * 4 := by
            change ((2#64 + BitVec.setWidth 64 szv) * 4).toNat = (2 + szv.toNat) * 4
            have ha2 : (2#64 + BitVec.setWidth 64 szv).toNat = szv.toNat + 2 := by
              rw [BitVec.add_comm 2#64 _, bv64_add_c_le (by rw [hsz64]; omega), hsz64]
            rw [bv64_mul4_nat _ (by rw [ha2]; omega), ha2]; omega
          have hpos_fit : pos.toNat + need.toNat < 2 ^ 64 := by
            have := Nat.le_trans hpos_hi hv19_hi'
            rw [hneed_eq]; omega
          refine ⟨fun _ => hQ false 0#32 0#32 ml_j (fun h => by cases h)
              (exportMemInv_to_region hw2), fun hvin_b => ?_⟩
          have hvin_le : pos.toNat + (2 + szv.toNat) * 4 ≤ v19.toNat := by
            have hle : (pos + need).toNat ≤ v19.toNat := le_of_ult_false hvin_b
            rwa [bv64_add_nat _ _ hpos_fit, hneed_eq] at hle
          have hpos0_cap : pos.toNat + 4 ≤ memCap.toNat := by
            have := Nat.le_trans hv19_hi' hLe; omega
          have hpos4_cap : (pos + 4#64).toNat + 4 ≤ memCap.toNat := by
            rw [bv64_add_c_le (by omega)]; have := Nat.le_trans hv19_hi' hLe; omega
          refine export_vg_wr32 hWr32 hpos0_cap hw2 ?_
          intro w2a m2a hw2a; t_wp_unfold
          refine export_vg_wr32 hWr32 hpos4_cap hw2a ?_
          clear hw2a
          intro w2b m2b hw2b
          refine wp_loop_inv (ts := [i64])
            (fun (k, ()) ml_k => ∃ wk, k.toNat ≤ szv.toNat ∧ MemInv wk ml_k)
            (fun (k, ()) _ => szv.toNat - k.toNat) ?_ ?_
          · intro _ hLoopK
            t_wp_unfold
            exact hLoopK (0#64, ()) m2b ⟨w2b, Nat.zero_le _, hw2b⟩
          · rintro _ ⟨k, ⟨⟩⟩ ml_k ⟨wk, hk_le, hwk⟩ hLoopK
            peel_blocks; t_wp_unfold
            refine ⟨fun hk_b => ?_, fun _ => ?_⟩
            · have hk_lt : k.toNat < szv.toNat := by
                have hlt := lt_of_ult_true hk_b; rwa [hsz64] at hlt
              have hk_ar_lt : cref.toNat + 3 + k.toNat < vs.arena.length := by omega
              have hk_ar : h.arena + (cref + 3#64 + k) * 4#64 =
                  h.arena + BitVec.ofNat 64 (4 * (cref.toNat + 3 + k.toNat)) := by
                rw [bv64_mul4_addr, bv64_add_nat (cref + 3#64) k
                  (by rw [bv64_add_c_le hcr3_fit]; omega), bv64_add_c_le hcr3_fit]
              refine export_load_arena_step (cref.toNat + 3 + k.toNat) hk_ar_lt hwk hk_ar ?_
              have hpos8_eq : (pos + 8#64).toNat = pos.toNat + 8 := bv64_add_c_le (by omega)
              have hk4_eq : (k * 4#64).toNat = 4 * k.toNat := by
                change (k * 4).toNat = 4 * k.toNat
                rw [bv64_mul4_nat k (by omega)]; omega
              have hoff : (pos + 8#64 + k * 4#64).toNat + 4 ≤ memCap.toNat := by
                rw [bv64_add_nat (pos + 8#64) (k * 4#64) (by rw [hpos8_eq, hk4_eq]; omega),
                  hpos8_eq, hk4_eq]
                have := Nat.le_trans hv19_hi' hLe; omega
              refine export_vg_wr32 hWr32 hoff hwk ?_
              intro wk' mk' hwk'; t_wp_unfold
              have hk1_eq : (k + 1#64).toNat = k.toNat + 1 := bv64_add_c_le (by omega)
              exact hLoopK (k + 1#64, ()) mk' (by dsimp only; rw [hk1_eq]; omega)
                ⟨wk', by rw [hk1_eq]; exact hk_lt, hwk'⟩
            · have hpn := bv64_add_nat pos need hpos_fit
              rw [hneed_eq] at hpn
              have hn1 := bv64_add_c_le (Nat.lt_of_le_of_lt
                (Nat.add_le_add_right (Nat.le_trans hn_le (Nat.le_trans hpos_hi hv19_hi')) 1)
                (Nat.lt_trans (Nat.add_lt_add_right hLt32 1) (by decide)))
              exact hJoinSat (pos + need, n_cls + 1#64, ()) ml_k
                ⟨wk, by rw [hpn]; omega, by rw [hpn]; exact hvin_le,
                  by rw [hpn, hn1]; omega, hwk⟩
      · intro _ hJoinJ
        t_wp_unfold
        refine wp_loop_inv (ts := [i64, i64])
          (fun (_, j, ()) ml_j => ml_j = ml2 ∧ j.toNat ≤ szv.toNat)
          (fun (_, j, ()) _ => szv.toNat - j.toNat) ?_ ?_
        · intro _ hLoopJ
          t_wp_unfold; exact hLoopJ (0#64, 0#64, ()) ml2 ⟨rfl, Nat.zero_le _⟩
        · rintro _ ⟨ucnt, j, ⟨⟩⟩ ml_j ⟨rfl, hj_le⟩ hLoopJ
          peel_blocks; t_wp_unfold
          refine ⟨fun hj_b => ?_, fun _ => hJoinJ (false, ucnt, j, ()) ml_j rfl⟩
          have hj_lt : j.toNat < szv.toNat := by
            have hlt := lt_of_ult_true hj_b; rwa [hsz64] at hlt
          have hj_ar_lt : cref.toNat + 3 + j.toNat < vs.arena.length := by omega
          have hj_ar : h.arena + (cref + 3#64 + j) * 4#64 =
              h.arena + BitVec.ofNat 64 (4 * (cref.toNat + 3 + j.toNat)) := by
            rw [bv64_mul4_addr, bv64_add_nat (cref + 3#64) j
              (by rw [bv64_add_c_le hcr3_fit]; omega), bv64_add_c_le hcr3_fit]
          refine export_load_arena_step (cref.toNat + 3 + j.toNat) hj_ar_lt hw2 hj_ar ?_
          refine ⟨fun _ => hJoinJ (true, ucnt, j, ()) ml_j rfl, fun hlit_f => ?_⟩
          let lit := BitVec.setWidth 64 vs.arena[cref.toNat + 3 + j.toNat]
          have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
            have hlt := lt_of_ule_false hlit_f
            rwa [bv64_mul2_nat h.cur_vars (by omega)] at hlt
          have hlit_vals : lit.toNat < vs.values.length :=
            Nat.lt_of_lt_of_le hlit_lt (by rw [hvals_len]; exact Nat.mul_le_mul_left 2 hcv_le_max)
          refine export_load_values_step lit.toNat hlit_vals hw2 (by rw [bv64_ofNat_toNat]) ?_
          refine ⟨fun _ => hJoinJ (true, ucnt, j, ()) ml_j rfl, fun _ => ?_⟩
          refine wp_join_group (ts := [i64]) (fun _ ml_u => ml_u = ml_j) ?_ ?_
          · rintro _ ⟨uc', ⟨⟩⟩ ml_u hml_u
            subst hml_u
            peel_blocks; t_wp_unfold
            have hj1_eq : (j + 1#64).toNat = j.toNat + 1 := bv64_add_c_le (by omega)
            exact hLoopJ (uc', j + 1#64, ()) ml_u (by dsimp only; rw [hj1_eq]; omega)
              ⟨rfl, by rw [hj1_eq]; exact hj_lt⟩
          · intro _ hJoinU
            t_wp_unfold
            refine ⟨fun _ => hJoinU (ucnt + 1#64, ()) ml_j rfl,
              fun _ => hJoinU (ucnt, ()) ml_j rfl⟩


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
          t_wp_unfold; exact hLoop1a (0#64, ()) m ⟨wmem0, Nat.zero_le _, hw0⟩
        · rintro _ ⟨vi, ⟨⟩⟩ ml ⟨w, hvi_le, hw_m⟩ hLoop1a
          peel_blocks
          t_wp_unfold
          refine ⟨fun hvi_b => ?_, fun hvi_nb => ?_⟩
          · have hvi_lt : vi.toNat < 2 * h.cur_vars.toNat := by
              have hlt := lt_of_ult_true hvi_b
              rwa [bv64_mul2_nat h.cur_vars (by omega)] at hlt
            have hvi_vals : vi.toNat < vs.values.length :=
              Nat.lt_of_lt_of_le hvi_lt (by rw [hvals_len]; exact Nat.mul_le_mul_left 2 hcv_le_max)
            have hvi_mem : (16384 + 32 + vi).toNat < w.length := by
              change (16384#64 + 32#64 + vi).toNat < w.length
              rw [bv64_add_nat (16384#64 + 32#64) vi (by
                  rw [show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl]; omega),
                show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl, hw_m.1]
              omega
            refine export_load_values_step vi.toNat hvi_vals hw_m (by rw [bv64_ofNat_toNat]) ?_
            refine export_store_wmem_u8 (16384 + 32 + vi) vs.values[vi.toNat] hvi_mem hw_m
              (by rw [BitVec.add_assoc]) ?_
            intro w' m' hw'
            have hvi1 : (vi + 1#64).toNat = vi.toNat + 1 := bv64_add_c_le (by omega)
            exact hLoop1a (vi + 1#64, ()) m' (by dsimp only; rw [hvi1]; omega)
              ⟨w', by rw [hvi1]; exact hvi_lt, hw'⟩
          · have hvi_nlt : ¬ vi < h.cur_vars * 2 := fun hlt =>
              absurd (BitVec.lt_def.mpr hlt) (Nat.not_lt.mpr (le_of_ult_false hvi_nb))
            have hvi_eq : vi.toNat = 2 * h.cur_vars.toNat :=
              Nat.le_antisymm hvi_le (by
                have hle := le_of_ult_false hvi_nb
                rwa [bv64_mul2_nat h.cur_vars (by omega)] at hle)
            refine wp_loop_inv (ts := [i64])
              (fun (vi1, _) ml1 => ∃ w1, vi1.toNat ≤ v11.toNat ∧ MemInv w1 ml1)
              (fun (vi1, _) _ => v11.toNat - vi1.toNat) ?_ ?_
            · intro _ hLoop1b
              t_wp_unfold; exact hLoop1b (vi, ()) ml ⟨w, by omega, hw_m⟩
            · rintro _ ⟨vi1, ⟨⟩⟩ ml1 ⟨w1, hvi1_le, hw1_m⟩ hLoop1b
              peel_blocks
              t_wp_unfold
              refine ⟨fun hvi1_b => ?_, fun _ => ?_⟩
              · have hvi1_lt : vi1.toNat < v11.toNat := lt_of_ult_true hvi1_b
                have hvi1_mem : (16384 + 32 + vi1).toNat < w1.length := by
                  change (16384#64 + 32#64 + vi1).toNat < w1.length
                  rw [bv64_add_nat (16384#64 + 32#64) vi1 (by
                      rw [show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl]; omega),
                    show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl, hw1_m.1]
                  omega
                refine export_store_wmem_u8 (16384 + 32 + vi1) 0#8 hvi1_mem hw1_m
                  (by rw [BitVec.add_assoc]) ?_
                intro w1' m1' hw1'
                have hvi11 : (vi1 + 1#64).toNat = vi1.toNat + 1 := bv64_add_c_le (by omega)
                exact hLoop1b (vi1 + 1#64, ()) m1' (by dsimp only; rw [hvi11]; omega)
                  ⟨w1', by rw [hvi11]; exact hvi1_lt, hw1'⟩
              · have haren_cap : vs.arena.length = h.arena_cap.toNat := hl .arena (by decide)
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
                have hl_arena : loadVal (h.At hp) i64 (hp + 112#64) = some h.arena := by
                  have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.arena)
                      (fun _ _ _ _ => False)
                      (.load i64 (.imm (hp + 112#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
                    have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
                    sym => fsteps; ftactic => rfl
                  rw [wp_load, Arg.val_imm] at hwp
                  obtain ⟨v, hv, hret⟩ := hwp
                  rw [wp_ret] at hret
                  dsimp only [vals, Arg.val] at hret
                  exact hret ▸ hv
                have hl_alen : loadVal (h.At hp) i64 (hp + 48#64) = some h.arena_len := by
                  have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.arena_len)
                      (fun _ _ _ _ => False)
                      (.load i64 (.imm (hp + 48#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
                    have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
                    sym => fsteps; ftactic => rfl
                  rw [wp_load, Arg.val_imm] at hwp
                  obtain ⟨v, hv, hret⟩ := hwp
                  rw [wp_ret] at hret
                  dsimp only [vals, Arg.val] at hret
                  exact hret ▸ hv
                have hm1_carved := hw1_m.2; dsimp only [ExportCarvedMem] at hm1_carved
                simp only [sep_assoc] at hm1_carved
                refine ⟨h.arena, loadVal_frame hm1_carved hl_arena, ?_⟩
                refine ⟨h.arena_len, loadVal_frame hm1_carved hl_alen, ?_⟩
                refine wp_join_group (ts := [i64, i64, i64])
                  (fun (pos, n_cls, _, ()) ml2 =>
                    ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
                      n_cls.toNat ≤ pos.toNat ∧ MemInv w2 ml2) ?_ ?_
                · rintro _ ⟨pos, n_cls, _, ⟨⟩⟩ ml2 ⟨w2, hp_lo, hp_hi, hn_le, hw2⟩
                  peel_blocks
                  exact export_loop3_epilogue_wp Γ hWr32 hWr16 hb hl hsp hMin hLe hLt32
                    hcv_pos hcv_le2m hcv_le_max hvals_len hwv_len hws_len hwlen_le
                    hwstk_lt hv12_lt hv19_lo hv19_hi hp_lo hp_hi hn_le hw2 hQ
                · intro _ hJoinLoop2
                  exact export_loop2_wp Γ hNext hWr32 hb hl hLe hLt32 hcv_pos
                    hcv_le2m hvals_len hcv_le_max haren_cap haren_len haren_lt
                    hv12_lt hv19_lo hv19_hi hw1_m hQ hJoinLoop2

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
