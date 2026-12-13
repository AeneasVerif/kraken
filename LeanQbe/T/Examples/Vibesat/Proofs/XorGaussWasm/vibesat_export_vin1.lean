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
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `vibesat_export_vin1`
(`Vibesat.Proofs.XorGaussWasm.vibesat_export_vin1`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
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

private theorem bv64_add1_nat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by wnf_omega

private theorem bv64_add2_nat {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2).toNat = x.toNat + 2 := by wnf_omega

private theorem bv64_add8_nat {x : BitVec 64} (h : x.toNat + 8 < 2 ^ 64) :
    (x + 8).toNat = x.toNat + 8 := by wnf_omega

private theorem bv64_add3_add_nat {a b : BitVec 64} (h : a.toNat + 3 + b.toNat < 2 ^ 64) :
    (a + 3 + b).toNat = a.toNat + 3 + b.toNat := by wnf_omega

private c0_subexpr! exportAfterLoop1Expr from Part1.vibesat_export_vin1_body at
  [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 8, jnzF,
   letSkip 6, loadSkip 1, letSkip 1, body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF]

private c0_subexpr_slice! exportEntrySlice from Part1.vibesat_export_vin1_body at []
  cut [k at [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF, letSkip 8, jnzF,
   letSkip 6, loadSkip 1, letSkip 1, body 0, letSkip 1, jnzF,
   body 0, letSkip 1, jnzF]]

private noncomputable def exportAfterLoop1K := exportAfterLoop1Expr

private c0_subexpr! exportLoop2Sub from exportAfterLoop1Expr at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, entry]

private c0_subexpr! exportLoop3Sub from exportAfterLoop1Expr at
  [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0]

private noncomputable def exportLoop2K := exportLoop2Sub
private noncomputable def exportLoop3K := exportLoop3Sub

private c0_subexpr_slice! exportAfterLoop1Slice from exportAfterLoop1Expr at []
  cut [kLoop2 at [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, entry],
       kLoop3 at [letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, body 0]]

private c0_subexpr! exportLoopJSub from exportLoop2Sub at [to_loop 2]
private c0_subexpr! exportLoopKSub from exportLoop2Sub at [to_loop 3]
private noncomputable def exportLoopJK := exportLoopJSub
private noncomputable def exportLoopKK := exportLoopKSub

private c0_subexpr_slice! exportLoop2Slice from exportLoop2Sub at []
  cut [kLoopJ at [to_loop 2], kLoopK at [to_loop 2]]

private c0_subexpr! exportLoopPSub from exportLoop3Sub at [to_loop 2]
private noncomputable def exportLoopPK := exportLoopPSub

private c0_subexpr_slice! exportLoop3Slice from exportLoop3Sub at []
  cut [kLoopP at [to_loop 2]]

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
  generalize (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
    (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64) = v19 at *
  let v11 : BitVec 64 := h.cur_vars * 2 + 3 &&& ~~~3
  let v12 : BitVec 64 := 16384#64 + 32#64 + v11
  have hv19_lo' : v12.toNat ≤ v19.toNat := hv19_lo
  have hv19_hi' : v19.toNat ≤ memBytes.toNat := hv19_hi
  have hv11_b := vin1_align4_bounds h.cur_vars.toNat (by omega)
  rw [BitVec.ofNat_toNat] at hv11_b
  have hv11_lo : 2 * h.cur_vars.toNat ≤ v11.toNat := hv11_b.1
  have hv11_hi : v11.toNat ≤ 2 * h.cur_vars.toNat + 3 := hv11_b.2
  have hv12_eq : v12.toNat = 16416 + v11.toNat := by dsimp only [v12]; wnf_omega
  have hcur_lt_wcap : 2 * h.cur_vars.toNat < 2 ^ 61 := by omega
  have hwcap_lt64 : h.wcap.toNat < 2 ^ 61 := by omega
  refine wp_slice_opaque
    (k0 := exportLoopPK memBase (h.cur_vars * 2) v19 h.values)
    (exportLoop3Slice_eq hp memBase memBytes h.cur_vars (h.cur_vars * 2) (16384 + 32)
      v12 v19 h.values pos n_cls)
    fun kLoopP hkLoopP => ?_
  unfold exportLoop3Slice
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  let pos3 := pos
  have hp3_lo : v12.toNat ≤ pos3.toNat := hp_lo
  have hp3_hi : pos3.toNat ≤ v19.toNat := hp_hi
  have hm2_c := hw2.2
  rw [exportCarvedMem_hdr_eq] at hm2_c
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
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨w2, hp_lo, hp_hi, Nat.zero_le _, Nat.zero_le _, hw2⟩
      · rintro _ ⟨pos3, n_bins, l0, ⟨⟩⟩ ml3
          ⟨w3, hp3_lo, hp3_hi, hnb_le, hl0_le, hw3⟩ hLoop3
        peel_blocks
        have h2cv : (h.cur_vars * 2).toNat = 2 * h.cur_vars.toNat :=
          bv64_mul2_nat h.cur_vars (by omega)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := by wnf_omega
              have hl0_vals : l0.toNat < vs.values.length :=
                Nat.lt_of_lt_of_le hl0_lt
                  (by rw [hvals_len]; exact Nat.mul_le_mul_left 2 hcv_le_max)
              have hl01_eq : (l0 + 1).toNat = l0.toNat + 1 :=
                bv64_add1_nat (Nat.lt_trans (Nat.succ_lt_succ hl0_lt) (by omega))
              refine wp_join_group (ts := [i64, i64])
                (fun (pos', n_bins', ()) ml4 =>
                  ∃ w4, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                    n_bins'.toNat ≤ pos'.toNat ∧ MemInv w4 ml4) ?_ ?_
              · rintro _ ⟨pos', n_bins', ⟨⟩⟩ ml4 ⟨w4, hp4_lo, hp4_hi, hnb4_le, hw4⟩
                peel_blocks
                sym =>
                  fsteps_nogrp
                  · ftactic => omega
                  · ftactic =>
                      exact ⟨w4, hp4_lo, hp4_hi, hnb4_le, by omega, hw4⟩
              · intro _ hJoinL0
                have h2l_lt : 2 * l0.toNat < vs.watch_vec.length := by
                  rw [hwv_len]; omega
                have h2l1_lt : 2 * l0.toNat + 1 < vs.watch_vec.length := by
                  rw [hwv_len]; omega
                have h2l_bv : (l0 * 2).toNat < vs.watch_vec.length := by
                  rw [hwv_len]; wnf_omega
                have h2l1_bv : (l0 * 2 + 1).toNat < vs.watch_vec.length := by
                  rw [hwv_len]; wnf_omega
                have hw3_mem := hw3.2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      clear hw3_mem
                      have hwb := vin1_watch_bounds hl hsp hl0_lt h2l_lt h2l1_lt
                      have hwv0_eq : vs.watch_vec[(l0 * 2).toNat]'h2l_bv =
                          vs.watch_vec[2 * l0.toNat]'h2l_lt := by
                        congr 1; wnf_omega
                      have hwv1_eq : vs.watch_vec[(l0 * 2 + 1).toNat]'h2l1_bv =
                          vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt := by
                        congr 1; wnf_omega
                      let woff := (vs.watch_vec[2 * l0.toNat]'h2l_lt).toNat
                      let wsz := (vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt).toNat
                      have hw0_64 :
                          (BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat]'h2l_lt)).toNat = woff :=
                        bv_sw64_nat _
                      have hw1_64 :
                          (BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat + 1]'h2l1_lt)).toNat =
                            wsz :=
                        bv_sw64_nat _
                      have hwend_eq : (BitVec.setWidth 64 vs.watch_vec[2 * l0.toNat] +
                          BitVec.setWidth 64 vs.watch_vec[2 * l0.toNat + 1]).toNat =
                            woff + wsz := by
                        rw [bv64_add_nat _ _
                            (by rw [hw0_64, hw1_64]; exact Nat.lt_of_le_of_lt hwb (by omega)),
                          hw0_64, hw1_64]
                      dsimp +zetaDelta only
                      try rw [hwv0_eq]
                      try rw [hwv1_eq]
                      rw [hkLoopP.eq]
                      unfold exportLoopPK exportLoopPSub
                      refine wp_loop_inv (ts := [i64, i64, i64])
                        (fun (pos_p, nb_p, p, ()) ml_p =>
                          ∃ wp', v12.toNat ≤ pos_p.toNat ∧ pos_p.toNat ≤ v19.toNat ∧
                            nb_p.toNat ≤ pos_p.toNat ∧ p.toNat ≤ woff + wsz + 1 ∧ MemInv wp' ml_p)
                        (fun (_, _, p, ()) _ => woff + wsz + 1 - p.toNat) ?_ ?_
                      · intro _ hLoopP
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨w3, hp3_lo, hp3_hi, hnb_le,
                              by rw [hw0_64]; omega, hw3⟩
                      · rintro _ ⟨pos_p, nb_p, p, ⟨⟩⟩ ml_p
                          ⟨wp', hpp_lo, hpp_hi, hnbp_le, hp_le, hwp'⟩ hLoopP
                        peel_blocks
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hp_lt : p.toNat < woff + wsz := by
                                dsimp only [woff, wsz] at *; wnf_omega
                              have hp_ws : p.toNat < vs.watch_stk.length := by
                                rw [hws_len]
                                exact Nat.lt_of_lt_of_le hp_lt (Nat.le_trans hwb hwlen_le)
                              have hwp_mem := hwp'.2
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  clear hwp_mem
                                  refine wp_join_group (ts := [i64, i64, i64])
                                    (fun (pos_j, nb_j, p_j, ()) ml_j =>
                                      ∃ wj, v12.toNat ≤ pos_j.toNat ∧ pos_j.toNat ≤ v19.toNat ∧
                                        nb_j.toNat ≤ pos_j.toNat ∧ p.toNat < p_j.toNat ∧
                                        p_j.toNat ≤ woff + wsz + 1 ∧ MemInv wj ml_j) ?_ ?_
                                  · rintro _ ⟨pos_j, nb_j, p_j, ⟨⟩⟩ ml_j
                                      ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_gt, hpj_le, hwj⟩
                                    peel_blocks
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => omega
                                      · ftactic => exact ⟨wj, hpj_lo, hpj_hi, hnbj_le, hpj_le, hwj⟩
                                  · intro _ hJoinP
                                    have hp2_eq : (p + 2).toNat = p.toNat + 2 :=
                                      bv64_add2_nat (Nat.lt_trans (by omega)
                                        (by decide : 2 ^ 30 + 2 < 2 ^ 64))
                                    have hp1_eq : (p + 1).toNat = p.toNat + 1 :=
                                      bv64_add1_nat (Nat.lt_trans (by omega)
                                        (by decide : 2 ^ 30 + 1 < 2 ^ 64))
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          refine wp_join_group (ts := [i64, i64])
                                            (fun (pos_b, nb_b, ()) ml_b =>
                                              ∃ wb, v12.toNat ≤ pos_b.toNat ∧
                                                pos_b.toNat ≤ v19.toNat ∧
                                                nb_b.toNat ≤ pos_b.toNat ∧ MemInv wb ml_b) ?_ ?_
                                          · rintro _ ⟨pos_b, nb_b, ⟨⟩⟩ ml_b
                                              ⟨wb, hpb_lo, hpb_hi, hnbb_le, hwb'⟩
                                            peel_blocks
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                exact ⟨wb, hpb_lo, hpb_hi, hnbb_le,
                                                  by omega, by omega, hwb'⟩
                                          · intro _ hJoinB
                                            let l1 := BitVec.setWidth 64
                                              (vs.watch_stk[p.toNat] &&& 0x7fffffff#32)
                                            have hFailP : Q (false, 0, 0, ()) ml_p :=
                                              hQ false 0 0 ml_p (fun h => by cases h)
                                                (exportMemInv_to_region hwp')
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hl1_lt :
                                                      l1.toNat < 2 * h.cur_vars.toNat := by
                                                    dsimp only [l1] at *; wnf_omega
                                                  have hl1_vals : l1.toNat < vs.values.length :=
                                                    Nat.lt_of_lt_of_le hl1_lt
                                                      (by rw [hvals_len]
                                                          exact Nat.mul_le_mul_left 2 hcv_le_max)
                                                  have hwp_mem := hwp'.2
                                                  dsimp +zetaDelta only at hl1_vals ⊢
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => exact hFailP
                                                    · ftactic =>
                                                        clear hwp_mem
                                                        have hpp8_fit : pos_p.toNat + 8 < 2 ^ 64 :=
                                                          Nat.lt_of_le_of_lt
                                                            (Nat.add_le_add_right
                                                              (Nat.le_trans hpp_hi hv19_hi') 8)
                                                            (Nat.lt_trans
                                                              (Nat.add_lt_add_right hLt32 8)
                                                              (by decide))
                                                        have hpp8_eq :
                                                            (pos_p + 8).toNat =
                                                              pos_p.toNat + 8 :=
                                                          bv64_add8_nat hpp8_fit
                                                        have hpp4_eq :
                                                            (pos_p + 4#64).toNat =
                                                              pos_p.toNat + 4 :=
                                                          bv64_add_c_le (Nat.lt_of_le_of_lt
                                                            (Nat.add_le_add_left (by decide) _)
                                                            hpp8_fit)
                                                        have hpp8_le :
                                                            pos_p.toNat + 8 ≤ v19.toNat := by
                                                          dsimp only [v12, v11] at *; wnf_omega
                                                        have hpp0_cap :
                                                            pos_p.toNat + 4 ≤ memCap.toNat :=
                                                          Nat.le_trans (by omega)
                                                            (Nat.le_trans hv19_hi' hLe)
                                                        have hpp4_cap :
                                                            (pos_p + 4#64).toNat + 4 ≤
                                                              memCap.toNat := by
                                                          rw [hpp4_eq]
                                                          exact Nat.le_trans hpp8_le
                                                            (Nat.le_trans hv19_hi' hLe)
                                                        refine export_vg_wr32 hWr32 hpp0_cap hwp' ?_
                                                        intro wb1 mb1 hwb1
                                                        sym => fsteps_nogrp; ftactic =>
                                                          refine export_vg_wr32 hWr32 hpp4_cap
                                                            hwb1 ?_
                                                          clear hwb1
                                                          intro wb2 mb2 hwb2
                                                          have hnbp1_eq :
                                                              (nb_p + 1).toNat =
                                                                nb_p.toNat + 1 :=
                                                            bv64_add1_nat (by omega)
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              exact ⟨wb2,
                                                                Nat.le_trans hpp_lo (by omega),
                                                                by omega, by omega,
                                                                hwb2⟩
                                                    · ftactic =>
                                                        exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                              · ftactic =>
                                                  exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                              · ftactic =>
                                                  exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                                      · ftactic =>
                                          exact ⟨wp', hpp_lo, hpp_hi, hnbp_le,
                                            by omega, by omega, hwp'⟩
                          · ftactic => exact ⟨wp', hpp_lo, hpp_hi, hnbp_le, hwp'⟩
                  · ftactic => exact ⟨w3, hp3_lo, hp3_hi, hnb_le, hw3⟩
          · ftactic =>
              refine wp_join0
                (fun ml_e => ∃ we, v12.toNat ≤ pos3.toNat ∧
                  pos3.toNat ≤ v19.toNat ∧ MemInv we ml_e) ?_ ?_
              · intro _ ml_e ⟨we, he_lo, he_hi, hwe⟩
                peel_blocks
                have h16_cap : 16384 + 32 ≤ memCap.toNat := by omega
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hwe ?_
                clear hwe; intro w_0 m_0 hw_0
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr16 hWr16 (Nat.le_trans (by decide) h16_cap) hw_0 ?_
                clear hw_0; intro w_1 m_1 hw_1
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr16 hWr16 (Nat.le_trans (by decide) h16_cap) hw_1 ?_
                clear hw_1; intro w_2 m_2 hw_2
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_2 ?_
                clear hw_2; intro w_3 m_3 hw_3
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_3 ?_
                clear hw_3; intro w_4 m_4 hw_4
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_4 ?_
                clear hw_4; intro w_5 m_5 hw_5
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_5 ?_
                clear hw_5; intro w_6 m_6 hw_6
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_6 ?_
                clear hw_6; intro w_7 m_7 hw_7
                rw [wp_let_add_eq]; dsimp only [Arg.val_var, Arg.val_imm, lift2]
                refine export_vg_wr32 hWr32 (Nat.le_trans (by decide) h16_cap) hw_7 ?_
                clear hw_7; intro w_8 m_8 hw_8
                have ho_b := vin1_v559_bounds pos3.toNat (by omega) (by omega)
                rw [BitVec.ofNat_toNat] at ho_b
                let ooff : BitVec 64 := pos3 + 15 &&& ~~~15
                have ho_lo : 16384 ≤ ooff.toNat := ho_b.1
                have ho_hi : ooff.toNat ≤ pos3.toNat + 15 := ho_b.2
                have hFail8 : Q (false, 0, 0, ()) m_8 :=
                  hQ false 0 0 m_8 (fun h => by cases h)
                    (exportMemInv_to_region hw_8)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hFail8
                  · ftactic =>
                      have ho4k : ooff.toNat + 4096 < memBytes.toNat := by
                        have := Nat.le_trans he_hi hv19_hi
                        dsimp only [ooff] at *; wnf_omega
                      refine wp_join_group (ts := [i64])
                        (fun (omax0, ()) ml_o =>
                          ml_o = m_8 ∧ omax0.toNat ≤ 4194304) ?_ ?_
                      · rintro _ ⟨omax0, ⟨⟩⟩ ml_o ⟨hml_o, hom_le⟩
                        subst ml_o
                        peel_blocks
                        have hom_b := bv64_mask_bounds omax0 15#64 (by
                          rw [show (15#64 : BitVec 64).toNat = 15 from rfl]; omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact hFail8
                          · ftactic => exact hFail8
                          · ftactic =>
                              have h64 : 64 ≤ (omax0 &&& ~~~15).toNat := by wnf_omega
                              have hle_mb :
                                  ooff.toNat + (omax0 &&& ~~~15).toNat ≤
                                    memBytes.toNat := by
                                have := Nat.le_trans he_hi hv19_hi
                                have := hom_b.1
                                dsimp only [ooff] at *; wnf_omega
                              refine hQ true (BitVec.setWidth 32 ooff)
                                (BitVec.setWidth 32 (omax0 &&& ~~~15)) m_8 ?_
                                (exportMemInv_to_region hw_8)
                              intro _
                              rw [bv_sw32_nat ooff (Nat.lt_trans (by omega) hLt32),
                                bv_sw32_nat (omax0 &&& ~~~15)
                                  (Nat.lt_of_le_of_lt
                                    (Nat.le_trans hom_b.1 hom_le) (by decide))]
                              exact ⟨ho_lo, h64, hle_mb⟩
                      · intro _ hJoinOmax
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, by decide⟩
                          · ftactic => exact ⟨rfl, by dsimp only [ooff] at *; wnf_omega⟩
              · intro _ hJoinEpi
                have hFail3 : Q (false, 0, 0, ()) ml3 :=
                  hQ false 0 0 ml3 (fun h => by cases h) (exportMemInv_to_region hw3)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hFail3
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
  generalize (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3) +
    (memBytes - (16384#64 + 32#64 + (h.cur_vars * 2 + 3 &&& ~~~3))) / 3#64 &&& ~~~7#64) = v19 at *
  let v11 : BitVec 64 := h.cur_vars * 2 + 3 &&& ~~~3
  let v12 : BitVec 64 := 16384#64 + 32#64 + v11
  have hv11_b := vin1_align4_bounds h.cur_vars.toNat (by omega)
  rw [BitVec.ofNat_toNat] at hv11_b
  have hv11_lo : 2 * h.cur_vars.toNat ≤ v11.toNat := hv11_b.1
  have hv11_hi : v11.toNat ≤ 2 * h.cur_vars.toNat + 3 := hv11_b.2
  have hv12_eq : v12.toNat = 16416 + v11.toNat := by dsimp only [v12]; wnf_omega
  have hv19_lo' : v12.toNat ≤ v19.toNat := hv19_lo
  have hv19_hi' : v19.toNat ≤ memBytes.toNat := hv19_hi
  let MemInv := ExportMemInv hp h ext vs memBase memCap R
  refine wp_slice_opaque2
    (k1 := exportLoopJK (h.cur_vars * 2) h.values h.arena)
    (k2 := exportLoopKK memBase h.arena)
    (exportLoop2Slice_eq hp memBase (h.cur_vars * 2) v12 v19 h.values h.arena h.arena_len
      (outJ, ()))
    fun kLoopJ kLoopK hkLoopJ hkLoopK => ?_
  unfold exportLoop2Slice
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
        exact ⟨w1, Nat.le_refl _, hv19_lo, Nat.zero_le _, Nat.zero_le _, hw1_m⟩
  · rintro _ ⟨pos, n_cls, cref, ⟨⟩⟩ ml2
      ⟨w2, hpos_lo, hpos_hi, hn_le, hcref_le, hw2⟩ hLoop2
    peel_blocks
    have hcr3_fit : cref.toNat + 3 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt
        (Nat.le_trans hcref_le haren_len) haren_lt) 3) (by decide)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcr3 : cref.toNat + 3 ≤ h.arena_len.toNat := by wnf_omega
          have hcr_len : cref.toNat < vs.arena.length := by omega
          have hcr2_len : cref.toNat + 2 < vs.arena.length := by omega
          have hcr2_bv : (cref + 2#64).toNat < vs.arena.length := by
            rw [bv64_add_c_le (by omega)]; exact hcr2_len
          have hw2_mem := hw2.2
          sym =>
            fsteps_nogrp
            ftactic =>
              clear hw2_mem
              dsimp only
              refine export_arena_next hNext hb hl hw2 ?_
              refine wp_join_group (ts := [i64, i64])
                (fun (pos', n_cls', ()) ml3 =>
                  ∃ w3, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                    n_cls'.toNat ≤ pos'.toNat ∧ MemInv w3 ml3) ?_ ?_
              · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml3 ⟨w3, hp_lo, hp_hi, hn'_le, hw3⟩
                peel_blocks
                have hcr32 := bv_sw32_nat cref (Nat.lt_of_le_of_lt hcref_le
                  (Nat.lt_trans (Nat.lt_of_le_of_lt haren_len haren_lt) (by decide)))
                have hnxt := vin1_next_off_cast vs.arena h.arena_len.toNat
                  (BitVec.setWidth 32 cref).toNat (by rw [hcr32]; exact hcr3)
                  (Nat.lt_of_le_of_lt haren_len (Nat.lt_trans haren_lt (by decide)))
                have hnxt64 : (BitVec.setWidth 64 (BitVec.ofNat 32
                    (arenaNextOff vs.arena h.arena_len.toNat
                      (BitVec.setWidth 32 cref).toNat))).toNat =
                    arenaNextOff vs.arena h.arena_len.toNat (BitVec.setWidth 32 cref).toNat := by
                  rw [hnxt.2.2.2, BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hnxt.2.2.1
                    (Nat.lt_of_le_of_lt haren_len haren_lt)) (by decide))
                sym =>
                  fsteps_nogrp
                  · ftactic => rw [hnxt64, hcr32] at *; omega
                  · ftactic =>
                      exact ⟨w3, hp_lo, hp_hi, hn'_le, by rw [hnxt64]; exact hnxt.2.2.1, hw3⟩
              · intro _ hAfterClause
                have hcr2_eq : vs.arena[(cref + 2#64).toNat]'hcr2_bv =
                    vs.arena[cref.toNat + 2]'hcr2_len := by
                  congr 1; exact bv64_add_c_le (by omega)
                dsimp +zetaDelta only
                try rw [hcr2_eq]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      let szv := vs.arena[cref.toNat + 2]'hcr2_len
                      have hsz3 : 3 ≤ szv.toNat := by dsimp only [szv] at *; wnf_omega
                      have hsz16 : szv.toNat ≤ 16 := by dsimp only [szv] at *; wnf_omega
                      have hsz64 := bv_sw64_nat szv
                      have hcr_sz : cref.toNat + 3 + szv.toNat ≤ h.arena_len.toNat := by
                        dsimp only [szv] at *; wnf_omega
                      refine wp_join_group (ts := [.bool, i64, i64])
                        (fun _ ml_j => ml_j = ml2) ?_ ?_
                      · rintro _ ⟨sat, ucnt, _, ⟨⟩⟩ ml_j hml_j
                        subst ml_j
                        peel_blocks
                        refine wp_join_group (ts := [i64, i64])
                          (fun (pos', n_cls', ()) ml_a =>
                            ∃ w3, v12.toNat ≤ pos'.toNat ∧ pos'.toNat ≤ v19.toNat ∧
                              n_cls'.toNat ≤ pos'.toNat ∧ MemInv w3 ml_a) ?_ ?_
                        · rintro _ ⟨pos', n_cls', ⟨⟩⟩ ml_a h_a
                          peel_blocks
                          sym =>
                            fsteps_nogrp
                            ftactic => exact h_a
                        · intro _ hJoinSat
                          have hFail2 : Q (false, 0, 0, ()) ml2 :=
                            hQ false 0 0 ml2 (fun h => by cases h)
                              (exportMemInv_to_region hw2)
                          let need : BitVec 64 :=
                            (2 + BitVec.setWidth 64 (vs.arena[cref.toNat + 2]'hcr2_len)) * 4
                          have hneed_eq : need.toNat = (2 + szv.toNat) * 4 := by
                            change ((2#64 + BitVec.setWidth 64 szv) * 4).toNat =
                              (2 + szv.toNat) * 4
                            have ha2 : (2#64 + BitVec.setWidth 64 szv).toNat = szv.toNat + 2 := by
                              rw [BitVec.add_comm 2#64 _, bv64_add_c_le (by rw [hsz64]; omega),
                                hsz64]
                            rw [bv64_mul4_nat _ (by rw [ha2]; omega), ha2]; omega
                          have hpos_fit : pos.toNat + need.toNat < 2 ^ 64 := by
                            have := Nat.le_trans hpos_hi hv19_hi'
                            rw [hneed_eq]; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                            · ftactic => exact hFail2
                            · ftactic =>
                                have hvin_le : pos.toNat + (2 + szv.toNat) * 4 ≤ v19.toNat := by
                                  dsimp only [v12, v11, szv] at *; wnf_omega
                                have hpos0_cap : pos.toNat + 4 ≤ memCap.toNat := by
                                  have := Nat.le_trans hv19_hi' hLe; omega
                                have hpos4_cap : (pos + 4#64).toNat + 4 ≤ memCap.toNat := by
                                  rw [bv64_add_c_le (by omega)]
                                  have := Nat.le_trans hv19_hi' hLe; omega
                                refine export_vg_wr32 hWr32 hpos0_cap hw2 ?_
                                intro w2a m2a hw2a
                                sym => fsteps_nogrp; ftactic =>
                                  refine export_vg_wr32 hWr32 hpos4_cap hw2a ?_
                                  clear hw2a
                                  intro w2b m2b hw2b
                                  rw [hkLoopK.eq]
                                  unfold exportLoopKK exportLoopKSub
                                  refine wp_loop_inv (ts := [i64])
                                    (fun (k, ()) ml_k => ∃ wk, k.toNat ≤ szv.toNat ∧ MemInv wk ml_k)
                                    (fun (k, ()) _ => szv.toNat - k.toNat) ?_ ?_
                                  · intro _ hLoopK
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact ⟨w2b, Nat.zero_le _, hw2b⟩
                                  · rintro _ ⟨k, ⟨⟩⟩ ml_k ⟨wk, hk_le, hwk⟩ hLoopK
                                    peel_blocks
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hk_lt : k.toNat < szv.toNat := ‹_›
                                          have hk1_eq : (k + 1).toNat = k.toNat + 1 :=
                                            bv64_add1_nat (by omega)
                                          have hk_ar_lt :
                                              (cref + 3 + k).toNat < vs.arena.length := by
                                            rw [bv64_add3_add_nat (by omega)]; omega
                                          have hwk_mem := hwk.2
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              clear hwk_mem
                                              have hpos8_eq : (pos + 8#64).toNat =
                                                  pos.toNat + 8 := bv64_add_c_le (by omega)
                                              have hk4_eq : (k * 4#64).toNat = 4 * k.toNat := by
                                                change (k * 4).toNat = 4 * k.toNat
                                                rw [bv64_mul4_nat k (by omega)]; omega
                                              have hoff : (pos + 8#64 + k * 4#64).toNat + 4 ≤
                                                  memCap.toNat := by
                                                rw [bv64_add_nat (pos + 8#64) (k * 4#64)
                                                    (by rw [hpos8_eq, hk4_eq]; omega),
                                                  hpos8_eq, hk4_eq]
                                                have := Nat.le_trans hv19_hi' hLe; omega
                                              refine export_vg_wr32 hWr32 hoff hwk ?_
                                              intro wk' mk' hwk'
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => omega
                                                · ftactic =>
                                                    exact ⟨wk', by omega, hwk'⟩
                                      · ftactic =>
                                          have hpn : (pos + (2 + BitVec.setWidth 64
                                              (vs.arena[cref.toNat + 2]'hcr2_len)) * 4).toNat =
                                            pos.toNat + (2 + szv.toNat) * 4 := by
                                            rw [← hneed_eq]
                                            exact bv64_add_nat pos need hpos_fit
                                          have hn1 : (n_cls + 1).toNat = n_cls.toNat + 1 :=
                                            bv64_add1_nat (Nat.lt_of_le_of_lt
                                              (Nat.add_le_add_right
                                                (Nat.le_trans hn_le
                                                  (Nat.le_trans hpos_hi hv19_hi')) 1)
                                              (Nat.lt_trans (Nat.add_lt_add_right hLt32 1)
                                                (by decide)))
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact ⟨wk,
                                                Nat.le_trans hpos_lo (by omega),
                                                by omega, by omega, hwk⟩
                            · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                            · ftactic => exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩
                      · intro _ hJoinJ
                        rw [hkLoopJ.eq]
                        unfold exportLoopJK exportLoopJSub
                        refine wp_loop_inv (ts := [i64, i64])
                          (fun (_, j, ()) ml_j => ml_j = ml2 ∧ j.toNat ≤ szv.toNat)
                          (fun (_, j, ()) _ => szv.toNat - j.toNat) ?_ ?_
                        · intro _ hLoopJ
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, Nat.zero_le _⟩
                        · rintro _ ⟨ucnt, j, ⟨⟩⟩ ml_j ⟨hml_j, hj_le⟩ hLoopJ
                          subst ml_j
                          peel_blocks
                          have h2cv : (h.cur_vars * 2).toNat = 2 * h.cur_vars.toNat :=
                            bv64_mul2_nat h.cur_vars (by omega)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hj_lt : j.toNat < szv.toNat := ‹_›
                                have hj1_eq : (j + 1).toNat = j.toNat + 1 :=
                                  bv64_add1_nat (by omega)
                                have hj_ar_lt : (cref + 3 + j).toNat < vs.arena.length := by
                                  rw [bv64_add3_add_nat (by omega)]; omega
                                have hw2_mem := hw2.2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rfl
                                  · ftactic => rfl
                                  · ftactic =>
                                      clear hw2_mem
                                      refine wp_join_group (ts := [i64])
                                        (fun _ ml_u => ml_u = ml2) ?_ ?_
                                      · rintro _ ⟨uc', ⟨⟩⟩ ml_u hml_u
                                        subst hml_u
                                        peel_blocks
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => omega
                                          · ftactic =>
                                              exact ⟨rfl, by omega⟩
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
      · ftactic =>
          exact ⟨w2, hpos_lo, hpos_hi, hn_le, hw2⟩


/-- WP soundness proof for `vibesat_export_vin1` against `vibesatExportVin1Spec`. -/
public theorem vibesat_export_vin1_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    (hWr16 : Γ.Has "vg_wr16" vgWr16Spec) :
    ∀ a m Q X, vibesatExportVin1Spec a m Q X →
      Func.wp Γ Part1.vibesat_export_vin1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, ⟨⟩⟩ m Q X
    ⟨F0, h, ext, vs, memCap, R, hm6, hb, hl, hsp, hMin, hLe, hLt32, hm, hQ⟩
  have hFail0 : Q (false, 0, 0, ()) m := hQ false 0 0 m (fun hc => by cases hc) hm
  obtain ⟨wmem0, hw0⟩ := exportMemInv_of_region hm
  clear hm
  have hm_hdr := hw0.2
  rw [exportCarvedMem_hdr_eq] at hm_hdr
  refine FC.Ext.func_wp_eq (exportEntrySlice_eq hp memBase memBytes) ?_
  refine wp_slice_opaque (k0 := exportAfterLoop1K hp memBase memBytes) rfl fun kNext hkNext => ?_
  unfold exportEntrySlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic =>
        clear hm_hdr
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
          dsimp only [v12, v11] at *; wnf_omega
        have hv19_b := vin1_v19_bounds v12 memBytes (by omega) (by omega)
        have hv19_lo : v12.toNat ≤ v19.toNat := hv19_b.1
        have hv19_hi : v19.toNat ≤ memBytes.toNat := hv19_b.2
        have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
        have hcv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
        let MemInv := ExportMemInv hp h ext vs memBase memCap R
        refine wp_loop_inv (ts := [i64])
          (fun (vi, _) ml => ∃ w, vi.toNat ≤ 2 * h.cur_vars.toNat ∧ MemInv w ml)
          (fun (vi, _) _ => 2 * h.cur_vars.toNat - vi.toNat) ?_ ?_
        · intro _ hLoop1a
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨wmem0, Nat.zero_le _, hw0⟩
        · rintro _ ⟨vi, ⟨⟩⟩ ml ⟨w, hvi_le, hw_m⟩ hLoop1a
          peel_blocks
          have h2cv : (h.cur_vars * 2).toNat = 2 * h.cur_vars.toNat :=
            bv64_mul2_nat h.cur_vars (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvi_lt : vi.toNat < 2 * h.cur_vars.toNat := by omega
                have hvi_vals : vi.toNat < vs.values.length :=
                  Nat.lt_of_lt_of_le hvi_lt
                    (by rw [hvals_len]; exact Nat.mul_le_mul_left 2 hcv_le_max)
                have hvi_off : (16384#64 + 32#64 + vi).toNat = 16416 + vi.toNat := by
                  rw [bv64_add_nat (16384#64 + 32#64) vi (by
                      rw [show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl]; omega),
                    show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl]
                have hvi_mem : (16384#64 + 32#64 + vi).toNat < w.length := by
                  rw [hvi_off, hw_m.1]; omega
                have hw_len : w.length < 2 ^ 64 := by rw [hw_m.1]; exact memCap.isLt
                have hw_mem := hw_m.2
                sym =>
                  fsteps_nogrp
                  · ftactic => wnf_omega
                  · ftactic =>
                      rename_i m' pk hpk hpk_len hm'
                      exact ⟨pk, by wnf_omega, hpk_len.trans hw_m.1, by fperm hm'⟩
            · ftactic =>
                refine wp_loop_inv (ts := [i64])
                  (fun (vi1, _) ml1 => ∃ w1, vi1.toNat ≤ v11.toNat ∧ MemInv w1 ml1)
                  (fun (vi1, _) _ => v11.toNat - vi1.toNat) ?_ ?_
                · intro _ hLoop1b
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨w, by omega, hw_m⟩
                · rintro _ ⟨vi1, ⟨⟩⟩ ml1 ⟨w1, hvi1_le, hw1_m⟩ hLoop1b
                  peel_blocks
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hvi1_lt : vi1.toNat < v11.toNat := by dsimp only [v11] at *; wnf_omega
                        have hvi1_off : (16384#64 + 32#64 + vi1).toNat = 16416 + vi1.toNat := by
                          rw [bv64_add_nat (16384#64 + 32#64) vi1 (by
                              rw [show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl]
                              omega),
                            show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl]
                        have hvi1_mem : (16384#64 + 32#64 + vi1).toNat < w1.length := by
                          rw [hvi1_off, hw1_m.1]; omega
                        have hw1_len : w1.length < 2 ^ 64 := by rw [hw1_m.1]; exact memCap.isLt
                        have hw1_mem := hw1_m.2
                        sym =>
                          fsteps_nogrp
                          · ftactic => wnf_omega
                          · ftactic =>
                              rename_i m1' pk hpk hpk_len hm1'
                              exact ⟨pk, by wnf_omega,
                                hpk_len.trans hw1_m.1, by fperm hm1'⟩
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
                        have hw1_mem := hw1_m.2
                        rw [exportCarvedMem_hdr_eq] at hw1_mem
                        rw [hkNext.eq]
                        unfold exportAfterLoop1K
                        refine wp_slice_opaque2
                          (k1 := exportLoop2K hp memBase (h.cur_vars * 2) v12 v19 h.values)
                          (k2 := exportLoop3K hp memBase memBytes h.cur_vars (h.cur_vars * 2)
                            (16384 + 32) v12 v19 h.values)
                          (exportAfterLoop1Slice_eq hp memBase memBytes h.cur_vars
                            (h.cur_vars * 2) (16384 + 32) v12 v19 h.values)
                          fun kLoop2 kLoop3 hkLoop2 hkLoop3 => ?_
                        unfold exportAfterLoop1Slice
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            clear hw1_mem
                            refine wp_join_group (ts := [i64, i64, i64])
                              (fun (pos, n_cls, _, ()) ml2 =>
                                ∃ w2, v12.toNat ≤ pos.toNat ∧ pos.toNat ≤ v19.toNat ∧
                                  n_cls.toNat ≤ pos.toNat ∧ MemInv w2 ml2) ?_ ?_
                            · rintro _ ⟨pos, n_cls, _, ⟨⟩⟩ ml2 ⟨w2, hp_lo, hp_hi, hn_le, hw2⟩
                              peel_blocks
                              rw [hkLoop3.eq]
                              unfold exportLoop3K
                              exact export_loop3_epilogue_wp Γ hWr32 hWr16 hb hl hsp hMin hLe hLt32
                                hcv_pos hcv_le2m hcv_le_max hvals_len hwv_len hws_len hwlen_le
                                hwstk_lt hv12_lt hv19_lo hv19_hi hp_lo hp_hi hn_le hw2 hQ
                            · intro _ hJoinLoop2
                              rw [hkLoop2.eq]
                              unfold exportLoop2K
                              exact export_loop2_wp Γ hNext hWr32 hb hl hLe hLt32 hcv_pos
                                hcv_le2m hvals_len hcv_le_max haren_cap haren_len haren_lt
                                hv12_lt hv19_lo hv19_hi hw1_m hQ hJoinLoop2

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
