/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_unpermute_model` (`Proofs.Extend.kissat_unpermute_model`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem two_mul_lt_of_lt {a b : Nat} (h : a < b) : 2 * a < 2 * b :=
  Nat.mul_lt_mul_of_pos_left h (by decide)

private theorem two_mul_add1_lt_of_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * a + 2 ≤ 2 * b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

private theorem lt63_of_lt30 {a : Nat} (h : a < 2 ^ 30) : a < 2 ^ 63 :=
  Nat.lt_trans h (by decide)

public theorem kissat_unpermute_model_wp (Γ : Env) :
    ∀ xs m Q X, unpermuteModelSpec xs m Q X →
      Func.wp Γ kissat_unpermute_model_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, ext, R, hok, hm, hQ⟩
  have hmv := hok.mv_bound
  have hec := hok.ec_bound
  have hel := hok.el_le
  have hvl := hok.vals_len
  have hex := hok.ext_len
  dsimp only [Func.wp, kissat_unpermute_model_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ vals m rfl hm
    · ftactic => exact hQ vals m rfl hm
    · ftactic => exact hQ vals m rfl hm
    · ftactic => exact hQ vals m rfl hm
    · ftactic =>
        have hlen_pos : 0 < h.extend_len.toNat :=
          Nat.pos_of_ne_zero fun h0 =>
            (by assumption : h.extend_len ≠ 0#64) (BitVec.eq_of_toNat_eq h0)
        have h0_lt : 0 < ext.length := hex ▸ Nat.lt_of_lt_of_le hlen_pos hel
        let mv_bv : BitVec 64 := (ext[0] &&& extPermMask).setWidth 64
        have hmv_eq : mv_bv.toNat = (ext[0 / 4] &&& 0x1FFFFFFF#32).toNat % 2 ^ 64 := by
          dsimp only [mv_bv, extPermMask]; exact BitVec.toNat_setWidth ..
        have hmv_to : mv_bv.toNat ≤ h.max_vars.toNat := by
          have hnot : ¬ h.max_vars.toNat < (ext[0 / 4] &&& 0x1FFFFFFF#32).toNat % 2 ^ 64 := by
            assumption
          rw [hmv_eq]; exact Nat.le_of_not_lt hnot
        have hmv_30 : mv_bv.toNat < 2 ^ 30 := Nat.lt_of_le_of_lt hmv_to hmv
        have h1mv_toNat : (1#64 + mv_bv).toNat = 1 + mv_bv.toNat :=
          bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_left hmv_30 1) (by decide))
        have h1mv_le_len : 1 + mv_bv.toNat ≤ h.extend_len.toNat := by
          have hnot : ¬ h.extend_len.toNat <
              (1#64 + (ext[0 / 4] &&& 0x1FFFFFFF#32).setWidth 64).toNat := by assumption
          have hle := Nat.le_of_not_lt hnot
          change (1#64 + mv_bv).toNat ≤ h.extend_len.toNat at hle
          rwa [h1mv_toNat] at hle
        refine wp_loop_inv (ts := [i64])
          (fun (e, ()) m1 =>
            e.toNat ≤ mv_bv.toNat ∧
            ∃ vals1 : List (BitVec 8), vals1.length = vals.length ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.values vals1 ⋆
                array (t := i32) h.extend_stk ext ⋆ R) m1)
          (fun (e, ()) _ => mv_bv.toNat - e.toNat)
          ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic => exact ⟨Nat.zero_le _, vals, rfl, hm⟩
        · intro J ⟨e, ⟨⟩⟩ m1 ⟨hele, vals1, hvl1, hm1⟩ ih1
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have he_lt : e.toNat < mv_bv.toNat := by
                  rw [hmv_eq]; assumption
                have he_mv : e.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le he_lt hmv_to
                have he_30 : e.toNat < 2 ^ 30 := Nat.lt_trans he_mv hmv
                have he1 : (e + 1#64).toNat = e.toNat + 1 := bv64_add1_toNat_lt he_lt
                have h1e_toNat : (1#64 + e).toNat = 1 + e.toNat :=
                  bv64_add_toNat (Nat.lt_trans (Nat.add_lt_add_left he_30 1) (by decide))
                have h1e_lt : (1#64 + e).toNat < ext.length := by
                  rw [h1e_toNat, hex]
                  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left he_lt 1)
                    (Nat.le_trans h1mv_le_len hel)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i8])
                      (fun _ m2 =>
                        (Eq (h.At hp) ⋆ array (t := i8) h.values vals1 ⋆
                          array (t := i32) h.extend_stk ext ⋆ R) m2)
                      ?_ ?_
                    · rintro J2 ⟨pv, ⟨⟩⟩ m2 hm2
                      have he_or1 : ((e <<< (1#64).toNat) ||| 1#64).toNat < vals1.length := by
                        rw [show (1#64 : BitVec 64).toNat = 1 from rfl,
                          bv64_shl1_or1_toNat (lt63_of_lt30 he_30), hvl1, hvl]
                        exact two_mul_add1_lt_of_lt he_mv
                      sym =>
                        fsteps
                        · ftactic =>
                            change mv_bv.toNat - (e + 1#64).toNat < mv_bv.toNat - e.toNat
                            rw [he1]; exact Nat.sub_lt_sub_left he_lt (Nat.lt_succ_self _)
                        · ftactic =>
                            refine ⟨by
                                change (e + 1#64).toNat ≤ mv_bv.toNat
                                rw [he1]; exact Nat.succ_le_of_lt he_lt,
                              vals1.set ((e <<< 1 ||| 1#64).toNat / 1) pv,
                              by simp [hvl1], by framecalc⟩
                    · intro J2 hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h1e_idx : ((1#64 + e) * 4#64).toNat / 4 = (1#64 + e).toNat := by
                              have h1e_30 : (1#64 + e).toNat < 2 ^ 30 :=
                                Nat.lt_trans (hex ▸ h1e_lt) hec
                              have hmul : (1#64 + e).toNat * 4 < 2 ^ 64 :=
                                Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h1e_30 (by decide))
                                  (by decide)
                              rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                                Nat.mod_eq_of_lt hmul, Nat.mul_div_cancel _ (by decide)]
                            have hiv_lt : (ext[(1#64 + e).toNat]'h1e_lt).toNat <
                                h.max_vars.toNat := by
                              have hcond :
                                  (ext[((1#64 + e) * 4#64).toNat / 4]'(by
                                    rw [h1e_idx]; exact h1e_lt)).toNat % 2 ^ 64 <
                                    h.max_vars.toNat := by assumption
                              simp only [h1e_idx] at hcond
                              rwa [Nat.mod_eq_of_lt (Nat.lt_trans
                                (ext[(1#64 + e).toNat]'h1e_lt).isLt (by decide))] at hcond
                            have hiv2 :
                                ((ext[(1#64 + e).toNat]'h1e_lt).setWidth 64 <<<
                                  (1 : Nat)).toNat < vals1.length := by
                              rw [bv64_shl1_lt63_toNat (by
                                  rw [Common.bv32_setWidth64_toNat]
                                  exact lt63_of_lt30 (Nat.lt_trans hiv_lt hmv)),
                                Common.bv32_setWidth64_toNat, hvl1, hvl]
                              exact two_mul_lt_of_lt hiv_lt
                            sym =>
                              fsteps
                              all_goals ftactic => exact hm1
                        · ftactic =>
                            sym =>
                              fsteps
                              ftactic => exact hm1
            · ftactic =>
                sym =>
                  fsteps
                  ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (fun (e2, ()) m2 =>
                        e2.toNat ≤ mv_bv.toNat ∧
                        ∃ vals2 : List (BitVec 8), vals2.length = vals.length ∧
                          (Eq (h.At hp) ⋆ array (t := i8) h.values vals2 ⋆
                            array (t := i32) h.extend_stk ext ⋆ R) m2)
                      (fun (e2, ()) _ => mv_bv.toNat - e2.toNat)
                      ?_ ?_
                    · intro J2 hJ2
                      sym =>
                        fsteps
                        ftactic => exact ⟨Nat.zero_le _, vals1, hvl1, hm1⟩
                    · intro J2 ⟨e2, ⟨⟩⟩ m2 ⟨he2le, vals2, hvl2, hm2⟩ ih2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have he2_lt : e2.toNat < mv_bv.toNat := by
                              rw [hmv_eq]; assumption
                            have he2_mv : e2.toNat < h.max_vars.toNat :=
                              Nat.lt_of_lt_of_le he2_lt hmv_to
                            have he2_30 : e2.toNat < 2 ^ 30 := Nat.lt_trans he2_mv hmv
                            have he2_1 : (e2 + 1#64).toNat = e2.toNat + 1 :=
                              bv64_add1_toNat_lt he2_lt
                            have he2_or1 : ((e2 <<< (1#64).toNat) ||| 1#64).toNat <
                                vals2.length := by
                              rw [show (1#64 : BitVec 64).toNat = 1 from rfl,
                                bv64_shl1_or1_toNat (lt63_of_lt30 he2_30), hvl2, hvl]
                              exact two_mul_add1_lt_of_lt he2_mv
                            have he2_shl : (e2 <<< (1#64).toNat).toNat < vals2.length := by
                              rw [show (1#64 : BitVec 64).toNat = 1 from rfl,
                                bv64_shl1_lt63_toNat (lt63_of_lt30 he2_30), hvl2, hvl]
                              exact two_mul_lt_of_lt he2_mv
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_group (ts := [i32])
                                  (fun _ m3 =>
                                    ∃ vals2a : List (BitVec 8), vals2a.length = vals.length ∧
                                      (Eq (h.At hp) ⋆ array (t := i8) h.values vals2a ⋆
                                        array (t := i32) h.extend_stk ext ⋆ R) m3)
                                  ?_ ?_
                                · rintro J3 ⟨nv, ⟨⟩⟩ m3 ⟨vals2a, hvl2a, hm3⟩
                                  have he2_or1a : ((e2 <<< (1#64).toNat) ||| 1#64).toNat <
                                      vals2a.length := by
                                    rw [show (1#64 : BitVec 64).toNat = 1 from rfl,
                                      bv64_shl1_or1_toNat (lt63_of_lt30 he2_30), hvl2a, hvl]
                                    exact two_mul_add1_lt_of_lt he2_mv
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                        change mv_bv.toNat - (e2 + 1#64).toNat <
                                          mv_bv.toNat - e2.toNat
                                        rw [he2_1]
                                        exact Nat.sub_lt_sub_left he2_lt (Nat.lt_succ_self _)
                                    · ftactic =>
                                        refine ⟨by
                                            change (e2 + 1#64).toNat ≤ mv_bv.toNat
                                            rw [he2_1]; exact Nat.succ_le_of_lt he2_lt,
                                          vals2a.set ((e2 <<< 1 ||| 1#64).toNat / 1)
                                            (nv.setWidth 8),
                                          by simp [hvl2a], by framecalc⟩
                                · intro J3 hJ3
                                  have he2_or1_div1 : ((e2 <<< 1 ||| 1#64).toNat / 1) <
                                      vals2.length := by
                                    rw [Nat.div_one]; exact he2_or1
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                        refine ⟨vals2.set ((e2 <<< 1).toNat / 1)
                                          (vals2[(e2 <<< 1 ||| 1#64).toNat / 1]'he2_or1_div1),
                                          by simp [hvl2], by framecalc⟩
                                    · ftactic =>
                                        refine ⟨vals2.set ((e2 <<< 1).toNat / 1)
                                          (vals2[(e2 <<< 1 ||| 1#64).toNat / 1]'he2_or1_div1),
                                          by simp [hvl2], by framecalc⟩
                        · ftactic =>
                            sym =>
                              fsteps
                              ftactic => exact hQ vals2 m2 hvl2 hm2

end LeanQbe.T.Examples.Kissat.Proofs.Extend
