/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_unpermute_model
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_unpermute_model` (`Proofs.Extend.kissat_unpermute_model`)
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Src.Extend

public theorem kissat_unpermute_model_wp (Γ : Env) :
    ∀ xs m Q X, unpermuteModelSpec xs m Q X →
      Func.wp Γ kissat_unpermute_model_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vals, ext, R, hok, hm, hQ⟩
  have hmv := hok.mv_bound
  have hec := hok.ec_bound
  have hel := hok.el_le
  have hvl := hok.vals_len
  have hex := hok.ext_len
  unfold Func.wp kissat_unpermute_model_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ vals m rfl hm
    · ftactic => exact hQ vals m rfl hm
    · ftactic => exact hQ vals m rfl hm
    · ftactic => exact hQ vals m rfl hm
    · ftactic =>
        have hlen_pos : 0 < h.extend_len.toNat := by
          have hne : h.extend_len ≠ 0#64 := by assumption
          exact Nat.pos_of_ne_zero fun hz => hne (by apply BitVec.eq_of_toNat_eq; exact hz)
        have h0_lt : 0 < ext.length := by rw [hex]; omega
        let mv_bv : BitVec 64 := (ext[0] &&& extPermMask).setWidth 64
        have hmv_eq : mv_bv.toNat = (ext[0 / 4] &&& 0x1FFFFFFF#32).toNat % 2 ^ 64 := by
          have hlt := bv32_and_perm_lt ext[0]
          dsimp only [mv_bv, extPermMask]
          rw [bv_setWidth_toNat _ (by decide)]
          simp only [Nat.zero_div]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hmv_to : mv_bv.toNat ≤ h.max_vars.toNat := by
          have h1 : ¬ h.max_vars.toNat < (ext[0 / 4] &&& 0x1FFFFFFF#32).toNat % 2 ^ 64 := by
            assumption
          omega
        have h1mv_le_len : 1 + mv_bv.toNat ≤ h.extend_len.toNat := by
          have h1 : ¬ h.extend_len.toNat <
              ((1 : BitVec 64).toNat + (ext[0 / 4] &&& 0x1FFFFFFF#32).toNat) % 2 ^ 64 := by
            assumption
          have hlt := bv32_and_perm_lt ext[0]
          simp only [Nat.zero_div] at h1
          have h1_eq : (1 : BitVec 64).toNat = 1 := rfl
          rw [h1_eq, Nat.mod_eq_of_lt (by omega : 1 + (ext[0] &&& 0x1FFFFFFF#32).toNat < 2 ^ 64)]
            at h1
          rw [hmv_eq]; simp only [Nat.zero_div]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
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
                have he_lt : e.toNat < mv_bv.toNat := hmv_eq ▸ by assumption
                have he1 : (e + 1#64).toNat = e.toNat + 1 := by bv_omega
                have h1e_lt : (1#64 + e).toNat < ext.length := by rw [hex]; bv_omega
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
                        rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hvl1, hvl,
                          bv64_shl1_or1_toNat (by omega)]
                        omega
                      sym =>
                        fsteps
                        · ftactic => bv_omega
                        · ftactic =>
                            refine ⟨by bv_omega, vals1.set ((e <<< 1 ||| 1#64).toNat / 1) pv,
                              by simp [hvl1], by framecalc⟩
                    · intro J2 hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hiv_lt : (ext[(1#64 + e).toNat]'h1e_lt).toNat <
                                h.max_vars.toNat := by
                              have h1 :
                                  (ext[(1 + e.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                    rw [hex]; bv_omega)).toNat % 2 ^ 64 < h.max_vars.toNat := by
                                assumption
                              have hidx : (1 + e.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                  (1#64 + e).toNat := by bv_omega
                              simp only [hidx] at h1
                              have hlt := (ext[(1#64 + e).toNat]'h1e_lt).isLt
                              rw [Nat.mod_eq_of_lt (by omega)] at h1
                              exact h1
                            have hiv2 :
                                ((ext[(1#64 + e).toNat]'h1e_lt).setWidth 64 <<<
                                  (1 : Nat)).toNat < vals1.length := by
                              rw [hvl1, hvl, bv64_shl1_toNat (by
                                rw [bv_setWidth_toNat _ (by decide)]; omega),
                                bv_setWidth_toNat _ (by decide)]
                              omega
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
                            have he2_lt : e2.toNat < mv_bv.toNat := hmv_eq ▸ by assumption
                            have he2_1 : (e2 + 1#64).toNat = e2.toNat + 1 := by bv_omega
                            have he2_or1 : ((e2 <<< (1#64).toNat) ||| 1#64).toNat <
                                vals2.length := by
                              rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hvl2, hvl,
                                bv64_shl1_or1_toNat (by omega)]
                              omega
                            have he2_shl : (e2 <<< (1#64).toNat).toNat < vals2.length := by
                              rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hvl2, hvl,
                                bv64_shl1_toNat (by omega)]
                              omega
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
                                    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hvl2a, hvl,
                                      bv64_shl1_or1_toNat (by omega)]
                                    omega
                                  sym =>
                                    fsteps
                                    · ftactic => bv_omega
                                    · ftactic =>
                                        refine ⟨by bv_omega,
                                          vals2a.set ((e2 <<< 1 ||| 1#64).toNat / 1)
                                            (nv.setWidth 8),
                                          by simp [hvl2a], by framecalc⟩
                                · intro J3 hJ3
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                        refine ⟨vals2.set ((e2 <<< 1).toNat / 1)
                                          (vals2[(e2 <<< 1 ||| 1#64).toNat / 1]'(by
                                            simp only [show (1#64 : BitVec 64).toNat = 1 from rfl]
                                              at he2_or1
                                            omega)),
                                          by simp [hvl2], by framecalc⟩
                                    · ftactic =>
                                        refine ⟨vals2.set ((e2 <<< 1).toNat / 1)
                                          (vals2[(e2 <<< 1 ||| 1#64).toNat / 1]'(by
                                            simp only [show (1#64 : BitVec 64).toNat = 1 from rfl]
                                              at he2_or1
                                            omega)),
                                          by simp [hvl2], by framecalc⟩
                        · ftactic =>
                            sym =>
                              fsteps
                              ftactic => exact hQ vals2 m2 hvl2 hm2

end LeanQbe.T.Examples.Kissat.Proofs.Extend
