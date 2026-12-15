/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_init_values` (`Proofs.Walk.kissat_walk_init_values`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private theorem nat_two_mul_or_one {n : Nat} (hn : n < 2 ^ 29) : (2 * n ||| 1) = 2 * n + 1 := by
  have h := lit_neg_shl64 (r := BitVec.ofNat 64 n) (by
    unfold dimacsBound; simp only [BitVec.toNat_ofNat]; omega)
  rwa [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm n 2,
    show (1#32 : BitVec 32).toNat = 1 from rfl] at h

public theorem kissat_walk_init_values_wp (Γ : Env) :
    ∀ a m Q X, walkInitValuesSpec a m Q X →
      Func.wp Γ kissat_walk_init_values_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, hmx, hlen, hm, hQ⟩
  have hmx_u := hmx; unfold dimacsBound at hmx_u
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hph_len : vs.phases.length = h.max_vars.toNat := hlen .phases (by decide)
  have hpt_len : vs.phases_target.length = h.max_vars.toNat := hlen .phases_target (by decide)
  have hwv_len : vs.walk_vals.length = 2 * h.max_vars.toNat := hlen .walk_vals (by decide)
  have hwb_len : vs.walk_best.length = h.max_vars.toNat := hlen .walk_best (by decide)
  have htrc_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  simp only [walkInitValsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group
        (fun (cv, ()) m0 => m0 = m ∧ cv.toNat ≤ h.max_vars.toNat)
        (fun _ ⟨cv, ⟨⟩⟩ m0 ⟨hm0, hcv_le⟩ => by
          rw [hm0]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv
                (Inv := fun (v, ()) mL =>
                  ∃ wvL wbL, wvL.length = vs.walk_vals.length ∧ wbL.length = vs.walk_best.length ∧
                    v.toNat ≤ cv.toNat ∧
                    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                      array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.phases vs.phases ⋆
                      array (t := i8) h.phases_target vs.phases_target ⋆
                      array (t := i8) h.walk_vals wvL ⋆ array (t := i8) h.walk_best wbL ⋆
                      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R) mL)
                (μ := fun (v, ()) _ => cv.toNat - v.toNat)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨vs.walk_vals, vs.walk_best, rfl, rfl, Nat.zero_le _, ?_⟩
                      fperm hm)
                (fun _ ⟨v, ⟨⟩⟩ mL ⟨wvL, wbL, hwvL, hwbL, hvle, hmL⟩ ih => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hv_lt : v.toNat < cv.toNat := by assumption
                        have h2v : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
                          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                            Nat.mod_eq_of_lt (by omega)]
                          omega
                        have hv2_vals : (v <<< (1 : Nat)).toNat < vs.values.length := by omega
                        have hv2_bv : (v <<< (1#64 : BitVec 64)).toNat < vs.values.length := by
                          change (v <<< (1#64 : BitVec 64).toNat).toNat < _
                          simp only [BitVec.toNat_ofNat]
                          rw [show (1 % 2 ^ 64 : Nat) = 1 from rfl, h2v]
                          omega
                        have hv2_div : (v <<< (1 : Nat)).toNat / 1 < vs.values.length := by omega
                        have hv2_bv_div :
                            (v <<< (1#64 : BitVec 64)).toNat / 1 < vs.values.length := by
                          rw [Nat.div_one]; exact hv2_bv
                        have hv_fl : v.toNat < vs.flags.length := by omega
                        have hv_ph : v.toNat < vs.phases.length := by omega
                        have hv_pt : v.toNat < vs.phases_target.length := by omega
                        have h2v_wv : 2 * v.toNat < wvL.length := by omega
                        have h2v1_wv : (2 * v.toNat ||| 1) < wvL.length := by
                          rw [nat_two_mul_or_one (by omega)]; omega
                        have hv_wb : v.toNat < wbL.length := by omega
                        have h2v_eq_nat : (v <<< (1 : Nat)) = BitVec.ofNat 64 (2 * v.toNat) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
                          rw [Nat.pow_one, Nat.mul_comm v.toNat 2]
                        rw [h2v_eq_nat]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (fun _ m1 => m1 = mL) ?_ ?_
                            · rintro _ ⟨p, ⟨⟩⟩ m1 hm1
                              rw [hm1]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [h2v_eq_nat]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_group (fun _ m2 =>
                                          (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                                            array (t := i32) h.flags vs.flags ⋆
                                            array (t := i8) h.phases vs.phases ⋆
                                            array (t := i8) h.phases_target vs.phases_target ⋆
                                            array (t := i8) h.walk_vals
                                              (wvL.set (2 * v.toNat) p) ⋆
                                            array (t := i8) h.walk_best wbL ⋆
                                            array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ R) m2)
                                        (fun _ ⟨nv, ⟨⟩⟩ m2 hm2 => by
                                          have h2v1_eq : (v <<< (1 : Nat) ||| (1 : BitVec 64)) =
                                              BitVec.ofNat 64 (2 * v.toNat + 1) := by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [BitVec.toNat_or, h2v,
                                              show (1 : BitVec 64).toNat = 1 from rfl,
                                              nat_two_mul_or_one (by omega), BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]
                                          rw [h2v1_eq]
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hv1 :
                                                    (v + 1 : BitVec 64).toNat = v.toNat + 1 :=
                                                  bv64_add1_lt hv_lt (by omega)
                                                rw [hv1]; omega
                                            · ftactic =>
                                                have hv1 :
                                                    (v + 1 : BitVec 64).toNat = v.toNat + 1 :=
                                                  bv64_add1_lt hv_lt (by omega)
                                                rename_i pk1 _ hpk1 _ _ pk2 _ hpk2 hm'
                                                exact ⟨pk1, pk2, hpk1.trans (by simp [hwvL]),
                                                  hpk2.trans hwbL, by rw [hv1]; omega,
                                                  by fperm hm'⟩)
                                        (fun _ _ => by
                                          sym =>
                                            fsteps_nogrp <;> ftactic =>
                                              rename_i pk_h _ hm' _ _; rw [pk_h] at hm'; fperm hm')
                            · intro _ _
                              sym =>
                                fsteps_nogrp
                                · ftactic => rfl
                                · ftactic =>
                                    refine wp_join_group (fun _ m1 => m1 = mL)
                                      (fun _ _ m1 hm1 => by
                                        rw [hm1]; sym => fsteps_nogrp; ftactic => rfl)
                                      (fun _ _ => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine wp_join_group (fun _ m1 => m1 = mL)
                                                (fun _ _ m1 hm1 => by
                                                  rw [hm1]
                                                  refine wp_join_group (fun _ m2 => m2 = mL)
                                                    (fun _ _ m2 hm2 => by
                                                      rw [hm2]; sym => fsteps_nogrp; ftactic => rfl)
                                                    (fun _ _ => by
                                                      sym => fsteps_nogrp <;> ftactic => rfl))
                                                (fun _ _ => by
                                                  sym => fsteps_nogrp <;> ftactic => rfl)
                                          · ftactic => rfl)
                    · ftactic =>
                        have h2cv : (cv <<< (1 : Nat)).toNat = 2 * cv.toNat := by
                          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                            Nat.mod_eq_of_lt (by omega)]
                          omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_loop_inv
                              (Inv := fun (l, ()) m2 =>
                                ∃ trcL, trcL.length = vs.tarjan_reach.length ∧
                                  l.toNat ≤ 2 * cv.toNat ∧
                                  (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                                    array (t := i32) h.flags vs.flags ⋆
                                    array (t := i8) h.phases vs.phases ⋆
                                    array (t := i8) h.phases_target vs.phases_target ⋆
                                    array (t := i8) h.walk_vals wvL ⋆
                                    array (t := i8) h.walk_best wbL ⋆
                                    array (t := i32) h.tarjan_reach trcL ⋆ R) m2)
                              (μ := fun (l, ()) _ => 2 * cv.toNat - l.toNat)
                              (fun _ _ => by
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨vs.tarjan_reach, rfl, Nat.zero_le _, hmL⟩)
                              (fun _ ⟨l, ⟨⟩⟩ m2 ⟨trcL, htrcL, hl_le, hm2⟩ ih2 => by
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hl_lt : l.toNat < 2 * cv.toNat := by assumption
                                      have hl1 : (l + 1 : BitVec 64).toNat = l.toNat + 1 :=
                                        bv64_add1_lt hl_lt (by omega)
                                      rw [hl1]; omega
                                  · ftactic =>
                                      have hl_lt : l.toNat < 2 * cv.toNat := by assumption
                                      have hl1 : (l + 1 : BitVec 64).toNat = l.toNat + 1 :=
                                        bv64_add1_lt hl_lt (by omega)
                                      rename_i pk _ hpk hm'
                                      exact ⟨pk, hpk.trans htrcL,
                                        by rw [hl1]; omega, by fperm hm'⟩
                                  · ftactic =>
                                      refine hQ wvL wbL trcL m2 hwvL hwbL htrcL ?_
                                      simp only [walkInitValsArrs, ArrSet.cons, ArrSet.nil,
                                        arrset_simp, sep_emp]
                                      fperm hm2)))
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, Nat.le_refl _⟩
            · ftactic => exact ⟨rfl, by omega⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
