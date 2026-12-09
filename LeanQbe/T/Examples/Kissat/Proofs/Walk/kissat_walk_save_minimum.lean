/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_save_minimum
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_save_minimum` (`Proofs.Walk.kissat_walk_save_minimum`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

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

public theorem kissat_walk_save_minimum_wp (Γ : Env) :
    ∀ a m Q X, walkSaveMinSpec a m Q X →
      Func.wp Γ kissat_walk_save_minimum_body a m Q X := by
  rintro ⟨hp, best_pos, trail_ok, ⟨⟩⟩ m Q X ⟨h, vs, R, hmx, hlen, hm, hQ⟩
  have hmx_u := hmx; unfold dimacsBound at hmx_u
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hph_len : vs.phases.length = h.max_vars.toNat := hlen .phases (by decide)
  have hwb_len : vs.walk_best.length = h.max_vars.toNat := hlen .walk_best (by decide)
  have hws_len : vs.wsort.length = 2 * h.max_vars.toNat := hlen .wsort (by decide)
  simp only [walkSaveMinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine hQ vs.phases vs.walk_best m rfl rfl ?_
        simp only [walkSaveMinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
        exact hm
    · ftactic =>
        refine hQ vs.phases vs.walk_best m rfl rfl ?_
        simp only [walkSaveMinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
        exact hm
    · ftactic =>
        have hcv_pos : 0 < h.cur_vars.toNat := by
          have hne : h.cur_vars ≠ 0 := by assumption
          exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := by omega
        have hlim_le : ((h.cur_vars >>> (2 : Nat)) + 1#64).toNat ≤ h.max_vars.toNat := by
          have hsh : (h.cur_vars >>> (2 : Nat)).toNat = h.cur_vars.toNat / 4 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
          omega
        refine wp_join_group (fun _ mF =>
            ∃ wb1, wb1.length = vs.walk_best.length ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.phases vs.phases ⋆
                array (t := i8) h.walk_best wb1 ⋆ array (t := i32) h.wsort vs.wsort ⋆ R) mF)
          (fun _ _ mF ⟨wb1, hwb1, hmF⟩ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_loop_inv
                  (Inv := fun (v, ()) mL =>
                    ∃ phL, phL.length = vs.phases.length ∧ v.toNat ≤ h.cur_vars.toNat ∧
                      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                        array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.phases phL ⋆
                        array (t := i8) h.walk_best wb1 ⋆
                        array (t := i32) h.wsort vs.wsort ⋆ R) mL)
                  (μ := fun (v, ()) _ => h.cur_vars.toNat - v.toNat)
                  (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨vs.phases, rfl, Nat.zero_le _, hmF⟩)
                  (fun _ ⟨v, ⟨⟩⟩ mL ⟨phL, hphL, hv_le, hmL⟩ ih => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hv_lt : v.toNat < h.cur_vars.toNat := by assumption
                          have hv2_vals : (v <<< (1 : Nat)).toNat < vs.values.length := by
                            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                              Nat.mod_eq_of_lt (by omega)]
                            omega
                          have hv_fl : v.toNat < vs.flags.length := by omega
                          have hv_wb : v.toNat < wb1.length := by omega
                          have hv_ph : v.toNat < phL.length := by omega
                          refine wp_join0 (fun mJ =>
                                  ∃ phJ, phJ.length = vs.phases.length ∧
                                    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                                      array (t := i32) h.flags vs.flags ⋆
                                      array (t := i8) h.phases phJ ⋆
                                      array (t := i8) h.walk_best wb1 ⋆
                                      array (t := i32) h.wsort vs.wsort ⋆ R) mJ)
                                (fun _ mJ ⟨phJ, hphJ, hmJ⟩ => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hv1 : (v + 1 : BitVec 64).toNat = v.toNat + 1 :=
                                          bv64_add1_lt hv_lt (by omega)
                                        rw [hv1]; omega
                                    · ftactic =>
                                        have hv1 : (v + 1 : BitVec 64).toNat = v.toNat + 1 :=
                                          bv64_add1_lt hv_lt (by omega)
                                        exact ⟨phJ, hphJ, by rw [hv1]; omega, hmJ⟩)
                                (fun _ _ => by
                                  have h2v_eq_nat : (v <<< (1 : Nat)) =
                                      BitVec.ofNat 64 (2 * v.toNat) := by
                                    apply BitVec.eq_of_toNat_eq
                                    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
                                      Nat.shiftLeft_eq]
                                    rw [Nat.pow_one, Nat.mul_comm v.toNat 2]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [h2v_eq_nat]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_join0 (fun mK =>
                                                ∃ phK, phK.length = vs.phases.length ∧
                                                  (Eq (h.At hp) ⋆
                                                    array (t := i8) h.values vs.values ⋆
                                                    array (t := i32) h.flags vs.flags ⋆
                                                    array (t := i8) h.phases phK ⋆
                                                    array (t := i8) h.walk_best wb1 ⋆
                                                    array (t := i32) h.wsort vs.wsort ⋆ R) mK)
                                              (fun _ mK ⟨phK, hphK, hmK⟩ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic => exact ⟨phK, hphK, hmK⟩)
                                              (fun _ _ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      refine ⟨phL.set v.toNat wb1[v.toNat],
                                                        by simp [hphL], by framecalc⟩
                                                  · ftactic => exact ⟨phL, hphL, hmL⟩)
                                        · ftactic => exact ⟨phL, hphL, hmL⟩
                                        · ftactic => exact ⟨phL, hphL, hmL⟩)
                      · ftactic =>
                          refine hQ phL wb1 mL hphL hwb1 ?_
                          simp only [walkSaveMinArrs, ArrSet.cons, ArrSet.nil,
                            arrset_simp, sep_emp]
                          framecalc using hmL))
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group
                    (fun (lim, ()) m0 => m0 = m ∧ lim.toNat ≤ h.max_vars.toNat)
                    (fun _ ⟨lim, ⟨⟩⟩ _ ⟨rfl, hlim⟩ => by
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_loop_inv
                            (Inv := fun (k, ()) mL =>
                              ∃ wbL, wbL.length = vs.walk_best.length ∧ k.toNat ≤ lim.toNat ∧
                                (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                                  array (t := i32) h.flags vs.flags ⋆
                                  array (t := i8) h.phases vs.phases ⋆
                                  array (t := i8) h.walk_best wbL ⋆
                                  array (t := i32) h.wsort vs.wsort ⋆ R) mL)
                            (μ := fun (k, ()) _ => lim.toNat - k.toNat)
                            (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨vs.walk_best, rfl, Nat.zero_le _, by framecalc using hm⟩)
                            (fun _ ⟨k, ⟨⟩⟩ mL ⟨wbL, hwbL, hk_le, hmL⟩ ih => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hk_lt : k.toNat < lim.toNat := by assumption
                                    have hk_ws : k.toNat < vs.wsort.length := by omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join0 (fun mJ =>
                                            ∃ wbJ, wbJ.length = vs.walk_best.length ∧
                                              (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                                                array (t := i32) h.flags vs.flags ⋆
                                                array (t := i8) h.phases vs.phases ⋆
                                                array (t := i8) h.walk_best wbJ ⋆
                                                array (t := i32) h.wsort vs.wsort ⋆ R) mJ)
                                          (fun _ mJ ⟨wbJ, hwbJ, hmJ⟩ => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hk1 : (k + 1 : BitVec 64).toNat =
                                                      k.toNat + 1 :=
                                                    bv64_add1_lt hk_lt (by omega)
                                                  rw [hk1]; omega
                                              · ftactic =>
                                                  have hk1 : (k + 1 : BitVec 64).toNat =
                                                      k.toNat + 1 :=
                                                    bv64_add1_lt hk_lt (by omega)
                                                  exact ⟨wbJ, hwbJ, by rw [hk1]; omega, hmJ⟩)
                                          (fun _ _ => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hbv_lt : vs.wsort[k.toNat].toNat <
                                                      wbL.length := by omega
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine wp_join_group
                                                        (fun _ m2 =>
                                                          (Eq (h.At hp) ⋆
                                                            array (t := i8) h.values vs.values ⋆
                                                            array (t := i32) h.flags vs.flags ⋆
                                                            array (t := i8) h.phases vs.phases ⋆
                                                            array (t := i8) h.walk_best wbL ⋆
                                                            array (t := i32) h.wsort vs.wsort ⋆ R)
                                                            m2)
                                                        (fun _ ⟨nv, ⟨⟩⟩ m2 hm2 => by
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              exact ⟨wbL.set
                                                                vs.wsort[k.toNat].toNat
                                                                (nv.setWidth 8), by simp [hwbL],
                                                                by framecalc⟩)
                                                        (fun _ _ => by
                                                          sym =>
                                                            fsteps_nogrp <;> ftactic => framecalc)
                                              · ftactic => exact ⟨wbL, hwbL, by framecalc⟩)
                                · ftactic => exact ⟨wbL, hwbL, hmL⟩))
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨rfl, hlim_le⟩
                        · ftactic => exact ⟨rfl, by omega⟩)
              · ftactic => exact ⟨vs.walk_best, rfl, by framecalc using hm⟩
              · ftactic => exact ⟨vs.walk_best, rfl, by framecalc using hm⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Walk
