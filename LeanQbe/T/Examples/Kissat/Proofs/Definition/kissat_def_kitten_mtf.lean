/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_mtf`
(`Proofs.Definition.kissat_def_kitten_mtf`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def MtfKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4200 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv) ∨ 4224 + 5 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem mtfKeep_eq_hdr {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {val : BitVec 32} (heq : scr' = scra.set idx val)
    (hidx : (4200 ≤ idx ∧ idx < 4204) ∨
      idx = 16800 / 4 ∨ idx = 16804 / 4 ∨ idx = 16808 / 4 ∨ idx = 16812 / 4)
    (hk : MtfKeep scr0 mv scra) :
    MtfKeep scr0 mv scr' :=
  heq ▸ ⟨by simp [hk.1], fun i hi hor => by
    rw [List.getElem?_set_ne (by rcases hidx with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl <;> omega)]
    exact hk.2 i hi hor⟩

private theorem mtfKeep_eq_q {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} (k : Nat)
    {x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat val)
    (hmv : mv.toNat ≤ 8192) (hk_bd : 2 ≤ k ∧ k ≤ 4) (hx : x.toNat < mv.toNat)
    (hk : MtfKeep scr0 mv.toNat scra) :
    MtfKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun i hi hor => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ i := by
    rw [fa1_k6_off_add mv x hmv (by omega) (by omega)]
    have h1 : 2 * mv.toNat ≤ k * mv.toNat := Nat.mul_le_mul_right mv.toNat hk_bd.1
    have h2 : k * mv.toNat ≤ 4 * mv.toNat := Nat.mul_le_mul_right mv.toNat hk_bd.2
    omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 i hi hor

/-- FrameCalc WP soundness proof of `kissat_def_kitten_mtf` against `defKittenMtfSpec`. -/
public theorem kissat_def_kitten_mtf_wp (Γ : Env) :
    ∀ a m Q X, defKittenMtfSpec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4192 : 4192 < scr.length := by omega
  let mv := scr[4214]'h4214
  let nv := scr[4192]'h4192
  have hmv_eq : (scr[fkhMaxV]?.getD 0#32) = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_mtf_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        have hv_lt : v.toNat < nv.toNat := by
          have hnot : ¬ scr[16768 / 4].toNat ≤ v.toNat := by assumption
          change ¬ nv.toNat ≤ v.toNat at hnot; omega
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ scr[16856 / 4].toNat < scr[16768 / 4].toNat := by assumption
          change ¬ mv.toNat < nv.toNat at hnot; omega
        have hqp_v : (4224#32 + 2#32 * mv + v).toNat = 4224 + 2 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 2) hmv_hi (by decide) (by omega)
        have hqn_v : (4224#32 + 3#32 * mv + v).toNat = 4224 + 3 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 3) hmv_hi (by decide) (by omega)
        have hqs_v : (4224#32 + 4#32 * mv + v).toNat = 4224 + 4 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 4) hmv_hi (by decide) (by omega)
        let invM : Mem 64 → Prop := fun mj => ∃ scrj : List (BitVec 32),
          MtfKeep scr mv.toNat scrj ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj
        refine wp_join0 invM ?_ ?_
        · rintro _ mj ⟨scrj, hkj, hmj⟩
          have hlj : scrj.length = scr.length := hkj.1
          have hqs_lt : (4224#32 + 4#32 * mv + v).toNat < scrj.length := by
            rw [hlj, hqs_v]; omega
          sym =>
            fsteps
            ftactic =>
              have hkeep : MtfKeep scr mv.toNat _ :=
                mtfKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                  (mtfKeep_eq_q 4 (by assumption) hmv_hi ⟨by decide, by decide⟩ (by omega)
                    (mtfKeep_eq_hdr (by assumption) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hkj))
              refine hQ _ _ hkeep.1 (fun idx hi hor => ?_) (by framecalc)
              rw [hmv_eq] at hor; exact hkeep.2 idx hi hor
        · intro J0 hJ0
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hqp_lt : (4224#32 + 2#32 * mv + v).toNat < scr.length := by
                  rw [hqp_v]; omega
                have hqn_lt : (4224#32 + 3#32 * mv + v).toNat < scr.length := by
                  rw [hqn_v]; omega
                let pv := scr[(4224#32 + 2#32 * mv + v).toNat]'hqp_lt
                let nx := scr[(4224#32 + 3#32 * mv + v).toNat]'hqn_lt
                refine wp_join0 invM ?_ ?_
                · rintro _ m1 ⟨scr1, hk1, hm1⟩
                  have hl1 : scr1.length = scr.length := hk1.1
                  refine wp_join0 invM ?_ ?_
                  · rintro _ m2 ⟨scr2, hk2, hm2⟩
                    have hl2 : scr2.length = scr.length := hk2.1
                    have h4201 : 4201 < scr2.length := by omega
                    let ol := scr2[4201]'h4201
                    have hqp2 : (4224#32 + 2#32 * mv + v).toNat < scr2.length := by
                      rw [hl2, hqp_v]; omega
                    have hqn2 : (4224#32 + 3#32 * mv + v).toNat < scr2.length := by
                      rw [hl2, hqn_v]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join0 invM ?_ ?_
                        · rintro _ m3 ⟨scr3, hk3, hm3⟩
                          have hl3 : scr3.length = scr.length := hk3.1
                          sym =>
                            fsteps
                            ftactic =>
                              exact ⟨_, mtfKeep_eq_hdr (by assumption)
                                (Or.inr (Or.inr (Or.inl rfl))) hk3, by framecalc⟩
                        · intro J3 hJ3
                          sym =>
                            fsteps
                            · ftactic =>
                                have hol_lt : ol.toNat < nv.toNat := by assumption
                                have hqn_ol : (4224#32 + 3#32 * mv + ol).toNat =
                                    4224 + 3 * mv.toNat + ol.toNat :=
                                  fa1_k6_off_add mv ol (k := 3) hmv_hi (by decide) (by omega)
                                refine ⟨_, ?_, by framecalc⟩
                                refine mtfKeep_eq_q 3 (by assumption) hmv_hi ⟨by decide, by decide⟩
                                  (Nat.lt_of_lt_of_le hol_lt hnv_le) ?_
                                refine mtfKeep_eq_q 3 (by assumption) hmv_hi ⟨by decide, by decide⟩
                                  (by omega) ?_
                                exact mtfKeep_eq_q 2 (by assumption) hmv_hi ⟨by decide, by decide⟩
                                  (by omega) hk2
                            · ftactic =>
                                refine ⟨_, ?_, by framecalc⟩
                                refine mtfKeep_eq_hdr (by assumption) (Or.inr (Or.inl rfl)) ?_
                                refine mtfKeep_eq_q 3 (by assumption) hmv_hi ⟨by decide, by decide⟩
                                  (by omega) ?_
                                exact mtfKeep_eq_q 2 (by assumption) hmv_hi ⟨by decide, by decide⟩
                                  (by omega) hk2
                  · intro J2 hJ2
                    sym =>
                      fsteps
                      · ftactic =>
                          have hhc : scr[(4224 + 3 % 2 ^ 32 * mv.toNat + v.toNat) % 2 ^ 32].toNat <
                              scr[16768 / 4].toNat := by assumption
                          have hidx_eq : (4224 + 3 % 2 ^ 32 * mv.toNat + v.toNat) % 2 ^ 32 =
                              (4224#32 + 3#32 * mv + v).toNat := by
                            rw [hqn_v]; apply Nat.mod_eq_of_lt; omega
                          have hnx_lt : nx.toNat < nv.toNat := by
                            have hget : scr[(4224 + 3 % 2 ^ 32 * mv.toNat + v.toNat) % 2 ^ 32]'(by
                                rw [hidx_eq]; exact hqn_lt) = nx := by
                              rw [← Option.some_inj,
                                ← List.getElem?_eq_getElem (by rw [hidx_eq]; exact hqn_lt),
                                hidx_eq, List.getElem?_eq_getElem hqn_lt]
                            rw [hget] at hhc; exact hhc
                          have hqp_nx : (4224#32 + 2#32 * mv + nx).toNat =
                              4224 + 2 * mv.toNat + nx.toNat :=
                            fa1_k6_off_add mv nx (k := 2) hmv_hi (by decide) (by omega)
                          exact ⟨_, mtfKeep_eq_q 2 (by assumption) hmv_hi ⟨by decide, by decide⟩
                            (Nat.lt_of_lt_of_le hnx_lt hnv_le) hk1, by framecalc⟩
                      · ftactic =>
                          exact ⟨_, mtfKeep_eq_hdr (by assumption)
                            (Or.inr (Or.inr (Or.inl rfl))) hk1, by framecalc⟩
                · intro J1 hJ1
                  sym =>
                    fsteps
                    · ftactic =>
                        have hhc : scr[(4224 + 2 % 2 ^ 32 * mv.toNat + v.toNat) % 2 ^ 32].toNat <
                            scr[16768 / 4].toNat := by assumption
                        have hidx_eq : (4224 + 2 % 2 ^ 32 * mv.toNat + v.toNat) % 2 ^ 32 =
                            (4224#32 + 2#32 * mv + v).toNat := by
                          rw [hqp_v]; apply Nat.mod_eq_of_lt; omega
                        have hpv_lt : pv.toNat < nv.toNat := by
                          have hget : scr[(4224 + 2 % 2 ^ 32 * mv.toNat + v.toNat) % 2 ^ 32]'(by
                              rw [hidx_eq]; exact hqp_lt) = pv := by
                            rw [← Option.some_inj,
                              ← List.getElem?_eq_getElem (by rw [hidx_eq]; exact hqp_lt),
                              hidx_eq, List.getElem?_eq_getElem hqp_lt]
                          rw [hget] at hhc; exact hhc
                        have hqn_pv : (4224#32 + 3#32 * mv + pv).toNat =
                            4224 + 3 * mv.toNat + pv.toNat :=
                          fa1_k6_off_add mv pv (k := 3) hmv_hi (by decide) (by omega)
                        exact ⟨_, mtfKeep_eq_q 3 (by assumption) hmv_hi ⟨by decide, by decide⟩
                          (Nat.lt_of_lt_of_le hpv_lt hnv_le) ⟨rfl, fun _ _ _ => rfl⟩,
                          by framecalc⟩
                    · ftactic =>
                        exact ⟨_, mtfKeep_eq_hdr (by assumption) (Or.inr (Or.inl rfl))
                          ⟨rfl, fun _ _ _ => rfl⟩, by framecalc⟩
            · ftactic => exact ⟨scr, ⟨rfl, fun _ _ _ => rfl⟩, hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition