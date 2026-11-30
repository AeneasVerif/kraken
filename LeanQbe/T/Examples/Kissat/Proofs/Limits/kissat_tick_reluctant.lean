/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_tick_reluctant
public import LeanQbe.T.Examples.Kissat.Proofs.Limits.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_tick_reluctant` (`Proofs.Limits.kissat_tick_reluctant`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Limits

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits

private theorem fullHdr_rel_wait_overwrite (h : FullHdr) (w1 w2 t u v : BitVec 64) :
    ((((h.set_rel_wait w1).set_rel_trigger t).set_rel_wait w2).set_rel_u u).set_rel_v v =
      (((h.set_rel_trigger t).set_rel_wait w2).set_rel_u u).set_rel_v v := by
  unfold FullHdr.set_rel_wait FullHdr.set_rel_trigger FullHdr.set_rel_u FullHdr.set_rel_v
  rfl

private theorem fullHdr_rel_wait_self (h : FullHdr) :
    (if 0#64 < h.rel_wait then h.set_rel_wait (h.rel_wait - 1#64) else h).rel_wait =
      if 0#64 < h.rel_wait then h.rel_wait - 1#64 else h.rel_wait := by
  by_cases hw : 0#64 < h.rel_wait
  · simp only [hw, ↓reduceIte]; unfold FullHdr.set_rel_wait; rfl
  · simp only [hw, ↓reduceIte]

public theorem kissat_tick_reluctant_wp (_Γ : Env) :
    ∀ a m Q X, tickReluctantSpec a m Q X →
      Func.wp _Γ kissat_tick_reluctant_body a m Q X := by
  intro (hp, ()) m Q X ⟨h, R, hm, hQ⟩
  have hQw : False ∨
      ∀ m', (Eq ((tickReluctantHdr h).At hp) ⋆ R) m' → Q () m' := Or.inr hQ
  clear hQ
  unfold Func.wp kissat_tick_reluctant_body
  sym =>
    fsteps_nogrp
    · ftactic => (
        rcases hQw with hF | hQ
        · exact hF.elim
        have hst : h.stable = 0#64 := by assumption
        apply hQ m
        simpa [tickReluctantHdr, hst] using hm)
    · ftactic => (
        rcases hQw with hF | hQ
        · exact hF.elim
        have hpr : h.rel_period = 0#64 := by assumption
        apply hQ m
        simpa [tickReluctantHdr, hpr] using hm)
    · ftactic => (
        rcases hQw with hF | hQ
        · exact hF.elim
        have htr : h.rel_trigger ≠ 0#64 := by assumption
        apply hQ m
        simpa [tickReluctantHdr, htr] using hm)
    · ftactic => (
        have hst : h.stable ≠ 0#64 := by assumption
        have hpr : h.rel_period ≠ 0#64 := by assumption
        have htr : h.rel_trigger = 0#64 := by assumption
        let w1 := if 0#64 < h.rel_wait then h.rel_wait - 1#64 else h.rel_wait
        let h1 := if 0#64 < h.rel_wait then h.set_rel_wait w1 else h
        refine wp_join_group (ts := []) (fun _ ml => (Eq (h1.At hp) ⋆ R) ml) ?_ ?_
        · rintro _ ⟨⟩ ml1 hm1
          rw [Blocks.get_here]
          have h1wait : h1.rel_wait = w1 := by
            by_cases hw : 0#64 < h.rel_wait
            · simp only [h1, hw, ↓reduceIte]; unfold FullHdr.set_rel_wait; rfl
            · simp only [h1, w1, hw, ↓reduceIte]
          sym =>
            fsteps_nogrp
            · ftactic => (
                rcases hQw with hF | hQ
                · exact hF.elim
                have hw1_pos : (0#64 : BitVec 64).toNat < h1.rel_wait.toNat := by assumption
                have hw1_pos' : 0#64 < w1 := by rw [← h1wait]; exact hw1_pos
                have hwait_pos : 0#64 < h.rel_wait := by
                  by_cases hw : 0#64 < h.rel_wait
                  · exact hw
                  · simp [w1, hw] at hw1_pos'
                have hh1 : h1 = h.set_rel_wait w1 := by simp [h1, hwait_pos]
                apply hQ ml1
                simpa [tickReluctantHdr, hst, hpr, htr, w1, hw1_pos', ← hh1] using hm1)
            · ftactic => (
                have hw1_le : ¬ (0#64 : BitVec 64).toNat < h1.rel_wait.toNat := by assumption
                have hw1_nlt : ¬ (0#64 < w1) := by rw [← h1wait]; exact hw1_le
                let u0 := if h.rel_u = 0#64 ∨ h.rel_v = 0#64 then 1#64 else h.rel_u
                let v0 := if h.rel_u = 0#64 ∨ h.rel_v = 0#64 then 1#64 else h.rel_v
                have hu1 : h1.rel_u = h.rel_u := by
                  by_cases hw : 0#64 < h.rel_wait
                  · simp only [h1, hw, ↓reduceIte]; unfold FullHdr.set_rel_wait; rfl
                  · simp only [h1, hw, ↓reduceIte]
                have hv1 : h1.rel_v = h.rel_v := by
                  by_cases hw : 0#64 < h.rel_wait
                  · simp only [h1, hw, ↓reduceIte]; unfold FullHdr.set_rel_wait; rfl
                  · simp only [h1, hw, ↓reduceIte]
                have hp1 : h1.rel_period = h.rel_period := by
                  by_cases hw : 0#64 < h.rel_wait
                  · simp only [h1, hw, ↓reduceIte]; unfold FullHdr.set_rel_wait; rfl
                  · simp only [h1, hw, ↓reduceIte]
                have hl1 : h1.rel_limit = h.rel_limit := by
                  by_cases hw : 0#64 < h.rel_wait
                  · simp only [h1, hw, ↓reduceIte]; unfold FullHdr.set_rel_wait; rfl
                  · simp only [h1, hw, ↓reduceIte]
                refine wp_join_group (ts := [i64, i64])
                  (fun (u, v, ()) ml2 => ml2 = ml1 ∧ u = u0 ∧ v = v0) ?_ ?_
                · rintro _ ⟨u, v, ⟨⟩⟩ ml2 ⟨hml2, rfl, rfl⟩
                  rw [Blocks.get_here]; dsimp only
                  let step :=
                    if (u0 &&& (0#64 - u0)) = v0 then (u0 + 1#64, 1#64) else (u0, v0 <<< 1)
                  refine wp_join_group (ts := [i64, i64])
                    (fun (u', v', ()) ml3 => ml3 = ml2 ∧ u' = step.1 ∧ v' = step.2) ?_ ?_
                  · rintro _ ⟨u', v', ⟨⟩⟩ ml3 ⟨hml3, rfl, rfl⟩
                    rw [Blocks.get_here]; dsimp only
                    let lim30 : BitVec 64 := 1#64 <<< 30
                    let clamp1 :=
                      if step.2 = 0#64 ∨ lim30 < step.2 ∨ lim30 < h.rel_period then
                        (1#64, 1#64)
                      else
                        step
                    refine wp_join_group (ts := [i64, i64])
                      (fun (uc, vc, ()) ml4 => ml4 = ml3 ∧ uc = clamp1.1 ∧ vc = clamp1.2) ?_ ?_
                    · rintro _ ⟨uc, vc, ⟨⟩⟩ ml4 ⟨hml4, rfl, rfl⟩
                      rw [Blocks.get_here]; dsimp only
                      let wait0 := clamp1.2 * h.rel_period
                      let res :=
                        if 0#64 < h.rel_limit ∧ h.rel_limit < wait0 then
                          (1#64, 1#64, h.rel_period)
                        else
                          (clamp1.1, clamp1.2, wait0)
                      sym =>
                        fsteps_nogrp
                        ftactic => (
                          refine wp_join_group (ts := [i64, i64, i64])
                            (fun (uf, vf, wf, ()) ml5 =>
                              ml5 = ml4 ∧ uf = res.1 ∧ vf = res.2.1 ∧ wf = res.2.2) ?_ ?_
                          · rintro _ ⟨uf, vf, wf, ⟨⟩⟩ ml5 ⟨hml5, rfl, rfl, rfl⟩
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              ftactic => (
                                rcases hQw with hF | hQ
                                · exact hF.elim
                                refine hQ _ ?_
                                have heq_hdr :
                                    (((h1.set_rel_trigger 1#64).set_rel_wait res.2.2).set_rel_u
                                      res.1).set_rel_v res.2.1 = tickReluctantHdr h := by
                                  unfold tickReluctantHdr
                                  rw [ite_eq_right_iff.mpr (by
                                    intro hc; rcases hc with h1c | h2c | h3c <;> contradiction)]
                                  dsimp only [w1] at hw1_nlt
                                  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt hw1_nlt)]
                                  dsimp only [h1]
                                  split
                                  · exact fullHdr_rel_wait_overwrite h w1 res.2.2 1#64 res.1 res.2.1
                                  · rfl
                                rw [← heq_hdr]
                                rw [hp1, hml5, hml4, hml3, hml2] at *
                                assumption)
                          · intro _ hJoinRes
                            sym =>
                              fsteps_nogrp
                              · ftactic => (
                                  have hlim_pos : 0#64 < h.rel_limit := BitVec.lt_def.mpr
                                    (by
                                      rw [← hl1]
                                      exact (by assumption :
                                        BitVec.toNat (0 : BitVec 64) < h1.rel_limit.toNat))
                                  have hw_gt : h.rel_limit < wait0 := BitVec.lt_def.mpr (by
                                    dsimp only [wait0]
                                    rw [← hl1, ← hp1, BitVec.toNat_mul]
                                    exact (by assumption :
                                      h1.rel_limit.toNat <
                                        clamp1.2.toNat * h1.rel_period.toNat % 2 ^ 64))
                                  refine ⟨rfl, ?_⟩
                                  simp [res, hlim_pos, hw_gt, hp1])
                              · ftactic => (
                                  have hw_le : ¬ (h.rel_limit < wait0) := fun hlt =>
                                    (by assumption : ¬ h1.rel_limit.toNat <
                                      clamp1.2.toNat * h1.rel_period.toNat % 2 ^ 64)
                                    (by
                                      rw [hl1, hp1, ← BitVec.toNat_mul]
                                      exact BitVec.lt_def.mp hlt)
                                  refine ⟨rfl, ?_⟩
                                  simp [res, hw_le, wait0, hp1])
                              · ftactic => (
                                  have hlim_z : ¬ (0#64 < h.rel_limit) := fun hlt =>
                                    (by assumption : ¬ (0#64 : BitVec 64).toNat <
                                      h1.rel_limit.toNat)
                                    (by rw [hl1]; exact BitVec.lt_def.mp hlt)
                                  refine ⟨rfl, ?_⟩
                                  simp [res, hlim_z, wait0, hp1]))
                    · intro _ hJoinClamp
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            have hvz : step.2 = 0#64 := by assumption
                            refine ⟨rfl, ?_⟩; simp [clamp1, hvz])
                        · ftactic => (
                            have hvb : lim30 < step.2 := BitVec.lt_def.mpr (by assumption)
                            refine ⟨rfl, ?_⟩
                            simp [clamp1, hvb])
                        · ftactic => (
                            have hpb : lim30 < h.rel_period := BitVec.lt_def.mpr
                              (by rw [← hp1]; exact (by assumption : _))
                            refine ⟨rfl, ?_⟩
                            simp [clamp1, hpb])
                        · ftactic => (
                            have hvz : step.2 ≠ 0#64 := by assumption
                            have hvb : ¬ (lim30 < step.2) := fun hlt =>
                              (by assumption : ¬ (1 <<< OfNat.ofNat 30 : BitVec 64).toNat <
                                step.2.toNat) (BitVec.lt_def.mp hlt)
                            have hpb : ¬ (lim30 < h.rel_period) := fun hlt =>
                              (by assumption : ¬ (1 <<< OfNat.ofNat 30 : BitVec 64).toNat <
                                h1.rel_period.toNat)
                              (by rw [hp1]; exact BitVec.lt_def.mp hlt)
                            refine ⟨rfl, ?_⟩
                            simp [clamp1, hvz, hvb, hpb])
                  · intro _ hJoinStep
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                          refine ⟨rfl, ?_⟩
                          dsimp only [step]
                          split <;> first
                            | exact ⟨rfl, rfl⟩
                            | exact absurd (by assumption : (u0 &&& (0#64 - u0)) = v0)
                                (by assumption))
                      · ftactic => (
                          refine ⟨rfl, ?_⟩
                          dsimp only [step]
                          split <;> first
                            | exact absurd (by assumption : (u0 &&& (0#64 - u0)) = v0)
                                (by assumption)
                            | exact ⟨rfl, rfl⟩)
                · intro _ hJoinUV
                  sym =>
                    fsteps_nogrp
                    · ftactic => (
                        have huz : h1.rel_u = 0#64 := by assumption
                        rw [hu1] at huz
                        refine ⟨rfl, ?_⟩; simp [u0, v0, huz])
                    · ftactic => (
                        have hvz : h1.rel_v = 0#64 := by assumption
                        rw [hv1] at hvz
                        refine ⟨rfl, ?_⟩; simp [u0, v0, hvz])
                    · ftactic => (
                        have huz : h1.rel_u ≠ 0#64 := by assumption
                        have hvz : h1.rel_v ≠ 0#64 := by assumption
                        rw [hu1] at huz; rw [hv1] at hvz
                        refine ⟨rfl, ?_⟩; simp [u0, v0, huz, hvz, hu1, hv1]))
        · intro _ hJoin1
          sym =>
            fsteps_nogrp
            · ftactic => (
                have hw_pos : (0#64 : BitVec 64).toNat < h.rel_wait.toNat := by assumption
                have hw_bv : 0#64 < h.rel_wait := BitVec.lt_def.mpr hw_pos
                simp [h1, w1, hw_bv]; assumption)
            · ftactic => (
                have hw_z : ¬ (0#64 : BitVec 64).toNat < h.rel_wait.toNat := by assumption
                have hw_bv : ¬ (0#64 < h.rel_wait) := fun hlt => hw_z (BitVec.lt_def.mp hlt)
                simp [h1, hw_bv, hm]))

end LeanQbe.T.Examples.Kissat.Proofs.Limits
