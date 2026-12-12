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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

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
    (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv) ∨ 4224 + 5 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private def MtfInv (hp : BitVec 64) (h : FullHdr) (R : Mem 64 → Prop)
    (scr0 : List (BitVec 32)) (mv : Nat) (mj : Mem 64) : Prop :=
  ∃ scrj : List (BitVec 32),
    MtfKeep scr0 mv scrj ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj

private theorem mtfKeep_set {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {val : BitVec 32} (heq : scr' = scra.set idx val)
    (hidx : idx = 4200 ∨ idx = 4201 ∨ idx = 4203 ∨ (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 5 * mv))
    (hk : MtfKeep scr0 mv scra) :
    MtfKeep scr0 mv scr' :=
  heq ▸ ⟨by simp [hk.1], fun i hi hor => by
    rw [List.getElem?_set_ne (by rcases hidx with rfl | rfl | rfl | ⟨_, _⟩ <;> omega)]
    exact hk.2 i hi hor⟩

/-- FrameCalc WP soundness proof of `kissat_def_kitten_mtf` against `defKittenMtfSpec`. -/
public theorem kissat_def_kitten_mtf_wp (Γ : Env) :
    ∀ a m Q X, defKittenMtfSpec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_body a m Q X := by
  rintro ⟨hp, v, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4192 : 4192 < scr.length := by omega
  have hmv_eq : (scr[fkhMaxV]?.getD 0#32) = scr[4214]'h4214 := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : Q () m := hQ scr m rfl (fun _ _ _ => rfl) hm
  unfold Func.wp kissat_def_kitten_mtf_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic => exact hret_noop
    · ftactic =>
        refine wp_join0 (MtfInv hp h R scr (scr[4214]'h4214).toNat) ?_ ?_
        · rintro _ m1 ⟨scr1, hk1, hm1⟩
          have hl1 : scr1.length = scr.length := hk1.1
          refine wp_join0 (MtfInv hp h R scr (scr[4214]'h4214).toNat) ?_ ?_
          · rintro _ m2 ⟨scr2, hk2, hm2⟩
            have hl2 : scr2.length = scr.length := hk2.1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join0 (MtfInv hp h R scr (scr[4214]'h4214).toNat) ?_ ?_
                · rintro _ m3 ⟨scr3, hk3, hm3⟩
                  have hl3 : scr3.length = scr.length := hk3.1
                  sym =>
                    fsteps
                    ftactic =>
                      have hkeep : MtfKeep scr (scr[4214]'h4214).toNat _ :=
                        mtfKeep_set (by assumption)
                          (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                          (mtfKeep_set (by assumption) (Or.inr (Or.inr (Or.inl rfl)))
                            (mtfKeep_set (by assumption) (Or.inr (Or.inl rfl)) hk3))
                      refine hQ _ _ hkeep.1 (fun idx hi hor => ?_) (by framecalc)
                      rw [hmv_eq] at hor; exact hkeep.2 idx hi hor
                · intro J3 hJ3
                  sym =>
                    fsteps
                    · ftactic =>
                        refine ⟨_, mtfKeep_set (by assumption)
                          (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                          (mtfKeep_set (by assumption)
                            (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                            (mtfKeep_set (by assumption)
                              (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) hk2)),
                          by framecalc⟩
                    · ftactic =>
                        refine ⟨_, mtfKeep_set (by assumption) (Or.inl rfl)
                          (mtfKeep_set (by assumption)
                            (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                            (mtfKeep_set (by assumption)
                              (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) hk2)),
                          by framecalc⟩
          · intro J2 hJ2
            sym =>
              fsteps
              · ftactic =>
                  exact ⟨_, mtfKeep_set (by assumption)
                    (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) hk1, by framecalc⟩
              · ftactic =>
                  exact ⟨_, mtfKeep_set (by assumption) (Or.inr (Or.inl rfl)) hk1, by framecalc⟩
        · intro J1 hJ1
          sym =>
            fsteps
            · ftactic =>
                exact ⟨_, mtfKeep_set (by assumption)
                  (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) ⟨rfl, fun _ _ _ => rfl⟩,
                  by framecalc⟩
            · ftactic =>
                exact ⟨_, mtfKeep_set (by assumption) (Or.inl rfl) ⟨rfl, fun _ _ _ => rfl⟩,
                  by framecalc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
