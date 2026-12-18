/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `NumOpt.Proofs.Checker.HalfCoordConj`: FrameCalc WP Proofs for Half-Line & Coord Conjugates

Verifies `bwen_half_conj_hi` and `bwen_coord_conj_hi_p` against `bwenHalfConjHiSpec` and
`bwenCoordConjHiPSpec` (`<= std3`, explicit branch/join handling):
1. `bwen_half_conj_hi_wp`: 1D half-line Fenchel conjugate upper bound via
   `halfConj_fenchel_ineq_{lo,hi,quad}`.
2. `bwen_coord_conj_hi_p_wp`: per-coordinate BWEN conjugate upper bound via
   `UnifiedProb.coordConj_split` with clean non-loop join factoring.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem f64ValRat_zero' : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero

private theorem halfConj_rho0_unb_neg {c bar_c a x : Rat}
    (hc : c ≤ bar_c) (hbar : bar_c ≤ 0) (ha : 0 ≤ a) (hax : a ≤ x) :
    c * x - (0 / 2) * ratSq x ≤ bar_c * a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc (by grind : 0 ≤ x)
  have h2 := Rat.mul_le_mul_of_nonneg_left hax (by grind : 0 ≤ -bar_c)
  grind

private theorem halfConj_rho0_fin_pos {c bar_c b x : Rat}
    (hc : c ≤ bar_c) (hbar : 0 ≤ bar_c) (hx : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (0 / 2) * ratSq x ≤ bar_c * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hxb hbar
  grind

private theorem decodeLoBound_cases {b : BitVec 64} {opt : Option Rat}
    (h : decodeLoBound b = some opt) :
    (f64IsFinite b = true ∧ opt = some (f64ValRat b)) ∨
    (b = ivNInfBits ∧ opt = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨hf, h.symm⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hni : (b == 0xFFF0000000000000#64) = true
    · simp only [hni, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp hni, h.symm⟩
    · have hnif := Bool.eq_false_iff.mpr hni
      simp only [hnif, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeHiBound_cases {b : BitVec 64} {opt : Option Rat}
    (h : decodeHiBound b = some opt) :
    (f64IsFinite b = true ∧ opt = some (f64ValRat b)) ∨
    (b = ivPInfBits ∧ opt = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite b = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨hf, h.symm⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpi : (b == 0x7FF0000000000000#64) = true
    · simp only [hpi, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp hpi, h.symm⟩
    · have hpif := Bool.eq_false_iff.mpr hpi
      simp only [hpif, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem fcmpLeaf_ge_zero_pinf : fcmpLeaf .ge .d ivPInfBits 0#64 = true := by decide
private theorem fcmpLeaf_le_zero_ninf : fcmpLeaf .le .d ivNInfBits 0#64 = true := by decide
private theorem fcmpLeaf_lt_zero_pinf' : fcmpLeaf .lt .d ivPInfBits (0 : BitVec 64) = false := by
  decide
private theorem fcmpLeaf_gt_zero_ninf' : fcmpLeaf .gt .d ivNInfBits (0 : BitVec 64) = false := by
  decide

private theorem fcmpLeaf_le_ninf_false {a : BitVec 64} (ha : f64IsFinite a = true) :
    fcmpLeaf .le .d a ivNInfBits = false := by
  have hfa : (unpackFloat .d a).isFinite = true := by
    rwa [← f64IsFinite_iff_isFinite]
  unfold fcmpLeaf
  have hni : unpackFloat .d ivNInfBits = .infinity .negative := rfl
  rw [hni]
  cases hu : unpackFloat .d a with
  | notANumber | infinity _ => rw [hu] at hfa; cases hfa
  | zero _ | finite _ _ _ _ => rfl

private theorem decodeHiBound_of_not_nan_le {a b : BitVec 64}
    (ha : f64IsFinite a = true)
    (hNotNan : ¬((9218868437227405312 : BitVec 64).toNat < (b &&& 9223372036854775807).toNat))
    (hle : fcmpLeaf .le .d a b = true) :
    (f64IsFinite b = true ∧ decodeHiBound b = some (some (f64ValRat b)) ∧
      f64ValRat a ≤ f64ValRat b) ∨
    (b = ivPInfBits ∧ decodeHiBound b = some none) := by
  by_cases hbf : f64IsFinite b = true
  · left
    refine ⟨hbf, ?_, (fcmpLeaf_eq_rat_le ha hbf).mp hle⟩
    unfold decodeHiBound; simp [hbf]
  · right
    have hnotF : (unpackFloat .d b).isFinite = false := by
      rw [← f64IsFinite_iff_isFinite]; exact Bool.eq_false_iff.mpr hbf
    have hnotNanB : isFloatNaN .d b = false := by
      by_cases hn : isFloatNaN .d b = true
      · exact absurd ((f64IsNaN_iff b).mp hn) hNotNan
      · exact Bool.eq_false_iff.mpr hn
    have hinf : b = ivPInfBits ∨ b = ivNInfBits := by
      cases hu : unpackFloat .d b with
      | notANumber => unfold isFloatNaN at hnotNanB; rw [hu] at hnotNanB; cases hnotNanB
      | zero _ | finite _ _ _ _ => rw [hu] at hnotF; cases hnotF
      | infinity s =>
        cases s with
        | positive =>
          left
          have h1 : fcmpLeaf .eq .d b 0x7FF0000000000000#64 = true := by
            unfold fcmpLeaf; rw [hu, unpack_pinf]; decide
          exact (fcmpLeaf_eq_pinf_iff b).mp h1
        | negative =>
          right
          have h1 : fcmpLeaf .eq .d b 0xFFF0000000000000#64 = true := by
            unfold fcmpLeaf; rw [hu, unpack_ninf]; decide
          exact (fcmpLeaf_eq_ninf_iff b).mp h1
    rcases hinf with rfl | rfl
    · exact ⟨rfl, by decide⟩
    · rw [fcmpLeaf_le_ninf_false ha] at hle; cases hle

private theorem decodeHiBound_neg_lo {lj : BitVec 64} {lOpt : Option Rat}
    (h : decodeLoBound lj = some lOpt) :
    decodeHiBound (lj ^^^ 0x8000000000000000#64) =
      some (lOpt.map (fun l => -l)) := by
  rcases decodeLoBound_cases h with ⟨hf, rfl⟩ | ⟨rfl, rfl⟩
  · have hnf : f64IsFinite (lj ^^^ 0x8000000000000000#64) = true := by
      rwa [f64IsFinite_fneg]
    unfold decodeHiBound
    simp only [hnf, ↓reduceIte, f64ValRat_neg, Option.map_some]
  · decide

/-- `bwen_half_conj_hi` satisfies `bwenHalfConjHiSpec`. -/
public theorem bwen_half_conj_hi_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec) :
    ∀ xs m Q X, bwenHalfConjHiSpec xs m Q X → Func.wp Γ bwen_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp bwen_half_conj_hi_body
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by
        apply hJ () mem
        sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        · -- Branch 1: `b == 0.0` -> return `0.0`
          tactic =>
            have hbarF : f64IsFinite barC = true :=
              (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF : f64IsFinite rhoJ = true :=
              (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have hrhoNN : 0 ≤ f64ValRat rhoJ := (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
            have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
            have hbDec := decodeHiBound_of_not_nan_le haF (by assumption) (by assumption)
            rcases hbDec with ⟨hbF, hbSome, habLe⟩ | ⟨hbPinf, _⟩
            · have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hbF).mp (by assumption)
              exact hQ 0#64 fun _ =>
                ⟨hbarF, hrhoF, hrhoNN, haF, haNN, some (f64ValRat b), hbSome,
                  fun c x _ hax hxb => by
                    dsimp only [hiSat] at hxb
                    have hx0 : x = 0 := by grind
                    subst hx0; rw [f64ValRat_zero]; unfold ratSq; grind⟩
            · have hbeq : fcmpLeaf .eq .d b 0 = true := by assumption
              rw [hbPinf] at hbeq; exact absurd hbeq (by decide)
        · -- Branch 2: `rho_j == 0.0`, finite `b`, `bar_c >= 0.0`: `f64_mul_hi(bar_c, b)`
          fcall hMulHi; rename_i r hr
          fsteps
          tactic =>
            exact hQ r fun hrf => by
              obtain ⟨hbarF, hbF, hle⟩ := hr hrf
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
              have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
              have hbarNN : 0 ≤ f64ValRat barC := (fcmpLeaf_ge_zero_iff hbarF).mp (by assumption)
              refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, some (f64ValRat b),
                by unfold decodeHiBound; simp [hbF], fun c x hc hax hxb => ?_⟩
              rw [hrho0]
              exact Rat.le_trans (halfConj_rho0_fin_pos hc hbarNN (by grind) hxb) hle
        · -- Branch 3: `rho_j == 0.0`, finite `b`, `bar_c < 0.0`, `a == 0.0` -> `0.0`
          tactic =>
            have hbarF : f64IsFinite barC = true :=
              (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF : f64IsFinite rhoJ = true :=
              (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
            have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
            have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
            have hbarLe : f64ValRat barC ≤ 0 := by
              by_cases hle : f64ValRat barC ≤ 0
              · exact hle
              · exfalso
                have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (by grind)
                have h2 : fcmpLeaf .ge .d barC 0#64 = false := by assumption
                rw [h2] at h1; cases h1
            exact hQ 0#64 fun _ =>
              ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, by rw [ha0]; decide,
                some (f64ValRat b), by unfold decodeHiBound; simp [hbF], fun c x hc hax _ => by
                  rw [hrho0, f64ValRat_zero]
                  have h1 := halfConj_rho0_unb_neg (a := 0) hc hbarLe Rat.le_refl
                    (by rw [ha0] at hax; exact hax)
                  grind⟩
        · -- Branch 4: `rho_j == 0.0`, finite `b`, `bar_c < 0.0`, `a > 0`: `f64_mul_hi(bar_c, a)`
          fcall hMulHi; rename_i r hr
          fsteps
          tactic =>
            exact hQ r fun hrf => by
              obtain ⟨hbarF, haF, hle⟩ := hr hrf
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have hbF : f64IsFinite b = true := (f64IsFinite_iff_expMask b).mpr (by assumption)
              have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
              have hbarLe : f64ValRat barC ≤ 0 := by
                by_cases hle' : f64ValRat barC ≤ 0
                · exact hle'
                · exfalso
                  have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (by grind)
                  have h2 : fcmpLeaf .ge .d barC 0#64 = false := by assumption
                  rw [h2] at h1; cases h1
              refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, some (f64ValRat b),
                by unfold decodeHiBound; simp [hbF], fun c x hc hax _ => ?_⟩
              rw [hrho0]; exact Rat.le_trans (halfConj_rho0_unb_neg hc hbarLe haNN hax) hle
        · -- Branch 5: `rho_j == 0.0`, `!iv_is_finite(b)`, `bar_c > 0.0` -> `iv_pinf()`
          tactic => exact hPinf
        · -- Branch 6: `rho_j == 0.0`, `!iv_is_finite(b)`, `bar_c <= 0`, `a == 0.0` -> `0.0`
          tactic =>
            have hbarF : f64IsFinite barC = true :=
              (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF : f64IsFinite rhoJ = true :=
              (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
            have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
            have hbDec : decodeHiBound b = some none := by
              rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with
                ⟨hbF, _, _⟩ | ⟨_, hsome⟩
              · exfalso; exact absurd (by assumption) ((f64IsFinite_iff_expMask b).mp hbF)
              · exact hsome
            have hbarLe : f64ValRat barC ≤ 0 := by
              by_cases hle : f64ValRat barC ≤ 0
              · exact hle
              · exfalso
                have h1 := (fcmpLeaf_gt_zero_iff hbarF).mpr (by grind)
                have h2 : fcmpLeaf .gt .d barC 0#64 = false := by assumption
                rw [h2] at h1; cases h1
            exact hQ 0#64 fun _ =>
              ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, by rw [ha0]; decide, none, hbDec,
                fun c x hc hax _ => by
                  rw [hrho0, f64ValRat_zero]
                  have h1 := halfConj_rho0_unb_neg (a := 0) hc hbarLe Rat.le_refl
                    (by rw [ha0] at hax; exact hax)
                  grind⟩
        · -- Branch 7: `rho_j == 0.0`, `!iv_is_finite(b)`, `bar_c <= 0`, `a > 0`
          fcall hMulHi; rename_i r hr
          fsteps
          tactic =>
            exact hQ r fun hrf => by
              obtain ⟨hbarF, haF, hle⟩ := hr hrf
              have hrhoF : f64IsFinite rhoJ = true :=
                (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
              have hrho0 : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
              have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
              have hbDec : decodeHiBound b = some none := by
                rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with
                  ⟨hbF, _, _⟩ | ⟨_, hsome⟩
                · exfalso; exact absurd (by assumption) ((f64IsFinite_iff_expMask b).mp hbF)
                · exact hsome
              have hbarLe : f64ValRat barC ≤ 0 := by
                by_cases hle' : f64ValRat barC ≤ 0
                · exact hle'
                · exfalso
                  have h1 := (fcmpLeaf_gt_zero_iff hbarF).mpr (by grind)
                  have h2 : fcmpLeaf .gt .d barC 0#64 = false := by assumption
                  rw [h2] at h1; cases h1
              refine ⟨hbarF, hrhoF, by rw [hrho0]; decide, haF, haNN, none, hbDec,
                fun c x hc hax _ => ?_⟩
              rw [hrho0]; exact Rat.le_trans (halfConj_rho0_unb_neg hc hbarLe haNN hax) hle
        · -- Branch 8: `rho_j > 0.0`: left endpoint / right endpoint / interior quadratic
          fcall hMulLo; rename_i raLo hraLo
          fstep
          ftactic =>
            have hbarF : f64IsFinite barC = true :=
              (f64IsFinite_iff_expMask barC).mpr (by assumption)
            have hrhoF : f64IsFinite rhoJ = true :=
              (f64IsFinite_iff_expMask rhoJ).mpr (by assumption)
            have hrhoNN : 0 ≤ f64ValRat rhoJ := (fcmpLeaf_ge_zero_iff hrhoF).mp (by assumption)
            have haF : f64IsFinite a = true := (f64IsFinite_iff_expMask a).mpr (by assumption)
            have haNN : 0 ≤ f64ValRat a := (fcmpLeaf_ge_zero_iff haF).mp (by assumption)
            have ⟨bOpt, hbDec⟩ : ∃ bOpt, decodeHiBound b = some bOpt := by
              rcases decodeHiBound_of_not_nan_le haF (by assumption) (by assumption) with
                ⟨_, h, _⟩ | ⟨_, h⟩
              · exact ⟨_, h⟩
              · exact ⟨_, h⟩
            -- Join after `if (iv_is_finite(ra_lo) && bar_c <= ra_lo)`: right endpoint or interior
            have hAfterLeft : J () mem := by
              apply hJ () mem
              sym =>
                fstep
                ftactic =>
                  -- Join after `if (iv_is_finite(b)) { ... }`: interior quadratic
                  have hJquad : J () mem := by
                    apply hJ () mem
                    sym =>
                      fcall hMulLo; rename_i twoRhoLo h2r
                      fstep
                      ftactic =>
                        have hJ2 : J () mem := by
                          apply hJ () mem
                          sym => fsteps; tactic => exact hPinf
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          fcall hMulHi; rename_i sqHi hsqHi
                          fcall hDivHi; rename_i r hr
                          fsteps
                          tactic =>
                            have h2rF0 : f64IsFinite twoRhoLo = true :=
                              (f64IsFinite_iff_expMask twoRhoLo).mpr (by assumption)
                            have h2rPos : 0 < f64ValRat twoRhoLo :=
                              (fcmpLeaf_gt_zero_iff h2rF0).mp (by assumption)
                            exact hQ r fun hrf => by
                              obtain ⟨hsqF, h2rF, _, hdivLe⟩ := hr hrf
                              obtain ⟨_, _, hsqLe⟩ := hsqHi hsqF
                              obtain ⟨_, _, h2rLe⟩ := h2r h2rF
                              have hTwoEq : f64ValRat (4611686018427387904 : BitVec 64) = 2 :=
                                f64ValRat_two
                              rw [hTwoEq] at h2rLe
                              have hrhoPos : 0 < f64ValRat rhoJ := by grind
                              refine ⟨hbarF, hrhoF, Rat.le_of_lt hrhoPos, haF, haNN, bOpt, hbDec,
                                fun c x hc hax _ => ?_⟩
                              have h1 := halfConj_fenchel_ineq_quad (x := x) hrhoPos hc (by grind)
                              have hinv := rat_one_div_le_one_div h2rPos h2rLe
                              have h2 := Rat.mul_le_mul_of_nonneg_left hinv
                                (ratSq_nonneg (f64ValRat barC))
                              have hsqLe' : ratSq (f64ValRat barC) ≤ f64ValRat sqHi := hsqLe
                              have h3 := Rat.mul_le_mul_of_nonneg_right hsqLe'
                                (rat_div_nonneg (a := 1) (by decide) h2rPos)
                              grind
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    fcall hMulHi; rename_i rbHi hrbHi
                    fsteps_nogrp
                    fcall hMulHi; rename_i linHi hlinHi
                    fcall hMulLo; rename_i bbLo hbbLo
                    fcall hMulLo; rename_i rbbLo hrbbLo
                    fcall hMulLo; rename_i qLo hqLo
                    fcall hSubHi; rename_i r hr
                    fsteps
                    tactic =>
                      have hrbF : f64IsFinite rbHi = true :=
                        (f64IsFinite_iff_expMask rbHi).mpr (by assumption)
                      have hrbLeBar : f64ValRat rbHi ≤ f64ValRat barC :=
                        (fcmpLeaf_eq_rat_ge hbarF hrbF).mp (by assumption)
                      have hrbGe := (hrbHi hrbF).2.2
                      exact hQ r fun hrf => by
                        obtain ⟨hlinF, hqF, hsubLe⟩ := hr hrf
                        obtain ⟨_, hbF, hlinLe⟩ := hlinHi hlinF
                        obtain ⟨_, hrbbF, hqLe⟩ := hqLo hqF
                        obtain ⟨_, hbbF, hrbbLe⟩ := hrbbLo hrbbF
                        obtain ⟨_, _, hbbLe⟩ := hbbLo hbbF
                        have hHalfEq : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                          f64ValRat_half
                        rw [hHalfEq] at hqLe
                        refine ⟨hbarF, hrhoF, hrhoNN, haF, haNN, some (f64ValRat b),
                          by unfold decodeHiBound; simp [hbF], fun c x hc hax hxb => ?_⟩
                        have h1 := halfConj_fenchel_ineq_hi hrhoNN hc (by grind) hxb (by grind)
                        have hqBd : f64ValRat qLo ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat b) := by
                          have hmul1 : f64ValRat rhoJ * f64ValRat bbLo ≤
                              f64ValRat rhoJ * (f64ValRat b * f64ValRat b) :=
                            Rat.mul_le_mul_of_nonneg_left hbbLe hrhoNN
                          have hmul2 : (1 / 2 : Rat) * f64ValRat rbbLo ≤
                              (1 / 2) * (f64ValRat rhoJ * (f64ValRat b * f64ValRat b)) :=
                            Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hrbbLe hmul1)
                              (rat_div_nonneg (by decide) (by decide))
                          unfold ratSq; grind
                        grind
            clear hJ
            sym =>
              fsteps_nogrp
              · -- `iv_is_finite(ra_lo) && bar_c <= ra_lo` & `a == 0.0` -> `0.0`
                tactic =>
                  have ha0 : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
                  have hraF : f64IsFinite raLo = true :=
                    (f64IsFinite_iff_expMask raLo).mpr (by assumption)
                  have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo :=
                    (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                  have hraLe := (hraLo hraF).2.2
                  exact hQ 0#64 fun _ =>
                    ⟨hbarF, hrhoF, hrhoNN, haF, by rw [ha0]; decide, bOpt, hbDec,
                      fun c x hc hax _ => by
                        have h1 := halfConj_fenchel_ineq_lo (a := 0) hrhoNN hc
                          Rat.le_refl (by rw [ha0] at hax; exact hax)
                          (by rw [ha0] at hraLe; grind)
                        rw [f64ValRat_zero]; unfold ratSq at h1 ⊢; grind⟩
              · -- `iv_is_finite(ra_lo) && bar_c <= ra_lo` & `a > 0`: `lin_hi - quad_lo`
                fcall hMulHi; rename_i linHi hlinHi
                fcall hMulLo; rename_i aaLo haaLo
                fcall hMulLo; rename_i raaLo hraaLo
                fcall hMulLo; rename_i qLo hqLo
                fcall hSubHi; rename_i r hr
                fsteps
                tactic =>
                  have hraF : f64IsFinite raLo = true :=
                    (f64IsFinite_iff_expMask raLo).mpr (by assumption)
                  have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo :=
                    (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                  have hraLe := (hraLo hraF).2.2
                  exact hQ r fun hrf => by
                    obtain ⟨hlinF, hqF, hsubLe⟩ := hr hrf
                    obtain ⟨_, _, hlinLe⟩ := hlinHi hlinF
                    obtain ⟨_, hraaF, hqLe⟩ := hqLo hqF
                    obtain ⟨_, haaF, hraaLe⟩ := hraaLo hraaF
                    obtain ⟨_, _, haaLe⟩ := haaLo haaF
                    have hHalfEq : f64ValRat (4602678819172646912 : BitVec 64) = 1 / 2 :=
                      f64ValRat_half
                    rw [hHalfEq] at hqLe
                    refine ⟨hbarF, hrhoF, hrhoNN, haF, haNN, bOpt, hbDec, fun c x hc hax _ => ?_⟩
                    have h1 := halfConj_fenchel_ineq_lo hrhoNN hc haNN hax (by grind)
                    have hqBd : f64ValRat qLo ≤ (f64ValRat rhoJ / 2) * ratSq (f64ValRat a) := by
                      have hmul1 : f64ValRat rhoJ * f64ValRat aaLo ≤
                          f64ValRat rhoJ * (f64ValRat a * f64ValRat a) :=
                        Rat.mul_le_mul_of_nonneg_left haaLe hrhoNN
                      have hmul2 : (1 / 2 : Rat) * f64ValRat raaLo ≤
                          (1 / 2) * (f64ValRat rhoJ * (f64ValRat a * f64ValRat a)) :=
                        Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hraaLe hmul1)
                          (rat_div_nonneg (by decide) (by decide))
                      unfold ratSq; grind
                    grind

/-- `bwen_coord_conj_hi_p` satisfies `bwenCoordConjHiPSpec` via `UnifiedProb.coordConj_split`. -/
public theorem bwen_coord_conj_hi_p_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hHalf : Γ.Has "bwen_half_conj_hi" bwenHalfConjHiSpec) :
    ∀ xs m Q X, bwenCoordConjHiPSpec xs m Q X →
      Func.wp Γ bwen_coord_conj_hi_p_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X ⟨ps, pb, P, R, hm, hVal, hj, hQ⟩
  unfold Func.wp bwen_coord_conj_hi_p_body
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hj58 : j.toNat < 2 ^ 58 := by unfold bwenMaxDim at hPpMax; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLpL, hLnL, hRhoL, hLoL, hHiL, _, _, _,
    hCoord, _⟩ := hVal
  have hCj := hCoord jF
  rcases hCj with ⟨hlpF, hlpV, hlnF, hlnV, hrhoF, hrhoV, hloDec, hhiDec⟩
  have hPinf : Q (ivPInfBits, ()) mem :=
    hQ ivPInfBits fun hf => by rw [f64IsFinite_pinf] at hf; cases hf
  have hQnan : Q (ivQNaNBits, ()) mem :=
    hQ ivQNaNBits fun hf => by rw [f64IsFinite_qnan] at hf; cases hf
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  sym =>
    fstep
    ftactic =>
      have hJpinf : J () mem := by
        apply hJ () mem
        sym => fsteps; tactic => exact hPinf
      clear hJ
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hvloF : f64IsFinite vLo = true := (f64IsFinite_iff_expMask vLo).mpr (by assumption)
          have hvhiF : f64IsFinite vHi = true := (f64IsFinite_iff_expMask vHi).mpr (by assumption)
          clear hm
          have hlpEq : pb.lpWs[j.toNat]'(by omega) = pb.lpWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.lpWs 0#64 (by omega) rfl
          have hlnEq : pb.lnWs[j.toNat]'(by omega) = pb.lnWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.lnWs 0#64 (by omega) rfl
          have hrhoEq : pb.rhoWs[j.toNat]'(by omega) = pb.rhoWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.rhoWs 0#64 (by omega) rfl
          have hloEq : pb.loWs[j.toNat]'(by omega) = pb.loWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.loWs 0#64 (by omega) rfl
          have hhiEq : pb.hiWs[j.toNat]'(by omega) = pb.hiWs.getD j.toNat 0#64 :=
            getElem_eq_getD pb.hiWs 0#64 (by omega) rfl
          let lj : BitVec 64 := pb.loWs.getD j.toNat 0#64
          let hjW : BitVec 64 := pb.hiWs.getD j.toNat 0#64
          have hNoPos : fcmpLeaf .ge .d hjW 0#64 = false →
              ∀ z : Rat, 0 ≤ z → hiSat (P.hi jF) z → False := by
            intro hgeF z hz hhiS
            rcases decodeHiBound_cases hhiDec with ⟨hfin, hopt⟩ | ⟨hpi, _⟩
            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS
              dsimp only [hjW, jF] at hgeF hfin hhiS
              have hlt : f64ValRat (pb.hiWs.getD j.toNat 0#64) < 0 := by
                by_cases h0 : 0 ≤ f64ValRat (pb.hiWs.getD j.toNat 0#64)
                · have := (fcmpLeaf_ge_zero_iff hfin).mpr h0
                  rw [hgeF] at this; cases this
                · grind
              grind
            · dsimp only [hjW, jF] at hgeF hpi
              rw [hpi, fcmpLeaf_ge_zero_pinf] at hgeF; cases hgeF
          have hNoNeg : fcmpLeaf .le .d lj 0#64 = false →
              ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → False := by
            intro hleF y hy hloS
            rcases decodeLoBound_cases hloDec with ⟨hfin, hopt⟩ | ⟨hni, _⟩
            · rw [hopt] at hloS; dsimp only [loSat] at hloS
              dsimp only [lj, jF] at hleF hfin hloS
              have hgt : 0 < f64ValRat (pb.loWs.getD j.toNat 0#64) := by
                by_cases h0 : f64ValRat (pb.loWs.getD j.toNat 0#64) ≤ 0
                · have := (fcmpLeaf_le_zero_iff hfin).mpr h0
                  rw [hleF] at this; cases this
                · grind
              grind
            · dsimp only [lj, jF] at hleF hni
              rw [hni, fcmpLeaf_le_zero_ninf] at hleF; cases hleF
          -- Join 1: continuation after `if (has_pos)`
          have hJpos : ∀ psiPos : BitVec 64,
              (fcmpLeaf .ge .d hjW 0#64 = true →
                f64IsFinite psiPos = true ∧
                ∀ v z : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                  0 ≤ z → loSat (P.lo jF) z → hiSat (P.hi jF) z →
                  (v - P.lamPos jF) * z - (P.rho jF / 2) * ratSq z ≤ f64ValRat psiPos) →
              J (psiPos, ()) mem := by
            intro psiPos hPosBd
            apply hJ (psiPos, ()) mem
            sym =>
              fstep
              ftactic =>
                -- Join 2: continuation after `if (has_neg)`
                have hJneg : ∀ psiNeg : BitVec 64,
                    (fcmpLeaf .le .d lj 0#64 = true →
                      f64IsFinite psiNeg = true ∧
                      ∀ v y : Rat, f64ValRat vLo ≤ v → v ≤ f64ValRat vHi →
                        0 ≤ y → loSat (P.lo jF) (-y) → hiSat (P.hi jF) (-y) →
                        (-v - P.lamNeg jF) * y - (P.rho jF / 2) * ratSq y ≤ f64ValRat psiNeg) →
                    J (psiNeg, ()) mem := by
                  intro psiNeg hNegBd
                  apply hJ (psiNeg, ()) mem
                  sym =>
                    fsteps
                    · -- `has_pos && has_neg`, `iv_is_nan(psi_pos)` -> `qNaN`
                      tactic => exact hQnan
                    · -- `has_pos && has_neg`, `iv_is_nan(psi_neg)` -> `qNaN`
                      tactic => exact hQnan
                    · -- `has_pos && has_neg`, `psi_pos > psi_neg` -> `psi_pos`
                      tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hgtT : fcmpLeaf .gt .d psiPos psiNeg = true := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleN : f64ValRat psiNeg ≤ f64ValRat psiPos :=
                          Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp hgtT)
                        exact hQ psiPos fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiPos)
                            (fun z' hz' hlo' hhi' => hpB v z' hvl hvh hz' hlo' hhi')
                            (fun y' hy' hlo' hhi' =>
                              Rat.le_trans (hnB v y' hvl hvh hy' hlo' hhi') hleN)
                            z hloS hhiS⟩
                    · -- `has_pos && has_neg`, `!(psi_pos > psi_neg)` -> `psi_neg`
                      tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hgtF : fcmpLeaf .gt .d psiPos psiNeg = false := by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleT
                        obtain ⟨hpF, hpB⟩ := hPosBd hgeT
                        obtain ⟨hnF, hnB⟩ := hNegBd hleT
                        have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg := by
                          by_cases hle' : f64ValRat psiPos ≤ f64ValRat psiNeg
                          · exact hle'
                          · exfalso
                            have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr (by grind)
                            rw [hgtF] at h1; cases h1
                        exact hQ psiNeg fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiNeg)
                            (fun z' hz' hlo' hhi' =>
                              Rat.le_trans (hpB v z' hvl hvh hz' hlo' hhi') hleP)
                            (fun y' hy' hlo' hhi' => hnB v y' hvl hvh hy' hlo' hhi')
                            z hloS hhiS⟩
                    · -- `has_pos && !has_neg` -> `psi_pos`
                      tactic =>
                        have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true :=
                          by assumption
                        have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeT; rw [hloEq] at hleF
                        obtain ⟨_, hpB⟩ := hPosBd hgeT
                        exact hQ psiPos fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiPos)
                            (fun z' hz' hlo' hhi' => hpB v z' hvl hvh hz' hlo' hhi')
                            (fun y' hy' hlo' _ => False.elim (hNoNeg hleF y' hy' hlo'))
                            z hloS hhiS⟩
                    · -- `!has_pos` -> `psi_neg`
                      tactic =>
                        have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false :=
                          by assumption
                        rw [hhiEq] at hgeF
                        exact hQ psiNeg fun _ => ⟨hvloF, hvhiF, fun v z hvl hvh hloS hhiS =>
                          P.coordConj_split jF v (f64ValRat psiNeg)
                            (fun z' hz' _ hhi' => False.elim (hNoPos hgeF z' hz' hhi'))
                            (fun y' hy' hlo' hhi' => by
                              by_cases hn : fcmpLeaf .le .d lj 0#64 = true
                              · exact (hNegBd hn).2 v y' hvl hvh hy' hlo' hhi'
                              · exact False.elim
                                  (hNoNeg (Bool.eq_false_iff.mpr hn) y' hy' hlo'))
                            z hloS hhiS⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `has_neg = true`: `a_neg = (hj < 0.0) ? -hj : 0.0` join
                    fstep
                    ftactic =>
                      have hJaneg : ∀ aNeg : BitVec 64,
                          (∀ y : Rat, 0 ≤ y → hiSat (P.hi jF) (-y) → f64ValRat aNeg ≤ y) →
                          J (aNeg, ()) mem := by
                        intro aNeg haNegBd
                        apply hJ (aNeg, ()) mem
                        sym =>
                          fsteps_nogrp
                          fcall hSubHi; rename_i barCn hBarCn
                          fsteps_nogrp
                          fcall hHalf; rename_i psiNeg hPsiNeg
                          fsteps_nogrp
                          · tactic =>
                              intro _
                              have hpsiF : f64IsFinite psiNeg = true :=
                                (f64IsFinite_iff_expMask _).mpr (by assumption)
                              obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiNeg hpsiF
                              obtain ⟨_, _, hsubLe⟩ := hBarCn hbarF
                              refine ⟨hpsiF, fun v y hvl hvh hy hloS hhiS => ?_⟩
                              have hbEq : bOpt = (P.lo jF).map (fun l => -l) := by
                                rw [hloEq] at hbDec
                                have h1 := decodeHiBound_neg_lo hloDec
                                rw [h1] at hbDec
                                exact Option.some.inj hbDec.symm
                              have hhiNeg : hiSat bOpt y := by
                                rw [hbEq]
                                cases hopt : P.lo jF with
                                | none => trivial
                                | some l =>
                                  rw [hopt] at hloS
                                  dsimp only [loSat, hiSat, Option.map_some] at hloS ⊢
                                  grind
                              have hcLe : -v - P.lamNeg jF ≤ f64ValRat barCn := by
                                rw [hlnEq, hlnV, f64ValRat_neg] at hsubLe
                                grind
                              have hres := hBound (-v - P.lamNeg jF) y hcLe
                                (haNegBd y hy hhiS) hhiNeg
                              rw [hrhoEq, hrhoV] at hres
                              exact hres
                          · tactic => exact hPinf
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hltT : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'(by omega)) 0 = true :=
                              by assumption
                            intro y hy hhiS
                            rcases decodeHiBound_cases hhiDec with ⟨_, hopt⟩ | ⟨hpi, _⟩
                            · rw [hopt] at hhiS; dsimp only [hiSat] at hhiS
                              rw [hhiEq, f64ValRat_neg]; dsimp only [jF] at hhiS; grind
                            · dsimp only [jF] at hpi
                              rw [hhiEq, hpi, fcmpLeaf_lt_zero_pinf'] at hltT; cases hltT
                        · tactic =>
                            intro y hy _; rw [f64ValRat_zero']; exact hy
                  · -- `has_neg = false`
                    tactic =>
                      have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false :=
                        by assumption
                      intro hleT
                      rw [hloEq] at hleF
                      dsimp only [lj] at hleT
                      rw [hleF] at hleT; cases hleT
          clear hJ
          sym =>
            fsteps_nogrp
            · -- `has_pos = true`: `a_pos = (lj > 0.0) ? lj : 0.0` join
              fstep
              ftactic =>
                have hJapos : ∀ aPos : BitVec 64,
                    (∀ z : Rat, 0 ≤ z → loSat (P.lo jF) z → f64ValRat aPos ≤ z) →
                    J (aPos, ()) mem := by
                  intro aPos haPosBd
                  apply hJ (aPos, ()) mem
                  sym =>
                    fcall hSubHi; rename_i barCp hBarCp
                    fsteps_nogrp
                    fcall hHalf; rename_i psiPos hPsiPos
                    fsteps_nogrp
                    · tactic =>
                        intro _
                        have hpsiF : f64IsFinite psiPos = true :=
                          (f64IsFinite_iff_expMask _).mpr (by assumption)
                        obtain ⟨hbarF, _, _, _, _, bOpt, hbDec, hBound⟩ := hPsiPos hpsiF
                        obtain ⟨_, _, hsubLe⟩ := hBarCp hbarF
                        refine ⟨hpsiF, fun v z hvl hvh hz hloS hhiS => ?_⟩
                        have hbEq : bOpt = P.hi jF := by
                          rw [hhiEq, hhiDec] at hbDec
                          exact Option.some.inj hbDec.symm
                        have hcLe : v - P.lamPos jF ≤ f64ValRat barCp := by
                          rw [hlpEq, hlpV] at hsubLe; grind
                        have hres := hBound (v - P.lamPos jF) z hcLe
                          (haPosBd z hz hloS) (hbEq ▸ hhiS)
                        rw [hrhoEq, hrhoV] at hres
                        exact hres
                    · tactic => exact hPinf
                clear hJ
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hgtT : fcmpLeaf .gt .d (pb.loWs[j.toNat]'(by omega)) 0 = true :=
                        by assumption
                      intro z hz hloS
                      rcases decodeLoBound_cases hloDec with ⟨_, hopt⟩ | ⟨hni, _⟩
                      · rw [hopt] at hloS; dsimp only [loSat] at hloS
                        rw [hloEq]; exact hloS
                      · dsimp only [jF] at hni
                        rw [hloEq, hni, fcmpLeaf_gt_zero_ninf'] at hgtT; cases hgtT
                  · tactic =>
                      intro z hz _; rw [f64ValRat_zero']; exact hz
            · -- `has_pos = false`
              tactic =>
                have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false :=
                  by assumption
                intro hgeT
                rw [hhiEq] at hgeF
                dsimp only [hjW] at hgeT
                rw [hgeF] at hgeT; cases hgeT

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.HalfCoordConj
