/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.Iv64ScalarComp
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualGap.DualHalfCoordComp`: Completeness WP for Half-Line & Coord Conjugates

Verifies `bwen_half_conj_hi` (`bwenHalfConjHiCompSpec`) and `bwen_coord_conj_hi_p`
(`bwenCoordConjHiPCompSpec`) on Tier-1 finite-box problems (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Iv64ScalarComp
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure `halfConjExact` & Outward-Rounding Lemmas -/

private theorem u64_4_le_one_div_8 : 4 * u64 ≤ (1 : Rat) / 8 := by
  have h51 : 4 * u64 = pow2Z (-51) := by
    unfold u64; rw [show (-51 : Int) = (-52) + 1 by omega, pow2Z_add_one,
      show (-52 : Int) = (-53) + 1 by omega, pow2Z_add_one]; grind
  have h8 : (1 : Rat) / 8 = pow2Z (-3) := by
    rw [show (-3 : Int) = -(3 : Nat) by omega, pow2Z_neg, pow2Z_ofNat_eq 3]; grind
  rw [h51, h8]; exact pow2Z_le_of_le (by omega)

private structure BoxP (P : Prop) : Prop where
  unbox : P

private theorem halfConjExact_attained_nn {c ρ a b : Rat} (hρ0 : 0 ≤ ρ) (hab : a ≤ b) :
    ∃ x : Rat, a ≤ x ∧ x ≤ b ∧ halfConjExact c ρ a b = c * x - (ρ / 2) * ratSq x := by
  unfold halfConjExact
  by_cases hρ : 0 < ρ
  · simp only [hρ, ↓reduceIte]
    refine ⟨ratClamp a b (c / ρ), ?_, ?_, rfl⟩
    · unfold ratClamp
      split
      · exact Rat.le_refl
      · split <;> grind
    · unfold ratClamp
      split
      · exact hab
      · split <;> grind
  · have hρz : ρ = 0 := by grind
    simp only [hρz, Rat.lt_irrefl, ↓reduceIte]
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte]; exact ⟨b, hab, Rat.le_refl, by grind⟩
    · simp only [hc, ↓reduceIte]; exact ⟨a, Rat.le_refl, hab, by grind⟩

private theorem halfConjExact_ge {c ρ a b x : Rat} (hρ0 : 0 ≤ ρ) (ha0 : 0 ≤ a)
    (hax : a ≤ x) (hxb : x ≤ b) :
    c * x - (ρ / 2) * ratSq x ≤ halfConjExact c ρ a b := by
  unfold halfConjExact
  by_cases hρ : 0 < ρ
  · simp only [hρ, ↓reduceIte]
    have hab : a ≤ b := Rat.le_trans hax hxb
    unfold ratClamp
    by_cases h1 : c / ρ < a
    · simp only [h1, ↓reduceIte]
      have hle : c ≤ ρ * a := by
        have := (rat_div_le_iff hρ).mp (Rat.le_of_lt h1); grind
      exact halfConj_fenchel_ineq_lo hρ0 Rat.le_refl ha0 hax hle
    · by_cases h2 : b < c / ρ
      · simp only [h1, h2, ↓reduceIte]
        have hge : ρ * b ≤ c := by
          have := (rat_le_div_iff hρ).mp (Rat.le_of_lt h2); grind
        exact halfConj_fenchel_ineq_hi hρ0 Rat.le_refl (by grind) hxb hge
      · simp only [h1, h2, ↓reduceIte]
        have heq : c * (c / ρ) - (ρ / 2) * ratSq (c / ρ) = ratSq c / (2 * ρ) := by
          have hne : ρ ≠ 0 := by grind
          unfold ratSq; grind
        rw [heq]
        exact halfConj_fenchel_ineq_quad hρ Rat.le_refl (by grind)
  · have hρz : ρ = 0 := by grind
    simp only [hρz, Rat.lt_irrefl, ↓reduceIte]
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte]
      have hm := Rat.mul_le_mul_of_nonneg_left hxb hc; grind
    · simp only [hc, ↓reduceIte]
      have hm := Rat.mul_le_mul_of_nonneg_left hax (by grind : 0 ≤ -c); grind

private theorem halfConjExact_eq_lo {c ρ a b : Rat} (hρ : 0 < ρ) (hab : a ≤ b) (hle : c ≤ ρ * a) :
    halfConjExact c ρ a b = c * a - (ρ / 2) * ratSq a := by
  unfold halfConjExact; simp only [hρ, ↓reduceIte]
  unfold ratClamp
  have hd : c / ρ ≤ a := (rat_div_le_iff hρ).mpr (by grind)
  by_cases hlt : c / ρ < a
  · simp only [hlt, ↓reduceIte]
  · have heq : c / ρ = a := by grind
    simp only [hlt, show ¬(b < c / ρ) by grind, ↓reduceIte]
    rw [heq]

private theorem halfConjExact_eq_hi {c ρ a b : Rat} (hρ : 0 < ρ) (hab : a ≤ b) (hge : ρ * b ≤ c) :
    halfConjExact c ρ a b = c * b - (ρ / 2) * ratSq b := by
  unfold halfConjExact; simp only [hρ, ↓reduceIte]
  unfold ratClamp
  have hd : b ≤ c / ρ := (rat_le_div_iff hρ).mpr (by grind)
  have h1 : ¬(c / ρ < a) := by grind
  by_cases hgt : b < c / ρ
  · simp only [h1, hgt, ↓reduceIte]
  · have heq : c / ρ = b := by grind
    simp only [h1, hgt, ↓reduceIte]
    rw [heq]

private theorem halfConjExact_eq_quad {c ρ a b : Rat} (hρ : 0 < ρ)
    (h1 : ρ * a ≤ c) (h2 : c ≤ ρ * b) :
    halfConjExact c ρ a b = ratSq c / (2 * ρ) := by
  unfold halfConjExact; simp only [hρ, ↓reduceIte]
  unfold ratClamp
  have hd1 : a ≤ c / ρ := (rat_le_div_iff hρ).mpr (by grind)
  have hd2 : c / ρ ≤ b := (rat_div_le_iff hρ).mpr (by grind)
  simp only [show ¬(c / ρ < a) by grind, show ¬(b < c / ρ) by grind, ↓reduceIte]
  have hne : ρ ≠ 0 := by grind
  unfold ratSq; grind

private theorem halfConjExact_lipschitz {c1 c2 ρ a b M_β : Rat}
    (hρ0 : 0 ≤ ρ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M_β) (hc : c1 ≤ c2) :
    halfConjExact c2 ρ a b ≤ halfConjExact c1 ρ a b + M_β * (c2 - c1) := by
  obtain ⟨x, hax, hxb, hxEq⟩ := halfConjExact_attained_nn (c := c2) hρ0 hab
  have hge := halfConjExact_ge (c := c1) hρ0 ha0 hax hxb
  have hm := Rat.mul_le_mul_of_nonneg_right (by grind : x ≤ M_β) (by grind : 0 ≤ c2 - c1)
  rw [hxEq]; grind

private theorem halfConj_endpoint_ub {barC rhoJ xBit : BitVec 64} {M_c M_β M_ρ : Rat}
    (hMc0 : 0 ≤ M_c) (hMcBd : M_c ≤ pow2Z 650) (hbarBd : (f64ValRat barC).abs ≤ M_c)
    (hMβ0 : 0 ≤ M_β) (hMβBd : M_β ≤ pow2Z 200) (hx0 : 0 ≤ f64ValRat xBit) (hxM : f64ValRat xBit ≤
      M_β)
    (hMρ0 : 0 ≤ M_ρ) (hMρBd : M_ρ ≤ pow2Z 200) (hrho0 : 0 ≤
      f64ValRat rhoJ) (hrhoM : f64ValRat rhoJ ≤ M_ρ) :
    (f64ValRat barC * f64ValRat xBit).abs ≤ pow2Z 950 ∧
    (f64ValRat xBit * f64ValRat xBit).abs ≤ pow2Z 950 ∧
    (∀ linHi : BitVec 64,
      f64ValRat barC * f64ValRat xBit ≤ f64ValRat linHi →
      f64ValRat linHi ≤ f64ValRat barC * f64ValRat xBit +
        4 * u64 * (f64ValRat barC * f64ValRat xBit).abs + 4 * eta64 →
      ∀ xxLo : BitVec 64,
        f64ValRat xBit * f64ValRat xBit -
          4 * u64 * (f64ValRat xBit * f64ValRat xBit).abs - 4 * eta64 ≤ f64ValRat xxLo →
        f64ValRat xxLo ≤ f64ValRat xBit * f64ValRat xBit →
        (f64ValRat rhoJ * f64ValRat xxLo).abs ≤ pow2Z 950 ∧
        ∀ rxxLo : BitVec 64,
          f64ValRat rhoJ * f64ValRat xxLo -
            4 * u64 * (f64ValRat rhoJ * f64ValRat xxLo).abs - 4 * eta64 ≤ f64ValRat rxxLo →
          f64ValRat rxxLo ≤ f64ValRat rhoJ * f64ValRat xxLo →
          ((1 / 2) * f64ValRat rxxLo).abs ≤ pow2Z 950 ∧
          ∀ qLo : BitVec 64,
            (1 / 2) * f64ValRat rxxLo -
              4 * u64 * ((1 / 2) * f64ValRat rxxLo).abs - 4 * eta64 ≤ f64ValRat qLo →
            f64ValRat qLo ≤ (1 / 2) * f64ValRat rxxLo →
            (f64ValRat linHi - f64ValRat qLo).abs ≤ pow2Z 950 ∧
            ∀ r : BitVec 64,
              f64ValRat linHi - f64ValRat qLo ≤ f64ValRat r →
              f64ValRat r ≤ f64ValRat linHi - f64ValRat qLo +
                4 * u64 * (f64ValRat linHi - f64ValRat qLo).abs + 4 * eta64 →
              f64ValRat r ≤ f64ValRat barC * f64ValRat xBit -
                (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) +
                64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
                64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870)) := by
  have hu4 := u64_4_le_one_div_8
  have hcxAbs : (f64ValRat barC * f64ValRat xBit).abs ≤ M_β * M_c := by
    rw [rat_abs_mul, rat_abs_eq (f64ValRat xBit), ite_eq_left hx0]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) hx0 hbarBd hxM; grind
  have hMbMc : M_β * M_c ≤ pow2Z 850 := by
    have hm := rat_mul_le_mul hMβ0 hMc0 hMβBd hMcBd; rwa [← pow2Z_add] at hm
  have hxxNN : 0 ≤ f64ValRat xBit * f64ValRat xBit := ratSq_nonneg _
  have hxxLe : f64ValRat xBit * f64ValRat xBit ≤ ratSq M_β :=
    rat_mul_le_mul hx0 hx0 hxM hxM
  have hMbSq : ratSq M_β ≤ pow2Z 400 := by
    have hm := rat_mul_le_mul hMβ0 hMβ0 hMβBd hMβBd; rwa [← pow2Z_add] at hm
  have hMrMbSq : M_ρ * ratSq M_β ≤ pow2Z 600 := by
    have hm := rat_mul_le_mul hMρ0 (ratSq_nonneg M_β) hMρBd hMbSq; rwa [← pow2Z_add] at hm
  have h1 : (f64ValRat barC * f64ValRat xBit).abs ≤ pow2Z 950 :=
    Rat.le_trans (Rat.le_trans hcxAbs hMbMc) (pow2Z_le_of_le (by omega))
  have h2 : (f64ValRat xBit * f64ValRat xBit).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hxxNN]
    exact Rat.le_trans (Rat.le_trans hxxLe hMbSq) (pow2Z_le_of_le (by omega))
  refine ⟨h1, h2, fun linHi hlinGe hlinLe xxLo hxxGe hxxLe' => ?_⟩
  rw [rat_abs_eq, ite_eq_left hxxNN] at hxxGe
  have hxxAbs : (f64ValRat xxLo).abs ≤ ratSq M_β + 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 hxxNN
    have := eta64_pos; rw [rat_abs_le_iff]; grind
  have hrxxAbs : (f64ValRat rhoJ * f64ValRat xxLo).abs ≤ M_ρ * ratSq M_β + 4 * M_ρ * eta64 := by
    rw [rat_abs_mul, rat_abs_eq (f64ValRat rhoJ), ite_eq_left hrho0]
    have hm := rat_mul_le_mul hrho0 (rat_abs_nonneg _) hrhoM hxxAbs; grind
  have h4Me : 4 * M_ρ * eta64 ≤ pow2Z 600 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hMρBd (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    have h4e : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    rw [h4e, ← pow2Z_add] at hm
    have hcomm : 4 * M_ρ * eta64 = M_ρ * (4 * eta64) := by grind
    rw [hcomm, h4e]; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
  have hrxx950 : (f64ValRat rhoJ * f64ValRat xxLo).abs ≤ pow2Z 950 := by
    have h601 : pow2Z 601 = 2 * pow2Z 600 := pow2Z_add_one 600
    have hle := pow2Z_le_of_le (show (601 : Int) ≤ 950 by omega)
    have := pow2Z_pos 600; grind
  refine ⟨hrxx950, fun rxxLo hrxxGe hrxxLe => ?_⟩
  have hrxxAbs2 : (f64ValRat rxxLo).abs ≤ 2 * (M_ρ * ratSq M_β) + 8 * (M_ρ + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat rxxLo - f64ValRat rhoJ * f64ValRat xxLo)
      (f64ValRat rhoJ * f64ValRat xxLo)
    rw [show f64ValRat rxxLo - _ + _ = f64ValRat rxxLo by grind] at htri
    have hdiff : (f64ValRat rxxLo - f64ValRat rhoJ * f64ValRat xxLo).abs ≤
        4 * u64 * (f64ValRat rhoJ * f64ValRat xxLo).abs + 4 * eta64 := by
      rw [rat_abs_le_iff]; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (rat_abs_nonneg (f64ValRat rhoJ * f64ValRat xxLo)); have := eta64_pos; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 (rat_abs_nonneg (f64ValRat rhoJ * f64ValRat xxLo))
    have := Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β)
    have := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
  have hhalfAbs : ((1 / 2) * f64ValRat rxxLo).abs ≤ M_ρ * ratSq M_β + 4 * (M_ρ + 1) * eta64 := by
    rw [rat_abs_mul, rat_abs_eq (1 / 2), ite_eq_left (by grind)]; grind
  have hhalf950 : ((1 / 2) * f64ValRat rxxLo).abs ≤ pow2Z 950 := by
    have he4 : 4 * eta64 ≤ pow2Z 600 := by
      have h4e : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [h4e]; exact pow2Z_le_of_le (by omega)
    have h602 : pow2Z 602 = 4 * pow2Z 600 := by
      rw [show (602 : Int) = 601 + 1 by omega, pow2Z_add_one,
          show (601 : Int) = 600 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (602 : Int) ≤ 950 by omega)
    have := pow2Z_pos 600; grind
  refine ⟨hhalf950, fun qLo hqGe hqLe => ?_⟩
  have hlinAbs : (f64ValRat linHi).abs ≤ 2 * (M_β * M_c) + 4 * eta64 := by
    have htri := rat_abs_add_le (f64ValRat linHi - f64ValRat barC * f64ValRat xBit)
      (f64ValRat barC * f64ValRat xBit)
    rw [show f64ValRat linHi - _ + _ = f64ValRat linHi by grind] at htri
    have hdiff : (f64ValRat linHi - f64ValRat barC * f64ValRat xBit).abs ≤
        4 * u64 * (f64ValRat barC * f64ValRat xBit).abs + 4 * eta64 := by
      rw [rat_abs_le_iff]; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (rat_abs_nonneg (f64ValRat barC * f64ValRat xBit)); have := eta64_pos; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 (rat_abs_nonneg (f64ValRat barC * f64ValRat xBit))
    have := Rat.mul_nonneg hMβ0 hMc0; grind
  have hqAbs : (f64ValRat qLo).abs ≤ 2 * (M_ρ * ratSq M_β) + 12 * (M_ρ + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat qLo - (1 / 2) * f64ValRat rxxLo)
      ((1 / 2) * f64ValRat rxxLo)
    rw [show f64ValRat qLo - _ + _ = f64ValRat qLo by grind] at htri
    have hdiff : (f64ValRat qLo - (1 / 2) * f64ValRat rxxLo).abs ≤
        4 * u64 * ((1 / 2) * f64ValRat rxxLo).abs + 4 * eta64 := by
      rw [rat_abs_le_iff]; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (rat_abs_nonneg ((1 / 2) * f64ValRat rxxLo)); have := eta64_pos; grind
    have hm := Rat.mul_le_mul_of_nonneg_right hu4 (rat_abs_nonneg ((1 / 2) * f64ValRat rxxLo))
    have := Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β)
    have := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
  have hsubAbs : (f64ValRat linHi - f64ValRat qLo).abs ≤
      2 * (M_β * M_c + M_ρ * ratSq M_β) + 16 * (M_ρ + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat linHi) (-f64ValRat qLo)
    rw [rat_abs_neg, show f64ValRat linHi + -f64ValRat qLo =
      f64ValRat linHi - f64ValRat qLo by grind] at htri
    have := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos); have := eta64_pos; grind
  have hsub950 : (f64ValRat linHi - f64ValRat qLo).abs ≤ pow2Z 950 := by
    have h600 : pow2Z 600 ≤ pow2Z 850 := pow2Z_le_of_le (by omega)
    have he16 : 16 * (M_ρ + 1) * eta64 ≤ pow2Z 850 := by
      have he4 : 4 * eta64 ≤ pow2Z 600 := by
        have h4e : 4 * eta64 = pow2Z (-1073) := by
          unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
            show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
        rw [h4e]; exact pow2Z_le_of_le (by omega)
      have h603 : pow2Z 603 = 8 * pow2Z 600 := by
        rw [show (603 : Int) = 602 + 1 by omega, pow2Z_add_one,
            show (602 : Int) = 601 + 1 by omega, pow2Z_add_one,
            show (601 : Int) = 600 + 1 by omega, pow2Z_add_one]; grind
      have hle := pow2Z_le_of_le (show (603 : Int) ≤ 850 by omega)
      have := pow2Z_pos 600; grind
    have h853 : pow2Z 853 = 8 * pow2Z 850 := by
      rw [show (853 : Int) = 852 + 1 by omega, pow2Z_add_one,
          show (852 : Int) = 851 + 1 by omega, pow2Z_add_one,
          show (851 : Int) = 850 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (853 : Int) ≤ 950 by omega)
    have := pow2Z_pos 850; grind
  refine ⟨hsub950, fun r hrGe hrLe => ?_⟩
  have hqLoBound : (f64ValRat rhoJ / 2) * ratSq (f64ValRat xBit) -
      10 * u64 * (M_ρ * ratSq M_β) - 16 * (M_ρ + 1) * eta64 ≤ f64ValRat qLo := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hxxGe hrho0
    have h2 := Rat.mul_le_mul_of_nonneg_left hrxxAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h3 := Rat.mul_le_mul_of_nonneg_left hhalfAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h4 := Rat.mul_le_mul_of_nonneg_right hrhoM (by have := eta64_pos; grind : 0 ≤ 4 * eta64)
    have h5 := rat_mul_le_mul hrho0 hxxNN hrhoM hxxLe
    have h6 := Rat.mul_le_mul_of_nonneg_left h5 (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h7 := Rat.mul_le_mul_of_nonneg_right hu4 (Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos))
    have h8 := Rat.mul_le_mul_of_nonneg_right hu4
      (Rat.mul_nonneg (by grind : 0 ≤ M_ρ + 1) (Rat.le_of_lt eta64_pos))
    have hD2 : 4 * u64 * (M_ρ * ratSq M_β + 4 * M_ρ * eta64) =
        4 * u64 * (M_ρ * ratSq M_β) + 4 * (4 * u64 * (M_ρ * eta64)) := by grind
    have hD3 : 4 * u64 * (M_ρ * ratSq M_β + 4 * (M_ρ + 1) * eta64) =
        4 * u64 * (M_ρ * ratSq M_β) + 4 * (4 * u64 * ((M_ρ + 1) * eta64)) := by grind
    have hxSq : ratSq (f64ValRat xBit) = f64ValRat xBit * f64ValRat xBit := rfl
    have := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos)
    have := eta64_pos; rw [hxSq]; grind
  have hmLin := Rat.mul_le_mul_of_nonneg_left hcxAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hmSub := Rat.mul_le_mul_of_nonneg_left hsubAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hmSubE := Rat.mul_le_mul_of_nonneg_right hu4
    (Rat.mul_nonneg (by grind : 0 ≤ 16 * (M_ρ + 1)) (Rat.le_of_lt eta64_pos))
  have hmSub' : 4 * u64 * (2 * (M_β * M_c + M_ρ * ratSq M_β) + 16 * (M_ρ + 1) * eta64) =
      8 * u64 * (M_β * M_c + M_ρ * ratSq M_β) + 4 * u64 * (16 * (M_ρ + 1) * eta64) := by grind
  have h1NN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMβ0 hMc0)
  have h2NN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β))
  have h3NN := Rat.mul_nonneg hMβ0 (Rat.le_of_lt eta64_pos)
  have h4NN := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos)
  have h5NN := pow2Z_pos (-870)
  have := eta64_pos; grind

/-- Interior branch of `bwen_half_conj_hi` (`ra_lo < bar_c < rb_hi`, `2^(-200) ≤ rho_j`). -/
private theorem halfConj_interior_ub {barC rhoJ a b raLo rbHi : BitVec 64} {M_c M_β M_ρ : Rat}
    (hMc0 : 0 ≤ M_c) (hMβ0 : 0 ≤ M_β) (hMβBd : M_β ≤ pow2Z 200)
    (ha0 : 0 ≤ f64ValRat a) (hab : f64ValRat a ≤ f64ValRat b) (hbM : f64ValRat b ≤ M_β)
    (hMρ0 : 0 ≤ M_ρ) (hMρBd : M_ρ ≤ pow2Z 200)
    (hrhoLo : pow2Z (-200) ≤ f64ValRat rhoJ) (hrhoM : f64ValRat rhoJ ≤ M_ρ)
    (hraGe : f64ValRat rhoJ * f64ValRat a -
      4 * u64 * (f64ValRat rhoJ * f64ValRat a).abs - 4 * eta64 ≤ f64ValRat raLo)
    (_hraLe : f64ValRat raLo ≤ f64ValRat rhoJ * f64ValRat a)
    (_hrbGe : f64ValRat rhoJ * f64ValRat b ≤ f64ValRat rbHi)
    (hrbLe : f64ValRat rbHi ≤ f64ValRat rhoJ * f64ValRat b +
      4 * u64 * (f64ValRat rhoJ * f64ValRat b).abs + 4 * eta64)
    (hBarGtRa : f64ValRat raLo < f64ValRat barC)
    (hBarLtRb : f64ValRat barC < f64ValRat rbHi) :
    (2 * f64ValRat rhoJ).abs ≤ pow2Z 950 ∧
    (∀ twoRhoLo : BitVec 64,
      2 * f64ValRat rhoJ - 4 * u64 * (2 * f64ValRat rhoJ).abs - 4 * eta64 ≤ f64ValRat twoRhoLo →
      f64ValRat twoRhoLo ≤ 2 * f64ValRat rhoJ →
      0 < f64ValRat twoRhoLo ∧
      (f64ValRat barC * f64ValRat barC).abs ≤ pow2Z 950 ∧
      ∀ sqHi : BitVec 64,
        f64ValRat barC * f64ValRat barC ≤ f64ValRat sqHi →
        f64ValRat sqHi ≤ f64ValRat barC * f64ValRat barC +
          4 * u64 * (f64ValRat barC * f64ValRat barC).abs + 4 * eta64 →
        (f64ValRat sqHi / f64ValRat twoRhoLo).abs ≤ pow2Z 950 ∧
        ∀ r : BitVec 64,
          f64ValRat sqHi / f64ValRat twoRhoLo ≤ f64ValRat r →
          f64ValRat r ≤ f64ValRat sqHi / f64ValRat twoRhoLo +
            4 * u64 * (f64ValRat sqHi / f64ValRat twoRhoLo).abs + 4 * eta64 →
          f64ValRat r ≤
            halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
            64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
            64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870)) := by
  have hu4 := u64_4_le_one_div_8
  have hrhoPos : 0 < f64ValRat rhoJ := by have := pow2Z_pos (-200); grind
  have h2r950 : (2 * f64ValRat rhoJ).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left (by grind)]
    have h201 : pow2Z 201 = 2 * pow2Z 200 := pow2Z_add_one 200
    have hle := pow2Z_le_of_le (show (201 : Int) ≤ 950 by omega); grind
  have heLeRhoU : 4 * eta64 ≤ 4 * u64 * (2 * f64ValRat rhoJ) := by
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h2 : 8 * u64 * pow2Z (-200) = pow2Z (-250) := by
      unfold u64; rw [show (-250 : Int) = ((3 : Nat) : Int) + (-53) + (-200) by omega,
        pow2Z_add, pow2Z_add, pow2Z_ofNat_eq 3]; grind
    have hle := pow2Z_le_of_le (show (-1073 : Int) ≤ -250 by omega)
    have hm := Rat.mul_le_mul_of_nonneg_left hrhoLo (by have := u64_pos; grind : 0 ≤ 8 * u64)
    grind
  refine ⟨h2r950, fun twoRhoLo h2rGe h2rLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left (by grind)] at h2rGe
  have h2rLower : (1 - 8 * u64) * (2 * f64ValRat rhoJ) ≤ f64ValRat twoRhoLo := by grind
  have h2rHalf : f64ValRat rhoJ ≤ f64ValRat twoRhoLo := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) / 2 ≤ 1 - 8 * u64)
      (by grind : 0 ≤ 2 * f64ValRat rhoJ)
    grind
  have h2rPos : 0 < f64ValRat twoRhoLo := by grind
  -- Bound `|barC| ≤ 2 * rho * M_β + 4 * eta64`
  have hrbNN : 0 ≤ f64ValRat rhoJ * f64ValRat b := Rat.mul_nonneg (Rat.le_of_lt hrhoPos) (by grind)
  have hraNN : 0 ≤ f64ValRat rhoJ * f64ValRat a := Rat.mul_nonneg (Rat.le_of_lt hrhoPos) ha0
  rw [rat_abs_eq, ite_eq_left hrbNN] at hrbLe
  rw [rat_abs_eq, ite_eq_left hraNN] at hraGe
  have hbarAbs : (f64ValRat barC).abs ≤ 2 * (f64ValRat rhoJ * M_β) + 4 * eta64 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_right hu4 hrbNN
    have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 hraNN
    have hm3 := Rat.mul_le_mul_of_nonneg_left hbM (Rat.le_of_lt hrhoPos)
    rw [rat_abs_le_iff]; grind
  have hbarSqBound : ratSq (f64ValRat barC) ≤
      4 * ratSq (f64ValRat rhoJ) * ratSq M_β + 32 * ratSq eta64 := by
    have h1 :=
      rat_sq_le_sq_of_abs_le (a := f64ValRat barC) (b := 2 * (f64ValRat rhoJ * M_β) + 4 * eta64)
      (by rw [rat_abs_eq (2 * (f64ValRat rhoJ * M_β) + 4 * eta64),
            ite_eq_left (by have := Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hMβ0
                            have := eta64_pos; grind)]
          exact hbarAbs)
    have h2 := rat_sq_add_le_two_mul (2 * (f64ValRat rhoJ * M_β)) (4 * eta64)
    have h3 : ratSq (2 * (f64ValRat rhoJ * M_β)) = 4 * ratSq (f64ValRat rhoJ) * ratSq M_β := by
      unfold ratSq; grind
    have h4 : ratSq (4 * eta64) = 16 * ratSq eta64 := by unfold ratSq; grind
    have h5 : 2 * ratSq (2 * (f64ValRat rhoJ * M_β)) = 8 * ratSq (f64ValRat rhoJ) * ratSq M_β := by
      rw [h3]; grind
    -- Wait: `2 * 4 = 8`, NOT `4`! Use `ratSq (a + b) ≤ 2 a^2 + 2 b^2` => `8 * rho^2 * M_β^2 + 32 *
    -- eta64^2`!
    -- Even better: `hbarAbs` is actually `≤ (5/4) * (rhoJ * M_β) + 4 * eta64`, so `2 * (25/16) =
    -- 25/8 ≤ 4`!!
    have hbarAbsTight : (f64ValRat barC).abs ≤ (5 / 4) * (f64ValRat rhoJ * M_β) + 4 * eta64 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_right hu4 hrbNN
      have hm2 := Rat.mul_le_mul_of_nonneg_right hu4 hraNN
      have hm3 := Rat.mul_le_mul_of_nonneg_left hbM (Rat.le_of_lt hrhoPos)
      rw [rat_abs_le_iff]; grind
    have h1' :=
      rat_sq_le_sq_of_abs_le (a := f64ValRat barC) (b :=
      (5 / 4) * (f64ValRat rhoJ * M_β) + 4 * eta64)
      (by rw [rat_abs_eq ((5 / 4) * (f64ValRat rhoJ * M_β) + 4 * eta64),
            ite_eq_left (by have := Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hMβ0
                            have := eta64_pos; grind)]
          exact hbarAbsTight)
    have h2' := rat_sq_add_le_two_mul ((5 / 4) * (f64ValRat rhoJ * M_β)) (4 * eta64)
    have h3' : ratSq ((5 / 4) * (f64ValRat rhoJ * M_β)) =
      (25 / 16) * (ratSq (f64ValRat rhoJ) * ratSq M_β) := by
      unfold ratSq; grind
    have hnn := Rat.mul_nonneg (ratSq_nonneg (f64ValRat rhoJ)) (ratSq_nonneg M_β)
    grind
  have hbarSqNN : 0 ≤ f64ValRat barC * f64ValRat barC := ratSq_nonneg (f64ValRat barC)
  have hbarSq950 : (f64ValRat barC * f64ValRat barC).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq (f64ValRat barC * f64ValRat barC), ite_eq_left hbarSqNN]
    have hrm : f64ValRat rhoJ * M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul (Rat.le_of_lt hrhoPos) hMβ0 (Rat.le_trans hrhoM hMρBd) hMβBd
      rwa [← pow2Z_add] at hm
    have hrmSq : ratSq (f64ValRat rhoJ) * ratSq M_β ≤ pow2Z 800 := by
      have h1 : ratSq (f64ValRat rhoJ) * ratSq M_β = ratSq (f64ValRat rhoJ * M_β) := by
        unfold ratSq; grind
      rw [h1]; have hm := rat_mul_le_mul (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hMβ0)
        (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hMβ0) hrm hrm
      rwa [← pow2Z_add] at hm
    have heSq : 32 * ratSq eta64 ≤ pow2Z 800 := by
      have h1 : ratSq eta64 = pow2Z (-2150) := by unfold ratSq eta64; rw [← pow2Z_add]; rfl
      have h2 : 32 * pow2Z (-2150) = pow2Z (-2145) := by
        rw [show (-2145 : Int) = ((5 : Nat) : Int) + (-2150) by omega,
          pow2Z_add, pow2Z_ofNat_eq 5]; grind
      rw [h1, h2]; exact pow2Z_le_of_le (by omega)
    have h803 : pow2Z 803 = 8 * pow2Z 800 := by
      rw [show (803 : Int) = 802 + 1 by omega, pow2Z_add_one,
          show (802 : Int) = 801 + 1 by omega, pow2Z_add_one,
          show (801 : Int) = 800 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (803 : Int) ≤ 950 by omega)
    have := pow2Z_pos 800; change ratSq (f64ValRat barC) ≤ pow2Z 950; grind
  refine ⟨h2rPos, hbarSq950, fun sqHi hsqGe hsqLe => ?_⟩
  rw [rat_abs_eq (f64ValRat barC * f64ValRat barC), ite_eq_left hbarSqNN] at hsqLe
  have hsqNN : 0 ≤ f64ValRat sqHi := Rat.le_trans (ratSq_nonneg _) hsqGe
  have hdivNN : 0 ≤ f64ValRat sqHi / f64ValRat twoRhoLo := rat_div_nonneg hsqNN h2rPos
  -- Bound `barC^2 / (2 * rhoJ) ≤ 2 * M_ρ * M_β^2 + pow2Z (-870)`
  have hQuadUb : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤
      2 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
    rw [rat_div_le_iff (by grind)]
    have h1 : ratSq (f64ValRat rhoJ) = f64ValRat rhoJ * f64ValRat rhoJ := rfl
    have h2 : 4 * ratSq (f64ValRat rhoJ) * ratSq M_β ≤ 4 * M_ρ * ratSq M_β * f64ValRat rhoJ := by
      have hm := Rat.mul_le_mul_of_nonneg_right hrhoM
        (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) (ratSq_nonneg M_β))
      rw [h1]; grind
    have h3 : 32 * ratSq eta64 ≤ pow2Z (-870) * (2 * f64ValRat rhoJ) := by
      have he : 32 * ratSq eta64 = pow2Z (-2145) := by
        unfold ratSq eta64
        rw [← pow2Z_add, show (-1075 : Int) + (-1075) = -2150 by omega,
          show (-2145 : Int) = ((5 : Nat) : Int) + (-2150) by omega,
          pow2Z_add, pow2Z_ofNat_eq 5]; grind
      have hlo : pow2Z (-1069) ≤ pow2Z (-870) * (2 * f64ValRat rhoJ) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hrhoLo (by have := pow2Z_pos (-870); grind :
          0 ≤ 2 * pow2Z (-870))
        have hpow : 2 * pow2Z (-870) * pow2Z (-200) = pow2Z (-1069) := by
          rw [show (-1069 : Int) = (-1070) + 1 by omega, pow2Z_add_one,
              show (-1070 : Int) = (-870) + (-200) by omega, pow2Z_add]; grind
        grind
      have hle := pow2Z_le_of_le (show (-2145 : Int) ≤ -1069 by omega)
      grind
    grind
  -- Bound `4 * eta64 / twoRhoLo ≤ 4 * pow2Z (-870)`
  have heDiv : 4 * eta64 / f64ValRat twoRhoLo ≤ 4 * pow2Z (-870) := by
    rw [rat_div_le_iff h2rPos]
    have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hrhoLo h2rHalf)
      (by have := pow2Z_pos (-870); grind : 0 ≤ 4 * pow2Z (-870))
    have h1 : 4 * eta64 = pow2Z (-1073) := by
      unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
        show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
    have h2 : 4 * pow2Z (-870) * pow2Z (-200) = pow2Z (-1068) := by
      rw [show (-1068 : Int) = ((2 : Nat) : Int) + ((-870) + (-200)) by omega,
        pow2Z_add, pow2Z_add, pow2Z_ofNat_eq 2]; grind
    have hle := pow2Z_le_of_le (show (-1073 : Int) ≤ -1068 by omega); grind
  -- Bound `1 / twoRhoLo ≤ (1 + 16 * u64) / (2 * rhoJ)`
  have hInvDiv : f64ValRat sqHi / f64ValRat twoRhoLo ≤
      (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) + 4 * pow2Z (-870) := by
    have h1 : f64ValRat sqHi / f64ValRat twoRhoLo ≤
        ((1 + 4 * u64) * ratSq (f64ValRat barC)) / f64ValRat twoRhoLo +
          4 * eta64 / f64ValRat twoRhoLo := by
      have hsplit : ((1 + 4 * u64) * ratSq (f64ValRat barC) + 4 * eta64) / f64ValRat twoRhoLo =
          ((1 + 4 * u64) * ratSq (f64ValRat barC)) / f64ValRat twoRhoLo +
          4 * eta64 / f64ValRat twoRhoLo := by
        have hne : f64ValRat twoRhoLo ≠ 0 := by grind
        grind
      rw [← hsplit]; exact rat_div_le_div_of_nonneg_right (by unfold ratSq; grind) h2rPos
    have h2 : ((1 + 4 * u64) * ratSq (f64ValRat barC)) / f64ValRat twoRhoLo ≤
        (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) := by
      have hfactor : (1 + 4 * u64) ≤ (1 + 16 * u64) * (1 - 8 * u64) := by
        have hu128 : 128 * u64 ≤ 4 := by have := u64_4_le_one_div_8; grind
        have hm := Rat.mul_le_mul_of_nonneg_right hu128 (Rat.le_of_lt u64_pos); grind
      rw [rat_div_le_iff h2rPos]
      have hm1 := Rat.mul_le_mul_of_nonneg_left h2rLower
        (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + 16 * u64)
          (rat_div_nonneg (ratSq_nonneg (f64ValRat barC)) (by grind : 0 < 2 * f64ValRat rhoJ)))
      have hcancel : (1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) *
          ((1 - 8 * u64) * (2 * f64ValRat rhoJ)) =
          ((1 + 16 * u64) * (1 - 8 * u64)) * ratSq (f64ValRat barC) := by
        have hne : 2 * f64ValRat rhoJ ≠ 0 := by grind
        grind
      have hm2 := Rat.mul_le_mul_of_nonneg_right hfactor (ratSq_nonneg (f64ValRat barC))
      grind
    grind
  have hdiv950 : (f64ValRat sqHi / f64ValRat twoRhoLo).abs ≤ pow2Z 950 := by
    rw [rat_abs_eq, ite_eq_left hdivNN]
    have hMrMbSq : M_ρ * ratSq M_β ≤ pow2Z 600 := by
      have hMbSq : ratSq M_β ≤ pow2Z 400 := by
        have hm := rat_mul_le_mul hMβ0 hMβ0 hMβBd hMβBd; rwa [← pow2Z_add] at hm
      have hm := rat_mul_le_mul hMρ0 (ratSq_nonneg M_β) hMρBd hMbSq; rwa [← pow2Z_add] at hm
    have h16u : 1 + 16 * u64 ≤ 2 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right h16u
      (rat_div_nonneg (ratSq_nonneg (f64ValRat barC)) (by grind : 0 < 2 * f64ValRat rhoJ))
    have h870 : pow2Z (-870) ≤ pow2Z 600 := pow2Z_le_of_le (by omega)
    have h604 : pow2Z 604 = 16 * pow2Z 600 := by
      rw [show (604 : Int) = 603 + 1 by omega, pow2Z_add_one,
          show (603 : Int) = 602 + 1 by omega, pow2Z_add_one,
          show (602 : Int) = 601 + 1 by omega, pow2Z_add_one,
          show (601 : Int) = 600 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (604 : Int) ≤ 950 by omega)
    have := pow2Z_pos 600; grind
  -- Sliver lemma: `barC^2 / (2*rho) - halfConjExact barC rho a b ≤ u64 * M_ρ * M_β^2 + pow2Z
  -- (-870)`
  have hSliver : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) ≤
      halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
      u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
    have hSliverHelper : ∀ x : Rat, 0 ≤ x → x ≤ M_β →
        (f64ValRat barC - f64ValRat rhoJ * x).abs ≤
          4 * u64 * (f64ValRat rhoJ * x) + 4 * eta64 →
        ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) -
          (f64ValRat barC * x - (f64ValRat rhoJ / 2) * ratSq x) ≤
          u64 * (M_ρ * ratSq M_β) + pow2Z (-870) := by
      intro x hx0 hxM hdiff
      have hId : ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ) -
          (f64ValRat barC * x - (f64ValRat rhoJ / 2) * ratSq x) =
          ratSq (f64ValRat barC - f64ValRat rhoJ * x) / (2 * f64ValRat rhoJ) := by
        have hne : f64ValRat rhoJ ≠ 0 := by grind
        unfold ratSq; grind
      rw [hId, rat_div_le_iff (by grind)]
      have hsq1 := rat_sq_le_sq_of_abs_le
        (a := f64ValRat barC - f64ValRat rhoJ * x)
        (b := 4 * u64 * (f64ValRat rhoJ * x) + 4 * eta64)
        (by rw [rat_abs_eq (4 * u64 * (f64ValRat rhoJ * x) + 4 * eta64),
              ite_eq_left (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
                                (Rat.mul_nonneg (Rat.le_of_lt hrhoPos) hx0)
                              have := eta64_pos; grind)]
            exact hdiff)
      have hsq2 := rat_sq_add_le_two_mul (4 * u64 * (f64ValRat rhoJ * x)) (4 * eta64)
      have h32u : 32 * ratSq u64 ≤ 2 * u64 := by
        have hu16 : 16 * u64 ≤ 1 := by grind
        have hm := Rat.mul_le_mul_of_nonneg_right hu16 (Rat.le_of_lt u64_pos)
        unfold ratSq; grind
      have hrxSq : ratSq (f64ValRat rhoJ) * ratSq x ≤ M_ρ * ratSq M_β * f64ValRat rhoJ := by
        have hx2 := rat_mul_le_mul hx0 hx0 hxM hxM
        have hm := rat_mul_le_mul (Rat.le_of_lt hrhoPos) (ratSq_nonneg x) hrhoM hx2
        have hm2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hrhoPos)
        unfold ratSq at hm hm2 ⊢; grind
      have hmA := rat_mul_le_mul (by have := ratSq_nonneg u64; grind : 0 ≤ 32 * ratSq u64)
        (Rat.mul_nonneg (ratSq_nonneg _) (ratSq_nonneg x)) h32u hrxSq
      have he32 : 32 * ratSq eta64 ≤ pow2Z (-870) * (2 * f64ValRat rhoJ) := by
        have he : 32 * ratSq eta64 = pow2Z (-2145) := by
          unfold ratSq eta64
          rw [← pow2Z_add, show (-1075 : Int) + (-1075) = -2150 by omega,
            show (-2145 : Int) = ((5 : Nat) : Int) + (-2150) by omega,
            pow2Z_add, pow2Z_ofNat_eq 5]; grind
        have hlo : pow2Z (-1069) ≤ pow2Z (-870) * (2 * f64ValRat rhoJ) := by
          have hm := Rat.mul_le_mul_of_nonneg_left hrhoLo
            (by have := pow2Z_pos (-870); grind : 0 ≤ 2 * pow2Z (-870))
          have hpow : 2 * pow2Z (-870) * pow2Z (-200) = pow2Z (-1069) := by
            rw [show (-1069 : Int) = (-1070) + 1 by omega, pow2Z_add_one,
                show (-1070 : Int) = (-870) + (-200) by omega, pow2Z_add]; grind
          grind
        have hle := pow2Z_le_of_le (show (-2145 : Int) ≤ -1069 by omega); grind
      have hEq1 : 2 * ratSq (4 * u64 * (f64ValRat rhoJ * x)) =
          (32 * ratSq u64) * (ratSq (f64ValRat rhoJ) * ratSq x) := by unfold ratSq; grind
      have hEq2 : 2 * ratSq (4 * eta64) = 32 * ratSq eta64 := by unfold ratSq; grind
      have hEq3 : (2 * u64) * (M_ρ * ratSq M_β * f64ValRat rhoJ) =
          u64 * (M_ρ * ratSq M_β) * (2 * f64ValRat rhoJ) := by grind
      grind
    by_cases h1 : f64ValRat barC < f64ValRat rhoJ * f64ValRat a
    · rw [halfConjExact_eq_lo hrhoPos hab (by grind)]
      have hd : (f64ValRat barC - f64ValRat rhoJ * f64ValRat a).abs ≤
          4 * u64 * (f64ValRat rhoJ * f64ValRat a) + 4 * eta64 := by rw [rat_abs_le_iff]; grind
      have := hSliverHelper (f64ValRat a) ha0 (by grind) hd; grind
    · by_cases h2 : f64ValRat rhoJ * f64ValRat b < f64ValRat barC
      · rw [halfConjExact_eq_hi hrhoPos hab (by grind)]
        have hd : (f64ValRat barC - f64ValRat rhoJ * f64ValRat b).abs ≤
            4 * u64 * (f64ValRat rhoJ * f64ValRat b) + 4 * eta64 := by rw [rat_abs_le_iff]; grind
        have := hSliverHelper (f64ValRat b) (by grind) hbM hd; grind
      · rw [halfConjExact_eq_quad hrhoPos (by grind) (by grind)]
        have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β))
        have := pow2Z_pos (-870); grind
  refine ⟨hdiv950, fun r hrGe hrLe => ?_⟩
  rw [rat_abs_eq, ite_eq_left hdivNN] at hrLe
  have hQNN := rat_div_nonneg (ratSq_nonneg (f64ValRat barC)) (by grind : 0 < 2 * f64ValRat rhoJ)
  have hm1 := Rat.mul_le_mul_of_nonneg_left hQuadUb (by have := u64_pos; grind : 0 ≤ 16 * u64)
  have hm2 := Rat.mul_le_mul_of_nonneg_left hInvDiv (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hm3 := Rat.mul_le_mul_of_nonneg_left hQuadUb (by have := u64_pos; grind : 0 ≤ 8 * u64)
  have h16u : 1 + 16 * u64 ≤ 2 := by grind
  have hm4 := Rat.mul_le_mul_of_nonneg_right h16u hQNN
  have h4uP : 4 * u64 * (4 * pow2Z (-870)) ≤ pow2Z (-870) := by
    have h :=
      Rat.mul_le_mul_of_nonneg_right hu4 (by have := pow2Z_pos (-870); grind : 0 ≤ 4 * pow2Z (-870))
    have heq : 4 * u64 * (4 * pow2Z (-870)) = (4 * u64) * (4 * pow2Z (-870)) := by grind
    have := pow2Z_pos (-870); grind
  have h16uP : 16 * u64 * pow2Z (-870) ≤ pow2Z (-870) := by
    have :=
      Rat.mul_le_mul_of_nonneg_right (by grind : 16 * u64 ≤ 1) (Rat.le_of_lt (pow2Z_pos (-870)))
    grind
  have h8uP : 8 * u64 * pow2Z (-870) ≤ pow2Z (-870) := by
    have :=
      Rat.mul_le_mul_of_nonneg_right (by grind : 8 * u64 ≤ 1) (Rat.le_of_lt (pow2Z_pos (-870)))
    grind
  have h1NN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMβ0 hMc0)
  have h2NN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β))
  have h3NN := Rat.mul_nonneg hMβ0 (Rat.le_of_lt eta64_pos)
  have h4NN := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos)
  have h5NN := pow2Z_pos (-870); have := eta64_pos
  have hDist1 : 16 * u64 * (2 * (M_ρ * ratSq M_β) + pow2Z (-870)) =
      32 * u64 * (M_ρ * ratSq M_β) + 16 * u64 * pow2Z (-870) := by grind
  have hDist2 : 8 * u64 * (2 * (M_ρ * ratSq M_β) + pow2Z (-870)) =
      16 * u64 * (M_ρ * ratSq M_β) + 8 * u64 * pow2Z (-870) := by grind
  have hDist3 : 4 * u64 * ((1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) +
      4 * pow2Z (-870)) =
      4 * u64 * ((1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ))) +
      4 * u64 * (4 * pow2Z (-870)) := by grind
  have hDist4 : 4 * u64 * ((1 + 16 * u64) * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ))) ≤
      8 * u64 * (ratSq (f64ValRat barC) / (2 * f64ValRat rhoJ)) := by
    have := Rat.mul_le_mul_of_nonneg_left hm4 (by have := u64_pos; grind : 0 ≤ 4 * u64); grind
  grind

/-! ## 2. `bwen_half_conj_hi_comp_wp` -/

set_option maxHeartbeats 500000 in
public theorem bwen_half_conj_hi_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoCompSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiCompSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiCompSpec) :
    ∀ xs m Q X, bwenHalfConjHiCompSpec xs m Q X → Func.wp Γ bwen_half_conj_hi_body xs m Q X := by
  rintro ⟨barC, rhoJ, a, b, ⟨⟩⟩ mem Q X
    ⟨M_c, M_β, M_ρ, hbarF, hrhoF, haF, hbF, hMc0, hMcBd, hbarBd,
      hMβ0, hMβBd, ha0, hab, hbM, hMρ0, hMρBd, hrho0, hrhoM, hrhoSep, hQ⟩
  unfold Func.wp bwen_half_conj_hi_body
  have hQp : BoxP (∀ r : BitVec 64,
      (f64IsFinite r = true ∧
       (∀ x : Rat, f64ValRat a ≤ x → x ≤ f64ValRat b →
         f64ValRat barC * x - (f64ValRat rhoJ / 2) * ratSq x ≤ f64ValRat r) ∧
       f64ValRat r ≤
         halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a) (f64ValRat b) +
         64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
         64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870)) →
      Q (r, ()) mem) := ⟨fun r ⟨h1, h2, h3⟩ => hQ r h1 h2 h3⟩
  clear hQ
  have herrNN : 0 ≤ 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) +
      64 * (M_β + M_ρ + 1) * eta64 + 64 * pow2Z (-870) := by
    have h1a := Rat.mul_nonneg hMβ0 hMc0
    have h1b := Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β)
    have h1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 64 * u64)
      (by grind : 0 ≤ M_β * M_c + M_ρ * ratSq M_β)
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 64 * (M_β + M_ρ + 1)) (Rat.le_of_lt eta64_pos)
    have h3 := pow2Z_pos (-870); grind
  have hrhoGe0 : fcmpLeaf .ge .d rhoJ 0#64 = true := (fcmpLeaf_ge_zero_iff hrhoF).mpr hrho0
  have haGe0 : fcmpLeaf .ge .d a 0#64 = true := (fcmpLeaf_ge_zero_iff haF).mpr ha0
  have habLe : fcmpLeaf .le .d a b = true := (fcmpLeaf_eq_rat_le haF hbF).mpr hab
  have hbNotNan : ¬((9218868437227405312 : BitVec 64).toNat <
    (b &&& 9223372036854775807).toNat) := by
    intro hlt
    have hnan := (f64IsNaN_iff b).mpr (by rw [BitVec.lt_def]; exact hlt)
    have hnot := isFloatNaN_of_f64IsFinite_true hbF; rw [hnan] at hnot; cases hnot
  sym =>
    fstep
    ftactic =>
      clear hJ
      sym =>
        fsteps_nogrp
        · -- Branch 1: `b == 0.0` -> `0.0`
          tactic =>
            have hb0 : f64ValRat b = 0 := (fcmpLeaf_eq_zero_iff hbF).mp (by assumption)
            have ha0' : f64ValRat a = 0 := by grind
            refine hQp.unbox 0#64 ⟨f64IsFinite_zero, fun x hax hxb => ?_, ?_⟩
            · have hx0 : x = 0 := by grind
              subst hx0; rw [f64ValRat_zero]; unfold ratSq; grind
            · rw [f64ValRat_zero, ha0', hb0]
              have h0 : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) 0 0 = 0 := by
                obtain ⟨x, hx1, hx2, hxEq⟩ := halfConjExact_attained_nn hrho0 (Rat.le_refl (a := 0))
                have : x = 0 := by grind
                subst this; rw [hxEq]; unfold ratSq; grind
              rw [h0]; grind
        · -- Branch 2: `rho_j == 0.0`, finite `b`, `bar_c >= 0.0`: `f64_mul_hi(bar_c, b)`
          ftactic =>
            have hrho0' : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
            have hbarNN : 0 ≤ f64ValRat barC := (fcmpLeaf_ge_zero_iff hbarF).mp (by assumption)
            have hcbAbs : (f64ValRat barC * f64ValRat b).abs ≤ pow2Z 950 := by
              rw [rat_abs_mul, rat_abs_eq (f64ValRat b), ite_eq_left (by grind)]
              have hm1 := rat_mul_le_mul (rat_abs_nonneg _) (by grind) hbarBd hbM
              have hm2 := rat_mul_le_mul hMc0 hMβ0 hMcBd hMβBd; rw [← pow2Z_add] at hm2
              exact Rat.le_trans (Rat.le_trans hm1 hm2) (pow2Z_le_of_le (by omega))
            refine head_wp_call (vs := (barC, b, ())) rfl
              (hMulHi (barC, b, ()) mem _ X ⟨hbarF, hbF, hcbAbs, fun r hrF hrGe hrLe => ?_⟩)
            sym =>
              fsteps
              tactic =>
                refine hQp.unbox r ⟨hrF, fun x hax hxb => ?_, ?_⟩
                · rw [hrho0']; have := Rat.mul_le_mul_of_nonneg_left hxb hbarNN; grind
                · have hex : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a)
                    (f64ValRat b) =
                      f64ValRat barC * f64ValRat b := by
                    unfold halfConjExact; simp [hrho0', hbarNN]
                  have hcbM : (f64ValRat barC * f64ValRat b).abs ≤ M_β * M_c := by
                    rw [rat_abs_mul, rat_abs_eq (f64ValRat b), ite_eq_left (by grind)]
                    have hm := rat_mul_le_mul (rat_abs_nonneg _) (by grind) hbarBd hbM; grind
                  have hm :=
                    Rat.mul_le_mul_of_nonneg_left hcbM (by have := u64_pos; grind : 0 ≤ 4 * u64)
                  have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMβ0 hMc0)
                  have h2 :=
                    Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β))
                  have h3 := Rat.mul_nonneg (by grind : 0 ≤ M_β + M_ρ + 1) (Rat.le_of_lt eta64_pos)
                  have h4 := pow2Z_pos (-870); have := eta64_pos
                  have hdist : 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) =
                      64 * u64 * (M_β * M_c) + 64 * u64 * (M_ρ * ratSq M_β) := by grind
                  have hdist2 : 64 * (M_β + M_ρ + 1) * eta64 =
                      64 * M_β * eta64 + 64 * M_ρ * eta64 + 64 * eta64 := by grind
                  have hmb0 := Rat.mul_nonneg hMβ0 (Rat.le_of_lt eta64_pos)
                  have hmr0 := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos)
                  rw [hex]; grind
        · -- Branch 3: `rho_j == 0.0`, finite `b`, `bar_c < 0.0`, `a == 0.0` -> `0.0`
          tactic =>
            have hrho0' : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
            have ha0' : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
            have hbarLe : f64ValRat barC ≤ 0 := by
              by_cases h : f64ValRat barC ≤ 0; · exact h
              · exfalso; have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (by grind)
                have h2 : fcmpLeaf .ge .d barC 0#64 = false := (by assumption)
                rw [h1] at h2; cases h2
            refine hQp.unbox 0#64 ⟨f64IsFinite_zero, fun x hax _ => ?_, ?_⟩
            · rw [hrho0', f64ValRat_zero]; have := Rat.mul_le_mul_of_nonneg_left (by grind : 0 ≤ x)
                (by grind : 0 ≤ -f64ValRat barC); grind
            · have h0 : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a)
                (f64ValRat b) = 0 := by
                unfold halfConjExact; rw [hrho0', ha0']; simp only [Rat.lt_irrefl, ↓reduceIte]
                by_cases h0' : 0 ≤ f64ValRat barC
                · have : f64ValRat barC = 0 := by grind
                  simp [this]
                · simp [h0']
              rw [f64ValRat_zero, h0]; grind
        · -- Branch 4: `rho_j == 0.0`, finite `b`, `bar_c < 0.0`, `a > 0`: `f64_mul_hi(bar_c, a)`
          ftactic =>
            have hrho0' : f64ValRat rhoJ = 0 := (fcmpLeaf_eq_zero_iff hrhoF).mp (by assumption)
            have hbarLt : f64ValRat barC < 0 := by
              by_cases h : f64ValRat barC < 0; · exact h
              · exfalso; have h1 := (fcmpLeaf_ge_zero_iff hbarF).mpr (by grind)
                have h2 : fcmpLeaf .ge .d barC 0#64 = false := (by assumption)
                rw [h1] at h2; cases h2
            have hcaAbs : (f64ValRat barC * f64ValRat a).abs ≤ pow2Z 950 := by
              rw [rat_abs_mul, rat_abs_eq (f64ValRat a), ite_eq_left ha0]
              have hm1 := rat_mul_le_mul (rat_abs_nonneg _) ha0 hbarBd (Rat.le_trans hab hbM)
              have hm2 := rat_mul_le_mul hMc0 hMβ0 hMcBd hMβBd; rw [← pow2Z_add] at hm2
              exact Rat.le_trans (Rat.le_trans hm1 hm2) (pow2Z_le_of_le (by omega))
            refine head_wp_call (vs := (barC, a, ())) rfl
              (hMulHi (barC, a, ()) mem _ X ⟨hbarF, haF, hcaAbs, fun r hrF hrGe hrLe => ?_⟩)
            sym =>
              fsteps
              tactic =>
                refine hQp.unbox r ⟨hrF, fun x hax _ => ?_, ?_⟩
                · rw [hrho0']
                  have := Rat.mul_le_mul_of_nonneg_left hax (by grind : 0 ≤ -f64ValRat barC)
                  grind
                · have hex : halfConjExact (f64ValRat barC) (f64ValRat rhoJ) (f64ValRat a)
                    (f64ValRat b) =
                      f64ValRat barC * f64ValRat a := by
                    unfold halfConjExact; simp [hrho0', show ¬(0 ≤ f64ValRat barC) by grind]
                  have hcaM : (f64ValRat barC * f64ValRat a).abs ≤ M_β * M_c := by
                    rw [rat_abs_mul, rat_abs_eq (f64ValRat a), ite_eq_left ha0]
                    have hm := rat_mul_le_mul (rat_abs_nonneg _) ha0 hbarBd (Rat.le_trans hab hbM)
                    grind
                  have hm :=
                    Rat.mul_le_mul_of_nonneg_left hcaM (by have := u64_pos; grind : 0 ≤ 4 * u64)
                  have h1 := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMβ0 hMc0)
                  have h2 :=
                    Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρ0 (ratSq_nonneg M_β))
                  have h3 := Rat.mul_nonneg (by grind : 0 ≤ M_β + M_ρ + 1) (Rat.le_of_lt eta64_pos)
                  have h4 := pow2Z_pos (-870); have := eta64_pos
                  have hdist : 64 * u64 * (M_β * M_c + M_ρ * ratSq M_β) =
                      64 * u64 * (M_β * M_c) + 64 * u64 * (M_ρ * ratSq M_β) := by grind
                  have hdist2 : 64 * (M_β + M_ρ + 1) * eta64 =
                      64 * M_β * eta64 + 64 * M_ρ * eta64 + 64 * eta64 := by grind
                  have hmb0 := Rat.mul_nonneg hMβ0 (Rat.le_of_lt eta64_pos)
                  have hmr0 := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos)
                  rw [hex]; grind
        · -- Dead: `!iv_is_finite(b)`
          tactic => exact False.elim (not_iv_is_finite_false hbF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hbF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hbF (by assumption))
        · -- Branch 8: `rho_j > 0.0`
          ftactic =>
            have hrhoPos : 0 < f64ValRat rhoJ := by
              by_cases h : 0 < f64ValRat rhoJ; · exact h
              · exfalso; have h0 : f64ValRat rhoJ = 0 := by grind
                have h1 := (fcmpLeaf_eq_zero_iff hrhoF).mpr h0
                have h2 : fcmpLeaf .eq .d rhoJ 0#64 = false := (by assumption)
                rw [h1] at h2; cases h2
            have hrhoLo : pow2Z (-200) ≤ f64ValRat rhoJ := by
              rcases hrhoSep with h0 | hlo
              · exfalso; grind
              · exact hlo
            have hraAbs : (f64ValRat rhoJ * f64ValRat a).abs ≤ pow2Z 950 := by
              rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrho0 ha0)]
              have hm :=
                rat_mul_le_mul hrho0 ha0 (Rat.le_trans hrhoM hMρBd) (Rat.le_trans (by grind) hMβBd)
              rw [← pow2Z_add] at hm; exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
            refine head_wp_call (vs := (rhoJ, a, ())) rfl
              (hMulLo (rhoJ, a, ()) mem _ X ⟨hrhoF, haF, hraAbs, fun raLo hraF hraGe hraLe => ?_⟩)
            sym =>
              fstep
              ftactic =>
                have hAfterLeft : BoxP (f64ValRat raLo < f64ValRat barC → J () mem) := ⟨by
                  intro hBarGtRa
                  apply hJ () mem
                  sym =>
                    fstep
                    ftactic =>
                      have hJquad : BoxP ((∃ rbHi : BitVec 64,
                          f64ValRat rhoJ * f64ValRat b ≤ f64ValRat rbHi ∧
                          f64ValRat rbHi ≤ f64ValRat rhoJ * f64ValRat b +
                            4 * u64 * (f64ValRat rhoJ * f64ValRat b).abs + 4 * eta64 ∧
                          f64ValRat barC < f64ValRat rbHi) → J () mem) := ⟨by
                        rintro ⟨rbHi, hrbGe, hrbLe, hBarLtRb⟩
                        apply hJ () mem
                        have hInt := halfConj_interior_ub hMc0 hMβ0 hMβBd ha0 hab hbM hMρ0 hMρBd
                          hrhoLo hrhoM hraGe hraLe hrbGe hrbLe hBarGtRa hBarLtRb
                        sym =>
                          ftactic =>
                            refine head_wp_call (vs := (0x4000000000000000#64, rhoJ, ())) rfl
                              (hMulLo (0x4000000000000000#64, rhoJ, ()) mem _ X ⟨f64IsFinite_two,
                                hrhoF,
                                by rw [f64ValRat_two]; exact hInt.1,
                                fun twoRhoLo h2rF h2rGe h2rLe => ?_⟩)
                            rw [f64ValRat_two] at h2rGe h2rLe
                            obtain ⟨h2rPos, hsq950, hStepSq⟩ := hInt.2 twoRhoLo h2rGe h2rLe
                            sym =>
                              fstep
                              ftactic =>
                                clear hJ
                                sym =>
                                  fsteps
                                  · ftactic =>
                                      refine head_wp_call (vs := (barC, barC, ())) rfl
                                        (hMulHi (barC, barC, ()) mem _ X ⟨hbarF, hbarF, hsq950,
                                          fun sqHi hsqF hsqGe hsqLe => ?_⟩)
                                      obtain ⟨hdiv950, hStepDiv⟩ := hStepSq sqHi hsqGe hsqLe
                                      sym =>
                                        ftactic =>
                                          refine head_wp_call (vs := (sqHi, twoRhoLo, ())) rfl
                                            (hDivHi (sqHi, twoRhoLo, ()) mem _ X ⟨hsqF, h2rF,
                                              by grind, hdiv950,
                                              fun r hrF hrGe hrLe => ?_⟩)
                                          have hrUb := hStepDiv r hrGe hrLe
                                          sym =>
                                            fsteps
                                            tactic =>
                                              refine hQp.unbox r ⟨hrF, fun x hax _ => ?_, hrUb⟩
                                              have h1 := halfConj_fenchel_ineq_quad
                                                (c := f64ValRat barC) (bar_c :=
                                                  f64ValRat barC) (x := x)
                                                hrhoPos Rat.le_refl (Rat.le_trans ha0 hax)
                                              have hinv := rat_one_div_le_one_div h2rPos h2rLe
                                              have h2 := Rat.mul_le_mul_of_nonneg_left hinv
                                                (ratSq_nonneg (f64ValRat barC))
                                              have h3 := Rat.mul_le_mul_of_nonneg_right
                                                (show ratSq (f64ValRat barC) ≤
                                                  f64ValRat sqHi from hsqGe)
                                                (rat_div_nonneg (a := 1) (by decide) h2rPos)
                                              grind
                                  · tactic =>
                                      have hgt := (fcmpLeaf_gt_zero_iff h2rF).mpr h2rPos
                                      have hfl : fcmpLeaf .gt .d twoRhoLo 0#64 = false := by
                                        assumption
                                      rw [hgt] at hfl; cases hfl
                                  · tactic =>
                                      exact False.elim
                                        (not_iv_is_finite_false h2rF (by assumption))⟩
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hrbAbs : (f64ValRat rhoJ * f64ValRat b).abs ≤ pow2Z 950 := by
                              rw [rat_abs_eq, ite_eq_left (Rat.mul_nonneg hrho0 (by grind))]
                              have hm := rat_mul_le_mul hrho0 (by grind) (Rat.le_trans hrhoM hMρBd)
                                (Rat.le_trans hbM hMβBd)
                              rw [← pow2Z_add] at hm
                              exact Rat.le_trans hm (pow2Z_le_of_le (by omega))
                            refine head_wp_call (vs := (rhoJ, b, ())) rfl
                              (hMulHi (rhoJ, b, ()) mem _ X ⟨hrhoF, hbF, hrbAbs,
                                fun rbHi hrbF hrbGe hrbLe => ?_⟩)
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hrbLeBar : f64ValRat rbHi ≤ f64ValRat barC :=
                                    (fcmpLeaf_eq_rat_ge hbarF hrbF).mp (by assumption)
                                  have hEp := halfConj_endpoint_ub hMc0 hMcBd hbarBd hMβ0 hMβBd
                                    (by grind) hbM hMρ0 hMρBd hrho0 hrhoM
                                  refine head_wp_call (vs := (barC, b, ())) rfl
                                    (hMulHi (barC, b, ()) mem _ X ⟨hbarF, hbF, hEp.1,
                                      fun linHi hlinF hlinGe hlinLe => ?_⟩)
                                  sym =>
                                    ftactic =>
                                      refine head_wp_call (vs := (b, b, ())) rfl
                                        (hMulLo (b, b, ()) mem _ X ⟨hbF, hbF, hEp.2.1,
                                          fun bbLo hbbF hbbGe hbbLe => ?_⟩)
                                      obtain ⟨hrbb950, hStepRbb⟩ :=
                                        hEp.2.2 linHi hlinGe hlinLe bbLo hbbGe hbbLe
                                      sym =>
                                        ftactic =>
                                          refine head_wp_call (vs := (rhoJ, bbLo, ())) rfl
                                            (hMulLo (rhoJ, bbLo, ()) mem _ X ⟨hrhoF, hbbF, hrbb950,
                                              fun rbbLo hrbbF hrbbGe hrbbLe => ?_⟩)
                                          obtain ⟨hq950, hStepQ⟩ := hStepRbb rbbLo hrbbGe hrbbLe
                                          sym =>
                                            ftactic =>
                                              refine head_wp_call (vs :=
                                                (0x3FE0000000000000#64, rbbLo, ())) rfl
                                                (hMulLo (0x3FE0000000000000#64, rbbLo,
                                                  ()) mem _ X ⟨f64IsFinite_half, hrbbF,
                                                  by rw [f64ValRat_half]; exact hq950,
                                                  fun qLo hqF hqGe hqLe => ?_⟩)
                                              rw [f64ValRat_half] at hqGe hqLe
                                              obtain ⟨hsub950, hStepR⟩ := hStepQ qLo hqGe hqLe
                                              sym =>
                                                ftactic =>
                                                  refine head_wp_call (vs := (linHi, qLo, ())) rfl
                                                    (hSubHi (linHi, qLo, ()) mem _ X ⟨hlinF, hqF,
                                                      hsub950,
                                                      fun r hrF hrGe hrLe => ?_⟩)
                                                  have hrUb := hStepR r hrGe hrLe
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      refine hQp.unbox r ⟨hrF, fun x hax hxb =>
                                                        ?_, ?_⟩
                                                      · have h1 := halfConj_fenchel_ineq_hi
                                                          (c := f64ValRat barC) (bar_c :=
                                                            f64ValRat barC)
                                                          hrho0 Rat.le_refl (Rat.le_trans ha0 hax)
                                                            hxb
                                                          (Rat.le_trans hrbGe hrbLeBar)
                                                        have hqBd : f64ValRat qLo ≤
                                                            (f64ValRat rhoJ / 2) *
                                                              ratSq (f64ValRat b) := by
                                                          have hm1 :=
                                                            Rat.mul_le_mul_of_nonneg_left hbbLe
                                                            hrho0
                                                          unfold ratSq; grind
                                                        grind
                                                      · rw [halfConjExact_eq_hi hrhoPos hab
                                                          (Rat.le_trans hrbGe hrbLeBar)]
                                                        exact hrUb
                              · tactic =>
                                  have hlt : f64ValRat barC < f64ValRat rbHi := by
                                    by_cases h : f64ValRat barC < f64ValRat rbHi; · exact h
                                    · exfalso
                                      have h1 := (fcmpLeaf_eq_rat_ge hbarF hrbF).mpr (by grind)
                                      have h2 : fcmpLeaf .ge .d barC rbHi = false := by assumption
                                      rw [h1] at h2; cases h2
                                  exact hJquad.unbox ⟨rbHi, hrbGe, hrbLe, hlt⟩
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false hrbF (by assumption))
                        · tactic => exact False.elim (not_iv_is_finite_false hbF (by assumption))⟩
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `bar_c <= ra_lo` & `a == 0.0` -> `0.0`
                    tactic =>
                      have ha0' : f64ValRat a = 0 := (fcmpLeaf_eq_zero_iff haF).mp (by assumption)
                      have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo :=
                        (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                      refine hQp.unbox 0#64 ⟨f64IsFinite_zero, fun x hax _ => ?_, ?_⟩
                      · have h1 := halfConj_fenchel_ineq_lo
                          (c := f64ValRat barC) (bar_c := f64ValRat barC) (a := 0) (x := x)
                          hrho0 Rat.le_refl Rat.le_refl (by rw [ha0'] at hax; exact hax)
                          (by have := Rat.le_trans hbarLeRa hraLe; rw [ha0'] at this; grind)
                        rw [f64ValRat_zero]; unfold ratSq at h1 ⊢; grind
                      · rw [f64ValRat_zero,
                          halfConjExact_eq_lo hrhoPos hab (Rat.le_trans hbarLeRa hraLe), ha0',
                          show ratSq (0 : Rat) = 0 by unfold ratSq; grind]; grind
                  · -- `bar_c <= ra_lo` & `a > 0`: `lin_hi - quad_lo`
                    ftactic =>
                      have hbarLeRa : f64ValRat barC ≤ f64ValRat raLo :=
                        (fcmpLeaf_eq_rat_le hbarF hraF).mp (by assumption)
                      have hEp := halfConj_endpoint_ub hMc0 hMcBd hbarBd hMβ0 hMβBd
                        ha0 (by grind) hMρ0 hMρBd hrho0 hrhoM
                      refine head_wp_call (vs := (barC, a, ())) rfl
                        (hMulHi (barC, a, ()) mem _ X ⟨hbarF, haF, hEp.1,
                          fun linHi hlinF hlinGe hlinLe => ?_⟩)
                      sym =>
                        ftactic =>
                          refine head_wp_call (vs := (a, a, ())) rfl
                            (hMulLo (a, a, ()) mem _ X ⟨haF, haF, hEp.2.1,
                              fun aaLo haaF haaGe haaLe => ?_⟩)
                          obtain ⟨hraa950, hStepRaa⟩ := hEp.2.2 linHi hlinGe hlinLe aaLo haaGe haaLe
                          sym =>
                            ftactic =>
                              refine head_wp_call (vs := (rhoJ, aaLo, ())) rfl
                                (hMulLo (rhoJ, aaLo, ()) mem _ X ⟨hrhoF, haaF, hraa950,
                                  fun raaLo hraaF hraaGe hraaLe => ?_⟩)
                              obtain ⟨hq950, hStepQ⟩ := hStepRaa raaLo hraaGe hraaLe
                              sym =>
                                ftactic =>
                                  refine head_wp_call (vs := (0x3FE0000000000000#64, raaLo, ())) rfl
                                    (hMulLo (0x3FE0000000000000#64, raaLo,
                                      ()) mem _ X ⟨f64IsFinite_half, hraaF,
                                      by rw [f64ValRat_half]; exact hq950,
                                      fun qLo hqF hqGe hqLe => ?_⟩)
                                  rw [f64ValRat_half] at hqGe hqLe
                                  obtain ⟨hsub950, hStepR⟩ := hStepQ qLo hqGe hqLe
                                  sym =>
                                    ftactic =>
                                      refine head_wp_call (vs := (linHi, qLo, ())) rfl
                                        (hSubHi (linHi, qLo, ()) mem _ X ⟨hlinF, hqF, hsub950,
                                          fun r hrF hrGe hrLe => ?_⟩)
                                      have hrUb := hStepR r hrGe hrLe
                                      sym =>
                                        fsteps
                                        tactic =>
                                          refine hQp.unbox r ⟨hrF, fun x hax _ => ?_, ?_⟩
                                          · have h1 :=
                                              halfConj_fenchel_ineq_lo hrho0 Rat.le_refl ha0 hax
                                              (Rat.le_trans hbarLeRa hraLe)
                                            have hqBd : f64ValRat qLo ≤
                                                (f64ValRat rhoJ / 2) * ratSq (f64ValRat a) := by
                                              have hm1 := Rat.mul_le_mul_of_nonneg_left haaLe hrho0
                                              unfold ratSq; grind
                                            grind
                                          · rw [halfConjExact_eq_lo hrhoPos hab
                                              (Rat.le_trans hbarLeRa hraLe)]
                                            exact hrUb
                  · tactic =>
                      have hgt : f64ValRat raLo < f64ValRat barC := by
                        by_cases h : f64ValRat raLo < f64ValRat barC; · exact h
                        · exfalso
                          have h1 := (fcmpLeaf_eq_rat_le hbarF hraF).mpr (by grind)
                          have h2 : fcmpLeaf .le .d barC raLo = false := by assumption
                          rw [h1] at h2; cases h2
                      exact hAfterLeft.unbox hgt
                  · tactic => exact False.elim (not_iv_is_finite_false hraF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false haF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hrhoF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hbarF (by assumption))

/-! ## 3. `bwen_coord_conj_hi_p_comp_wp` -/

private theorem regime_M_dual_v_le_644 {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    R.M_dual_v ≤ pow2Z 644 ∧ R.δ_dual_v ≤ pow2Z 616 := by
  have hMaxDim : bwenMaxDim = 1048576 := rfl
  have hnM := R.hDims.2.1; have hpM := R.hDims.2.2.2
  have hn20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hnM
  have hp20 : (p : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
    rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hpM
  have hMr421 : R.M_r ≤ pow2Z 421 := by
    have hXB : R.M_X * R.M_β ≤ pow2Z 400 := by
      have hm := rat_mul_le_mul R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1
      rwa [← pow2Z_add] at hm
    have hm := rat_mul_le_mul (Rat.natCast_nonneg (a := p)) (Rat.mul_nonneg R.hMX R.hMβ) hp20 hXB
    rw [← pow2Z_add] at hm
    have h1 : pow2Z 200 ≤ pow2Z 420 := pow2Z_le_of_le (by omega)
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    unfold BwenBoxRegime.M_r; have := R.hNoOverflow.2.1; grind
  have hMrHat422 : R.M_rHat ≤ pow2Z 422 := by
    have hpu : 12 * (p : Rat) * u64 ≤ 1 / 2 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt u64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
        unfold u64; rw [← pow2Z_add]; rfl
      have h29 : 16 * pow2Z (-33) = pow2Z (-29) := by
        rw [show (-29 : Int) = ((4 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 4]
        grind
      have hle := pow2Z_le_of_le (show (-29 : Int) ≤ -1 by omega); rw [pow2Z_neg_one] at hle
      have := pow2Z_pos (-33); grind
    have hm1 := Rat.mul_le_mul_of_nonneg_right hpu R.M_r_nonneg
    have hpe : 6 * (p : Rat) * eta64 ≤ pow2Z 420 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h52 : 8 * pow2Z (-1055) = pow2Z (-1052) := by
        rw [show (-1052 : Int) = ((3 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 3]
        grind
      have hle := pow2Z_le_of_le (show (-1052 : Int) ≤ 420 by omega)
      have := pow2Z_pos (-1055); grind
    have h422 : pow2Z 422 = 2 * pow2Z 421 := pow2Z_add_one 421
    have h421 : pow2Z 421 = 2 * pow2Z 420 := pow2Z_add_one 420
    have := pow2Z_pos 420
    unfold BwenBoxRegime.M_rHat BwenBoxRegime.δ_rMax; grind
  have hMdv : R.M_dual_v ≤ pow2Z 642 := by
    have h1 := rat_mul_le_mul (Rat.natCast_nonneg (a := n)) R.hMX hn20 R.hNoOverflow.1
    rw [← pow2Z_add] at h1
    have h2 := rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) R.hMX)
      R.M_rHat_nonneg h1 hMrHat422
    rw [← pow2Z_add] at h2; exact h2
  have hδdv : R.δ_dual_v ≤ pow2Z 616 := by
    have hnu : 64 * (n : Rat) * u64 ≤ pow2Z (-27) := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt u64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * u64 = pow2Z (-33) := by
        unfold u64; rw [← pow2Z_add]; rfl
      have h27 : 64 * pow2Z (-33) = pow2Z (-27) := by
        rw [show (-27 : Int) = ((6 : Nat) : Int) + (-33) by omega, pow2Z_add, pow2Z_ofNat_eq 6]
        grind
      grind
    have h1 : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat ≤ pow2Z 615 := by
      have hnuNN : 0 ≤ 64 * (n : Rat) * u64 :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 64 * (n : Rat))
          (Rat.le_of_lt u64_pos)
      have hm := rat_mul_le_mul hnuNN R.M_dual_v_nonneg hnu hMdv
      rw [← pow2Z_add] at hm
      have heq : 64 * (n : Rat) * (n : Rat) * u64 * R.M_X * R.M_rHat =
          (64 * (n : Rat) * u64) * R.M_dual_v := by unfold BwenBoxRegime.M_dual_v; grind
      rw [heq]; exact hm
    have h2 : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) ≤
      pow2Z 610 := by
      have hnn :=
        rat_mul_le_mul (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)) hn20 hn20
      rw [← pow2Z_add] at hnn
      have hsum : R.M_X + R.M_rHat + 1 ≤ pow2Z 424 := by
        have h1' : R.M_X ≤ pow2Z 422 := Rat.le_trans R.hNoOverflow.1 (pow2Z_le_of_le (by omega))
        have h2' : (1 : Rat) ≤ pow2Z 422 := by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
        have h424 : pow2Z 424 = 4 * pow2Z 422 := by
          rw [show (424 : Int) = 423 + 1 by omega, pow2Z_add_one,
              show (423 : Int) = 422 + 1 by omega, pow2Z_add_one]; grind
        have := pow2Z_pos 422; grind
      have hm1 :=
        rat_mul_le_mul (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n)))
        (by have := R.hMX; have := R.M_rHat_nonneg; grind) hnn hsum
      rw [← pow2Z_add] at hm1
      have hcoeff : 128 * u64 * pow2Z (-537) = pow2Z (-583) := by
        unfold u64; rw [show (-583 : Int) = ((7 : Nat) : Int) + (-53) + (-537) by omega,
          pow2Z_add, pow2Z_add, pow2Z_ofNat_eq 7]; grind
      have hcNN : 0 ≤ 128 * u64 * pow2Z (-537) :=
        Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 128 * u64) (Rat.le_of_lt (pow2Z_pos (-537)))
      have hm2 := Rat.mul_le_mul_of_nonneg_right hm1 hcNN
      rw [hcoeff, ← pow2Z_add] at hm2
      have hle :=
        pow2Z_le_of_le (show ((((20 : Nat) : Int) + ((20 : Nat) : Int)) + 424) + (-583) ≤
        610 by omega)
      have heq : 128 * (n : Rat) * (n : Rat) * u64 * (R.M_X + R.M_rHat + 1) * pow2Z (-537) =
          ((n : Rat) * (n : Rat) * (R.M_X + R.M_rHat + 1)) * pow2Z (-583) := by rw [← hcoeff]; grind
      rw [heq]; exact Rat.le_trans hm2 hle
    have h3 : 64 * (n : Rat) * eta64 ≤ pow2Z 610 := by
      have hm := Rat.mul_le_mul_of_nonneg_right hn20 (Rat.le_of_lt eta64_pos)
      have hpow : pow2Z ((20 : Nat) : Int) * eta64 = pow2Z (-1055) := by
        unfold eta64; rw [← pow2Z_add]; rfl
      have h49 : 64 * pow2Z (-1055) = pow2Z (-1049) := by
        rw [show (-1049 : Int) = ((6 : Nat) : Int) + (-1055) by omega, pow2Z_add, pow2Z_ofNat_eq 6]
        grind
      have hle := pow2Z_le_of_le (show (-1049 : Int) ≤ 610 by omega); grind
    have h616 : pow2Z 616 = 2 * pow2Z 615 := pow2Z_add_one 615
    have h615 : pow2Z 615 = 32 * pow2Z 610 := by
      rw [show (615 : Int) = ((5 : Nat) : Int) + 610 by omega, pow2Z_add, pow2Z_ofNat_eq 5]; grind
    have := pow2Z_pos 610
    unfold BwenBoxRegime.δ_dual_v; grind
  exact ⟨Rat.le_trans hMdv (pow2Z_le_of_le (by omega)), hδdv⟩

private theorem coordConj_half_to_conjCoord_pos {n p : Nat} {B : BwenProblem n p}
    (j : Fin p) (v aPos : Rat)
    (haPos : aPos = if 0 < B.lo j then B.lo j else 0) (hhiNN : 0 ≤ B.hi j) :
    0 ≤ aPos ∧ aPos ≤ B.hi j ∧
    halfConjExact (v - B.lamPos j) (B.rho j) aPos (B.hi j) ≤ B.conjCoord j v := by
  have hloLeHi := B.hbox j
  have ha0 : 0 ≤ aPos := by rw [haPos]; split <;> grind
  have hab : aPos ≤ B.hi j := by rw [haPos]; split <;> grind
  refine ⟨ha0, hab, ?_⟩
  obtain ⟨x, hax, hxb, hxEq⟩ := halfConjExact_attained_nn (c := v - B.lamPos j) (B.hrho j) hab
  have hloX : B.lo j ≤ x := by rw [haPos] at hax; split at hax <;> grind
  have hf := B.penCoord_fenchel_ineq j v ⟨hloX, hxb⟩
  have hx0 : 0 ≤ x := by grind
  have hpen : B.penCoord j x = B.lamPos j * x + (B.rho j / 2) * ratSq x := by
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    by_cases hz : x ≤ 0
    · have : x = 0 := by grind
      subst this; simp [ratSq]; grind
    · simp only [hx0, hz, ↓reduceIte]; grind
  rw [hxEq]; rw [hpen] at hf; grind

private theorem coordConj_half_to_conjCoord_neg {n p : Nat} {B : BwenProblem n p}
    (j : Fin p) (v aNeg : Rat)
    (haNeg : aNeg = if B.hi j < 0 then -B.hi j else 0) (hloNP : B.lo j ≤ 0) :
    0 ≤ aNeg ∧ aNeg ≤ -B.lo j ∧
    halfConjExact (-v - B.lamNeg j) (B.rho j) aNeg (-B.lo j) ≤ B.conjCoord j v := by
  have hloLeHi := B.hbox j
  have ha0 : 0 ≤ aNeg := by rw [haNeg]; split <;> grind
  have hab : aNeg ≤ -B.lo j := by rw [haNeg]; split <;> grind
  refine ⟨ha0, hab, ?_⟩
  obtain ⟨y, hay, hyb, hyEq⟩ := halfConjExact_attained_nn (c := -v - B.lamNeg j) (B.hrho j) hab
  have hhiY : -y ≤ B.hi j := by rw [haNeg] at hay; split at hay <;> grind
  have hloY : B.lo j ≤ -y := by grind
  have hf := B.penCoord_fenchel_ineq j v ⟨hloY, hhiY⟩
  have hy0 : 0 ≤ y := by grind
  have hpen : B.penCoord j (-y) = B.lamNeg j * y + (B.rho j / 2) * ratSq y := by
    unfold BwenProblem.penCoord ratPosPart ratNegPart
    have hsq : ratSq (-y) = ratSq y := by unfold ratSq; grind
    by_cases hz : 0 ≤ -y
    · have : y = 0 := by grind
      subst this; simp [ratSq]; grind
    · simp only [hz, show -y ≤ 0 by grind, ↓reduceIte, hsq]; grind
  rw [hyEq]; rw [hpen] at hf; grind

@[expose] public def coordConjDeltaGen (M_β M_lam M_ρ M_v δ_v : Rat) : Rat :=
  4 * M_β * δ_v +
  128 * u64 * (M_β * (M_v + M_lam) + M_ρ * ratSq M_β) +
  128 * (M_β + M_ρ + 1) * eta64 + 128 * pow2Z (-870)

@[expose] public def bwenCoordConjHiPGenCompSpec : Spec [i64, i64, f64, f64] [f64] :=
  fun (probPtr, j, vLo, vHi, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (loVal hiVal : RVec P.p)
      (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
      (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
      (Reg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
      (hj : j.toNat < P.p) (v M_v δ_v : Rat) (Rm : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ Rm) m ∧
      ValidatedProb ps pb P ∧ Reg.RhoWellSeparated ∧
      0 ≤ M_v ∧ M_v ≤ pow2Z 644 ∧ 0 ≤ δ_v ∧ δ_v ≤ pow2Z 616 ∧
      f64IsFinite vLo = true ∧ f64IsFinite vHi = true ∧
      v.abs ≤ M_v ∧
      f64ValRat vLo ≤ v ∧ v ≤ f64ValRat vHi ∧
      f64ValRat vHi - f64ValRat vLo ≤ 2 * δ_v ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      ∀ r : BitVec 64,
        f64IsFinite r = true →
        (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
          loSat (P.lo ⟨j.toNat, hj⟩) z → hiSat (P.hi ⟨j.toNat, hj⟩) z →
          v' * z ≤ P.penCoord ⟨j.toNat, hj⟩ z + f64ValRat r) →
        B.conjCoord ⟨j.toNat, hj⟩ v ≤ f64ValRat r →
        f64ValRat r ≤ B.conjCoord ⟨j.toNat, hj⟩ v +
          coordConjDeltaGen Reg.M_β Reg.M_lam Reg.M_ρ M_v δ_v →
        Q (r, ()) m

private theorem coordConj_sub_to_δ_conj_gen {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {v vBound lam a b M_v δ_v : Rat} {vBit lamBit : BitVec 64}
    (hMv0 : 0 ≤ M_v) (hδv0 : 0 ≤ δ_v)
    (hvAbs : v.abs ≤ M_v)
    (hvGe : v ≤ f64ValRat vBit) (hvLe : f64ValRat vBit ≤ v + 2 * δ_v)
    (hlam0 : 0 ≤ f64ValRat lamBit) (hlamM : f64ValRat lamBit ≤ R.M_lam)
    (hlamEq : f64ValRat lamBit = lam)
    (hMv644 : M_v ≤ pow2Z 644) (hδv616 : δ_v ≤ pow2Z 616)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ R.M_β) (hρ0 : 0 ≤ vBound) :
    let M_c := (5 / 4) * (M_v + R.M_lam) + 3 * δ_v + 4 * eta64
    (f64ValRat vBit - f64ValRat lamBit).abs ≤ pow2Z 950 ∧
    0 ≤ M_c ∧ M_c ≤ pow2Z 650 ∧
    ∀ barC : BitVec 64,
      f64ValRat vBit - f64ValRat lamBit ≤ f64ValRat barC →
      f64ValRat barC ≤ f64ValRat vBit - f64ValRat lamBit +
        4 * u64 * (f64ValRat vBit - f64ValRat lamBit).abs + 4 * eta64 →
      (f64ValRat barC).abs ≤ M_c ∧
      ∀ r : BitVec 64,
        f64ValRat r ≤ halfConjExact (f64ValRat barC) vBound a b +
          64 * u64 * (R.M_β * M_c + R.M_ρ * ratSq R.M_β) +
          64 * (R.M_β + R.M_ρ + 1) * eta64 + 64 * pow2Z (-870) →
        f64ValRat r ≤ halfConjExact (v - lam) vBound a b +
          coordConjDeltaGen R.M_β R.M_lam R.M_ρ M_v δ_v := by
  intro M_c
  have hu4 := u64_4_le_one_div_8
  have hMlam0 := R.hMlam; have hMβ0 := R.hMβ; have hMρ0 := R.hMρ
  have hvlAbs : (f64ValRat vBit - f64ValRat lamBit).abs ≤
    M_v + 2 * δ_v + R.M_lam := by
    rw [rat_abs_le_iff] at hvAbs ⊢; grind
  have hMcNN : 0 ≤ M_c := by dsimp only [M_c]; have := eta64_pos; grind
  have hMc650 : M_c ≤ pow2Z 650 := by
    have hlam644 : R.M_lam ≤ pow2Z 644 :=
      Rat.le_trans R.hNoOverflow.2.2.2.1 (pow2Z_le_of_le (by omega))
    have hδ644 : δ_v ≤ pow2Z 644 := Rat.le_trans hδv616 (pow2Z_le_of_le (by omega))
    have he644 : 4 * eta64 ≤ pow2Z 644 := by
      have h1 : 4 * eta64 = pow2Z (-1073) := by
        unfold eta64; rw [show (-1073 : Int) = (-1074) + 1 by omega, pow2Z_add_one,
          show (-1074 : Int) = (-1075) + 1 by omega, pow2Z_add_one]; grind
      rw [h1]; exact pow2Z_le_of_le (by omega)
    have h647 : pow2Z 647 = 8 * pow2Z 644 := by
      rw [show (647 : Int) = 646 + 1 by omega, pow2Z_add_one,
          show (646 : Int) = 645 + 1 by omega, pow2Z_add_one,
          show (645 : Int) = 644 + 1 by omega, pow2Z_add_one]; grind
    have hle := pow2Z_le_of_le (show (647 : Int) ≤ 650 by omega)
    have := pow2Z_pos 644; dsimp only [M_c]; grind
  have h950 : (f64ValRat vBit - f64ValRat lamBit).abs ≤ pow2Z 950 := by
    have hle : M_v + 2 * δ_v + R.M_lam ≤ M_c := by
      dsimp only [M_c]; have := eta64_pos; grind
    exact Rat.le_trans (Rat.le_trans hvlAbs hle) (Rat.le_trans hMc650 (pow2Z_le_of_le (by omega)))
  refine ⟨h950, hMcNN, hMc650, fun barC hbarGe hbarLe => ?_⟩
  have hbarAbs : (f64ValRat barC).abs ≤ M_c := by
    have htri := rat_abs_add_le (f64ValRat barC - (f64ValRat vBit - f64ValRat lamBit))
      (f64ValRat vBit - f64ValRat lamBit)
    rw [show f64ValRat barC - _ + _ = f64ValRat barC by grind] at htri
    have hdiff : (f64ValRat barC - (f64ValRat vBit - f64ValRat lamBit)).abs ≤
        4 * u64 * (f64ValRat vBit - f64ValRat lamBit).abs + 4 * eta64 := by
      rw [rat_abs_le_iff]; have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (rat_abs_nonneg (f64ValRat vBit - f64ValRat lamBit)); have := eta64_pos; grind
    have hm :=
      Rat.mul_le_mul_of_nonneg_right hu4 (rat_abs_nonneg (f64ValRat vBit - f64ValRat lamBit))
    dsimp only [M_c]; grind
  refine ⟨hbarAbs, fun r hrUb => ?_⟩
  have hLip := halfConjExact_lipschitz hρ0 ha0 hab hbM (c1 := v - lam) (c2 := f64ValRat barC)
    (by rw [← hlamEq]; grind)
  have hbarDiff : f64ValRat barC - (v - lam) ≤
      2 * δ_v + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hvlAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
    rw [← hlamEq]; grind
  have hmLip := Rat.mul_le_mul_of_nonneg_left hbarDiff hMβ0
  have h256u : 256 * u64 ≤ 1 := by
    have h45 : 256 * u64 = pow2Z (-45) := by
      unfold u64; rw [show (-45 : Int) = ((8 : Nat) : Int) + (-53) by omega,
        pow2Z_add, pow2Z_ofNat_eq 8]; grind
    rw [h45, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
  have hmUδ := Rat.mul_le_mul_of_nonneg_right (by grind : 200 * u64 ≤ 1)
    (Rat.mul_nonneg hMβ0 hδv0)
  have hmUe := Rat.mul_le_mul_of_nonneg_right h256u (Rat.mul_nonneg hMβ0 (Rat.le_of_lt eta64_pos))
  have h1NN := Rat.mul_nonneg hMβ0 hδv0
  have h2NN :=
    Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMβ0 (by grind : 0 ≤ M_v + R.M_lam))
  have h3NN := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg hMρ0 (ratSq_nonneg R.M_β))
  have h4NN := Rat.mul_nonneg (by grind : 0 ≤ R.M_β + R.M_ρ + 1) (Rat.le_of_lt eta64_pos)
  have h5NN := pow2Z_pos (-870)
  have hDist : R.M_β * (2 * δ_v + 4 * u64 * (M_v + 2 * δ_v + R.M_lam) + 4 * eta64) =
      2 * R.M_β * δ_v + 4 * u64 * (R.M_β * (M_v + R.M_lam)) +
      (8 * u64) * (R.M_β * δ_v) + 4 * R.M_β * eta64 := by grind
  have hDist2 : 64 * u64 * (R.M_β * M_c) =
      80 * u64 * (R.M_β * (M_v + R.M_lam)) +
      (192 * u64) * (R.M_β * δ_v) + (256 * u64) * (R.M_β * eta64) := by
    dsimp only [M_c]; grind
  have hmβE := Rat.mul_nonneg hMβ0 (Rat.le_of_lt eta64_pos)
  have hmρE := Rat.mul_nonneg hMρ0 (Rat.le_of_lt eta64_pos)
  have := eta64_pos
  unfold coordConjDeltaGen; grind

private theorem decodeLoBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeLoBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases Option.some.inj h
    · cases h

private theorem decodeHiBound_some_fin {w : BitVec 64} {r : Rat}
    (h : decodeHiBound w = some (some r)) : f64IsFinite w = true ∧ f64ValRat w = r := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact ⟨hf, h⟩
  · have hff := Bool.eq_false_iff.mpr hf
    simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases Option.some.inj h
    · cases h

set_option maxHeartbeats 500000 in
/-- `bwen_coord_conj_hi_p` satisfies `bwenCoordConjHiPGenCompSpec` for arbitrary shifted `w` bounds
`M_v ≤ 2^644`, `δ_v ≤ 2^616` (`<= std3`, zero `sorry`). -/
public theorem bwen_coord_conj_hi_p_gen_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hHalf : Γ.Has "bwen_half_conj_hi" bwenHalfConjHiCompSpec) :
    ∀ xs m Q X, bwenCoordConjHiPGenCompSpec xs m Q X →
      Func.wp Γ bwen_coord_conj_hi_p_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v, M_v, δ_v, R, hm, hVal, hRhoSep,
      hMv0, hMdv644, hδv0, hδdv616, hvloF, hvhiF, hvAbs, hvLoLe, hvHiGe, hvWidth, hQ⟩
  unfold Func.wp bwen_coord_conj_hi_p_body
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let jF : Fin P.p := ⟨j.toNat, hj⟩
  let δC := coordConjDeltaGen Reg.M_β Reg.M_lam Reg.M_ρ M_v δ_v
  have hQp : ∀ r : BitVec 64,
      (f64IsFinite r = true ∧
       (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
         loSat (P.lo jF) z → hiSat (P.hi jF) z → v' * z ≤ P.penCoord jF z + f64ValRat r) ∧
       B.conjCoord jF v ≤ f64ValRat r ∧
       f64ValRat r ≤ B.conjCoord jF v + δC) →
      Q (r, ()) mem := fun r ⟨h1, h2, h3, h4⟩ => hQ r h1 h2 h3 h4
  clear hQ
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hj58 : j.toNat < 2 ^ 58 := by unfold bwenMaxDim at hPpMax; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLpL, hLnL, hRhoL, hLoL, hHiL, _, _, _, hCoord,
    _⟩ := hVal
  have hCj := hCoord jF
  rcases hCj with ⟨hlpF, hlpV, hlnF, hlnV, hrhoF, hrhoV, hloDec, hhiDec⟩
  rw [hlo jF] at hloDec; rw [hhi jF] at hhiDec
  obtain ⟨hloF, hloV⟩ := decodeLoBound_some_fin hloDec
  obtain ⟨hhiF, hhiV⟩ := decodeHiBound_some_fin hhiDec
  have hloLeHi : loVal jF ≤ hiVal jF := B.hbox jF
  have hFinish : BoxP (∀ r : BitVec 64,
      f64IsFinite r = true →
      (∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
        loSat (P.lo jF) z → hiSat (P.hi jF) z → v' * z ≤ P.penCoord jF z + f64ValRat r) →
      f64ValRat r ≤ B.conjCoord jF v + δC →
      Q (r, ()) mem) := ⟨by
    intro r hrF hSnd hrUb
    obtain ⟨zStar, hzBox, hzEq⟩ := B.conjCoord_attained jF v
    have hloS : loSat (P.lo jF) zStar := by rw [hlo jF]; exact hzBox.1
    have hhiS : hiSat (P.hi jF) zStar := by rw [hhi jF]; exact hzBox.2
    have hle := hSnd v zStar hvLoLe hvHiGe hloS hhiS
    have hpenEq : P.penCoord jF zStar = B.penCoord jF zStar := rfl
    exact hQp r ⟨hrF, hSnd, by rw [hzEq, ← hpenEq]; grind, hrUb⟩⟩
  clear hQp
  unfold ProbMem BwenProbMem BwenProbStruct.toWords at hm
  sym =>
    fstep
    ftactic =>
      clear hJ
      sym =>
        fsteps_nogrp
        · fstep
          ftactic =>
            clear hm
            have hlpEq := getElem_eq_getD pb.lpWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hlnEq := getElem_eq_getD pb.lnWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hrhoEq :=
              getElem_eq_getD pb.rhoWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hloEq := getElem_eq_getD pb.loWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            have hhiEq := getElem_eq_getD pb.hiWs 0#64 (i := j.toNat) (j := j.toNat) (by omega) rfl
            let lj : BitVec 64 := pb.loWs.getD j.toNat 0#64
            let hjW : BitVec 64 := pb.hiWs.getD j.toNat 0#64
            have hNoPos : fcmpLeaf .ge .d hjW 0#64 = false →
                ∀ z : Rat, 0 ≤ z → hiSat (P.hi jF) z → False := by
              intro hgeF z hz hhiS; rw [hhi jF] at hhiS; dsimp only [hiSat] at hhiS
              by_cases h0 : 0 ≤ hiVal jF
              · have := (fcmpLeaf_ge_zero_iff hhiF).mpr (hhiV.symm ▸ h0); rw [hgeF] at this
                cases this
              · grind
            have hNoNeg : fcmpLeaf .le .d lj 0#64 = false →
                ∀ y : Rat, 0 ≤ y → loSat (P.lo jF) (-y) → False := by
              intro hleF y hy hloS; rw [hlo jF] at hloS; dsimp only [loSat] at hloS
              by_cases h0 : loVal jF ≤ 0
              · have := (fcmpLeaf_le_zero_iff hloF).mpr (hloV.symm ▸ h0); rw [hleF] at this
                cases this
              · grind
            have hJpos : ∀ psiPos : BitVec 64,
                (fcmpLeaf .ge .d hjW 0#64 = true →
                  f64IsFinite psiPos = true ∧
                  f64ValRat psiPos ≤ B.conjCoord jF v + δC ∧
                  ∀ v' z : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
                    0 ≤ z → loSat (P.lo jF) z → hiSat (P.hi jF) z →
                    (v' - P.lamPos jF) * z - (P.rho jF / 2) * ratSq z ≤ f64ValRat psiPos) →
                J (psiPos, ()) mem := by
              intro psiPos hPosBd
              apply hJ (psiPos, ()) mem
              sym =>
                fstep
                ftactic =>
                  have hJneg : ∀ psiNeg : BitVec 64,
                      (fcmpLeaf .le .d lj 0#64 = true →
                        f64IsFinite psiNeg = true ∧
                        f64ValRat psiNeg ≤ B.conjCoord jF v + δC ∧
                        ∀ v' y : Rat, f64ValRat vLo ≤ v' → v' ≤ f64ValRat vHi →
                          0 ≤ y → loSat (P.lo jF) (-y) → hiSat (P.hi jF) (-y) →
                          (-v' - P.lamNeg jF) * y - (P.rho jF / 2) * ratSq y ≤ f64ValRat psiNeg) →
                      J (psiNeg, ()) mem := by
                    intro psiNeg hNegBd
                    apply hJ (psiNeg, ()) mem
                    sym =>
                      fsteps
                      · -- Dead: `iv_is_nan(psi_pos)`
                        tactic =>
                          have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          rw [hhiEq] at hgeT; obtain ⟨hpF, _, _⟩ := hPosBd hgeT
                          have hnan := isFloatNaN_of_f64IsFinite_true hpF
                          have hgt : (9218868437227405312 : BitVec 64) <
                            (psiPos &&& 9223372036854775807#64) :=
                            by rw [BitVec.lt_def]; assumption
                          have hnan' := (f64IsNaN_iff psiPos).mpr hgt; rw [hnan] at hnan'
                          cases hnan'
                      · -- Dead: `iv_is_nan(psi_neg)`
                        tactic =>
                          have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          rw [hloEq] at hleT; obtain ⟨hnF, _, _⟩ := hNegBd hleT
                          have hnan := isFloatNaN_of_f64IsFinite_true hnF
                          have hgt : (9218868437227405312 : BitVec 64) <
                            (psiNeg &&& 9223372036854775807#64) :=
                            by rw [BitVec.lt_def]; assumption
                          have hnan' := (f64IsNaN_iff psiNeg).mpr hgt; rw [hnan] at hnan'
                          cases hnan'
                      · -- `has_pos && has_neg`, `psi_pos > psi_neg` -> `psi_pos`
                        tactic =>
                          have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          have hgtT : fcmpLeaf .gt .d psiPos psiNeg = true := by assumption
                          rw [hhiEq] at hgeT; rw [hloEq] at hleT
                          obtain ⟨hpF, hpUb, hpB⟩ := hPosBd hgeT
                          obtain ⟨hnF, _, hnB⟩ := hNegBd hleT
                          have hleN := Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hpF hnF).mp hgtT)
                          exact hFinish.unbox psiPos hpF (fun v' z hvl hvh hloS hhiS =>
                            P.coordConj_split jF v' (f64ValRat psiPos)
                              (fun z' hz' hlo' hhi' => hpB v' z' hvl hvh hz' hlo' hhi')
                              (fun y' hy' hlo' hhi' =>
                                Rat.le_trans (hnB v' y' hvl hvh hy' hlo' hhi') hleN)
                              z hloS hhiS) hpUb
                      · -- `has_pos && has_neg`, `!(psi_pos > psi_neg)` -> `psi_neg`
                        tactic =>
                          have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          have hgtF : fcmpLeaf .gt .d psiPos psiNeg = false := by assumption
                          rw [hhiEq] at hgeT; rw [hloEq] at hleT
                          obtain ⟨hpF, _, hpB⟩ := hPosBd hgeT
                          obtain ⟨hnF, hnUb, hnB⟩ := hNegBd hleT
                          have hleP : f64ValRat psiPos ≤ f64ValRat psiNeg := by
                            by_cases h : f64ValRat psiPos ≤ f64ValRat psiNeg; · exact h
                            · exfalso; have h1 := (fcmpLeaf_eq_rat_gt hpF hnF).mpr (by grind)
                              rw [h1] at hgtF; cases hgtF
                          exact hFinish.unbox psiNeg hnF (fun v' z hvl hvh hloS hhiS =>
                            P.coordConj_split jF v' (f64ValRat psiNeg)
                              (fun z' hz' hlo' hhi' =>
                                Rat.le_trans (hpB v' z' hvl hvh hz' hlo' hhi') hleP)
                              (fun y' hy' hlo' hhi' => hnB v' y' hvl hvh hy' hlo' hhi')
                              z hloS hhiS) hnUb
                      · -- `has_pos && !has_neg` -> `psi_pos`
                        tactic =>
                          have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 =
                            true := by assumption
                          have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 =
                            false := by assumption
                          rw [hhiEq] at hgeT; rw [hloEq] at hleF
                          obtain ⟨hpF, hpUb, hpB⟩ := hPosBd hgeT
                          exact hFinish.unbox psiPos hpF (fun v' z hvl hvh hloS hhiS =>
                            P.coordConj_split jF v' (f64ValRat psiPos)
                              (fun z' hz' hlo' hhi' => hpB v' z' hvl hvh hz' hlo' hhi')
                              (fun y' hy' hlo' _ => False.elim (hNoNeg hleF y' hy' hlo'))
                              z hloS hhiS) hpUb
                      · -- `!has_pos` -> `has_neg` MUST hold (`loVal ≤ hiVal < 0`) -> `psi_neg`
                        tactic =>
                          have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 =
                            false := by assumption
                          rw [hhiEq] at hgeF
                          have hhiLt0 : hiVal jF < 0 := by
                            by_cases h : hiVal jF < 0; · exact h
                            · exfalso; have := (fcmpLeaf_ge_zero_iff hhiF).mpr (by rw [hhiV]; grind)
                              rw [hgeF] at this; cases this
                          have hleT : fcmpLeaf .le .d lj 0#64 = true :=
                            (fcmpLeaf_le_zero_iff hloF).mpr (by rw [hloV]; grind)
                          obtain ⟨hnF, hnUb, hnB⟩ := hNegBd hleT
                          exact hFinish.unbox psiNeg hnF (fun v' z hvl hvh hloS hhiS =>
                            P.coordConj_split jF v' (f64ValRat psiNeg)
                              (fun z' hz' _ hhi' => False.elim (hNoPos hgeF z' hz' hhi'))
                              (fun y' hy' hlo' hhi' => hnB v' y' hvl hvh hy' hlo' hhi')
                              z hloS hhiS) hnUb
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- `has_neg = true`
                      fstep
                      ftactic =>
                        have hleT : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = true := by
                          assumption
                        rw [hloEq] at hleT
                        have hloNP : loVal jF ≤ 0 := hloV ▸ (fcmpLeaf_le_zero_iff hloF).mp hleT
                        have hJaneg : BoxP (∀ aNeg : BitVec 64,
                            (f64IsFinite aNeg = true ∧
                            f64ValRat aNeg = (if hiVal jF < 0 then -hiVal jF else 0) ∧
                            (∀ y : Rat, 0 ≤ y → hiSat (P.hi jF) (-y) → f64ValRat aNeg ≤ y)) →
                            J (aNeg, ()) mem) := ⟨by
                          intro aNeg ⟨haNegF, haNegEq, haNegBd⟩
                          apply hJ (aNeg, ()) mem
                          have hNegP :=
                            coordConj_half_to_conjCoord_neg (B := B) jF v (f64ValRat aNeg)
                            haNegEq hloNP
                          have hnvloF : f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true := by
                            rwa [f64IsFinite_fneg]
                          have hnvloV : f64ValRat (vLo ^^^ 0x8000000000000000#64) =
                            -f64ValRat vLo :=
                            f64ValRat_neg vLo
                          have hSubPrep :=
                            coordConj_sub_to_δ_conj_gen Reg (v := -v) (vBound := B.rho jF)
                            (lam := B.lamNeg jF) (a := f64ValRat aNeg) (b := -loVal jF)
                            (M_v := M_v) (δ_v := δ_v)
                            (vBit := vLo ^^^ 0x8000000000000000#64) (lamBit :=
                              pb.lnWs.getD j.toNat 0#64)
                            hMv0 hδv0 (by rw [rat_abs_neg]; exact hvAbs) (by rw [hnvloV]; grind)
                            (by rw [hnvloV]; grind) (by rw [hlnV]; exact (Reg.hlamNN jF).2)
                            (by rw [hlnV]; exact (Reg.hlam jF).2) hlnV hMdv644 hδdv616 hNegP.1
                              hNegP.2.1
                            (by have h1 : (loVal jF).abs ≤ Reg.M_β := (Reg.hbox jF).1
                                rw [rat_abs_le_iff] at h1; grind) (B.hrho jF)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine head_wp_call (vs := (vLo ^^^ 0x8000000000000000#64,
                                pb.lnWs[j.toNat]'(by omega), ())) rfl
                                (hSubHi (vLo ^^^ 0x8000000000000000#64,
                                pb.lnWs[j.toNat]'(by omega), ()) mem _ X ⟨hnvloF, hlnEq.symm ▸ hlnF,
                                  hlnEq.symm ▸ hSubPrep.1, fun barCn hbcF hbcGe hbcLe => ?_⟩)
                              rw [hlnEq] at hbcGe hbcLe
                              obtain ⟨hbcAbs, hStepR⟩ := hSubPrep.2.2.2 barCn hbcGe hbcLe
                              have hbNegF : f64IsFinite
                                ((pb.loWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64) =
                                true := by
                                rw [f64IsFinite_fneg, hloEq]; exact hloF
                              have hbNegV : f64ValRat
                                ((pb.loWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64) =
                                -loVal jF := by
                                rw [f64ValRat_neg, hloEq, hloV]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine head_wp_call (vs := (barCn, pb.rhoWs[j.toNat]'(by omega),
                                    aNeg, (pb.loWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64,
                                      ())) rfl
                                    (hHalf (barCn, pb.rhoWs[j.toNat]'(by omega),
                                    aNeg, (pb.loWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64,
                                      ()) mem _ X
                                      ⟨(5 / 4) * (M_v + Reg.M_lam) + 3 * δ_v + 4 * eta64,
                                        Reg.M_β, Reg.M_ρ, hbcF, hrhoEq.symm ▸ hrhoF,
                                      haNegF, hbNegF, hSubPrep.2.1, hSubPrep.2.2.1, hbcAbs,
                                      Reg.hMβ, Reg.hNoOverflow.2.2.1, hNegP.1,
                                        hbNegV.symm ▸ hNegP.2.1,
                                      by rw [hbNegV]; have h1 : (loVal jF).abs ≤ Reg.M_β :=
                                        (Reg.hbox jF).1
                                         rw [rat_abs_le_iff] at h1; grind,
                                      Reg.hMρ, Reg.hNoOverflow.2.2.2.2.1,
                                      by rw [hrhoEq, hrhoV]; exact B.hrho jF,
                                      by rw [hrhoEq, hrhoV]; exact Reg.hrhoHi jF,
                                      by rw [hrhoEq, hrhoV]; exact hRhoSep jF,
                                      fun psiNeg hpsiF hpsiSnd hpsiUb => ?_⟩)
                                  sym =>
                                    fsteps
                                    · tactic =>
                                        intro _
                                        refine ⟨hpsiF, ?_, fun v' y hvl hvh hy hloS hhiS => ?_⟩
                                        · rw [hrhoEq, hrhoV, hbNegV] at hpsiUb
                                          have hN : halfConjExact (-v - B.lamNeg jF) (B.rho jF)
                                              (f64ValRat aNeg) (-loVal jF) ≤ B.conjCoord jF v :=
                                                hNegP.2.2
                                          exact Rat.le_trans (hStepR psiNeg hpsiUb) (by grind)
                                        · have hle : -v' - P.lamNeg jF ≤ f64ValRat barCn := by
                                            rw [hnvloV, hlnV] at hbcGe; grind
                                          have hhiNeg : y ≤
                                            f64ValRat
                                            ((pb.loWs[j.toNat]'(by omega)) ^^^
                                            0x8000000000000000#64) := by
                                            rw [hbNegV]; rw [hlo jF] at hloS
                                            dsimp only [loSat] at hloS; grind
                                          have h1 := hpsiSnd y (haNegBd y hy hhiS) hhiNeg
                                          rw [hrhoEq, hrhoV] at h1
                                          have hm := Rat.mul_le_mul_of_nonneg_right hle hy; grind
                                    · tactic =>
                                        exact False.elim
                                          (not_iv_is_finite_false hpsiF (by assumption))⟩
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hltT : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'(by omega)) 0 =
                                true := by assumption
                              have hhiLt : hiVal jF < 0 :=
                                hhiV ▸ (fcmpLeaf_lt_zero_iff hhiF).mp (hhiEq ▸ hltT)
                              exact hJaneg.unbox
                                ((pb.hiWs[j.toNat]'(by omega)) ^^^ 0x8000000000000000#64)
                                ⟨by rw [f64IsFinite_fneg, hhiEq]; exact hhiF,
                                 by rw [f64ValRat_neg, hhiEq, hhiV, ite_eq_left hhiLt],
                                 fun y _ hhiS => by
                                   rw [f64ValRat_neg, hhiEq, hhiV]; rw [hhi jF] at hhiS
                                   dsimp only [hiSat] at hhiS; grind⟩
                          · tactic =>
                              have hltF : fcmpLeaf .lt .d (pb.hiWs[j.toNat]'(by omega)) 0 =
                                false := by assumption
                              have hhiGe : ¬(hiVal jF < 0) := fun h => by
                                have h1 := (fcmpLeaf_lt_zero_iff hhiF).mpr (hhiV.symm ▸ h)
                                rw [hhiEq] at hltF
                                exact Bool.false_ne_true (hltF.symm.trans h1)
                              exact hJaneg.unbox 0#64
                                ⟨f64IsFinite_zero, by rw [f64ValRat_zero, ite_eq_right hhiGe],
                                 fun y hy _ => by rw [f64ValRat_zero]; exact hy⟩
                    · tactic =>
                        have hleF : fcmpLeaf .le .d (pb.loWs[j.toNat]'(by omega)) 0#64 = false := by
                          assumption
                        intro hleT; rw [hloEq] at hleF; dsimp only [lj] at hleT; rw [hleF] at hleT
                        cases hleT
            clear hJ
            sym =>
              fsteps_nogrp
              · -- `has_pos = true`
                fstep
                ftactic =>
                  have hgeT : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = true := by
                    assumption
                  rw [hhiEq] at hgeT
                  have hhiNN : 0 ≤ hiVal jF := hhiV ▸ (fcmpLeaf_ge_zero_iff hhiF).mp hgeT
                  have hJapos : BoxP (∀ aPos : BitVec 64,
                      (f64IsFinite aPos = true ∧
                      f64ValRat aPos = (if 0 < loVal jF then loVal jF else 0) ∧
                      (∀ z : Rat, 0 ≤ z → loSat (P.lo jF) z → f64ValRat aPos ≤ z)) →
                      J (aPos, ()) mem) := ⟨by
                    intro aPos ⟨haPosF, haPosEq, haPosBd⟩
                    apply hJ (aPos, ()) mem
                    have hPosP := coordConj_half_to_conjCoord_pos (B := B) jF v (f64ValRat aPos)
                      haPosEq hhiNN
                    have hSubPrep := coordConj_sub_to_δ_conj_gen Reg (v := v) (vBound := B.rho jF)
                      (lam := B.lamPos jF) (a := f64ValRat aPos) (b := hiVal jF)
                      (M_v := M_v) (δ_v := δ_v)
                      (vBit := vHi) (lamBit := pb.lpWs.getD j.toNat 0#64)
                      hMv0 hδv0 hvAbs hvHiGe (by grind) (by rw [hlpV]; exact (Reg.hlamNN jF).1)
                      (by rw [hlpV]; exact (Reg.hlam jF).1) hlpV hMdv644 hδdv616 hPosP.1 hPosP.2.1
                      (by have h1 : (hiVal jF).abs ≤ Reg.M_β := (Reg.hbox jF).2
                          rw [rat_abs_le_iff] at h1; grind) (B.hrho jF)
                    sym =>
                      ftactic =>
                        refine head_wp_call (vs := (vHi, pb.lpWs[j.toNat]'(by omega), ())) rfl
                          (hSubHi (vHi, pb.lpWs[j.toNat]'(by omega), ()) mem _ X ⟨hvhiF,
                            hlpEq.symm ▸ hlpF,
                            hlpEq.symm ▸ hSubPrep.1, fun barCp hbcF hbcGe hbcLe => ?_⟩)
                        rw [hlpEq] at hbcGe hbcLe
                        obtain ⟨hbcAbs, hStepR⟩ := hSubPrep.2.2.2 barCp hbcGe hbcLe
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine head_wp_call (vs := (barCp, pb.rhoWs[j.toNat]'(by omega),
                              aPos, pb.hiWs[j.toNat]'(by omega), ())) rfl
                              (hHalf (barCp, pb.rhoWs[j.toNat]'(by omega),
                              aPos, pb.hiWs[j.toNat]'(by omega), ()) mem _ X
                                ⟨(5 / 4) * (M_v + Reg.M_lam) + 3 * δ_v + 4 * eta64,
                                  Reg.M_β, Reg.M_ρ, hbcF, hrhoEq.symm ▸ hrhoF,
                                haPosF, hhiEq.symm ▸ hhiF, hSubPrep.2.1, hSubPrep.2.2.1, hbcAbs,
                                Reg.hMβ, Reg.hNoOverflow.2.2.1, hPosP.1,
                                by rw [hhiEq, hhiV]; exact hPosP.2.1,
                                by rw [hhiEq, hhiV]; have h1 : (hiVal jF).abs ≤ Reg.M_β :=
                                  (Reg.hbox jF).2
                                   rw [rat_abs_le_iff] at h1; grind,
                                Reg.hMρ, Reg.hNoOverflow.2.2.2.2.1,
                                by rw [hrhoEq, hrhoV]; exact B.hrho jF,
                                by rw [hrhoEq, hrhoV]; exact Reg.hrhoHi jF,
                                by rw [hrhoEq, hrhoV]; exact hRhoSep jF,
                                fun psiPos hpsiF hpsiSnd hpsiUb => ?_⟩)
                            sym =>
                              fsteps
                              · tactic =>
                                  intro _
                                  refine ⟨hpsiF, ?_, fun v' z hvl hvh hz hloS hhiS => ?_⟩
                                  · rw [hrhoEq, hrhoV, hhiEq, hhiV] at hpsiUb
                                    have hP : halfConjExact (v - B.lamPos jF) (B.rho jF)
                                        (f64ValRat aPos) (hiVal jF) ≤ B.conjCoord jF v := hPosP.2.2
                                    exact Rat.le_trans (hStepR psiPos hpsiUb) (by grind)
                                  · have hle : v' - P.lamPos jF ≤ f64ValRat barCp := by
                                      rw [hlpV] at hbcGe; grind
                                    have hhiPos : z ≤ f64ValRat (pb.hiWs[j.toNat]'(by omega)) := by
                                      rw [hhiEq, hhiV]; rw [hhi jF] at hhiS
                                      dsimp only [hiSat] at hhiS; exact hhiS
                                    have h1 := hpsiSnd z (haPosBd z hz hloS) hhiPos
                                    rw [hrhoEq, hrhoV] at h1
                                    have hm := Rat.mul_le_mul_of_nonneg_right hle hz; grind
                              · tactic =>
                                  exact False.elim (not_iv_is_finite_false hpsiF (by assumption))⟩
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hgtT : fcmpLeaf .gt .d (pb.loWs[j.toNat]'(by omega)) 0 = true := by
                          assumption
                        have hloGt : 0 < loVal jF :=
                          hloV ▸ (fcmpLeaf_gt_zero_iff hloF).mp (hloEq ▸ hgtT)
                        exact hJapos.unbox (pb.loWs[j.toNat]'(by omega))
                          ⟨hloEq.symm ▸ hloF, by rw [hloEq, hloV, ite_eq_left hloGt],
                           fun z _ hloS => by rw [hloEq, hloV]; rw [hlo jF] at hloS; exact hloS⟩
                    · tactic =>
                        have hgtF : fcmpLeaf .gt .d (pb.loWs[j.toNat]'(by omega)) 0 = false := by
                          assumption
                        have hloNg : ¬(0 < loVal jF) := fun h => by
                          have h1 := (fcmpLeaf_gt_zero_iff hloF).mpr (hloV.symm ▸ h)
                          rw [hloEq] at hgtF
                          exact Bool.false_ne_true (hgtF.symm.trans h1)
                        exact hJapos.unbox 0#64
                          ⟨f64IsFinite_zero, by rw [f64ValRat_zero, ite_eq_right hloNg],
                           fun z hz _ => by rw [f64ValRat_zero]; exact hz⟩
              · tactic =>
                  have hgeF : fcmpLeaf .ge .d (pb.hiWs[j.toNat]'(by omega)) 0#64 = false := by
                    assumption
                  intro hgeT; rw [hhiEq] at hgeF; dsimp only [hjW] at hgeT; rw [hgeF] at hgeT
                  cases hgeT
        · tactic => exact False.elim (not_iv_is_finite_false hvhiF (by assumption))
        · tactic => exact False.elim (not_iv_is_finite_false hvloF (by assumption))

#assert_std3 bwen_half_conj_hi_comp_wp
#assert_std3 bwen_coord_conj_hi_p_gen_comp_wp

/-- `bwen_coord_conj_hi_p` satisfies `bwenCoordConjHiPCompSpec` (`<= std3`, zero `sorry`). -/
public theorem bwen_coord_conj_hi_p_comp_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiCompSpec)
    (hHalf : Γ.Has "bwen_half_conj_hi" bwenHalfConjHiCompSpec) :
    ∀ xs m Q X, bwenCoordConjHiPCompSpec xs m Q X →
      Func.wp Γ bwen_coord_conj_hi_p_body xs m Q X := by
  rintro ⟨probPtr, j, vLo, vHi, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v, R, hm, hVal, hRhoSep,
      hvloF, hvhiF, hvAbs, hvLoLe, hvHiGe, hvWidth, hQ⟩
  obtain ⟨hMdv644, hδdv616⟩ := regime_M_dual_v_le_644 Reg
  exact bwen_coord_conj_hi_p_gen_comp_wp Γ hSubHi hHalf (probPtr, j, vLo, vHi, ()) mem Q X
    ⟨ps, pb, P, loVal, hiVal, hlo, hhi, hcurv, Reg, hj, v, Reg.M_dual_v, Reg.δ_dual_v, R,
      hm, hVal, hRhoSep, Reg.M_dual_v_nonneg, hMdv644, Reg.δ_dual_v_nonneg, hδdv616,
      hvloF, hvhiF, hvAbs, hvLoLe, hvHiGe, hvWidth, hQ⟩

#assert_std3 bwen_coord_conj_hi_p_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.DualGap.DualHalfCoordComp
