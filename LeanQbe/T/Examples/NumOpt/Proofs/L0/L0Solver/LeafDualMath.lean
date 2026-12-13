/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafDualMath`: Pure Tightness Math for `leaf_dual_lower` (`<= std3`)

Pure (`<= std3`, zero FrameCalc) soundness, tightness, and no-overflow step lemmas for
`bwen_l0_vsolv_leaf_dual_lower` (`bwen_l0_verified_solver.h:443-544`):
1. `l0HalfConjExact_max_eq_conjCoord` & `l0HalfConjExact_mono_lip`.
2. `iv_signed_dn_step` & `iv_signed_up_step` for `yt_lo` and `tt_hi`.
3. `leaf_dual_fit_final_step` for `half_tt_hi` and `dual_fit_lo`.
4. `leaf_dual_barc_prep` & `leaf_dual_conj_sum_step` for `bar_cp`, `bar_cn`, `cj`, `conj_hi`.
5. `leaf_dual_final_step` for `base_lo` and `D_lo` (including `|D_lo| ≤ pow2Z 1018`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound

public section

/-! ## 1. Exact Equivalence & Lipschitzness of `l0HalfConjExact` -/

theorem l0HalfConjExact_nonneg {c rho b : Rat} (hρ : 0 < rho) (hb : 0 ≤ b) :
    0 ≤ l0HalfConjExact c rho b := by
  unfold l0HalfConjExact
  by_cases h0 : c ≤ 0 ∨ b = 0
  · simp only [h0, ↓reduceIte]; exact Rat.le_refl
  · simp only [h0, ↓reduceIte]
    by_cases hge : rho * b ≤ c
    · simp only [hge, ↓reduceIte]
      have h1 := Rat.mul_le_mul_of_nonneg_right hge hb
      have h2 : 0 ≤ (rho / 2) * ratSq b :=
        Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg b)
      unfold ratSq at *; grind
    · simp only [hge, ↓reduceIte]
      exact rat_div_nonneg (ratSq_nonneg c) (by grind)

theorem l0HalfConjExact_ge_eval {c rho b x : Rat}
    (hρ : 0 < rho) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    c * x - (rho / 2) * ratSq x ≤ l0HalfConjExact c rho b := by
  unfold l0HalfConjExact
  by_cases h0 : c ≤ 0 ∨ b = 0
  · simp only [h0, ↓reduceIte]
    rcases h0 with hc | hb0
    · have h1 : c * x ≤ 0 := by have := Rat.mul_nonneg (by grind : 0 ≤ -c) hx0; grind
      have h2 : 0 ≤ (rho / 2) * ratSq x :=
        Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hρ) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg x)
      grind
    · have hx : x = 0 := by grind
      rw [hx]; unfold ratSq; grind
  · simp only [h0, ↓reduceIte]
    by_cases hge : rho * b ≤ c
    · simp only [hge, ↓reduceIte]
      exact half_conj_end_ineq hρ Rat.le_refl hge hx0 hxb
    · simp only [hge, ↓reduceIte]
      exact half_conj_quad_ineq hρ Rat.le_refl hx0

theorem l0HalfConjExact_mono_lip {c c' rho b δ : Rat}
    (hρ : 0 < rho) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hle : c' ≤ c + δ) :
    l0HalfConjExact c' rho b ≤ l0HalfConjExact c rho b + b * δ := by
  have h0nn := l0HalfConjExact_nonneg (c := c) hρ hb
  have hbδ : 0 ≤ b * δ := Rat.mul_nonneg hb hδ
  conv => lhs; unfold l0HalfConjExact
  by_cases h0 : c' ≤ 0 ∨ b = 0
  · simp only [h0, ↓reduceIte]; grind
  · simp only [h0, ↓reduceIte]
    by_cases hge : rho * b ≤ c'
    · simp only [hge, ↓reduceIte]
      have hev := l0HalfConjExact_ge_eval (c := c) (rho := rho) (b := b) (x := b) hρ hb Rat.le_refl
      have hm := Rat.mul_le_mul_of_nonneg_right hle hb
      grind
    · simp only [hge, ↓reduceIte]
      let x := c' / rho
      have hx0 : 0 ≤ x := rat_div_nonneg (by grind) hρ
      have hxb : x ≤ b := by
        dsimp only [x]; rw [rat_div_le_iff hρ]; grind
      have hev := l0HalfConjExact_ge_eval (c := c) (rho := rho) (b := b) (x := x) hρ hx0 hxb
      have hid : ratSq c' / (2 * rho) = c' * x - (rho / 2) * ratSq x := by
        dsimp only [x]; unfold ratSq
        have hne : rho ≠ 0 := by grind
        grind
      have hm1 := Rat.mul_le_mul_of_nonneg_right hle hx0
      have hm2 := Rat.mul_le_mul_of_nonneg_right hxb hδ
      rw [hid]; grind

private theorem rat_lt_div_iff_mul {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    by_cases hle : b ≤ a * c
    · exfalso; have := (rat_div_le_iff hc).mpr hle; grind
    · grind
  · intro h
    by_cases hle : b / c ≤ a
    · exfalso; have := (rat_div_le_iff hc).mp hle; grind
    · grind

private theorem rat_div_lt_iff_mul {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    by_cases hle : b * c ≤ a
    · exfalso; have := (rat_le_div_iff hc).mpr hle; grind
    · grind
  · intro h
    by_cases hle : b ≤ a / c
    · exfalso; have := (rat_le_div_iff hc).mp hle; grind
    · grind

theorem l0HalfConjExact_max_eq_conjCoord {n p : Nat} (B : BwenProblem n p) (j : Fin p) (v : Rat)
    (hρ : 0 < B.rho j) (hlo0 : B.lo j ≤ 0) (hhi0 : 0 ≤ B.hi j)
    (hlp : 0 ≤ B.lamPos j) (hln : 0 ≤ B.lamNeg j) :
    max (l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j))
        (l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j)) =
      B.conjCoord j v := by
  have hmaxDef : ∀ a b : Rat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  have hρNe : B.rho j ≠ 0 := by grind
  unfold BwenProblem.conjCoord
  simp only [hρ, ↓reduceIte]
  unfold ratSoftAsym ratClamp BwenProblem.penCoord
  by_cases hp : B.lamPos j < v
  · have hcn : -v - B.lamNeg j ≤ 0 := by grind
    have hn0 : l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j) = 0 := by
      unfold l0HalfConjExact; simp [hcn]
    have hpNN := l0HalfConjExact_nonneg (c := v - B.lamPos j) hρ hhi0
    have hmaxEq : max (l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j))
        (l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j)) =
        l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) := by
      rw [hn0, hmaxDef]; split <;> grind
    rw [hmaxEq]
    simp only [hp, ↓reduceIte]
    have hxPos : 0 < (v - B.lamPos j) / B.rho j := rat_div_pos (by grind) hρ
    have hnotLo : ¬((v - B.lamPos j) / B.rho j < B.lo j) := by grind
    simp only [hnotLo, ↓reduceIte]
    unfold l0HalfConjExact
    by_cases hhiZ : B.hi j = 0
    · simp only [hhiZ, or_true, ↓reduceIte]
      unfold ratPosPart ratNegPart ratSq; split <;> split <;> grind
    · have hnot0 : ¬(v - B.lamPos j ≤ 0 ∨ B.hi j = 0) := by grind
      simp only [hnot0, ↓reduceIte]
      by_cases hge : B.rho j * B.hi j ≤ v - B.lamPos j
      · have hgt : B.hi j ≤ (v - B.lamPos j) / B.rho j := by
          rw [rat_le_div_iff hρ]; grind
        simp only [hge, ↓reduceIte]
        have hposP : ratPosPart (B.hi j) = B.hi j := by unfold ratPosPart; simp [hhi0]
        have hnegP : ratNegPart (B.hi j) = 0 := by unfold ratNegPart; split <;> grind
        by_cases hgt' : B.hi j < (v - B.lamPos j) / B.rho j
        · simp only [hgt', ↓reduceIte, hposP, hnegP]; grind
        · have heq : (v - B.lamPos j) / B.rho j = B.hi j := by grind
          rw [heq]; simp only [ite_self, hposP, hnegP]; grind
      · have hlt : ¬(B.hi j < (v - B.lamPos j) / B.rho j) := by
          intro h; rw [rat_lt_div_iff_mul hρ] at h; grind
        simp only [hge, hlt, ↓reduceIte]
        have hposP : ratPosPart ((v - B.lamPos j) / B.rho j) = (v - B.lamPos j) / B.rho j := by
          unfold ratPosPart; simp [Rat.le_of_lt hxPos]
        have hnegP : ratNegPart ((v - B.lamPos j) / B.rho j) = 0 := by
          unfold ratNegPart; split <;> grind
        rw [hposP, hnegP]; unfold ratSq; grind
  · by_cases hn : v < -B.lamNeg j
    · have hcp : v - B.lamPos j ≤ 0 := by grind
      have hp0 : l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) = 0 := by
        unfold l0HalfConjExact; simp [hcp]
      have hnNN := l0HalfConjExact_nonneg (c := -v - B.lamNeg j) hρ (by grind : 0 ≤ -B.lo j)
      rw [hp0, hmaxDef, ite_eq_left hnNN]
      simp only [hp, hn, ↓reduceIte]
      have hxNeg : (v + B.lamNeg j) / B.rho j < 0 := by
        have h1 : 0 < (-v - B.lamNeg j) / B.rho j := rat_div_pos (by grind) hρ
        have h2 : (v + B.lamNeg j) / B.rho j = -((-v - B.lamNeg j) / B.rho j) := by grind
        grind
      have hnotHi : ¬(B.hi j < (v + B.lamNeg j) / B.rho j) := by grind
      unfold l0HalfConjExact
      by_cases hloZ : -B.lo j = 0
      · have hlt : (v + B.lamNeg j) / B.rho j < B.lo j := by grind
        simp only [hloZ, or_true, ↓reduceIte, hlt]
        have hl0 : B.lo j = 0 := by grind
        rw [hl0]; unfold ratPosPart ratNegPart ratSq; simp; grind
      · have hnot0 : ¬(-v - B.lamNeg j ≤ 0 ∨ -B.lo j = 0) := by grind
        simp only [hnot0, ↓reduceIte]
        by_cases hge : B.rho j * (-B.lo j) ≤ -v - B.lamNeg j
        · have hle : (v + B.lamNeg j) / B.rho j ≤ B.lo j := by
            rw [rat_div_le_iff hρ]; grind
          simp only [hge, ↓reduceIte]
          have hposP : ratPosPart (B.lo j) = 0 := by unfold ratPosPart; split <;> grind
          have hnegP : ratNegPart (B.lo j) = -B.lo j := by unfold ratNegPart; split <;> grind
          by_cases hlt' : (v + B.lamNeg j) / B.rho j < B.lo j
          · simp only [hlt', ↓reduceIte, hposP, hnegP]; unfold ratSq; grind
          · have heq : (v + B.lamNeg j) / B.rho j = B.lo j := by grind
            rw [heq]; unfold ratSq; grind
        · have hnotLo : ¬((v + B.lamNeg j) / B.rho j < B.lo j) := by
            intro h; rw [rat_div_lt_iff_mul hρ] at h; grind
          simp only [hge, hnotLo, hnotHi, ↓reduceIte]
          have hposP : ratPosPart ((v + B.lamNeg j) / B.rho j) = 0 := by
            unfold ratPosPart; split <;> grind
          have hnegP : ratNegPart ((v + B.lamNeg j) / B.rho j) = -((v + B.lamNeg j) / B.rho j) := by
            unfold ratNegPart; split <;> grind
          rw [hposP, hnegP]; unfold ratSq; grind
    · have hcp : v - B.lamPos j ≤ 0 := by grind
      have hcn : -v - B.lamNeg j ≤ 0 := by grind
      have hp0 : l0HalfConjExact (v - B.lamPos j) (B.rho j) (B.hi j) = 0 := by
        unfold l0HalfConjExact; simp [hcp]
      have hn0 : l0HalfConjExact (-v - B.lamNeg j) (B.rho j) (-B.lo j) = 0 := by
        unfold l0HalfConjExact; simp [hcn]
      rw [hp0, hn0, hmaxDef]
      simp only [hp, hn, ↓reduceIte]
      have hz : (0 : Rat) / B.rho j = 0 := by grind
      rw [hz]
      have h1 : ¬((0 : Rat) < B.lo j) := by grind
      have h2 : ¬(B.hi j < (0 : Rat)) := by grind
      simp only [h1, h2, ↓reduceIte]
      unfold ratPosPart ratNegPart ratSq; simp; grind

/-! ## 2. Signed Downward & Upward Accumulation Steps (`yt_lo`, `tt_hi`) -/

theorem iv_signed_dn_step {sLo a b pVal rLo : BitVec 64}
    {exactOld M : Rat} {k K : Nat}
    (hsLoF : f64IsFinite sLo = true) (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      pVal)
    (hrLoRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sLo)
      (unpackFloat .d (ivNextDn pVal))) rLo)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900)
    (hProd : (f64ValRat a * f64ValRat b).abs ≤ M)
    (hNext : (exactOld + f64ValRat a * f64ValRat b).abs ≤ M)
    (hPrevLo : exactOld - (k : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat sLo)
    (hPrevLoU : f64ValRat sLo ≤ exactOld) :
    let exactNew := exactOld + f64ValRat a * f64ValRat b
    f64IsFinite (ivNextDn pVal) = true ∧ f64IsFinite (ivNextDn rLo) = true ∧
    exactNew - ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) ≤ f64ValRat (ivNextDn rLo) ∧
    f64ValRat (ivNextDn rLo) ≤ exactNew := by
  intro exactNew
  have ⟨hpDnF, hpDnU, hpDnL⟩ :=
    ivNextDn_fmul_tight haF hbF hpRel
      (Rat.le_trans hProd (Rat.le_trans hM (pow2Z_le_of_le (by omega))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M :=
    Rat.mul_le_mul_of_nonneg_left hProd (by have := u64_pos; grind)
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
  have hku : (k : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hk20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have hkEta : (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hk20 h1
      (c := -1050) (by omega)
  have h4uLe : 4 * u64 ≤ 1 / 4 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h4eta : 4 * eta64 ≤ pow2Z (-1073) := four_eta64_eq ▸ Rat.le_refl
  have hErrBound : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    have ha := Rat.mul_le_mul_of_nonneg_right hku hM0
    have hb := Rat.mul_le_mul_of_nonneg_right h4uLe hM0
    have hc := pow2Z_sum_le hkEta h4eta (k := -1050) (c := -1049) (by omega) (by omega) (by omega)
    grind
  have hsLoSumAbs : (f64ValRat sLo + f64ValRat (ivNextDn pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := by
    rw [rat_abs_le_iff] at hNext ⊢; constructor <;> grind
  have hSum901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 := by
    have h1 : (3 / 2) * M ≤ (3 / 2) * pow2Z 900 := by grind
    have h2 : pow2Z (-1049) ≤ (1 / 2) * pow2Z 900 := by
      have := pow2Z_le_of_le (show (-1049 : Int) ≤ 899 by omega)
      have : pow2Z 900 = 2 * pow2Z 899 := by rw [← pow2Z_add_one]; rfl
      rw [this]; grind
    have h901 : pow2Z 901 = 2 * pow2Z 900 := by rw [← pow2Z_add_one]; rfl
    rw [h901]; grind
  have ⟨hrLoF, hrLoU, hrLoL⟩ :=
    ivNextDn_fadd_tight hsLoF hpDnF hrLoRel
      (Rat.le_trans hsLoSumAbs (Rat.le_trans hSum901 (pow2Z_le_of_le (by omega))))
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    have h1 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    grind
  have h4uLo := Rat.mul_le_mul_of_nonneg_left hsLoSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  rw [hcast]
  have hM_u := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hM0
  have hEta := eta64_pos
  exact ⟨hpDnF, hrLoF, by dsimp only [exactNew]; grind, by dsimp only [exactNew]; grind⟩

theorem iv_signed_up_step {sHi a b pVal rHi : BitVec 64}
    {exactOld M : Rat} {k K : Nat}
    (hsHiF : f64IsFinite sHi = true) (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64 (unpackFloat .d a) (unpackFloat .d b))
      pVal)
    (hrHiRel : floatResultRel .d (UnpackedFloat.add .binary64 (unpackFloat .d sHi)
      (unpackFloat .d (ivNextUp pVal))) rHi)
    (hkLt : k < K) (hK : K ≤ bwenMaxDim) (hM0 : 0 ≤ M) (hM : M ≤ pow2Z 900)
    (hProd : (f64ValRat a * f64ValRat b).abs ≤ M)
    (hNext : (exactOld + f64ValRat a * f64ValRat b).abs ≤ M)
    (hPrevHiL : exactOld ≤ f64ValRat sHi)
    (hPrevHi : f64ValRat sHi ≤ exactOld + (k : Rat) * (20 * u64 * M + 20 * eta64)) :
    let exactNew := exactOld + f64ValRat a * f64ValRat b
    f64IsFinite (ivNextUp pVal) = true ∧ f64IsFinite (ivNextUp rHi) = true ∧
    exactNew ≤ f64ValRat (ivNextUp rHi) ∧
    f64ValRat (ivNextUp rHi) ≤ exactNew + ((k + 1 : Nat) : Rat) * (20 * u64 * M + 20 * eta64) := by
  intro exactNew
  have ⟨hpUpF, hpUpL, hpUpU⟩ :=
    ivNextUp_fmul_tight haF hbF hpRel
      (Rat.le_trans hProd (Rat.le_trans hM (pow2Z_le_of_le (by omega))))
  have h4uProd : 4 * u64 * (f64ValRat a * f64ValRat b).abs ≤ 4 * u64 * M :=
    Rat.mul_le_mul_of_nonneg_left hProd (by have := u64_pos; grind)
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
  have hku : (k : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hk20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have hkEta : (k : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hk20 h1
      (c := -1050) (by omega)
  have h4uLe : 4 * u64 ≤ 1 / 4 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h4eta : 4 * eta64 ≤ pow2Z (-1073) := four_eta64_eq ▸ Rat.le_refl
  have hErrBound : (k : Rat) * (20 * u64 * M + 20 * eta64) + (4 * u64 * M + 4 * eta64) ≤
      (1 / 2) * M + pow2Z (-1049) := by
    have ha := Rat.mul_le_mul_of_nonneg_right hku hM0
    have hb := Rat.mul_le_mul_of_nonneg_right h4uLe hM0
    have hc := pow2Z_sum_le hkEta h4eta (k := -1050) (c := -1049) (by omega) (by omega) (by omega)
    grind
  have hsHiSumAbs : (f64ValRat sHi + f64ValRat (ivNextUp pVal)).abs ≤
      (3 / 2) * M + pow2Z (-1049) := by
    rw [rat_abs_le_iff] at hNext ⊢; constructor <;> grind
  have hSum901 : (3 / 2) * M + pow2Z (-1049) ≤ pow2Z 901 := by
    have h1 : (3 / 2) * M ≤ (3 / 2) * pow2Z 900 := by grind
    have h2 : pow2Z (-1049) ≤ (1 / 2) * pow2Z 900 := by
      have := pow2Z_le_of_le (show (-1049 : Int) ≤ 899 by omega)
      have : pow2Z 900 = 2 * pow2Z 899 := by rw [← pow2Z_add_one]; rfl
      rw [this]; grind
    have h901 : pow2Z 901 = 2 * pow2Z 900 := by rw [← pow2Z_add_one]; rfl
    rw [h901]; grind
  have ⟨hrHiF, hrHiL, hrHiU⟩ :=
    ivNextUp_fadd_tight hsHiF hpUpF hrHiRel
      (Rat.le_trans hsHiSumAbs (Rat.le_trans hSum901 (pow2Z_le_of_le (by omega))))
  have h4uSum : 4 * u64 * ((3 / 2) * M + pow2Z (-1049)) ≤ 6 * u64 * M + eta64 := by
    have h1 : 4 * u64 * pow2Z (-1049) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    grind
  have h4uHi := Rat.mul_le_mul_of_nonneg_left hsHiSumAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  rw [hcast]
  have hM_u := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hM0
  have hEta := eta64_pos
  exact ⟨hpUpF, hrHiF, by dsimp only [exactNew]; grind, by dsimp only [exactNew]; grind⟩

/-! ## 3. Shared Power-of-Two & Nonnegativity Helpers for Dual Bounds -/

private theorem rangeSum_const_eq {p : Nat} (k : Nat) (hk : k ≤ p) (c : Rat) :
    rangeSum 0 k (fun _ : Fin p => c) = (k : Rat) * c := by
  induction k with
  | zero =>
    unfold rangeSum
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]; simp
  | succ m ih =>
    have hm : m < p := by omega
    rw [rangeSum_step (Nat.zero_le _) hm (fun _ => c), ih (by omega)]
    have h1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [h1]; grind

private theorem l0_dual_mcj_envelopes {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) (hpL0 : p ≤ l0VsolvMaxP)
    (hρPos : 0 < R.ρMin) (hρ200 : pow2Z (-200) ≤ R.ρMin) :
    let M_v := (n : Rat) * R.M_X * l0LeafMrHat R
    let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R
    0 ≤ l0LeafDualDotErr R ∧
    0 ≤ l0LeafHalfConjErr R ∧
    0 ≤ M_cj1 ∧
    M_v ≤ pow2Z 634 ∧
    M_v + l0LeafDualDotErr R + R.M_lam ≤ pow2Z 636 ∧
    l0LeafHalfConjErr R ≤ pow2Z 962 ∧
    M_cj1 ≤ pow2Z 1003 := by
  intro M_v M_cj1
  have hBds := l0_regime_pow2_bounds R hpL0
  have hmrhNN := l0LeafMrHat_nonneg R
  have hmrh414 : l0LeafMrHat R ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hMvNN : 0 ≤ M_v := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) hmrhNN
  have hMv634 : M_v ≤ pow2Z 634 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hnLe20 R.hNoOverflow.1 (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) hmrhNN h1 hmrh414
      (c := 634) (by omega)
  have hδvNN : 0 ≤ l0LeafDualDotErr R :=
    Rat.mul_nonneg Rat.natCast_nonneg
      (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMvNN
          have := eta64_pos; grind)
  have h20nu : (n : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hnLe20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have h20ne : (n : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hnLe20 h1
      (c := -1050) (by omega)
  have hMvSum636 : M_v + l0LeafDualDotErr R + R.M_lam ≤ pow2Z 636 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMvNN
    have h2 : pow2Z (-1050) ≤ (1 / 4) * pow2Z 634 := by
      have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 632 by omega)
      have hb : pow2Z 634 = 4 * pow2Z 632 := by
        have a1 : pow2Z 634 = 2 * pow2Z 633 := by rw [← pow2Z_add_one]; rfl
        have a2 : pow2Z 633 = 2 * pow2Z 632 := by rw [← pow2Z_add_one]; rfl
        grind
      rw [hb]; grind
    have h3 : R.M_lam ≤ (1 / 2) * pow2Z 634 := by
      have ha := Rat.le_trans R.hNoOverflow.2.2.2.1
        (pow2Z_le_of_le (show (200 : Int) ≤ 633 by omega))
      have hb : pow2Z 634 = 2 * pow2Z 633 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h635 : pow2Z 635 = 2 * pow2Z 634 := by rw [← pow2Z_add_one]; rfl
    have h636 : pow2Z 636 = 2 * pow2Z 635 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 634; unfold l0LeafDualDotErr; grind
  let δbar := l0LeafDualDotErr R + 4 * u64 * (M_v + l0LeafDualDotErr R + R.M_lam) + 4 * eta64
  have hdbNN : 0 ≤ δbar := by
    dsimp only [δbar]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
      (by have := R.hMlam; grind : 0 ≤ M_v + l0LeafDualDotErr R + R.M_lam)
    have := eta64_pos; grind
  let M_bar := M_v + l0LeafDualDotErr R + R.M_lam + δbar
  have hMbNN : 0 ≤ M_bar := by dsimp only [M_bar]; have := R.hMlam; grind
  let M_rb := R.M_ρ * R.M_β
  have hMrbNN : 0 ≤ M_rb := Rat.mul_nonneg R.hMρ R.hMβ
  have hMrb400 : M_rb ≤ pow2Z 400 :=
    pow2Z_mul_le R.hMρ R.hMβ R.hNoOverflow.2.2.2.2.1 R.hNoOverflow.2.2.1 (c := 400) (by omega)
  have hTopNN : 0 ≤ M_rb + 4 * u64 * M_rb + 4 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMrbNN
    have := eta64_pos; grind
  have hTop401 : M_rb + 4 * u64 * M_rb + 4 * eta64 ≤ pow2Z 401 := by
    have h4u : 4 * u64 ≤ 1 / 2 := by
      rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right h4u hMrbNN
    have h4e : 4 * eta64 ≤ (1 / 2) * pow2Z 400 := by
      rw [four_eta64_eq]
      have ha := pow2Z_le_of_le (show (-1073 : Int) ≤ 399 by omega)
      have hb : pow2Z 400 = 2 * pow2Z 399 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h401 : pow2Z 401 = 2 * pow2Z 400 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 400; rw [h401]; grind
  have hT2 : ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin ≤ pow2Z 1002 := by
    rw [rat_div_le_iff hρPos]
    have hsq := pow2Z_mul_le hTopNN hTopNN hTop401 hTop401 (c := 802) (by omega)
    have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 1002)) (Rat.le_of_lt (pow2Z_pos (-200)))
      Rat.le_refl hρ200
    rw [← pow2Z_add, show (1002 : Int) + -200 = 802 by omega] at hmul
    exact Rat.le_trans hsq hmul
  have hT1 : (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β ≤ pow2Z 836 :=
    pow2Z_mul_le (by have := R.hMlam; grind) R.hMβ hMvSum636 R.hNoOverflow.2.2.1
      (c := 836) (by omega)
  have hhcNN : 0 ≤ l0LeafHalfConjErr R := by
    unfold l0LeafHalfConjErr
    have hlinNN : 0 ≤ M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β := by
      have := Rat.mul_nonneg hMbNN R.hMβ
      have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
    have hbdy := rat_div_nonneg (ratSq_nonneg (4 * u64 * M_rb + 4 * eta64))
      (by grind : 0 < 2 * R.ρMin)
    have hend1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64) hlinNN
    have hend2 := Rat.mul_nonneg (by have := R.hMρ; grind : 0 ≤ 32 + 4 * R.M_ρ)
      (Rat.le_of_lt eta64_pos)
    have hint1 := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 32 * u64)
      (rat_div_nonneg (ratSq_nonneg (M_rb + 4 * u64 * M_rb + 4 * eta64)) hρPos)
    have hint2 := Rat.mul_nonneg
      (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos; grind : 0 ≤ 32 + 4 / R.ρMin)
      (Rat.le_of_lt eta64_pos)
    have hlip := Rat.mul_nonneg R.hMβ hdbNN
    dsimp only [M_bar, δbar, M_rb, M_v] at *; grind
  have hhc962 : l0LeafHalfConjErr R ≤ pow2Z 962 := by
    have h4uLe : 4 * u64 ≤ 1 := by
      rw [four_u64_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h4eLe : 4 * eta64 ≤ pow2Z 636 := by
      rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have hδbar638 : δbar ≤ pow2Z 638 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h4uLe
        (by have := R.hMlam; grind : 0 ≤ M_v + l0LeafDualDotErr R + R.M_lam)
      have h637 : pow2Z 637 = 2 * pow2Z 636 := by rw [← pow2Z_add_one]; rfl
      have h638 : pow2Z 638 = 2 * pow2Z 637 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 636; have := R.hMlam; dsimp only [δbar]; grind
    have hLip838 : R.M_β * δbar ≤ pow2Z 838 :=
      pow2Z_mul_le R.hMβ hdbNN R.hNoOverflow.2.2.1 hδbar638 (c := 838) (by omega)
    have hBdy902 : ratSq (4 * u64 * M_rb + 4 * eta64) / (2 * R.ρMin) ≤ pow2Z 902 := by
      rw [rat_div_le_iff (by grind : 0 < 2 * R.ρMin)]
      have h4u51 : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
      have h1 := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 4 * u64) hMrbNN h4u51 hMrb400
        (c := 349) (by omega)
      have h4e : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
      have ha := pow2Z_sum_le h1 h4e (k := 350) (c := 351) (by omega) (by omega) (by omega)
      have hnn : 0 ≤ 4 * u64 * M_rb + 4 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMrbNN
        have := eta64_pos; grind
      have hsq := pow2Z_mul_le hnn hnn ha ha (c := 702) (by omega)
      have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 902)) (Rat.le_of_lt (pow2Z_pos (-200)))
        Rat.le_refl (by grind : pow2Z (-200) ≤ 2 * R.ρMin)
      rw [← pow2Z_add, show (902 : Int) + -200 = 702 by omega] at hmul
      exact Rat.le_trans hsq hmul
    have hEnd840 : 32 * u64 * (M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β) +
        (32 + 4 * R.M_ρ) * eta64 ≤ pow2Z 840 := by
      have hMb639 : M_bar ≤ pow2Z 639 :=
        pow2Z_sum_le hMvSum636 hδbar638 (k := 638) (c := 639) (by omega) (by omega) (by omega)
      have h1 := pow2Z_mul_le hMbNN R.hMβ hMb639 R.hNoOverflow.2.2.1 (c := 839) (by omega)
      have h2a := pow2Z_mul_le R.hMβ R.hMβ R.hNoOverflow.2.2.1 R.hNoOverflow.2.2.1
        (c := 400) (by omega)
      have h2b := pow2Z_mul_le R.hMρ (ratSq_nonneg _) R.hNoOverflow.2.2.2.2.1 h2a
        (c := 600) (by omega)
      have hlin840 := pow2Z_sum_le h1 (by have := pow2Z_pos 600; grind :
        (1 / 2) * R.M_ρ * ratSq R.M_β ≤ pow2Z 600) (k := 839) (c := 840)
        (by omega) (by omega) (by omega)
      have h32u : 32 * u64 ≤ pow2Z (-48) := by
        rw [← pow2Z_5_eq]; unfold u64; rw [← pow2Z_add]; exact Rat.le_refl
      have hlinNN : 0 ≤ M_bar * R.M_β + (1 / 2) * R.M_ρ * ratSq R.M_β := by
        have := Rat.mul_nonneg hMbNN R.hMβ
        have := Rat.mul_nonneg R.hMρ (ratSq_nonneg R.M_β); grind
      have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 32 * u64) hlinNN h32u hlin840
        (c := 792) (by omega)
      have hb : (32 + 4 * R.M_ρ) * eta64 ≤ pow2Z (-870) := by
        have h202 : 4 * R.M_ρ ≤ pow2Z 202 := by
          rw [← pow2Z_2_eq]
          exact pow2Z_mul_le (Rat.le_of_lt (pow2Z_pos 2)) R.hMρ Rat.le_refl
            R.hNoOverflow.2.2.2.2.1 (c := 202) (by omega)
        have h203 : 32 + 4 * R.M_ρ ≤ pow2Z 203 := by
          have h32 : (32 : Rat) ≤ pow2Z 202 :=
            Rat.le_trans (by rw [pow2Z_5_eq]; exact Rat.le_refl) (pow2Z_le_of_le (by omega))
          have h203' : pow2Z 203 = 2 * pow2Z 202 := by rw [← pow2Z_add_one]; rfl
          rw [h203']; grind
        exact pow2Z_mul_le (by have := R.hMρ; grind) (Rat.le_of_lt eta64_pos) h203 eta64_le_pow2Z
          (c := -870) (by omega)
      exact Rat.le_trans (pow2Z_sum_le ha hb (k := 792) (c := 793) (by omega) (by omega) (by omega))
        (pow2Z_le_of_le (by omega))
    have hInt960 : 32 * u64 * (ratSq (M_rb + 4 * u64 * M_rb + 4 * eta64) / R.ρMin) +
        (32 + 4 / R.ρMin) * eta64 ≤ pow2Z 960 := by
      have h32u : 32 * u64 ≤ pow2Z (-48) := by
        rw [← pow2Z_5_eq]; unfold u64; rw [← pow2Z_add]; exact Rat.le_refl
      have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 32 * u64)
        (rat_div_nonneg (ratSq_nonneg (M_rb + 4 * u64 * M_rb + 4 * eta64)) hρPos) h32u hT2
        (c := 954) (by omega)
      have h4r : 4 / R.ρMin ≤ pow2Z 202 := by
        rw [rat_div_le_iff hρPos]
        have hmul := rat_mul_le_mul (Rat.le_of_lt (pow2Z_pos 202))
          (Rat.le_of_lt (pow2Z_pos (-200))) Rat.le_refl hρ200
        rw [← pow2Z_add, show (202 : Int) + -200 = 2 by omega, pow2Z_2_eq] at hmul; exact hmul
      have hb : (32 + 4 / R.ρMin) * eta64 ≤ pow2Z (-870) := by
        have h32 : (32 : Rat) ≤ pow2Z 202 :=
          Rat.le_trans (by rw [pow2Z_5_eq]; exact Rat.le_refl) (pow2Z_le_of_le (by omega))
        have h203 : 32 + 4 / R.ρMin ≤ pow2Z 203 := by
          have : pow2Z 203 = 2 * pow2Z 202 := by rw [← pow2Z_add_one]; rfl
          rw [this]; grind
        exact pow2Z_mul_le
          (by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 4) hρPos; grind)
          (Rat.le_of_lt eta64_pos) h203 eta64_le_pow2Z (c := -870) (by omega)
      exact Rat.le_trans (pow2Z_sum_le ha hb (k := 954) (c := 955) (by omega) (by omega) (by omega))
        (pow2Z_le_of_le (by omega))
    have h12 := pow2Z_sum_le hLip838 hBdy902 (k := 902) (c := 903) (by omega) (by omega) (by omega)
    have h34 := pow2Z_sum_le hEnd840 hInt960 (k := 960) (c := 961) (by omega) (by omega) (by omega)
    have htot := pow2Z_sum_le h12 h34 (k := 961) (c := 962) (by omega) (by omega) (by omega)
    unfold l0LeafHalfConjErr
    dsimp only [M_bar, δbar, M_rb, M_v] at htot ⊢; grind
  have hMcjNN : 0 ≤ M_cj1 := by
    dsimp only [M_cj1]
    have h1 := Rat.mul_nonneg (by have := R.hMlam; grind : 0 ≤ M_v + l0LeafDualDotErr R + R.M_lam)
      R.hMβ
    have h2 := rat_div_nonneg
      (ratSq_nonneg (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64)) hρPos
    grind
  have hMcj1003 : M_cj1 ≤ pow2Z 1003 := by
    have hT2' : ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin ≤
        pow2Z 1002 := by
      have heq : 4 * u64 * R.M_ρ * R.M_β = 4 * u64 * (R.M_ρ * R.M_β) := by grind
      rw [heq]; exact hT2
    have h836 := Rat.le_trans hT1 (pow2Z_le_of_le (show (836 : Int) ≤ 962 by omega))
    have h13 := pow2Z_sum_le h836 hhc962 (k := 962) (c := 963) (by omega) (by omega) (by omega)
    have htot := pow2Z_sum_le hT2' h13 (k := 1002) (c := 1003) (by omega) (by omega) (by omega)
    dsimp only [M_cj1]; grind
  exact ⟨hδvNN, hhcNN, hMcjNN, hMv634, hMvSum636, hhc962, hMcj1003⟩

private theorem bwen_conjCoord_le_mcj1 {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (q : Fin P.p) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
    let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R
    0 ≤ B.conjCoord q (P.xtVec θ q) ∧
    B.conjCoord q (P.xtVec θ q) + l0LeafHalfConjErr R ≤ M_cj1 := by
  intro B M_v M_cj1
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hδvNN := hEnv.1
  have hlo0 : B.lo q ≤ 0 := by have h := (hL0.2.2.2 q).1; rw [hlo q] at h; exact h
  have hhi0 : 0 ≤ B.hi q := by have h := (hL0.2.2.2 q).2.1; rw [hhi q] at h; exact h
  have hρPos : 0 < R.ρMin := hReg.1
  have hρqPos : 0 < B.rho q := rat_lt_of_lt_of_le hρPos (R.hrhoLo q)
  have hMvNN : 0 ≤ M_v :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) (l0LeafMrHat_nonneg R)
  have hvAbs : (P.xtVec θ q).abs ≤ M_v := by
    unfold UnifiedProb.xtVec dot UnifiedProb.col
    have h1 := finSum_abs_le (fun i : Fin P.n => P.X i q * θ i)
    have h2 : finSum (fun i : Fin P.n => (P.X i q * θ i).abs) ≤
        finSum (fun _ : Fin P.n => R.M_X * l0LeafMrHat R) := by
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i q) (hθ i)
    rw [finSum_const] at h2; dsimp only [M_v]; grind
  rw [← l0HalfConjExact_max_eq_conjCoord B q (P.xtVec θ q) hρqPos hlo0 hhi0
    (R.hlamNN q).1 (R.hlamNN q).2]
  have h1NN := l0HalfConjExact_nonneg (c := P.xtVec θ q - B.lamPos q) hρqPos hhi0
  have h2NN := l0HalfConjExact_nonneg (c := -P.xtVec θ q - B.lamNeg q) (b := -B.lo q) hρqPos
    (by grind)
  have hHalfLe : ∀ c b : Rat, c ≤ M_v → 0 ≤ b → b ≤ R.M_β →
      l0HalfConjExact c (B.rho q) b ≤
        (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
          ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin := by
    intro c b hc hb0 hbLe
    have hterm1NN : 0 ≤ (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β :=
      Rat.mul_nonneg (by have := R.hMlam; grind) R.hMβ
    have hterm2NN : 0 ≤ ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin :=
      rat_div_nonneg (ratSq_nonneg _) hρPos
    unfold l0HalfConjExact
    by_cases h0 : c ≤ 0 ∨ b = 0
    · simp only [h0, ↓reduceIte]; grind
    · simp only [h0, ↓reduceIte]
      by_cases hge : B.rho q * b ≤ c
      · simp only [hge, ↓reduceIte]
        have hcb : c * b ≤ M_v * R.M_β := rat_mul_le_mul (by grind) hb0 hc hbLe
        have hqNN : 0 ≤ (B.rho q / 2) * ratSq b :=
          Rat.mul_nonneg (rat_div_nonneg (Rat.le_of_lt hρqPos) (by decide : (0 : Rat) < 2))
            (ratSq_nonneg b)
        have h1 := Rat.mul_le_mul_of_nonneg_right
          (by have := R.hMlam; grind : M_v ≤ M_v + l0LeafDualDotErr R + R.M_lam) R.hMβ
        grind
      · simp only [hge, ↓reduceIte]
        have hcLe : c ≤ R.M_ρ * R.M_β := by
          have h1 := rat_mul_le_mul (Rat.le_of_lt hρqPos) hb0 (R.hrhoHi q) hbLe; grind
        have hcTop : c ≤ R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64 := by
          have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
            (Rat.mul_nonneg R.hMρ R.hMβ)
          have := eta64_pos; grind
        have hsq : ratSq c ≤ ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) :=
          rat_mul_le_mul (by grind) (by grind) hcTop hcTop
        have hdiv1 := rat_div_le_div_of_nonneg_right hsq (by grind : 0 < 2 * B.rho q)
        have hinv := rat_one_div_le_one_div hρPos
          (by have := R.hrhoLo q; grind : R.ρMin ≤ 2 * B.rho q)
        have hdiv2 := Rat.mul_le_mul_of_nonneg_left hinv
          (ratSq_nonneg (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64))
        have heq : ∀ u v : Rat, u * (1 / v) = u / v := fun u v => by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        rw [heq, heq] at hdiv2; grind
  have hhiLe : B.hi q ≤ R.M_β := (rat_abs_le_iff.mp (R.hbox q).2).2
  have hloLe : -B.lo q ≤ R.M_β := by have := (rat_abs_le_iff.mp (R.hbox q).1).1; grind
  have h1 := hHalfLe (P.xtVec θ q - B.lamPos q) (B.hi q)
    (by have := (rat_abs_le_iff.mp hvAbs).2; have := (R.hlamNN q).1; grind) hhi0 hhiLe
  have h2 := hHalfLe (-P.xtVec θ q - B.lamNeg q) (-B.lo q)
    (by have := (rat_abs_le_iff.mp hvAbs).1; have := (R.hlamNN q).2; grind)
    (by grind) hloLe
  have hmaxDef : ∀ x y : Rat, max x y = if x ≤ y then y else x := fun _ _ => rfl
  rw [hmaxDef]; dsimp only [M_cj1]
  constructor <;> split <;> grind

/-! ## 4. Dual Fit Combination Step (`half_tt_hi`, `dual_fit_lo`) -/

theorem leaf_dual_fit_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (_hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R)
    {ytLo ttHi rHalf rDf : BitVec 64}
    (hytF : f64IsFinite ytLo = true) (httF : f64IsFinite ttHi = true)
    (hHalf : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d 0x3FE0000000000000#64) (unpackFloat .d ttHi)) rHalf)
    (hDf : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d ytLo) (unpackFloat .d (ivNextUp rHalf))) rDf)
    (hytLo :
      let M_yt := (P.n : Rat) * R.M_y * l0LeafMrHat R
      dot P.y θ - (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64) ≤ f64ValRat ytLo)
    (hytHi : f64ValRat ytLo ≤ dot P.y θ)
    (httLo : normSq θ ≤ f64ValRat ttHi)
    (httHi :
      let M_tt := (P.n : Rat) * ratSq (l0LeafMrHat R)
      f64ValRat ttHi ≤ normSq θ + (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)) :
    let M_rh := l0LeafMrHat R
    let M_yt := (P.n : Rat) * R.M_y * M_rh
    let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
    let M_tt := (P.n : Rat) * ratSq M_rh
    let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
    let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
    let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
    let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
    f64IsFinite (ivNextUp rHalf) = true ∧ f64IsFinite (ivNextDn rDf) = true ∧
    f64ValRat (ivNextDn rDf) ≤ dot P.y θ - (1 / 2) * normSq θ ∧
    dot P.y θ - (1 / 2) * normSq θ - dualFitErr ≤ f64ValRat (ivNextDn rDf) ∧
    (f64ValRat (ivNextDn rDf)).abs ≤ M_df + dualFitErr := by
  intro M_rh M_yt ytErr M_tt ttErr halfTtErr M_df dualFitErr
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1
  have hmrhNN := l0LeafMrHat_nonneg R
  have hmrh414 : M_rh ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hMytNN : 0 ≤ M_yt := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMy) hmrhNN
  have hMyt634 : M_yt ≤ pow2Z 634 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMy hnLe20 R.hNoOverflow.2.1
      (c := 220) (by omega)
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMy) hmrhNN h1 hmrh414
      (c := 634) (by omega)
  have hMttNN : 0 ≤ M_tt := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have hMtt848 : M_tt ≤ pow2Z 848 := by
    have h1 := pow2Z_mul_le hmrhNN hmrhNN hmrh414 hmrh414 (c := 828) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 h1 (c := 848) (by omega)
  have h20nu : (P.n : Rat) * (20 * u64) ≤ 1 / 4 := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
      (c := -48) (by omega)
    have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hnLe20 h1
      (c := -28) (by omega)
    exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have h20ne : (P.n : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
    have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
    have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
      eta64_le_pow2Z (c := -1070) (by omega)
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hnLe20 h1
      (c := -1050) (by omega)
  have hytAbs : (dot P.y θ).abs ≤ M_yt := by
    have h1 := finSum_abs_le (fun i : Fin P.n => P.y i * θ i)
    have h2 : finSum (fun i : Fin P.n => (P.y i * θ i).abs) ≤
        finSum (fun _ : Fin P.n => R.M_y * M_rh) := by
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hy i) (hθ i)
    rw [finSum_const] at h2; unfold dot; dsimp only [M_yt]; grind
  have httExactLe : normSq θ ≤ M_tt := by
    have h1 : normSq θ ≤ finSum (fun _ : Fin P.n => ratSq M_rh) := by
      unfold normSq; refine finSum_le fun i => ?_
      have hsq : ratSq (θ i) = (θ i).abs * (θ i).abs := by
        unfold ratSq; rw [rat_abs_eq]; split <;> grind
      rw [hsq]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (hθ i) (hθ i)
    rw [finSum_const] at h1; exact h1
  have httNN : 0 ≤ f64ValRat ttHi := Rat.le_trans (normSq_nonneg _) httLo
  have httLeSum : f64ValRat ttHi ≤ M_tt + ttErr := by grind
  have htt849 : M_tt + ttErr ≤ pow2Z 849 := by
    have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMttNN
    have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 848 := by
      have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 847 by omega)
      have hb : pow2Z 848 = 2 * pow2Z 847 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h849 : pow2Z 849 = 2 * pow2Z 848 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 848; dsimp only [ttErr]; rw [h849]; grind
  have hHalfNN : 0 ≤ f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi := by
    rw [f64ValRat_half]; grind
  have hHalfBd : (f64ValRat 0x3FE0000000000000#64 * f64ValRat ttHi).abs ≤ pow2Z 849 := by
    rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half]
    have := pow2Z_pos 849; grind
  have ⟨hhF, hhLo, hhHi⟩ := ivNextUp_fmul_tight LeafPrimalBound.f64IsFinite_half httF hHalf
    (Rat.le_trans hHalfBd (pow2Z_le_of_le (by omega)))
  rw [f64ValRat_half] at hhLo
  rw [rat_abs_eq, ite_eq_left hHalfNN, f64ValRat_half] at hhHi
  have hhTight : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * normSq θ + halfTtErr := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (by grind : (1 / 2) * f64ValRat ttHi ≤ (1 / 2) * (M_tt + ttErr))
      (by have := u64_pos; grind : 0 ≤ 4 * u64)
    dsimp only [halfTtErr]; grind
  have hhLeTop : f64ValRat (ivNextUp rHalf) ≤ (1 / 2) * (M_tt + ttErr) + halfTtErr := by
    have httErrNN : 0 ≤ ttErr :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMttNN
            have := eta64_pos; grind)
    grind
  have hytAbsLe : (f64ValRat ytLo).abs ≤ M_yt + ytErr := by
    have hytErrNN : 0 ≤ ytErr :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMytNN
            have := eta64_pos; grind)
    rw [rat_abs_le_iff] at hytAbs ⊢; constructor <;> grind
  have hDiffAbsLe : (f64ValRat ytLo - f64ValRat (ivNextUp rHalf)).abs ≤ M_df := by
    have hhhNN : 0 ≤ f64ValRat (ivNextUp rHalf) := by grind
    rw [rat_abs_le_iff] at hytAbsLe ⊢
    dsimp only [M_df]; constructor <;> grind
  have hMdf852 : M_df ≤ pow2Z 852 := by
    have hyt635 : M_yt + ytErr ≤ pow2Z 635 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMytNN
      have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 634 := by
        have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 633 by omega)
        have hb : pow2Z 634 = 2 * pow2Z 633 := by rw [← pow2Z_add_one]; rfl
        rw [hb]; grind
      have h635 : pow2Z 635 = 2 * pow2Z 634 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 634; dsimp only [ytErr]; rw [h635]; grind
    have hht850 : halfTtErr ≤ pow2Z 850 := by
      have h4uLe : 4 * u64 ≤ 1 := by
        rw [four_u64_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
      have hMttSumNN : 0 ≤ M_tt + ttErr := Rat.le_trans httNN httLeSum
      have hm := Rat.mul_le_mul_of_nonneg_right h4uLe (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
      have he : 4 * eta64 ≤ pow2Z 849 := by
        rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
      have h850 : pow2Z 850 = 2 * pow2Z 849 := by rw [← pow2Z_add_one]; rfl
      dsimp only [halfTtErr]; rw [h850]; grind
    have ha := pow2Z_sum_le hyt635 (by have := pow2Z_pos 849; grind :
      (1 / 2) * (M_tt + ttErr) ≤ pow2Z 849) (k := 849) (c := 850) (by omega) (by omega) (by omega)
    have hb := pow2Z_sum_le ha hht850 (k := 850) (c := 851) (by omega) (by omega) (by omega)
    exact Rat.le_trans (by dsimp only [M_df]; grind) (Rat.le_trans hb (pow2Z_le_of_le (by omega)))
  have ⟨hdfF, hdfU, hdfL⟩ := ivNextDn_fsub_tight hytF hhF hDf
    (Rat.le_trans hDiffAbsLe (Rat.le_trans hMdf852 (pow2Z_le_of_le (by omega))))
  have h4uMdf := Rat.mul_le_mul_of_nonneg_left hDiffAbsLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hDfAbs : (f64ValRat (ivNextDn rDf)).abs ≤ M_df + dualFitErr := by
    have hytErrNN : 0 ≤ ytErr :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMytNN
            have := eta64_pos; grind)
    have httErrNN : 0 ≤ ttErr :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMttNN
            have := eta64_pos; grind)
    have hhtNN : 0 ≤ halfTtErr := by
      dsimp only [halfTtErr]
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
        (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
      have := eta64_pos; grind
    have hMdfNN : 0 ≤ M_df := Rat.le_trans (rat_abs_nonneg _) hDiffAbsLe
    have h4uNN := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMdfNN
    have he := eta64_pos
    rw [rat_abs_le_iff] at hDiffAbsLe ⊢
    dsimp only [dualFitErr]; constructor <;> grind
  exact ⟨hhF, hdfF, by grind, by dsimp only [dualFitErr]; grind, hDfAbs⟩

/-! ## 5. Coordinate Conjugate Prep & `conj_hi` Step -/

theorem leaf_dual_barc_prep {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (j : Fin P.p)
    {vLo vHi lpW lnW rCp rCn : BitVec 64}
    (hvLoF : f64IsFinite vLo = true) (hvHiF : f64IsFinite vHi = true)
    (hlpF : f64IsFinite lpW = true) (hlpEq : f64ValRat lpW = P.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnEq : f64ValRat lnW = P.lamNeg j)
    (hvLoLo : P.xtVec θ j - l0LeafDualDotErr R ≤ f64ValRat vLo)
    (hvLoHi : f64ValRat vLo ≤ P.xtVec θ j)
    (hvHiLo : P.xtVec θ j ≤ f64ValRat vHi)
    (hvHiHi : f64ValRat vHi ≤ P.xtVec θ j + l0LeafDualDotErr R)
    (hCp : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d vHi) (unpackFloat .d lpW)) rCp)
    (hCn : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (vLo ^^^ 0x8000000000000000#64)) (unpackFloat .d lnW)) rCn) :
    let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
    let δv := l0LeafDualDotErr R
    let δbar := δv + 4 * u64 * (M_v + δv + R.M_lam) + 4 * eta64
    let M_bar := M_v + δv + R.M_lam + δbar
    M_bar ≤ pow2Z 645 ∧
    f64IsFinite (ivNextUp rCp) = true ∧ f64IsFinite (ivNextUp rCn) = true ∧
    (f64ValRat (ivNextUp rCp)).abs ≤ M_bar ∧ (f64ValRat (ivNextUp rCn)).abs ≤ M_bar ∧
    P.xtVec θ j - P.lamPos j ≤ f64ValRat (ivNextUp rCp) ∧
    f64ValRat (ivNextUp rCp) ≤ P.xtVec θ j - P.lamPos j + δbar ∧
    -P.xtVec θ j - P.lamNeg j ≤ f64ValRat (ivNextUp rCn) ∧
    f64ValRat (ivNextUp rCn) ≤ -P.xtVec θ j - P.lamNeg j + δbar := by
  intro M_v δv δbar M_bar
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hδvNN : 0 ≤ δv := hEnv.1
  have hMvSum636 : M_v + δv + R.M_lam ≤ pow2Z 636 := hEnv.2.2.2.2.1
  have hMvNN : 0 ≤ M_v :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) (l0LeafMrHat_nonneg R)
  have hMbar645 : M_bar ≤ pow2Z 645 := by
    have h4uLe : 4 * u64 ≤ 1 := by
      rw [four_u64_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have h4eLe : 4 * eta64 ≤ pow2Z 636 := by
      rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_right h4uLe
      (by have := R.hMlam; grind : 0 ≤ M_v + δv + R.M_lam)
    have h637 : pow2Z 637 = 2 * pow2Z 636 := by rw [← pow2Z_add_one]; rfl
    have h638 : pow2Z 638 = 2 * pow2Z 637 := by rw [← pow2Z_add_one]; rfl
    have h638Le : pow2Z 638 ≤ pow2Z 645 := pow2Z_le_of_le (by omega)
    have := pow2Z_pos 636; have := R.hMlam
    dsimp only [M_bar, δbar]; grind
  have hvAbs : (P.xtVec θ j).abs ≤ M_v := by
    unfold UnifiedProb.xtVec dot UnifiedProb.col
    have h1 := finSum_abs_le (fun i : Fin P.n => P.X i j * θ i)
    have h2 : finSum (fun i : Fin P.n => (P.X i j * θ i).abs) ≤
        finSum (fun _ : Fin P.n => R.M_X * l0LeafMrHat R) := by
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hθ i)
    rw [finSum_const] at h2; dsimp only [M_v]; grind
  have hlpNN : 0 ≤ P.lamPos j := (R.hlamNN j).1
  have hlnNN : 0 ≤ P.lamNeg j := (R.hlamNN j).2
  have hlpHi : P.lamPos j ≤ R.M_lam := (R.hlam j).1
  have hlnHi : P.lamNeg j ≤ R.M_lam := (R.hlam j).2
  have hCpAbs : (f64ValRat vHi - f64ValRat lpW).abs ≤ M_v + δv + R.M_lam := by
    rw [hlpEq]; rw [rat_abs_le_iff] at hvAbs ⊢; constructor <;> grind
  have hCnAbs : (f64ValRat (vLo ^^^ 0x8000000000000000#64) - f64ValRat lnW).abs ≤
      M_v + δv + R.M_lam := by
    rw [f64ValRat_neg, hlnEq]; rw [rat_abs_le_iff] at hvAbs ⊢; constructor <;> grind
  have ⟨hcpF, hcpLo, hcpHi⟩ := ivNextUp_fsub_tight hvHiF hlpF hCp
    (Rat.le_trans hCpAbs (Rat.le_trans hMvSum636 (pow2Z_le_of_le (by omega))))
  have hnvLoF : f64IsFinite (vLo ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hvLoF
  have ⟨hcnF, hcnLo, hcnHi⟩ := ivNextUp_fsub_tight hnvLoF hlnF hCn
    (Rat.le_trans hCnAbs (Rat.le_trans hMvSum636 (pow2Z_le_of_le (by omega))))
  rw [hlpEq] at hcpLo hcpHi
  rw [f64ValRat_neg, hlnEq] at hcnLo hcnHi
  have h4uCp := Rat.mul_le_mul_of_nonneg_left hCpAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have h4uCn := Rat.mul_le_mul_of_nonneg_left hCnAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hδbarNN : 0 ≤ δbar := by
    dsimp only [δbar]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
      (by have := R.hMlam; grind : 0 ≤ M_v + δv + R.M_lam)
    have := eta64_pos; grind
  have hcpBarAbs : (f64ValRat (ivNextUp rCp)).abs ≤ M_bar := by
    rw [hlpEq] at hCpAbs h4uCp
    rw [rat_abs_le_iff] at hCpAbs ⊢; dsimp only [M_bar, δbar]; constructor <;> grind
  have hcnBarAbs : (f64ValRat (ivNextUp rCn)).abs ≤ M_bar := by
    rw [f64ValRat_neg, hlnEq] at hCnAbs h4uCn
    rw [rat_abs_le_iff] at hCnAbs ⊢; dsimp only [M_bar, δbar]; constructor <;> grind
  rw [hlpEq] at h4uCp; rw [f64ValRat_neg, hlnEq] at h4uCn
  exact ⟨hMbar645, hcpF, hcnF, hcpBarAbs, hcnBarAbs,
    by grind, by dsimp only [δbar]; grind,
    by grind, by dsimp only [δbar]; grind⟩

theorem leaf_dual_conj_sum_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R) (j : Fin P.p)
    {conjHi cjW rConj : BitVec 64} {a : Fin P.p → NodeState}
    (hconjF : f64IsFinite conjHi = true) (hcjF : f64IsFinite cjW = true)
    (hConj : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d conjHi) (unpackFloat .d cjW)) rConj)
    (ha1 : a j = .fixed1)
    (hcjNN : 0 ≤ f64ValRat cjW)
    (hcjTight :
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      f64ValRat cjW ≤ B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R)
    (hPrevL : 0 ≤ f64ValRat conjHi)
    (hPrevU :
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
      let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
        ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
        l0LeafHalfConjErr R
      f64ValRat conjHi ≤
        rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
          (j.val : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)) :
    let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
    let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
    let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
      ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
      l0LeafHalfConjErr R
    f64IsFinite (ivNextUp rConj) = true ∧
    f64ValRat conjHi + f64ValRat cjW ≤ f64ValRat (ivNextUp rConj) ∧
    f64ValRat (ivNextUp rConj) ≤
      rangeSum 0 (j.val + 1)
        (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        ((j.val + 1 : Nat) : Rat) *
          (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64) := by
  intro B M_v M_cj1
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hMcjNN : 0 ≤ M_cj1 := hEnv.2.2.1
  have hMcj1003 : M_cj1 ≤ pow2Z 1003 := hEnv.2.2.2.2.2.2
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1
  let pMcj := (P.p : Rat) * M_cj1
  have hpMcjNN : 0 ≤ pMcj := Rat.mul_nonneg Rat.natCast_nonneg hMcjNN
  have hpMcj1015 : pMcj ≤ pow2Z 1015 :=
    pow2Z_mul_le Rat.natCast_nonneg hMcjNN hpLe4096 hMcj1003 (c := 1015) (by omega)
  have hRangeDiff :
      rangeSum 0 j.val (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        (j.val : Rat) * l0LeafHalfConjErr R +
        (B.conjCoord j (P.xtVec θ j) + l0LeafHalfConjErr R) ≤ pMcj := by
    have h1 : rangeSum 0 j.val
        (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
        (j.val : Rat) * l0LeafHalfConjErr R ≤ (j.val : Rat) * M_cj1 := by
      have hle1 : rangeSum 0 j.val
          (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0) +
          rangeSum 0 j.val (fun _ : Fin P.p => l0LeafHalfConjErr R) ≤
          rangeSum 0 j.val (fun _ : Fin P.p => M_cj1) := by
        unfold rangeSum; rw [← finSum_add]
        refine finSum_le fun q => ?_
        by_cases hqj : 0 ≤ q.val ∧ q.val < j.val
        · simp only [hqj.1, hqj.2, and_self, ↓reduceIte]
          have hq := bwen_conjCoord_le_mcj1 hL0 hReg hθ q
          split
          · exact hq.2
          · grind
        · simp only [hqj, ↓reduceIte]; grind
      rw [rangeSum_const_eq j.val (Nat.le_of_lt j.isLt),
          rangeSum_const_eq j.val (Nat.le_of_lt j.isLt)] at hle1
      exact hle1
    have h2 := (bwen_conjCoord_le_mcj1 hL0 hReg hθ j).2
    have hj1Le : ((j.val + 1 : Nat) : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr j.isLt
    have hm := Rat.mul_le_mul_of_nonneg_right hj1Le hMcjNN
    have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    dsimp only [pMcj]; rw [hcast] at hm; grind
  have h8pu : (P.p : Rat) * (8 * u64) ≤ 1 / 4 := by
    have h8u : 8 * u64 ≤ pow2Z (-50) := by
      have := four_u64_eq
      have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
      grind
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hpLe4096 h8u
      (c := -38) (by omega)
    exact Rat.le_trans h1 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
  have h8pe : (P.p : Rat) * (8 * eta64) ≤ pow2Z (-1058) := by
    have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
      have := four_eta64_eq
      have : pow2Z (-1072) = 2 * pow2Z (-1073) := by rw [← pow2Z_add_one]; rfl
      grind
    exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hpLe4096 h8e
      (c := -1058) (by omega)
  have hSumLe : f64ValRat conjHi + f64ValRat cjW ≤ (5 / 4) * pMcj + pow2Z (-1058) := by
    have hjLe : (j.val : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_of_lt j.isLt)
    have haddNN : 0 ≤ 8 * u64 * pMcj + 8 * eta64 := by
      have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hpMcjNN
      have := eta64_pos; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hjLe haddNN
    have h2 := Rat.mul_le_mul_of_nonneg_right h8pu hpMcjNN
    grind
  have hSumNN : 0 ≤ f64ValRat conjHi + f64ValRat cjW := by grind
  have hSum1016 : (5 / 4) * pMcj + pow2Z (-1058) ≤ pow2Z 1016 := by
    have h1 : (5 / 4) * pMcj ≤ (5 / 4) * pow2Z 1015 := by grind
    have h2 : pow2Z (-1058) ≤ (1 / 2) * pow2Z 1015 := by
      have ha := pow2Z_le_of_le (show (-1058 : Int) ≤ 1014 by omega)
      have hb : pow2Z 1015 = 2 * pow2Z 1014 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have h1016 : pow2Z 1016 = 2 * pow2Z 1015 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 1015; rw [h1016]; grind
  have hSumAbs : (f64ValRat conjHi + f64ValRat cjW).abs ≤ pow2Z 1016 := by
    rw [rat_abs_eq, ite_eq_left hSumNN]; exact Rat.le_trans hSumLe hSum1016
  have ⟨hupF, hupL, hupU⟩ := ivNextUp_fadd_tight hconjF hcjF hConj
    (Rat.le_trans hSumAbs (pow2Z_le_of_le (by omega)))
  rw [rat_abs_eq, ite_eq_left hSumNN] at hupU
  have h4uSum : 4 * u64 * (f64ValRat conjHi + f64ValRat cjW) + 4 * eta64 ≤
      8 * u64 * pMcj + 8 * eta64 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hSumLe (by have := u64_pos; grind : 0 ≤ 4 * u64)
    have h2 : 4 * u64 * pow2Z (-1058) ≤ eta64 := by
      rw [four_u64_eq, ← pow2Z_add]; unfold eta64; exact pow2Z_le_of_le (by omega)
    have := Rat.mul_nonneg (Rat.le_of_lt u64_pos) hpMcjNN
    have := eta64_pos; grind
  have hstep := rangeSum_step (Nat.zero_le _) j.isLt
    (fun q => if a q = .fixed1 then B.conjCoord q (P.xtVec θ q) else 0)
  have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  refine ⟨hupF, hupL, ?_⟩
  rw [hstep, hcast]; simp only [ha1, ↓reduceIte]
  dsimp only [pMcj] at h4uSum; grind

/-! ## 6. Final Dual Combination Step (`base_lo`, `D_lo`, and `|D_lo| ≤ pow2Z 1018`) -/

set_option maxHeartbeats 600000 in
theorem leaf_dual_final_step {P : UnifiedProb} {lam0 : RVec P.p}
    {loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv R M_lam0)
    {a : Fin P.p → NodeState} (hleaf : ∀ j : Fin P.p, a j ≠ .undec)
    {θ : RVec P.n} (hθ : ∀ i : Fin P.n, (θ i).abs ≤ l0LeafMrHat R)
    {dfLo flLo cjHi rBase rD : BitVec 64}
    (hdfF : f64IsFinite dfLo = true) (hflF : f64IsFinite flLo = true)
    (hcjF : f64IsFinite cjHi = true)
    (hBase : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d dfLo) (unpackFloat .d flLo)) rBase)
    (hD : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d (ivNextDn rBase)) (unpackFloat .d cjHi)) rD)
    (hdfLo :
      let M_rh := l0LeafMrHat R
      let M_yt := (P.n : Rat) * R.M_y * M_rh
      let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
      let M_tt := (P.n : Rat) * ratSq M_rh
      let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
      let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
      let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
      let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
      dot P.y θ - (1 / 2) * normSq θ - dualFitErr ≤ f64ValRat dfLo ∧
      (f64ValRat dfLo).abs ≤ M_df + dualFitErr)
    (hflLo :
      let M_l0s := (P.p : Rat) * M_lam0
      let lam0Err := (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) - lam0Err ≤ f64ValRat flLo ∧
      f64ValRat flLo ≤ finSum (fun j => if a j = .fixed1 then lam0 j else 0))
    (hcjHi :
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let M_v := (P.n : Rat) * R.M_X * l0LeafMrHat R
      let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
        ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
        l0LeafHalfConjErr R
      let conjErr := (P.p : Rat) *
        (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)
      0 ≤ f64ValRat cjHi ∧
      f64ValRat cjHi ≤
        finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) + conjErr) :
    let Pl0 := toL0BwenProb P lam0 hL0 loVal hiVal hlo hhi hcurv
    f64IsFinite (ivNextDn rBase) = true ∧ f64IsFinite (ivNextDn rD) = true ∧
    (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 ∧
    Pl0.nodeDualObj a θ - l0LeafDualFpErr R M_lam0 ≤ f64ValRat (ivNextDn rD) := by
  intro Pl0
  let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
  let M_rh := l0LeafMrHat R
  let M_yt := (P.n : Rat) * R.M_y * M_rh
  let ytErr := (P.n : Rat) * (20 * u64 * M_yt + 20 * eta64)
  let M_tt := (P.n : Rat) * ratSq M_rh
  let ttErr := (P.n : Rat) * (20 * u64 * M_tt + 20 * eta64)
  let halfTtErr := (1 / 2) * ttErr + 4 * u64 * ((1 / 2) * (M_tt + ttErr)) + 4 * eta64
  let M_df := M_yt + ytErr + (1 / 2) * (M_tt + ttErr) + halfTtErr
  let dualFitErr := ytErr + halfTtErr + 4 * u64 * M_df + 4 * eta64
  let M_l0s := (P.p : Rat) * M_lam0
  let lam0Err := (P.p : Rat) * (8 * u64 * M_l0s + 8 * eta64)
  let M_v := (P.n : Rat) * R.M_X * M_rh
  let M_cj1 := (M_v + l0LeafDualDotErr R + R.M_lam) * R.M_β +
    ratSq (R.M_ρ * R.M_β + 4 * u64 * R.M_ρ * R.M_β + 4 * eta64) / R.ρMin +
    l0LeafHalfConjErr R
  let conjErr := (P.p : Rat) * (l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64)
  let M_base := M_df + dualFitErr + M_l0s + lam0Err
  let baseErr := dualFitErr + lam0Err + 4 * u64 * M_base + 4 * eta64
  let M_D := M_base + baseErr + (P.p : Rat) * M_cj1 + conjErr
  have hBds := l0_regime_pow2_bounds R hL0.2.2.1
  have hEnv := l0_dual_mcj_envelopes R hL0.2.2.1 hReg.1 (hReg.2.1 ▸ R.hNoOverflow.2.2.2.2.2.1)
  have hhcNN : 0 ≤ l0LeafHalfConjErr R := hEnv.2.1
  have hMcjNN : 0 ≤ M_cj1 := hEnv.2.2.1
  have hhc962 : l0LeafHalfConjErr R ≤ pow2Z 962 := hEnv.2.2.2.2.2.1
  have hMcj1003 : M_cj1 ≤ pow2Z 1003 := hEnv.2.2.2.2.2.2
  have hmrhNN := l0LeafMrHat_nonneg R
  have hmrh414 : M_rh ≤ pow2Z 414 := hBds.2.2.2.1
  have hnLe20 : (P.n : Rat) ≤ pow2Z 20 := by
    rw [pow2Z_20_eq]; exact Rat.natCast_le_natCast.mpr R.hDims.2.1
  have hpLe4096 : (P.p : Rat) ≤ pow2Z 12 := by
    rw [pow2Z_12_eq]; exact Rat.natCast_le_natCast.mpr hL0.2.2.1
  have hMytNN : 0 ≤ M_yt := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMy) hmrhNN
  have hMttNN : 0 ≤ M_tt := Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)
  have hytENN : 0 ≤ ytErr := Rat.mul_nonneg Rat.natCast_nonneg
    (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMytNN
        have := eta64_pos; grind)
  have httENN : 0 ≤ ttErr := Rat.mul_nonneg Rat.natCast_nonneg
    (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 20 * u64) hMttNN
        have := eta64_pos; grind)
  have hhtENN : 0 ≤ halfTtErr := by
    dsimp only [halfTtErr]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64)
      (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
    have := eta64_pos; grind
  have hMdfNN : 0 ≤ M_df := by dsimp only [M_df]; grind
  have hdfENN : 0 ≤ dualFitErr := by
    dsimp only [dualFitErr]
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMdfNN
    have := eta64_pos; grind
  have hMl0sNN : 0 ≤ M_l0s := Rat.mul_nonneg Rat.natCast_nonneg hReg.2.2.1
  have hl0ENN : 0 ≤ lam0Err := Rat.mul_nonneg Rat.natCast_nonneg
    (by have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hMl0sNN
        have := eta64_pos; grind)
  have hflSumLe : finSum (fun j => if a j = .fixed1 then lam0 j else 0) ≤ M_l0s := by
    have h1 : finSum (fun j => if a j = .fixed1 then lam0 j else 0) ≤
        finSum (fun _ : Fin P.p => M_lam0) :=
      finSum_le fun j => by split; exact hReg.2.2.2.2 j; exact hReg.2.2.1
    rw [finSum_const] at h1; exact h1
  have hflSumNN : 0 ≤ finSum (fun j => if a j = .fixed1 then lam0 j else 0) :=
    finSum_nonneg fun j => by split; exact (hL0.2.2.2 j).2.2; exact Rat.le_refl
  have hflAbs : (f64ValRat flLo).abs ≤ M_l0s + lam0Err := by
    rw [rat_abs_le_iff]; constructor <;> grind
  have hBaseAbs : (f64ValRat dfLo + f64ValRat flLo).abs ≤ M_base := by
    have h1 := rat_abs_add_le (f64ValRat dfLo) (f64ValRat flLo)
    have h2 := hdfLo.2
    dsimp only [M_base]; grind
  have hMbase854 : M_base ≤ pow2Z 854 := by
    have hMyt634 : M_yt ≤ pow2Z 634 := by
      have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMy hnLe20 R.hNoOverflow.2.1
        (c := 220) (by omega)
      exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMy) hmrhNN h1 hmrh414
        (c := 634) (by omega)
    have hMtt848 : M_tt ≤ pow2Z 848 := by
      have h1 := pow2Z_mul_le hmrhNN hmrhNN hmrh414 hmrh414 (c := 828) (by omega)
      exact pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hnLe20 h1 (c := 848) (by omega)
    have h20nu : (P.n : Rat) * (20 * u64) ≤ 1 / 4 := by
      have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
      have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt u64_pos) h20 u64_le_pow2Z
        (c := -48) (by omega)
      have h2 := pow2Z_mul_le Rat.natCast_nonneg (by have := u64_pos; grind) hnLe20 h1
        (c := -28) (by omega)
      exact Rat.le_trans h2 (pow2Z_neg2_eq ▸ pow2Z_le_of_le (by omega))
    have h20ne : (P.n : Rat) * (20 * eta64) ≤ pow2Z (-1050) := by
      have h20 : (20 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; decide
      have h1 := pow2Z_mul_le (by decide : (0 : Rat) ≤ 20) (Rat.le_of_lt eta64_pos) h20
        eta64_le_pow2Z (c := -1070) (by omega)
      exact pow2Z_mul_le Rat.natCast_nonneg (by have := eta64_pos; grind) hnLe20 h1
        (c := -1050) (by omega)
    have hyt635 : M_yt + ytErr ≤ pow2Z 635 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMytNN
      have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 634 := by
        have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 633 by omega)
        have hb : pow2Z 634 = 2 * pow2Z 633 := by rw [← pow2Z_add_one]; rfl
        rw [hb]; grind
      have h635 : pow2Z 635 = 2 * pow2Z 634 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 634; dsimp only [ytErr]; rw [h635]; grind
    have htt849 : M_tt + ttErr ≤ pow2Z 849 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h20nu hMttNN
      have h2 : pow2Z (-1050) ≤ (1 / 2) * pow2Z 848 := by
        have ha := pow2Z_le_of_le (show (-1050 : Int) ≤ 847 by omega)
        have hb : pow2Z 848 = 2 * pow2Z 847 := by rw [← pow2Z_add_one]; rfl
        rw [hb]; grind
      have h849 : pow2Z 849 = 2 * pow2Z 848 := by rw [← pow2Z_add_one]; rfl
      have := pow2Z_pos 848; dsimp only [ttErr]; rw [h849]; grind
    have h4uLe : 4 * u64 ≤ 1 := by
      rw [four_u64_eq, ← pow2Z_zero]; exact pow2Z_le_of_le (by omega)
    have hht850 : halfTtErr ≤ pow2Z 850 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h4uLe (by grind : 0 ≤ (1 / 2) * (M_tt + ttErr))
      have he : 4 * eta64 ≤ pow2Z 849 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
      have h850 : pow2Z 850 = 2 * pow2Z 849 := by rw [← pow2Z_add_one]; rfl
      dsimp only [halfTtErr]; rw [h850]; grind
    have hMdf851 : M_df ≤ pow2Z 851 := by
      have ha := pow2Z_sum_le hyt635 (by have := pow2Z_pos 849; grind :
        (1 / 2) * (M_tt + ttErr) ≤ pow2Z 849) (k := 849) (c := 850) (by omega) (by omega) (by omega)
      have hb := pow2Z_sum_le ha hht850 (k := 850) (c := 851) (by omega) (by omega) (by omega)
      exact Rat.le_trans (by dsimp only [M_df]; grind) hb
    have hDfErr852 : dualFitErr ≤ pow2Z 852 := by
      have hm := Rat.mul_le_mul_of_nonneg_right h4uLe hMdfNN
      have he : 4 * eta64 ≤ pow2Z 850 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
      have h1 : ytErr + halfTtErr ≤ pow2Z 851 :=
        pow2Z_sum_le (by grind : ytErr ≤ pow2Z 635) hht850 (k := 850) (c := 851)
          (by omega) (by omega) (by omega)
      have h2 : 4 * u64 * M_df + 4 * eta64 ≤ pow2Z 851 := by
        have h4uH : 4 * u64 ≤ 1 / 2 := by
          rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
        have hm2 := Rat.mul_le_mul_of_nonneg_right h4uH hMdfNN
        have h851 : pow2Z 851 = 2 * pow2Z 850 := by rw [← pow2Z_add_one]; rfl
        have := pow2Z_pos 850; rw [h851] at hMdf851 ⊢; grind
      have h852 : pow2Z 852 = 2 * pow2Z 851 := by rw [← pow2Z_add_one]; rfl
      dsimp only [dualFitErr]; rw [h852]; grind
    have hMl0s212 : M_l0s ≤ pow2Z 212 :=
      pow2Z_mul_le Rat.natCast_nonneg hReg.2.2.1 hpLe4096 hReg.2.2.2.1 (c := 212) (by omega)
    have hl0E212 : lam0Err ≤ pow2Z 212 := by
      have h8u : 8 * u64 ≤ pow2Z (-50) := by
        have := four_u64_eq; have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
        grind
      have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
        have := four_eta64_eq
        have : pow2Z (-1072) = 2 * pow2Z (-1073) := by rw [← pow2Z_add_one]; rfl
        grind
      have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 8 * u64) hMl0sNN h8u hMl0s212
        (c := 162) (by omega)
      have hb := pow2Z_sum_le ha h8e (k := 162) (c := 163) (by omega) (by omega) (by omega)
      have hnn : 0 ≤ 8 * u64 * M_l0s + 8 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) hMl0sNN
        have := eta64_pos; grind
      have hc := pow2Z_mul_le Rat.natCast_nonneg hnn hpLe4096 hb (c := 175) (by omega)
      exact Rat.le_trans hc (pow2Z_le_of_le (by omega))
    have ha := pow2Z_sum_le hMdf851 hDfErr852 (k := 852) (c := 853) (by omega) (by omega) (by omega)
    have hb := pow2Z_sum_le hMl0s212 hl0E212 (k := 212) (c := 213) (by omega) (by omega) (by omega)
    exact Rat.le_trans (by dsimp only [M_base]; grind)
      (pow2Z_sum_le ha hb (k := 853) (c := 854) (by omega) (by omega) (by omega))
  have ⟨hbF, hbU, hbL⟩ := ivNextDn_fadd_tight hdfF hflF hBase
    (Rat.le_trans hBaseAbs (Rat.le_trans hMbase854 (pow2Z_le_of_le (by omega))))
  have h4uBase := Rat.mul_le_mul_of_nonneg_left hBaseAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hMbaseNN : 0 ≤ M_base := by dsimp only [M_base]; grind
  have hBaseValAbs : (f64ValRat (ivNextDn rBase)).abs ≤ M_base + baseErr := by
    have h4uNN := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 4 * u64) hMbaseNN
    have := eta64_pos
    rw [rat_abs_le_iff] at hBaseAbs ⊢
    dsimp only [baseErr]; constructor <;> grind
  have hConjExactLe : finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) ≤
      (P.p : Rat) * M_cj1 := by
    have h1 : finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) ≤
        finSum (fun _ : Fin P.p => M_cj1) := by
      refine finSum_le fun q => ?_
      split
      · have hq := bwen_conjCoord_le_mcj1 hL0 hReg hθ q; grind
      · exact hMcjNN
    rw [finSum_const] at h1; exact h1
  have hSubAbs : (f64ValRat (ivNextDn rBase) - f64ValRat cjHi).abs ≤ M_D := by
    have hcjAbs : (f64ValRat cjHi).abs ≤ (P.p : Rat) * M_cj1 + conjErr := by
      rw [rat_abs_eq, ite_eq_left hcjHi.1]; grind
    have h1 := rat_abs_add_le (f64ValRat (ivNextDn rBase)) (-f64ValRat cjHi)
    have heq : f64ValRat (ivNextDn rBase) + -f64ValRat cjHi =
        f64ValRat (ivNextDn rBase) - f64ValRat cjHi := by grind
    rw [heq, rat_abs_neg] at h1
    dsimp only [M_D]; grind
  have hMD1017 : M_D ≤ pow2Z 1017 := by
    have hBaseErr855 : baseErr ≤ pow2Z 855 := by
      have h4uH : 4 * u64 ≤ 1 / 2 := by
        rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
      have hm := Rat.mul_le_mul_of_nonneg_right h4uH hMbaseNN
      have he : 4 * eta64 ≤ pow2Z 853 := by rw [four_eta64_eq]; exact pow2Z_le_of_le (by omega)
      have h1 : dualFitErr + lam0Err ≤ pow2Z 854 := by dsimp only [M_base] at hMbase854; grind
      have h2 : 4 * u64 * M_base + 4 * eta64 ≤ pow2Z 854 := by
        have h854 : pow2Z 854 = 2 * pow2Z 853 := by rw [← pow2Z_add_one]; rfl
        have := pow2Z_pos 853; rw [h854] at hMbase854 ⊢; grind
      have h855 : pow2Z 855 = 2 * pow2Z 854 := by rw [← pow2Z_add_one]; rfl
      dsimp only [baseErr]; rw [h855]; grind
    have hBaseTot856 := pow2Z_sum_le hMbase854 hBaseErr855 (k := 855) (c := 856)
      (by omega) (by omega) (by omega)
    have hpMcj1015 : (P.p : Rat) * M_cj1 ≤ pow2Z 1015 :=
      pow2Z_mul_le Rat.natCast_nonneg hMcjNN hpLe4096 hMcj1003 (c := 1015) (by omega)
    have hConjErr990 : conjErr ≤ pow2Z 990 := by
      have h8u : 8 * u64 ≤ pow2Z (-50) := by
        have := four_u64_eq; have : pow2Z (-50) = 2 * pow2Z (-51) := by rw [← pow2Z_add_one]; rfl
        grind
      have h8e : 8 * eta64 ≤ pow2Z (-1072) := by
        have := four_eta64_eq
        have : pow2Z (-1072) = 2 * pow2Z (-1073) := by rw [← pow2Z_add_one]; rfl
        grind
      have ha := pow2Z_mul_le (by have := u64_pos; grind : 0 ≤ 8 * u64)
        (Rat.mul_nonneg Rat.natCast_nonneg hMcjNN) h8u hpMcj1015 (c := 965) (by omega)
      have hb := pow2Z_sum_le ha h8e (k := 965) (c := 966) (by omega) (by omega) (by omega)
      have hc := pow2Z_sum_le hhc962 hb (k := 966) (c := 967) (by omega) (by omega) (by omega)
      have hnn : 0 ≤ l0LeafHalfConjErr R + 8 * u64 * ((P.p : Rat) * M_cj1) + 8 * eta64 := by
        have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64)
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := P.p)) hMcjNN)
        have := eta64_pos; grind
      have hd := pow2Z_mul_le Rat.natCast_nonneg hnn hpLe4096 (by grind : _ ≤ pow2Z 967)
        (c := 979) (by omega)
      exact Rat.le_trans hd (pow2Z_le_of_le (by omega))
    have hcTot1016 := pow2Z_sum_le hpMcj1015 hConjErr990 (k := 1015) (c := 1016)
      (by omega) (by omega) (by omega)
    exact Rat.le_trans (by dsimp only [M_D]; grind)
      (pow2Z_sum_le hBaseTot856 hcTot1016 (k := 1016) (c := 1017) (by omega) (by omega) (by omega))
  have ⟨hdF, hdU, hdL⟩ := ivNextDn_fsub_tight hbF hcjF hD
    (Rat.le_trans hSubAbs (Rat.le_trans hMD1017 (pow2Z_le_of_le (by omega))))
  have h4uMD := Rat.mul_le_mul_of_nonneg_left hSubAbs (by have := u64_pos; grind : 0 ≤ 4 * u64)
  have hDAbs1018 : (f64ValRat (ivNextDn rD)).abs ≤ pow2Z 1018 := by
    have h4u : 4 * u64 ≤ 1 / 2 := by
      rw [four_u64_eq, ← pow2Z_neg_one]; exact pow2Z_le_of_le (by omega)
    have h4e : 4 * eta64 ≤ (1 / 2) * pow2Z 1017 := by
      rw [four_eta64_eq]
      have ha := pow2Z_le_of_le (show (-1073 : Int) ≤ 1016 by omega)
      have hb : pow2Z 1017 = 2 * pow2Z 1016 := by rw [← pow2Z_add_one]; rfl
      rw [hb]; grind
    have hMDNN : 0 ≤ M_D := Rat.le_trans (rat_abs_nonneg _) hSubAbs
    have hm := Rat.mul_le_mul_of_nonneg_right h4u hMDNN
    have h1018 : pow2Z 1018 = 2 * pow2Z 1017 := by rw [← pow2Z_add_one]; rfl
    have := pow2Z_pos 1017
    rw [rat_abs_le_iff] at hSubAbs ⊢
    constructor <;> grind
  have hNodeEq : Pl0.nodeDualObj a θ =
      dot P.y θ - (1 / 2) * normSq θ +
      finSum (fun j => if a j = .fixed1 then lam0 j else 0) -
      finSum (fun j => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) := by
    unfold L0BwenProb.nodeDualObj
    have hc : finSum (fun j : Fin P.p => Pl0.nodeConjCoord j (a j) (Pl0.xtVec θ j)) =
        finSum (fun j : Fin P.p => if a j = .fixed1 then B.conjCoord j (P.xtVec θ j) else 0) -
        finSum (fun j : Fin P.p => if a j = .fixed1 then lam0 j else 0) := by
      rw [← finSum_sub]
      refine finSum_congr fun j => ?_
      unfold L0BwenProb.nodeConjCoord
      cases ha : a j with
      | fixed0 => simp; grind
      | fixed1 => rfl
      | undec => exact absurd ha (hleaf j)
    change dot P.y θ - (1 / 2) * normSq θ - _ = _
    rw [hc]; grind
  refine ⟨hbF, hdF, hDAbs1018, ?_⟩
  rw [hNodeEq]; unfold l0LeafDualFpErr
  dsimp only [M_rh, M_yt, ytErr, M_tt, ttErr, halfTtErr, M_df, dualFitErr,
    M_l0s, lam0Err, M_v, M_cj1, conjErr, M_base, baseErr, M_D] at *
  grind

end

#assert_std3 l0HalfConjExact_max_eq_conjCoord
#assert_std3 l0HalfConjExact_mono_lip
#assert_std3 iv_signed_dn_step
#assert_std3 iv_signed_up_step
#assert_std3 leaf_dual_fit_final_step
#assert_std3 leaf_dual_barc_prep
#assert_std3 leaf_dual_conj_sum_step
#assert_std3 leaf_dual_final_step

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafDualMath
