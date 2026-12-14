/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafCcdMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafCcdCardMath`: Pure RN-Even Multi-Sweep Leaf CCD Math (`<= std3`)

Pure (`<= std3`, zero C0 stepping) math for multi-sweep unrefreshed CCD in
`bwen_l0_card_node_propose_comp_wp`:
1. Binary64 constant bounds (`4.0`, `2^-900`, `1e-13`, `1e-12`) & multi-sweep power-of-2 envelopes.
2. Multi-sweep coordinate `curv`/`g`/`prox`/`delta`/`ad` (`l0_card_coord_curv_g_prox`).
3. Multi-sweep residual add-update (`l0_card_res_add_step`) and geometric cycle contraction
   (`l0_card_cycle_contraction`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath

open LeanQbe.T LeanQbe.T.FC FC.Head Float.Model
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

public section

/-! ## 1. Concrete Binary64 Constants & Multi-Sweep Power-of-Two Envelopes -/

private theorem f64ValRat_pow2_exact {b : BitVec 64} {e : Nat}
    (hs : f64Sign b = false) (he : f64Exp b = e) (hne : e ≠ 0) (hm : f64Mant b = 0) :
    f64ValRat b = pow2Z ((e : Int) - 1023) := by
  unfold f64ValRat f64MagRat; rw [hs, he, hm]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, beq_eq_false_iff_ne.mpr hne]
  rw [← pow2Z_ofNat_eq 52, ← pow2Z_add]; congr 1; omega

private theorem ratSoftAsym_abs_le {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym; rw [rat_abs_eq x]
  by_cases h1 : lp < x
  · simp only [h1, ↓reduceIte, show (0 : Rat) ≤ x by grind]
    rw [rat_abs_eq (x - lp), ite_eq_left (by grind)]; grind
  · by_cases h2 : x < -ln
    · simp only [h1, h2, ↓reduceIte, show ¬((0 : Rat) ≤ x) by grind]
      rw [rat_abs_eq (x + ln), ite_eq_right (by grind : ¬(0 ≤ x + ln))]; grind
    · simp only [h1, h2, ↓reduceIte, show (0 : Rat).abs = 0 by decide]; split <;> grind

theorem f64IsFinite_four : f64IsFinite 0x4010000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x4010000000000000#64 = 1025 from rfl]; omega)

theorem f64ValRat_four : f64ValRat 0x4010000000000000#64 = 4 := by
  rw [f64ValRat_pow2_exact (e := 1025) rfl rfl (by omega) rfl]
  rw [show ((1025 : Nat) : Int) - 1023 = 2 by omega]; exact pow2Z_2_eq

theorem f64IsFinite_minNudge : f64IsFinite 0x07B0000000000000#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x07B0000000000000#64 = 123 from rfl]; omega)

theorem f64ValRat_minNudge : f64ValRat 0x07B0000000000000#64 = l0CardMinNudge := by
  rw [f64ValRat_pow2_exact (e := 123) rfl rfl (by omega) rfl]; rfl

theorem f64IsFinite_1e13 : f64IsFinite 0x3D3C25C268497682#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3D3C25C268497682#64 = 979 from rfl]; omega)

theorem f64ValRat_1e13_le :
    f64ValRat 0x3D3C25C268497682#64 ≤ (1 - u64) * l0CardStopDeltaEff := by
  have hv : f64ValRat 0x3D3C25C268497682#64 ≤ pow2Z (-43) := by
    unfold f64ValRat f64MagRat
    rw [show f64Sign 0x3D3C25C268497682#64 = false from rfl,
      show f64Exp 0x3D3C25C268497682#64 = 979 from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, show (979 : Nat) ≠ 0 by omega]
    have hm : 2 ^ 52 + f64Mant 0x3D3C25C268497682#64 ≤ 2 ^ 53 := by
      have h1 : f64Mant 0x3D3C25C268497682#64 ≤ (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
        unfold f64Mant; rw [BitVec.toNat_and]; exact Nat.and_le_right
      have h2 : (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := rfl
      omega
    have hcast : ((2 ^ 52 + f64Mant 0x3D3C25C268497682#64 : Nat) : Rat) ≤ pow2Z 53 := by
      change _ ≤ pow2Z ((53 : Nat) : Int); rw [pow2Z_ofNat_eq 53]
      exact Rat.natCast_le_natCast.mpr hm
    have hmul := Rat.mul_le_mul_of_nonneg_right hcast
      (Rat.le_of_lt (pow2Z_pos ((979 : Nat) - 1075)))
    rw [← pow2Z_add] at hmul; exact Rat.le_trans hmul (pow2Z_le_of_le (by omega))
  have h1u : (3 / 4 : Rat) ≤ 1 - u64 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
  have h43 : pow2Z (-43) ≤ (3 / 4) * l0CardStopDeltaEff := by
    unfold l0CardStopDeltaEff
    have hp : pow2Z (-43) = 1 / pow2Z 43 := by
      have := pow2Z_add 43 (-43); have hpos := pow2Z_pos 43
      rw [show (43 : Int) + -43 = 0 by omega, pow2Z_zero] at this; grind
    rw [hp]
    have h43v : pow2Z 43 = ((2 ^ 43 : Nat) : Rat) := by
      change pow2Z ((43 : Nat) : Int) = _; exact pow2Z_ofNat_eq 43
    rw [h43v]
    have hle : ((20000000000000 : Nat) : Rat) ≤ ((3 * 2 ^ 43 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by decide)
    rw [Rat.natCast_mul] at hle
    have hpos : (0 : Rat) < ((2 ^ 43 : Nat) : Rat) := Rat.natCast_pos.mpr (by decide)
    grind
  have hnn : (0 : Rat) ≤ l0CardStopDeltaEff :=
    rat_div_nonneg (by decide) (by decide)
  have hm := Rat.mul_le_mul_of_nonneg_right h1u hnn
  grind

theorem f64IsFinite_1e12 : f64IsFinite 0x3D719799812DEA11#64 = true :=
  (f64IsFinite_iff_exp_lt _).mpr (by rw [show f64Exp 0x3D719799812DEA11#64 = 983 from rfl]; omega)

theorem f64ValRat_1e12_bounds :
    l0CardMinNudge ≤ f64ValRat 0x3D719799812DEA11#64 ∧
    f64ValRat 0x3D719799812DEA11#64 ≤ pow2Z (-39) := by
  unfold f64ValRat f64MagRat
  rw [show f64Sign 0x3D719799812DEA11#64 = false from rfl,
    show f64Exp 0x3D719799812DEA11#64 = 983 from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, show (983 : Nat) ≠ 0 by omega]
  have hmLo : 2 ^ 52 ≤ 2 ^ 52 + f64Mant 0x3D719799812DEA11#64 := Nat.le_add_right _ _
  have hmHi : 2 ^ 52 + f64Mant 0x3D719799812DEA11#64 ≤ 2 ^ 53 := by
    have h1 : f64Mant 0x3D719799812DEA11#64 ≤ (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
      unfold f64Mant; rw [BitVec.toNat_and]; exact Nat.and_le_right
    have h2 : (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 := rfl
    omega
  have hcLo : pow2Z 52 ≤ ((2 ^ 52 + f64Mant 0x3D719799812DEA11#64 : Nat) : Rat) := by
    change pow2Z ((52 : Nat) : Int) ≤ _; rw [pow2Z_ofNat_eq 52]
    exact Rat.natCast_le_natCast.mpr hmLo
  have hcHi : ((2 ^ 52 + f64Mant 0x3D719799812DEA11#64 : Nat) : Rat) ≤ pow2Z 53 := by
    change _ ≤ pow2Z ((53 : Nat) : Int); rw [pow2Z_ofNat_eq 53]
    exact Rat.natCast_le_natCast.mpr hmHi
  have h1 := Rat.mul_le_mul_of_nonneg_right hcLo (Rat.le_of_lt (pow2Z_pos ((983 : Nat) - 1075)))
  have h2 := Rat.mul_le_mul_of_nonneg_right hcHi (Rat.le_of_lt (pow2Z_pos ((983 : Nat) - 1075)))
  rw [← pow2Z_add] at h1 h2
  refine ⟨Rat.le_trans ?_ h1, Rat.le_trans h2 (pow2Z_le_of_le (by omega))⟩
  unfold l0CardMinNudge; exact pow2Z_le_of_le (by omega)

theorem ratPow_one_add_u64_le_two_24 {k : Nat} (hk : k ≤ 2 ^ 24) :
    ratPow (1 + u64) k ≤ 2 := by
  have hk24 : (k : Rat) ≤ pow2Z 24 := by
    change _ ≤ pow2Z ((24 : Nat) : Int); rw [pow2Z_ofNat_eq 24]
    exact Rat.natCast_le_natCast.mpr hk
  have hkU : (k : Rat) * u64 ≤ 1 / 2 := by
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hk24 u64_le_pow2Z
      (c := -1) (by omega)
    rwa [pow2Z_neg_one] at h1
  have hgam := one_add_pow_sub_one_le_gamma (Rat.le_of_lt u64_pos) k (by grind)
  unfold highamGamma at hgam
  have hden : 0 < 1 - (k : Rat) * u64 := by grind
  have hdiv : ((k : Rat) * u64) / (1 - (k : Rat) * u64) ≤ 1 := by
    rw [rat_div_le_iff hden]; grind
  grind

theorem l0CardDriftBound_zero {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    l0CardDriftBound R 0 = 0 := by
  unfold l0CardDriftBound; rw [ratPow_zero]; grind

theorem l0CardDriftBound_mono {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) : l0CardDriftBound R t₁ ≤ l0CardDriftBound R t₂ := by
  unfold l0CardDriftBound
  have hp1 := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hle
  have hnn : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) R.M_r_nonneg
    have := eta64_pos; grind
  have ht := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle) hnn
  have hpowNN : 0 ≤ ratPow (1 + u64) t₁ := ratPow_nonneg (by have := u64_pos; grind) t₁
  exact rat_mul_le_mul hpowNN (Rat.mul_nonneg Rat.natCast_nonneg hnn) hp1 ht

theorem cardMaxP_le_pow2Z14 {p : Nat} (hp : p ≤ l0CardMaxP) : (p : Rat) ≤ pow2Z 14 := by
  unfold l0CardMaxP at hp
  change _ ≤ pow2Z ((14 : Nat) : Int); rw [pow2Z_ofNat_eq 14]
  exact Rat.natCast_le_natCast.mpr (by omega)

theorem l0CardDriftBound_le_max {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {t : Nat} (ht : t ≤ 3 * p) :
    l0CardDriftBound R t ≤ l0CardDeltaRMax R := by
  have ht24 : t ≤ 2 ^ 24 := by
    unfold l0CardMaxP at hpM; omega
  have hpow := ratPow_one_add_u64_le_two_24 ht24
  have hnn : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) R.M_r_nonneg
    have := eta64_pos; grind
  have htR : (t : Rat) ≤ 4096 * (p : Rat) := by
    have h1 : (t : Rat) ≤ ((4096 * p : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    rw [Rat.natCast_mul] at h1; exact h1
  have hterm := Rat.mul_le_mul_of_nonneg_right htR hnn
  have hpowNN : 0 ≤ ratPow (1 + u64) t := ratPow_nonneg (by have := u64_pos; grind) t
  have hm := rat_mul_le_mul hpowNN (Rat.mul_nonneg Rat.natCast_nonneg hnn) hpow hterm
  unfold l0CardDriftBound l0CardDeltaRMax; grind

theorem l0LeafDeltaR0_le_driftBound {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    l0LeafDeltaR0 R ≤ l0CardDriftBound R (2 * p) := by
  have hpowGe1 : 1 ≤ ratPow (1 + u64) (2 * p) := by
    have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le (2 * p))
    rwa [ratPow_zero] at h
  have hnn : 0 ≤ ((2 * p : Nat) : Rat) * (8 * u64 * R.M_r + 2 * eta64) := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) R.M_r_nonneg
    have := eta64_pos
    exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  have hm := Rat.mul_le_mul_of_nonneg_right hpowGe1 hnn
  have hcast : ((2 * p : Nat) : Rat) = 2 * (p : Rat) := by simp [Rat.natCast_mul]
  have hpmr : 0 ≤ (p : Rat) * u64 * R.M_r :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg
  unfold l0LeafDeltaR0 l0CardDriftBound; rw [hcast] at hm; grind

/-- Self-contained `p ≤ 16384` (`2^14`) power-of-two regime envelope (replaces
`l0_regime_pow2_bounds`
which capped `p ≤ 4096`). -/
theorem l0_card_base_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) :
    R.M_r ≤ pow2Z 415 ∧
    l0LeafDeltaR0 R ≤ pow2Z 379 ∧
    l0LeafDeltaRMax R ≤ pow2Z 382 ∧
    l0LeafMrHat R ≤ pow2Z 416 ∧
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 636 ∧
    R.δ_diag ≤ pow2Z 607 := by
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp14 : (p : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 hpM
  have hMx2 : ratSq R.M_X ≤ pow2Z 400 :=
    pow2Z_mul_le R.hMX R.hMX R.hNoOverflow.1 R.hNoOverflow.1 (c := 400) (by omega)
  have hnMx2 : (n : Rat) * ratSq R.M_X ≤ pow2Z 420 :=
    pow2Z_mul_le Rat.natCast_nonneg (ratSq_nonneg _) hn20 hMx2 (c := 420) (by omega)
  have hcmax421 : R.c_max ≤ pow2Z 421 := by
    unfold BwenBoxRegime.c_max
    exact pow2Z_sum_le hnMx2 R.hNoOverflow.2.2.2.2.1 (k := 420) (c := 421)
      (by omega) (by omega) (by omega)
  have hMxMb : R.M_X * R.M_β ≤ pow2Z 400 :=
    pow2Z_mul_le R.hMX R.hMβ R.hNoOverflow.1 R.hNoOverflow.2.2.1 (c := 400) (by omega)
  have hpMxMb : (p : Rat) * R.M_X * R.M_β ≤ pow2Z 414 := by
    have h := pow2Z_mul_le Rat.natCast_nonneg (Rat.mul_nonneg R.hMX R.hMβ) hp14 hMxMb
      (c := 414) (by omega)
    grind
  have hMr415 : R.M_r ≤ pow2Z 415 := by
    unfold BwenBoxRegime.M_r
    exact pow2Z_sum_le R.hNoOverflow.2.1 hpMxMb (k := 414) (c := 415) (by omega) (by omega)
      (by omega)
  have hpu : (p : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hp14 u64_le_pow2Z (c := -39) (by omega)
  have hpuMr : (p : Rat) * u64 * R.M_r ≤ pow2Z 376 :=
    pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg hpu hMr415
      (c := 376) (by omega)
  have hpeta : (p : Rat) * eta64 ≤ pow2Z (-1061) :=
    pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hp14 eta64_le_pow2Z
      (c := -1061) (by omega)
  have hδr0 : l0LeafDeltaR0 R ≤ pow2Z 379 := by
    unfold l0LeafDeltaR0
    have h1 : 4 * (p : Rat) * u64 * R.M_r ≤ pow2Z 378 := by
      have hm := pow2Z_mul_le (by decide : (0 : Rat) ≤ 4)
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
        (by rw [← pow2Z_2_eq]; exact Rat.le_refl) hpuMr (c := 378) (by omega)
      grind
    have h2 : 4 * (p : Rat) * eta64 ≤ pow2Z (-1059) := by
      have hm := pow2Z_mul_le (by decide : (0 : Rat) ≤ 4)
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos))
        (by rw [← pow2Z_2_eq]; exact Rat.le_refl) hpeta (c := -1059) (by omega)
      grind
    exact pow2Z_sum_le h1 h2 (k := 378) (c := 379) (by omega) (by omega) (by omega)
  have hδrMax : l0LeafDeltaRMax R ≤ pow2Z 382 := by
    unfold l0LeafDeltaRMax
    have h24 : (24 : Rat) ≤ pow2Z 5 := by rw [pow2Z_5_eq]; grind
    have h12 : (12 : Rat) ≤ pow2Z 4 := by rw [pow2Z_4_eq]; grind
    have h1 : 24 * (p : Rat) * u64 * R.M_r ≤ pow2Z 381 := by
      have hm := pow2Z_mul_le (by decide : (0 : Rat) ≤ 24)
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
        h24 hpuMr (c := 381) (by omega)
      grind
    have h2 : 12 * (p : Rat) * eta64 ≤ pow2Z (-1057) := by
      have hm := pow2Z_mul_le (by decide : (0 : Rat) ≤ 12)
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos))
        h12 hpeta (c := -1057) (by omega)
      grind
    exact pow2Z_sum_le h1 h2 (k := 381) (c := 382) (by omega) (by omega) (by omega)
  have hMrHat416 : l0LeafMrHat R ≤ pow2Z 416 := by
    unfold l0LeafMrHat
    exact pow2Z_sum_le hMr415 hδrMax (k := 415) (c := 416) (by omega) (by omega) (by omega)
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (c := 40) (by omega)
  have hδcol389 : R.δ_col ≤ pow2Z 389 := by
    unfold BwenBoxRegime.δ_col
    have h1 := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hn20 u64_le_pow2Z
      (c := -33) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos))
      (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)) h1 hnMx2 (c := 387) (by omega)
    have h3 := pow2Z_two_mul_le h2 (c := 388) (by omega)
    have h3' : 2 * (n : Rat) * (n : Rat) * u64 * ratSq R.M_X ≤ pow2Z 388 := by grind
    have h4 : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
      have ha := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z
        (c := -1055) (by omega)
      have hb := pow2Z_two_mul_le ha (c := -1054) (by omega); grind
    exact pow2Z_sum_le h3' h4 (k := 388) (c := 389) (by omega) (by omega) (by omega)
  have hMg636 : R.M_g ≤ pow2Z 636 := by
    unfold BwenBoxRegime.M_g
    have h1 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)) R.hMβ
      hnMx2 R.hNoOverflow.2.2.1 (c := 620) (by omega)
    have h2a := pow2Z_mul_le Rat.natCast_nonneg R.hMX hn20 R.hNoOverflow.1 (c := 220) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) R.M_r_nonneg
      h2a hMr415 (c := 635) (by omega)
    exact pow2Z_sum_le h1 h2 (k := 635) (c := 636) (by omega) (by omega) (by omega)
  have hδdiag607 : R.δ_diag ≤ pow2Z 607 := by
    unfold BwenBoxRegime.δ_diag
    have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
    have h1 := Rat.mul_le_mul_of_nonneg_right h1u R.δ_col_nonneg
    have h1' := Rat.le_trans h1 (pow2Z_two_mul_le hδcol389 (c := 390) (by omega))
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
      R.δ_col_nonneg) R.hMβ h1' R.hNoOverflow.2.2.1 (c := 590) (by omega)
    have h3a := pow2Z_mul_le (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _)) u64_le_pow2Z hnMx2 (c := 367) (by omega)
    have h3 := pow2Z_mul_le (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
      (Rat.mul_nonneg Rat.natCast_nonneg (ratSq_nonneg _))) R.hMβ h3a R.hNoOverflow.2.2.1
      (c := 567) (by omega)
    have h3' : u64 * (n : Rat) * ratSq R.M_X * R.M_β ≤ pow2Z 567 := by grind
    have h4 := pow2Z_sum_le h2 h3' (k := 590) (c := 591) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h4 eta64_le_pow2Z (k := 591) (c := 607) (by omega) (by omega) (by omega)
  exact ⟨hMr415, hδr0, hδrMax, hMrHat416, hnMx2, hcmax421, hδcol389, hMg636, hδdiag607⟩

theorem l0_card_regime_pow2_bounds {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) :
    R.M_r ≤ pow2Z 415 ∧
    l0CardDeltaRMax R ≤ pow2Z 393 ∧
    l0CardMrHat R ≤ pow2Z 416 ∧
    (n : Rat) * ratSq R.M_X ≤ pow2Z 420 ∧
    R.c_max ≤ pow2Z 421 ∧
    R.δ_col ≤ pow2Z 389 ∧
    R.M_g ≤ pow2Z 636 ∧
    l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag ≤ pow2Z 623 ∧
    l0CardDeltaC R ≤ pow2Z 625 ∧
    R.M_g + l0CardDeltaC R ≤ pow2Z 637 := by
  have ⟨hMr415, _, _, _, hnMX2_420, hcmax421, hδcol389, hMg636, hδdiag⟩ :=
    l0_card_base_pow2_bounds R hpM
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hp14 : (p : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 hpM
  have hn2 : (n : Rat) * (n : Rat) ≤ pow2Z 40 :=
    pow2Z_mul_le Rat.natCast_nonneg Rat.natCast_nonneg hn20 hn20 (c := 40) (by omega)
  have hpu : (p : Rat) * u64 ≤ pow2Z (-39) :=
    pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt u64_pos) hp14 u64_le_pow2Z (c := -39) (by omega)
  have hpuMr : (p : Rat) * u64 * R.M_r ≤ pow2Z 376 :=
    pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg hpu hMr415
      (c := 376) (by omega)
  have h65536 : (65536 : Rat) = pow2Z 16 := by
    change _ = pow2Z ((16 : Nat) : Int); rw [pow2Z_ofNat_eq 16]; decide
  have h16384 : (16384 : Rat) = pow2Z 14 := by
    change _ = pow2Z ((14 : Nat) : Int); rw [pow2Z_ofNat_eq 14]; decide
  have hδrm393 : l0CardDeltaRMax R ≤ pow2Z 393 := by
    unfold l0CardDeltaRMax
    have h1 : 65536 * (p : Rat) * u64 * R.M_r ≤ pow2Z 392 := by
      have hm := pow2Z_mul_le (by decide : (0 : Rat) ≤ 65536)
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt u64_pos)) R.M_r_nonneg)
        (by rw [h65536]; exact Rat.le_refl) hpuMr (c := 392) (by omega)
      grind
    have h2 : 16384 * (p : Rat) * eta64 ≤ pow2Z (-1047) := by
      have hpeta := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hp14 eta64_le_pow2Z
        (c := -1061) (by omega)
      have hm := pow2Z_mul_le (by decide : (0 : Rat) ≤ 16384)
        (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos))
        (by rw [h16384]; exact Rat.le_refl) hpeta (c := -1047) (by omega)
      grind
    exact pow2Z_sum_le h1 h2 (k := 392) (c := 393) (by omega) (by omega) (by omega)
  have hMrHat416 : l0CardMrHat R ≤ pow2Z 416 := by
    unfold l0CardMrHat
    exact pow2Z_sum_le hMr415 hδrm393 (k := 415) (c := 416) (by omega) (by omega) (by omega)
  have hmrhNN : 0 ≤ l0CardMrHat R := by
    unfold l0CardMrHat l0CardDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
      0 ≤ 65536 * (p : Rat)) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
      0 ≤ 16384 * (p : Rat)) (Rat.le_of_lt eta64_pos)
    have := R.M_r_nonneg; grind
  have hδdot : l0CardDeltaDot R ≤ pow2Z 605 := by
    unfold l0CardDeltaDot
    have h1 := pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos) hn2 u64_le_pow2Z (c := -13) (by omega)
    have h2 := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt u64_pos)) R.hMX h1 R.hNoOverflow.1 (c := 187) (by omega)
    have h3 := pow2Z_mul_le (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
      Rat.natCast_nonneg) (Rat.le_of_lt u64_pos)) R.hMX) hmrhNN h2 hMrHat416 (c := 603) (by omega)
    have h4 := pow2Z_two_mul_le h3 (c := 604) (by omega)
    have h5 : 2 * (n : Rat) * eta64 ≤ pow2Z (-1054) := by
      have ha := pow2Z_mul_le Rat.natCast_nonneg (Rat.le_of_lt eta64_pos) hn20 eta64_le_pow2Z
        (c := -1055) (by omega)
      have hb := pow2Z_two_mul_le ha (c := -1054) (by omega); grind
    have h4' : 2 * (n : Rat) * (n : Rat) * u64 * R.M_X * l0CardMrHat R ≤ pow2Z 604 := by grind
    exact pow2Z_sum_le h4' h5 (k := 604) (c := 605) (by omega) (by omega) (by omega)
  have hδdrift : l0CardDeltaDrift R ≤ pow2Z 613 := by
    unfold l0CardDeltaDrift
    have h1 := pow2Z_mul_le Rat.natCast_nonneg R.hMX hn20 R.hNoOverflow.1 (c := 220) (by omega)
    have hδnn : 0 ≤ l0CardDeltaRMax R := by
      unfold l0CardDeltaRMax
      have ha := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
        0 ≤ 65536 * (p : Rat)) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
      have hb := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
        0 ≤ 16384 * (p : Rat)) (Rat.le_of_lt eta64_pos); grind
    exact pow2Z_mul_le (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) hδnn h1 hδrm393
      (c := 613) (by omega)
  have hsum623 : l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag ≤ pow2Z 623 := by
    have h1 := pow2Z_sum_le hδdot hδdrift (k := 613) (c := 614) (by omega) (by omega) (by omega)
    exact pow2Z_sum_le h1 hδdiag (k := 614) (c := 623) (by omega) (by omega) (by omega)
  have hδc625 : l0CardDeltaC R ≤ pow2Z 625 := by
    unfold l0CardDeltaC
    have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
    have hsumNN : 0 ≤ l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag := by
      have ha : 0 ≤ l0CardDeltaDot R := by
        unfold l0CardDeltaDot
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
          (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
          (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt u64_pos)) R.hMX) hmrhNN
        have := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := n); grind : 0 ≤ 2 * (n : Rat))
          (Rat.le_of_lt eta64_pos); grind
      have hb : 0 ≤ l0CardDeltaDrift R := by
        unfold l0CardDeltaDrift l0CardDeltaRMax
        have := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
          0 ≤ 65536 * (p : Rat)) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
        have := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
          0 ≤ 16384 * (p : Rat)) (Rat.le_of_lt eta64_pos)
        exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg R.hMX) (by grind)
      have hc : 0 ≤ R.δ_diag := by
        unfold BwenBoxRegime.δ_diag
        have := Rat.mul_nonneg (Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64)
          R.δ_col_nonneg) R.hMβ
        have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt u64_pos)
          (Rat.natCast_nonneg (a := n))) (ratSq_nonneg R.M_X)) R.hMβ
        have := eta64_pos; grind
      grind
    have h1 := Rat.mul_le_mul_of_nonneg_right h1u hsumNN
    have h1' := Rat.le_trans h1 (pow2Z_two_mul_le hsum623 (c := 624) (by omega))
    have h2 := pow2Z_mul_le (Rat.le_of_lt u64_pos) R.M_g_nonneg u64_le_pow2Z hMg636
      (c := 583) (by omega)
    exact pow2Z_sum_le h1' h2 (k := 624) (c := 625) (by omega) (by omega) (by omega)
  have hMgdc637 : R.M_g + l0CardDeltaC R ≤ pow2Z 637 :=
    pow2Z_sum_le hMg636 hδc625 (k := 636) (c := 637) (by omega) (by omega) (by omega)
  exact ⟨hMr415, hδrm393, hMrHat416, hnMX2_420, hcmax421, hδcol389, hMg636,
    hsum623, hδc625, hMgdc637⟩

/-! ## 2. Multi-Sweep Coordinate Step (`curv`, `g`, `prox`, `delta`, `ad`) & Residual Update -/

theorem l0_card_coord_curv_g_prox {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hρPos : 0 < R.ρMin) (hcMinEq : R.cMin = R.ρMin)
    {t : Nat} (ht : t ≤ 3 * p)
    {β : RVec p} {rVec : RVec n} (j : Fin p)
    (hβBox : B.BoxFeas β)
    (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ l0CardDriftBound R t)
    {x2W xrW rhoW boldW lpW lnW loW hiW curvW x2bW gW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * B.X i j).abs) + 2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2W) (unpackFloat .d rhoW)) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2W) (unpackFloat .d boldW)) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2bW) (unpackFloat .d xrW)) gW) :
    (f64IsFinite curvW = true ∧ R.ρMin / 2 ≤ f64ValRat curvW ∧ 0 < f64ValRat curvW ∧
      (f64ValRat curvW - B.curv j).abs ≤ R.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true ∧
      (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0CardDeltaC R) ∧
    (∀ (xuncW bnewW : BitVec 64),
      (f64ValRat lpW < f64ValRat gW →
        ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
            (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        xuncW = 0#64) →
      (let b1 := if fcmpLeaf .lt .d xuncW loW then loW else xuncW
       bnewW = if fcmpLeaf .gt .d b1 hiW then hiW else b1) →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j ∧
      (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0CardEpsCoord R ∧
      ∀ (deltaW : BitVec 64),
        floatResultRel .d (UnpackedFloat.sub .binary64
          (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW →
        let adW := deltaW &&& 0x7FFFFFFFFFFFFFFF#64
        f64IsFinite deltaW = true ∧ f64IsFinite adW = true ∧
        (1 - u64) * (f64ValRat bnewW - β j).abs ≤ f64ValRat adW) := by
  have hBds := l0_card_regime_pow2_bounds R hpM
  have ⟨_, _, _, hnMX2_420, hcmax421, hδcol389, hMg634, hsum619, _, hMgdc635⟩ := hBds
  have hρ200 : pow2Z (-200) ≤ R.ρMin := hcMinEq ▸ R.hNoOverflow.2.2.2.2.2.1
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.M_X]; simp [R.hMX, R.hX i j]
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    have hnn : 0 ≤ B.X i j * B.X i j := ratSq_nonneg (B.X i j)
    rw [rat_abs_eq, ite_eq_left hnn]; rfl
  have hx2δcol : (f64ValRat x2W - B.colSq j).abs ≤ R.δ_col := by
    rw [hcolAbsEq] at hx2Err; unfold BwenBoxRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hcurvLe : B.curv j ≤ R.c_max := by
    unfold BwenProblem.curv BwenBoxRegime.c_max; have := R.hrhoHi j; grind
  have hcurvSumNN : 0 ≤ f64ValRat x2W + f64ValRat rhoW := by rw [hrhoV]; have := B.hrho j; grind
  have hcurvSumLe : f64ValRat x2W + f64ValRat rhoW ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; unfold BwenProblem.curv at hcurvLe; rw [rat_abs_le_iff] at hx2δcol; grind
  have ⟨hcurvNN, hcurvNO⟩ := fadd_nearestOrOverflow hx2F hrhoF
  have hcurvEq : curvW = f64Add x2W rhoW := floatResultRel_eq_pack_of_res_not_nan hcurvRel hcurvNN
  have hcurvF : f64IsFinite curvW = true := by
    rw [hcurvEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hcurvNO ?_
    rw [rat_abs_eq, ite_eq_left hcurvSumNN]
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hcurvSumLe (pow2Z_sum_le hcmax421 hδcol389 (k := 421) (c := 422)
        (by omega) (by omega) (by omega))) (by omega)
  have hcurvRelErr := fadd_exact_subnormal_relErr hx2F hrhoF (hcurvEq ▸ hcurvF)
  rw [← hcurvEq, rat_abs_eq (f64ValRat x2W + f64ValRat rhoW), ite_eq_left hcurvSumNN] at hcurvRelErr
  have hcurvLo : R.ρMin / 2 ≤ f64ValRat curvW := by
    have hsumGe : R.ρMin ≤ f64ValRat x2W + f64ValRat rhoW := by
      rw [hrhoV]; have := R.hrhoLo j; grind
    have h1u : (1 / 2 : Rat) ≤ 1 - u64 := by have := u64_le_half; grind
    have hm := rat_mul_le_mul (by grind : (0 : Rat) ≤ 1 / 2) (Rat.le_of_lt hρPos) h1u hsumGe
    rw [rat_abs_le_iff] at hcurvRelErr; grind
  have hcurvPos : 0 < f64ValRat curvW := by grind
  have hcurvErr : (f64ValRat curvW - B.curv j).abs ≤ R.δ_a := by
    have htri := rat_abs_add_le (f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW))
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j)
    rw [show f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW) +
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j) = f64ValRat curvW - B.curv j by grind,
      show (f64ValRat x2W + f64ValRat rhoW) - B.curv j = f64ValRat x2W - B.colSq j by
        rw [hrhoV]; unfold BwenProblem.curv; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hcurvSumLe (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_a; grind
  have hδtLe : l0CardDriftBound R t ≤ l0CardDeltaRMax R := l0CardDriftBound_le_max R hpM ht
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ l0CardMrHat R := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [show rVec i - B.res β i + B.res β i = rVec i by grind] at htri
    have hres := (regime_res_abs_le_Mr R hβBox i).2
    have hd := hrDrift i; unfold l0CardMrHat; grind
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * l0CardMrHat R := by
    have hc : (n : Rat) * R.M_X * l0CardMrHat R = (n : Rat) * (R.M_X * l0CardMrHat R) := by grind
    rw [hc, ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (hrHat i)
  have hxrDotErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤ l0CardDeltaDot R := by
    unfold l0CardDeltaDot
    have hm := Rat.mul_le_mul_of_nonneg_left hxrAbsSum
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hxrDriftErr : (dot (B.col j) rVec - B.corr β j).abs ≤ l0CardDeltaDrift R := by
    unfold BwenProblem.corr dot BwenProblem.col l0CardDeltaDrift
    have heq : finSum (fun i => B.X i j * rVec i) - finSum (fun i => B.X i j * B.res β i) =
        finSum (fun i => B.X i j * (rVec i - B.res β i)) := by
      have h1 := finSum_sub (fun i => B.X i j * rVec i) (fun i => B.X i j * B.res β i)
      rw [← h1]; exact finSum_congr fun i => by grind
    rw [heq]; refine Rat.le_trans (finSum_abs_le _) ?_
    have hc : (n : Rat) * R.M_X * l0CardDeltaRMax R = (n : Rat) * (R.M_X * l0CardDeltaRMax R) := by
      grind
    rw [hc, ← finSum_const (n := n)]
    refine finSum_le fun i => by
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (Rat.le_trans (hrDrift i) hδtLe)
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hx2Le : f64ValRat x2W ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [rat_abs_le_iff] at hx2δcol; grind
  have hx2bProdAbs : (f64ValRat x2W * f64ValRat boldW).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul, hboldV, rat_abs_eq (f64ValRat x2W), ite_eq_left hx2NN]
    exact rat_mul_le_mul hx2NN (rat_abs_nonneg _) hx2Le hβjAbs
  have ⟨hx2bNN, hx2bNO⟩ := fmul_nearestOrOverflow hx2F hboldF
  have hx2bEq : x2bW = f64Mul x2W boldW := floatResultRel_eq_pack_of_res_not_nan hx2bRel hx2bNN
  have hx2bF : f64IsFinite x2bW = true := by
    rw [hx2bEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hx2bNO ?_
    have h1 := pow2Z_sum_le hnMX2_420 hδcol389 (k := 420) (c := 421)
      (by omega) (by omega) (by omega)
    have hnn : 0 ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
      have := R.δ_col_nonneg; grind
    have h2 := pow2Z_mul_le hnn R.hMβ h1 R.hNoOverflow.2.2.1 (c := 621) (by omega)
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hx2bProdAbs h2) (by omega)
  have hx2bMix := fmul_mixedRnErr hx2F hboldF (hx2bEq ▸ hx2bF)
  unfold MixedRnErr at hx2bMix; rw [← hx2bEq] at hx2bMix
  have hx2bDiagErr : (f64ValRat x2bW - B.colSq j * β j).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW)
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j)
    rw [show f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW +
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j) =
      f64ValRat x2bW - B.colSq j * β j by grind] at htri
    have hdiff : (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      rw [hboldV, show f64ValRat x2W * β j - B.colSq j * β j =
        (f64ValRat x2W - B.colSq j) * β j by grind, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hx2δcol hβjAbs
    have hm := Rat.mul_le_mul_of_nonneg_left hx2bProdAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_diag; grind
  have hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g := by
    have htri := rat_abs_add_le (B.colSq j * β j) (B.corr β j)
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      have hcsNN : 0 ≤ B.colSq j := normSq_nonneg _
      rw [rat_abs_mul, rat_abs_eq (B.colSq j), ite_eq_left hcsNN]
      exact rat_mul_le_mul hcsNN (rat_abs_nonneg _) hcolLe hβjAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col; refine Rat.le_trans (finSum_abs_le _) ?_
      have hc : (n : Rat) * R.M_X * R.M_r = (n : Rat) * (R.M_X * R.M_r) := by grind
      rw [hc, ← finSum_const (n := n)]
      refine finSum_le fun i => by
        rw [rat_abs_mul]; exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
          (regime_res_abs_le_Mr R hβBox i).2
    unfold BwenBoxRegime.M_g; grind
  have hgSumErr : (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j)).abs ≤
      l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag := by
    have h1 := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    have h2 := rat_abs_add_le (f64ValRat xrW - B.corr β j) (f64ValRat x2bW - B.colSq j * β j)
    rw [show f64ValRat xrW - dot (B.col j) rVec + (dot (B.col j) rVec - B.corr β j) =
      f64ValRat xrW - B.corr β j by grind] at h1
    rw [show f64ValRat xrW - B.corr β j + (f64ValRat x2bW - B.colSq j * β j) =
      f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j) by grind] at h2
    grind
  have hgSumAbs : (f64ValRat x2bW + f64ValRat xrW).abs ≤
      R.M_g + (l0CardDeltaDot R + l0CardDeltaDrift R + R.δ_diag) := by
    have ht := rat_abs_add_le (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [show f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j) +
      (B.colSq j * β j + B.corr β j) = f64ValRat x2bW + f64ValRat xrW by grind] at ht
    grind
  have ⟨hgNN, hgNO⟩ := fadd_nearestOrOverflow hx2bF hxrF
  have hgEq : gW = f64Add x2bW xrW := floatResultRel_eq_pack_of_res_not_nan hgRel hgNN
  have hgF : f64IsFinite gW = true := by
    rw [hgEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hgNO ?_
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hgSumAbs (pow2Z_sum_le hMg634 hsum619 (k := 636) (c := 637)
        (by omega) (by omega) (by omega))) (by omega)
  have hgRelErr := fadd_exact_subnormal_relErr hx2bF hxrF (hgEq ▸ hgF)
  rw [← hgEq] at hgRelErr
  have hgErr : (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0CardDeltaC R := by
    have ht := rat_abs_add_le (f64ValRat gW - (f64ValRat x2bW + f64ValRat xrW))
      (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j))
    rw [show f64ValRat gW - (f64ValRat x2bW + f64ValRat xrW) +
      (f64ValRat x2bW + f64ValRat xrW - (B.colSq j * β j + B.corr β j)) =
      f64ValRat gW - (B.colSq j * β j + B.corr β j) by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_left hgSumAbs (Rat.le_of_lt u64_pos)
    unfold l0CardDeltaC; grind
  have hgAbsLe : (f64ValRat gW).abs ≤ R.M_g + l0CardDeltaC R := by
    have ht := rat_abs_add_le (f64ValRat gW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [show f64ValRat gW - (B.colSq j * β j + B.corr β j) + (B.colSq j * β j + B.corr β j) =
      f64ValRat gW by grind] at ht
    grind
  refine ⟨⟨hcurvF, hcurvLo, hcurvPos, hcurvErr⟩, ⟨hx2bF, hgF, hgErr⟩,
    fun xuncW bnewW hBrPos hBrNeg hBrZero hbnewDef => ?_⟩
  have hcurv201 : pow2Z (-201) ≤ f64ValRat curvW := by
    have h2 : pow2Z (-200) = 2 * pow2Z (-201) := by rw [← pow2Z_add_one]; rfl
    grind
  have hdivFinOf : ∀ (numW : BitVec 64), f64IsFinite numW = true →
      (f64ValRat numW).abs ≤ pow2Z 638 → f64IsFinite (f64Div numW curvW) = true :=
    fun numW hnumF hnumAbs => by
      have ⟨_, hdNO⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
      refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
      have hqAbs : (f64ValRat numW / f64ValRat curvW).abs =
          (f64ValRat numW).abs / f64ValRat curvW := by
        have haA : (f64ValRat curvW).abs = f64ValRat curvW := by
          rw [rat_abs_eq]; simp [Rat.le_of_lt hcurvPos]
        have hm := rat_abs_mul (f64ValRat numW / f64ValRat curvW) (f64ValRat curvW)
        rw [haA, show f64ValRat numW / f64ValRat curvW * f64ValRat curvW = f64ValRat numW
          by grind] at hm
        have : f64ValRat curvW ≠ 0 := by grind
        grind
      rw [hqAbs]
      have hinv := rat_one_div_le_one_div (pow2Z_pos (-201)) hcurv201
      have hmul := rat_mul_le_mul (rat_abs_nonneg _)
        (rat_div_nonneg (by decide) hcurvPos) hnumAbs hinv
      have hdivEq : (f64ValRat numW).abs * (1 / f64ValRat curvW) =
          (f64ValRat numW).abs / f64ValRat curvW := by grind
      have hpowEq : pow2Z 638 * (1 / pow2Z (-201)) = pow2Z 839 := by
        have hp := pow2Z_add 839 (-201)
        have hne : pow2Z (-201) ≠ 0 := by have := pow2Z_pos (-201); grind
        grind
      rw [hdivEq, hpowEq] at hmul; exact pow2Z_le_lt_maxFinP hmul (by omega)
  have hxuncRes : f64IsFinite xuncW = true ∧
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0) := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrPos h1
      have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow hgF hlpF
      have hnumEq : numW = f64Sub gW lpW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
      have hlpNN : 0 ≤ f64ValRat lpW := hlpV ▸ (R.hlamNN j).1
      have hnumExAbs : (f64ValRat gW - f64ValRat lpW).abs ≤ R.M_g + l0CardDeltaC R := by
        rw [rat_abs_eq (f64ValRat gW - f64ValRat lpW), ite_eq_left (by grind)]
        rw [rat_abs_le_iff] at hgAbsLe; grind
      have hnumF : f64IsFinite (f64Sub gW lpW) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hnumNO
          (pow2Z_le_lt_maxFinP (Rat.le_trans hnumExAbs hMgdc635) (by omega))
      have hnumRelErr := fsub_exact_subnormal_relErr hgF hlpF hnumF
      have hnumAbs636 : (f64ValRat (f64Sub gW lpW)).abs ≤ pow2Z 638 := by
        have ht := rat_abs_add_le (f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW))
          (f64ValRat gW - f64ValRat lpW)
        rw [show f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW) +
          (f64ValRat gW - f64ValRat lpW) = f64ValRat (f64Sub gW lpW) by grind] at ht
        have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
        have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
          h1u (Rat.le_trans hnumExAbs hMgdc635)
        have h638 : pow2Z 638 = 2 * pow2Z 637 := by rw [← pow2Z_add_one]; rfl
        grind
      have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
      rw [hnumEq] at hdivRel
      have hxEq : xuncW = f64Div (f64Sub gW lpW) curvW :=
        floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
      exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun _ => ⟨hnumF, hxEq⟩,
        fun h => absurd h1 h, fun h => absurd h1 h⟩
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrNeg h1 h2
        have ⟨hnumNN, hnumNO⟩ := fadd_nearestOrOverflow hgF hlnF
        have hnumEq : numW = f64Add gW lnW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
        have hlnNN : 0 ≤ f64ValRat lnW := hlnV ▸ (R.hlamNN j).2
        have hnumExAbs : (f64ValRat gW + f64ValRat lnW).abs ≤ R.M_g + l0CardDeltaC R := by
          rw [rat_abs_eq (f64ValRat gW + f64ValRat lnW),
            ite_eq_right (by grind : ¬(0 ≤ f64ValRat gW + f64ValRat lnW))]
          rw [rat_abs_le_iff] at hgAbsLe; grind
        have hnumF : f64IsFinite (f64Add gW lnW) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hnumNO
            (pow2Z_le_lt_maxFinP (Rat.le_trans hnumExAbs hMgdc635) (by omega))
        have hnumRelErr := fadd_exact_subnormal_relErr hgF hlnF hnumF
        have hnumAbs636 : (f64ValRat (f64Add gW lnW)).abs ≤ pow2Z 638 := by
          have ht := rat_abs_add_le (f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW))
            (f64ValRat gW + f64ValRat lnW)
          rw [show f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW) +
            (f64ValRat gW + f64ValRat lnW) = f64ValRat (f64Add gW lnW) by grind] at ht
          have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
          have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
            h1u (Rat.le_trans hnumExAbs hMgdc635)
          have h638 : pow2Z 638 = 2 * pow2Z 637 := by rw [← pow2Z_add_one]; rfl
          grind
        have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
        rw [hnumEq] at hdivRel
        have hxEq : xuncW = f64Div (f64Add gW lnW) curvW :=
          floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
        exact ⟨hxEq ▸ hdivFinOf _ hnumF hnumAbs636, fun h => absurd h h1,
          fun _ _ => ⟨hnumF, hxEq⟩, fun _ h => absurd h2 h⟩
      · rw [hBrZero h1 h2]
        exact ⟨f64IsFinite_zero, fun h => absurd h h1, fun _ h => absurd h h2,
          fun _ _ => f64ValRat_zero⟩
  have hxuncF := hxuncRes.1
  dsimp only at hbnewDef
  have hbnewF : f64IsFinite bnewW = true := by rw [hbnewDef]; split <;> split <;> assumption
  have hbnewVal : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
    rw [hbnewDef]; unfold ratClamp
    have hboxW : f64ValRat loW ≤ f64ValRat hiW := by rw [hloV, hhiV]; exact B.hbox j
    by_cases hlt : fcmpLeaf .lt .d xuncW loW = true
    · have hltR := (fcmpLeaf_eq_rat_lt hxuncF hloF).mp hlt
      have hngt : fcmpLeaf .gt .d loW hiW = false := by
        cases h : fcmpLeaf .gt .d loW hiW with
        | false => rfl
        | true => have := (fcmpLeaf_eq_rat_gt hloF hhiF).mp h; grind
      simp [hlt, hltR, hngt]
    · have hnltR : ¬(f64ValRat xuncW < f64ValRat loW) :=
        fun hc => hlt ((fcmpLeaf_eq_rat_lt hxuncF hloF).mpr hc)
      by_cases hgt : fcmpLeaf .gt .d xuncW hiW = true
      · have hgtR := (fcmpLeaf_eq_rat_gt hxuncF hhiF).mp hgt
        simp [hlt, hnltR, hgt, hgtR]
      · have hngtR : ¬(f64ValRat hiW < f64ValRat xuncW) :=
          fun hc => hgt ((fcmpLeaf_eq_rat_gt hxuncF hhiF).mpr hc)
        simp [hlt, hnltR, hgt, hngtR]
  have hProx := leaf_scalar_prox_err hgF hcurvF hlpF hlnF hloF hhiF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) (by rw [hloV, hhiV]; exact B.hbox j)
    hcurvPos (B.curv_pos j) hgErr hcurvErr hxuncF hxuncRes.2 hbnewVal
  have hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j := by
    rw [hloV, hhiV] at hProx; exact hProx.1
  have hbnewErr : (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0CardEpsCoord R := by
    have h2 := hProx.2; rw [hloV, hhiV, hlpV, hlnV] at h2
    have htEq : ratClamp (B.lo j) (B.hi j)
        (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j) / B.curv j) =
        B.coordTarget β j := rfl
    rw [htEq] at h2
    have hsCLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs ≤
        R.M_g + l0CardDeltaC R :=
      Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgAbsLe
    have hsExLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs ≤
        R.M_g := Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
    have hδcNN : 0 ≤ l0CardDeltaC R := Rat.le_trans (rat_abs_nonneg _) hgErr
    have h2uNN : 0 ≤ (2 + u64) * u64 :=
      Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos)
    have hinvC := rat_one_div_le_one_div (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hcurvLo
    have hnum1 : (2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0CardDeltaC R ≤ (2 + u64) * u64 * (R.M_g + l0CardDeltaC R) + l0CardDeltaC R := by
      have := Rat.mul_le_mul_of_nonneg_left hsCLe h2uNN; grind
    have ht1 : ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0CardDeltaC R) / f64ValRat curvW ≤
        ((2 + u64) * u64 * (R.M_g + l0CardDeltaC R) + l0CardDeltaC R) / (R.ρMin / 2) := by
      have hnn := Rat.mul_nonneg h2uNN
        (rat_abs_nonneg (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)))
      have hm := rat_mul_le_mul (by grind) (rat_div_nonneg (by decide) hcurvPos) hnum1 hinvC
      have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
      rwa [he1, he1] at hm
    have hdenProd : (R.ρMin / 2) * R.ρMin ≤ f64ValRat curvW * B.curv j :=
      rat_mul_le_mul (rat_div_nonneg (Rat.le_of_lt hρPos) (by decide : (0 : Rat) < 2))
        (Rat.le_of_lt hρPos) hcurvLo (hcMinEq ▸ R.hcurvLo j)
    have hinvCD := rat_one_div_le_one_div
      (rat_mul_pos (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hρPos) hdenProd
    have hnum2 := Rat.mul_le_mul_of_nonneg_right hsExLe R.δ_a_nonneg
    have ht2 : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) ≤ R.M_g * R.δ_a / ((R.ρMin / 2) * R.ρMin) := by
      have hm := rat_mul_le_mul (Rat.mul_nonneg (rat_abs_nonneg _) R.δ_a_nonneg)
        (rat_div_nonneg (by decide) (rat_mul_pos hcurvPos (B.curv_pos j))) hnum2 hinvCD
      have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
      rwa [he1, he1] at hm
    unfold l0CardEpsCoord; grind
  refine ⟨hxuncF, hbnewF, hbnewBox.1, hbnewBox.2, hbnewErr, fun deltaW hdeltaRel => ?_⟩
  have ⟨hdNN, hdNO⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1; have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨Rat.le_trans h1 hbnewBox.1, Rat.le_trans hbnewBox.2 h2⟩
  have hdF : f64IsFinite deltaW = true := by
    rw [hdEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    have ht := rat_abs_add_le (f64ValRat boldW) (-f64ValRat bnewW)
    rw [rat_abs_neg, hboldV, show β j + -f64ValRat bnewW = β j - f64ValRat bnewW by grind] at ht
    have h201 : 2 * R.M_β ≤ pow2Z 201 := by
      have h := R.hNoOverflow.2.2.1; rw [show (201 : Int) = 200 + 1 by omega, pow2Z_add_one]; grind
    exact pow2Z_le_lt_maxFinP (Rat.le_trans (by rw [hboldV]; grind) h201) (by omega)
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdF)
  rw [← hdEq, hboldV] at hdRelErr
  have hsym : (β j - f64ValRat bnewW).abs = (f64ValRat bnewW - β j).abs := by
    rw [show β j - f64ValRat bnewW = -(f64ValRat bnewW - β j) by grind, rat_abs_neg]
  have htri := rat_abs_add_le (f64ValRat deltaW) (β j - f64ValRat bnewW - f64ValRat deltaW)
  rw [show f64ValRat deltaW + (β j - f64ValRat bnewW - f64ValRat deltaW) =
    β j - f64ValRat bnewW by grind] at htri
  have hsym2 : (β j - f64ValRat bnewW - f64ValRat deltaW).abs =
      (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs := by
    rw [show β j - f64ValRat bnewW - f64ValRat deltaW =
      -(f64ValRat deltaW - (β j - f64ValRat bnewW)) by grind, rat_abs_neg]
  refine ⟨hdF, by rw [f64IsFinite_fabs]; exact hdF, ?_⟩
  rw [f64ValRat_fabs]; grind

/-- Non-FMA residual ADD-update step `prod = delta * xj[i]; rNew = r[i] + prod`. -/
theorem l0_card_res_add_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {t : Nat} (ht : t ≤ 3 * p)
    {β : RVec p} (j : Fin p) (i : Fin n) (hβBox : B.BoxFeas β)
    {boldW bnewW deltaW xW rW prodW rNewW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdeltaRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d boldW) (unpackFloat .d bnewW)) deltaW)
    (hdeltaF : f64IsFinite deltaW = true)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = B.X i j)
    (hrF : f64IsFinite rW = true)
    (hrDrift : (f64ValRat rW - B.res β i).abs ≤ l0CardDriftBound R t)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d deltaW) (unpackFloat .d xW)) prodW)
    (hrNewRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW) :
    let β' := setCoord β j (f64ValRat bnewW)
    f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
    (f64ValRat rNewW - B.res β' i).abs ≤ l0CardDriftBound R (t + 1) := by
  intro β'
  have hBds := l0_card_regime_pow2_bounds R hpM
  have hMrHat414 := hBds.2.2.1
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hbnewBox
  have holdBAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hnewBAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h := R.boxFeas_abs_le hβ'Box j; dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdiffExAbs : (β j - f64ValRat bnewW).abs ≤ 2 * R.M_β := by
    have ht := rat_abs_add_le (β j) (-f64ValRat bnewW)
    rw [rat_abs_neg, show β j + -f64ValRat bnewW = β j - f64ValRat bnewW by grind] at ht; grind
  have ⟨hdNN, _⟩ := fsub_nearestOrOverflow hboldF hbnewF
  have hdEq : deltaW = f64Sub boldW bnewW := floatResultRel_eq_pack_of_res_not_nan hdeltaRel hdNN
  have hdRelErr := fsub_exact_subnormal_relErr hboldF hbnewF (hdEq ▸ hdeltaF)
  rw [← hdEq, hboldV] at hdRelErr
  have hdAbs : (f64ValRat deltaW).abs ≤ 3 * R.M_β := by
    have ht := rat_abs_add_le (f64ValRat deltaW - (β j - f64ValRat bnewW)) (β j - f64ValRat bnewW)
    rw [show f64ValRat deltaW - (β j - f64ValRat bnewW) + (β j - f64ValRat bnewW) =
      f64ValRat deltaW by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_right u64_le_half (rat_abs_nonneg (β j - f64ValRat bnewW))
    grind
  have hprodExAbs : (f64ValRat deltaW * f64ValRat xW).abs ≤ 3 * R.M_X * R.M_β := by
    rw [rat_abs_mul, hxV]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hdAbs (R.hX i j); grind
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hdeltaF hxF
  have hpEq : prodW = f64Mul deltaW xW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prodW = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    have h4Mb : 3 * R.M_β ≤ pow2Z 202 := by
      have h1 := pow2Z_two_mul_le R.hNoOverflow.2.2.1 (c := 201) (by omega)
      have h2 := pow2Z_two_mul_le h1 (c := 202) (by omega); have := R.hMβ; grind
    have h402 := pow2Z_mul_le (by have := R.hMβ; grind : 0 ≤ 3 * R.M_β) R.hMX
      h4Mb R.hNoOverflow.1 (c := 402) (by omega)
    have h402' : 3 * R.M_X * R.M_β ≤ pow2Z 402 := by grind
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hprodExAbs h402') (by omega)
  have hpMix := fmul_mixedRnErr hdeltaF hxF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix; rw [← hpEq] at hpMix
  have hresId := B.res_setCoord β j (f64ValRat bnewW) i
  have hmidErr : (f64ValRat rW + f64ValRat prodW - B.res β' i).abs ≤
      l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have heq : f64ValRat rW + f64ValRat prodW - B.res β' i =
        (f64ValRat rW - B.res β i) +
        ((f64ValRat prodW - f64ValRat deltaW * f64ValRat xW) +
          (f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j) := by
      dsimp only [β']; rw [hresId, hxV]; grind
    rw [heq]
    have ht1 := rat_abs_add_le (f64ValRat rW - B.res β i)
      ((f64ValRat prodW - f64ValRat deltaW * f64ValRat xW) +
        (f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j)
    have ht2 := rat_abs_add_le (f64ValRat prodW - f64ValRat deltaW * f64ValRat xW)
      ((f64ValRat deltaW - (β j - f64ValRat bnewW)) * B.X i j)
    rw [rat_abs_mul] at ht2
    have h1 : (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs ≤ 2 * u64 * R.M_β := by
      have hm := Rat.mul_le_mul_of_nonneg_left hdiffExAbs (Rat.le_of_lt u64_pos); grind
    have h2 : (f64ValRat deltaW - (β j - f64ValRat bnewW)).abs * (B.X i j).abs ≤
        2 * u64 * R.M_X * R.M_β := by
      have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j); grind
    have h3 := Rat.mul_le_mul_of_nonneg_left hprodExAbs (Rat.le_of_lt u64_pos)
    grind
  have hmidAbs : (f64ValRat rW + f64ValRat prodW).abs ≤
      R.M_r + l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have ht := rat_abs_add_le (f64ValRat rW + f64ValRat prodW - B.res β' i) (B.res β' i)
    rw [show f64ValRat rW + f64ValRat prodW - B.res β' i + B.res β' i =
      f64ValRat rW + f64ValRat prodW by grind] at ht
    have hres' := (regime_res_abs_le_Mr R hβ'Box i).2; grind
  have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
    unfold BwenBoxRegime.M_r
    have hp1 : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg R.hMX R.hMβ)
    have := R.hMy; grind
  have ⟨hrNN, hrNO⟩ := fadd_nearestOrOverflow hrF hpF
  have hrNewEq : rNewW = f64Add rW prodW := floatResultRel_eq_pack_of_res_not_nan hrNewRel hrNN
  have hrNewF : f64IsFinite rNewW = true := by
    rw [hrNewEq]; refine f64IsFinite_of_nearestOrOverflow_lt hrNO ?_
    have hδLe := l0CardDriftBound_le_max R hpM ht
    have h5u : 5 * u64 * R.M_X * R.M_β ≤ R.M_r := by
      have h5 : 5 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 5 * u64)
        (Rat.mul_nonneg R.hMX R.hMβ) h5 hMxMbLe; grind
    have hMr2 : R.M_r + l0CardDriftBound R t + 5 * u64 * R.M_X * R.M_β ≤ 2 * l0CardMrHat R := by
      have hδrmNN : 0 ≤ l0CardDeltaRMax R :=
        Rat.le_trans (Rat.le_trans (rat_abs_nonneg _) hrDrift) hδLe
      unfold l0CardMrHat; have := R.M_r_nonneg; grind
    have h417 := pow2Z_two_mul_le hMrHat414 (c := 417) (by omega)
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hmidAbs (pow2Z_sum_le (Rat.le_trans hMr2 h417) eta64_le_pow2Z
        (k := 417) (c := 418) (by omega) (by omega) (by omega))) (by omega)
  have hrAddRel := fadd_exact_subnormal_relErr hrF hpF (hrNewEq ▸ hrNewF)
  rw [← hrNewEq] at hrAddRel
  refine ⟨hpF, hrNewF, ?_⟩
  have hstepTri : (f64ValRat rNewW - B.res β' i).abs ≤
      (1 + u64) * l0CardDriftBound R t +
        (u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64)) := by
    have ht := rat_abs_add_le (f64ValRat rNewW - (f64ValRat rW + f64ValRat prodW))
      (f64ValRat rW + f64ValRat prodW - B.res β' i)
    rw [show f64ValRat rNewW - (f64ValRat rW + f64ValRat prodW) +
      (f64ValRat rW + f64ValRat prodW - B.res β' i) = f64ValRat rNewW - B.res β' i by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_left hmidAbs (Rat.le_of_lt u64_pos); grind
  have hArBd : u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64) ≤
      8 * u64 * R.M_r + 2 * eta64 := by
    have h1u : 1 + u64 ≤ 7 / 5 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left hMxMbLe (Rat.le_of_lt u64_pos)
    have hm2 := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ (1 + u64) * 5)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg R.hMX R.hMβ))
      (by grind : (1 + u64) * 5 ≤ 7) hm1
    have hm3 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + u64 ≤ 2) (Rat.le_of_lt eta64_pos)
    grind
  have hArNN : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) R.M_r_nonneg
    have := eta64_pos; grind
  have hpowGe1 : 1 ≤ ratPow (1 + u64) (t + 1) := by
    have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le (t + 1))
    rwa [ratPow_zero] at h
  have hArMul := Rat.mul_le_mul_of_nonneg_right hpowGe1 hArNN
  have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by simp [Rat.natCast_add]
  unfold l0CardDriftBound at hstepTri ⊢
  rw [ratPow_succ, hcast]; rw [ratPow_succ] at hArMul; grind

/-- Full-cycle geometric contraction with `l0CardEpsCoord R` → `l0CardECyc R`. -/
theorem l0_card_cycle_contraction {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) (hcMinEq : R.cMin = R.ρMin)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0CardEpsCoord R) :
    let β' := approxCycle steps β0
    B.BoxFeas β' ∧
    ∀ γ : RVec p, B.BoxFeas γ →
      B.obj β' - B.obj γ ≤ bwenCycleFactorQ p R.ρMin R.L * (B.obj β0 - B.obj γ) + l0CardECyc R := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  refine ⟨hfinalBox, fun γ hγ => ?_⟩
  let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(by omega) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(by omega)).coord = j := fun j => by
    have hj : j.val < steps.length := by omega
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(by omega),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hcover : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j := fun j =>
    let ⟨pre, suf, st, hs, hc, _⟩ := hbefore j; ⟨pre, suf, st, hs, hc⟩
  let w : RVec p := fun j => B.coordTarget (before j) j
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hepsNN := l0CardEpsCoord_nonneg R hρPos
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ l0CardEpsCoord R := fun j => by
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val; let st := steps[j.val]'(by omega)
    let suf := steps.drop (j.val + 1)
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstAcc : st.accepted = true := hacc st (List.getElem_mem (by omega))
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]; unfold setCoord; rw [hcj, ite_eq_left rfl]
    rw [hβ'j]; have herr := hstepErr pre st suf hsp; rwa [hcj] at herr
  have hΔ2 : normSq (vecSub β' w) ≤ l0CardDelta2 R := by
    unfold normSq vecSub l0CardDelta2
    rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq (l0CardEpsCoord R)]; simp [hepsNN, hfinal_sub_w j]
  have hEw : B.obj β' - B.obj w ≤ l0CardEw R :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord (B.coordTarget (approxCycle pre β0) st.coord)) ≤
        l0CardEStep R := fun pre st suf hsp _ => by
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  have hEStepNN : 0 ≤ l0CardEStep R := by
    unfold l0CardEStep
    have h1 := Rat.mul_nonneg (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (l0CardEpsCoord R))
    have h2 := Rat.mul_nonneg R.G_1_nonneg hepsNN; grind
  have hPath : actualStepSq steps β0 ≤ (4 / R.ρMin) * (B.obj β0 - B.obj β') + l0CardEPath R := by
    have hp := B.actualStepSq_le_of_step_slack hρPos (hcMinEq ▸ R.hcurvLo) hEStepNN steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  have hcon := B.perturbed_ccd_cycle_contraction hρPos R.hrhoLo R.hLip hnodup hcover hγ
    before hbefore hEw hPath
  dsimp only at hcon
  let c := (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin
  have hcNN : 0 ≤ c := rat_div_nonneg
    (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg R.L))
    (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := by grind
  have hcoefNN : 0 ≤ (p : Rat) * ratSq R.L / R.ρMin :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (ratSq_nonneg R.L)) hρPos
  have hnumLe :
      l0CardEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0CardEPath R + 4 * normSq (vecSub β' w)) ≤
      l0CardEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0CardEPath R + 4 * l0CardDelta2 R) := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (by grind : l0CardEPath R + 4 * normSq (vecSub β' w) ≤ l0CardEPath R + 4 * l0CardDelta2 R)
      hcoefNN
    grind
  have hEcycLe := rat_div_le_div_of_nonneg_right hnumLe h1cPos
  unfold bwenCycleFactorQ l0CardECyc bwenCycleRatioC
  dsimp only [β', w, c] at hcon hEcycLe ⊢; grind

/-! ## 3. Nonzero-Count RN-Even Refresh Lemmas (`p ≤ 16384` & Support-`K` Tight!) -/

private theorem card_ratPow_ge_one (k : Nat) : 1 ≤ ratPow (1 + u64) k := by
  have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le k)
  rwa [ratPow_zero] at h

private theorem card_ratPow_sub_one_ge_u64 {k : Nat} (hk : 1 ≤ k) :
    u64 ≤ ratPow (1 + u64) k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 := card_ratPow_ge_one k'
  rw [ratPow_succ]
  have := Rat.mul_le_mul_of_nonneg_left h1 (by have := u64_pos; grind : 0 ≤ 1 + u64); grind

private theorem card_rangeSum_abs_le {p : Nat} (m : Nat) (f : Fin p → Rat) :
    (rangeSum 0 m f).abs ≤ rangeSum 0 m (fun k => (f k).abs) := by
  unfold rangeSum
  refine Rat.le_trans (finSum_abs_le _) (finSum_le fun k => ?_)
  split; exact Rat.le_refl; decide

theorem card_refresh_step {p j cnt : Nat} {yi Mr : Rat} {xRow β : RVec p}
    (hj : j < p) (hcntLe : cnt ≤ j) (hpM : p ≤ l0CardMaxP) (_hMrNN : 0 ≤ Mr)
    (hMr421 : Mr ≤ pow2Z 421)
    (hA1Le : yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) ≤ Mr)
    {s xW bW prod s' : BitVec 64}
    (hsF : f64IsFinite s = true)
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = xRow ⟨j, hj⟩)
    (hbF : f64IsFinite bW = true) (hbV : f64ValRat bW = β ⟨j, hj⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d bW)) prod)
    (hsRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d s) (unpackFloat .d prod)) s') :
    f64IsFinite prod = true ∧ f64IsFinite s' = true ∧
    (f64ValRat s' - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 2) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        ((cnt + 1 : Nat) : Rat) * ratPow (1 + u64) (cnt + 1) * eta64 := by
  let S0 := rangeSum 0 j (fun k => xRow k * β k)
  let A0 := yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)
  let S1 := rangeSum 0 (j + 1) (fun k => xRow k * β k)
  let A1 := yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)
  have hSstep : S1 = S0 + xRow ⟨j, hj⟩ * β ⟨j, hj⟩ := rangeSum_step (Nat.zero_le _) hj _
  have hAstep : A1 = A0 + (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    dsimp only [A1, A0]; rw [rangeSum_step (Nat.zero_le _) hj]; grind
  have hA0nn : 0 ≤ A0 := by
    dsimp only [A0]; unfold rangeSum
    have := rat_abs_nonneg yi
    have := finSum_nonneg (fun k : Fin p => show 0 ≤ (if 0 ≤ k.val ∧ k.val < j then
      (xRow k * β k).abs else 0) by split; exact rat_abs_nonneg _; exact Rat.le_refl)
    grind
  have hA1nn : 0 ≤ A1 := by rw [hAstep]; have := rat_abs_nonneg (xRow ⟨j, hj⟩ * β ⟨j, hj⟩); grind
  have htermLe : (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs ≤ Mr := by grind
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hxF hbF
  have hpEq : prod = f64Mul xW bW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prod = true := by
    rw [hpEq]; refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    rw [hxV, hbV]; exact pow2Z_le_lt_maxFinP (Rat.le_trans htermLe hMr421) (by omega)
  have hpMix : MixedRnErr u64 eta64 (xRow ⟨j, hj⟩ * β ⟨j, hj⟩) (f64ValRat prod) := by
    rw [hpEq, ← hxV, ← hbV]; exact fmul_mixedRnErr hxF hbF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix
  have hc1Le : cnt + 1 ≤ 2 ^ 21 := by unfold l0CardMaxP at hpM; omega
  have hpow1Le2 : ratPow (1 + u64) (cnt + 1) ≤ 2 := ratPow_one_add_u64_le_two hc1Le
  have hpowLe2 : ratPow (1 + u64) cnt ≤ 2 := ratPow_one_add_u64_le_two (by omega)
  have hpowGe1 : 1 ≤ ratPow (1 + u64) cnt := card_ratPow_ge_one cnt
  have huLe : u64 ≤ ratPow (1 + u64) (cnt + 1) - 1 :=
    card_ratPow_sub_one_ge_u64 (by omega)
  have hmidErr : (f64ValRat s - f64ValRat prod - (yi - S1)).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) * A1 + ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat s - (yi - S0))
      (-(f64ValRat prod - xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [rat_abs_neg, show f64ValRat s - (yi - S0) + -(f64ValRat prod - xRow ⟨j, hj⟩ * β ⟨j, hj⟩) =
      f64ValRat s - f64ValRat prod - (yi - S1) by rw [hSstep]; grind] at htri
    have hmul := Rat.mul_le_mul_of_nonneg_right huLe (rat_abs_nonneg (xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [hAstep]; grind
  have hmidAbs : (f64ValRat s - f64ValRat prod).abs ≤
      ratPow (1 + u64) (cnt + 1) * A1 + ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat s - f64ValRat prod - (yi - S1)) (yi - S1)
    rw [show f64ValRat s - f64ValRat prod - (yi - S1) + (yi - S1) =
      f64ValRat s - f64ValRat prod by grind] at htri
    have hExAbs : (yi - S1).abs ≤ A1 := by
      have ht2 := rat_abs_add_le yi (-S1)
      rw [rat_abs_neg, show yi + -S1 = yi - S1 by grind] at ht2
      have hS1a := card_rangeSum_abs_le (j + 1) (fun k => xRow k * β k)
      dsimp only [S1, A1] at ht2 hS1a ⊢; grind
    grind
  have hc14 : (cnt : Rat) ≤ pow2Z 14 := cardMaxP_le_pow2Z14 (by omega)
  have hcEta : ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 ≤ pow2Z (-1058) := by
    have h1 : (cnt : Rat) * ratPow (1 + u64) cnt ≤ 2 * pow2Z 14 := by
      have := rat_mul_le_mul Rat.natCast_nonneg (by grind) hc14 hpowLe2; grind
    have h2 : (cnt : Rat) * ratPow (1 + u64) cnt + 1 ≤ pow2Z 16 := by
      have h15 : 2 * pow2Z 14 = pow2Z 15 := by rw [← pow2Z_add_one]; rfl
      have h1le : (1 : Rat) ≤ pow2Z 15 := pow2Z_zero ▸ pow2Z_le_of_le (by omega)
      have h16 : pow2Z 16 = 2 * pow2Z 15 := by rw [← pow2Z_add_one]; rfl
      grind
    have hnn : 0 ≤ (cnt : Rat) * ratPow (1 + u64) cnt + 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := cnt)) (by grind : 0 ≤ ratPow (1 + u64) cnt)
      grind
    exact pow2Z_mul_le hnn (Rat.le_of_lt eta64_pos) h2 eta64_le_pow2Z (c := -1058) (by omega)
  have ⟨hs'NN, hs'NO⟩ := fsub_nearestOrOverflow hsF hpF
  have hs'Eq : s' = f64Sub s prod := floatResultRel_eq_pack_of_res_not_nan hsRel hs'NN
  have hs'F : f64IsFinite s' = true := by
    rw [hs'Eq]; refine f64IsFinite_of_nearestOrOverflow_lt hs'NO ?_
    have h1 : ratPow (1 + u64) (cnt + 1) * A1 ≤ pow2Z 422 := by
      have := rat_mul_le_mul (by have := card_ratPow_ge_one (cnt + 1); grind) hA1nn
        hpow1Le2 (Rat.le_trans hA1Le hMr421)
      have h422 : pow2Z 422 = 2 * pow2Z 421 := by rw [← pow2Z_add_one]; rfl
      grind
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hmidAbs (pow2Z_sum_le h1 hcEta (k := 422) (c := 423)
        (by omega) (by omega) (by omega))) (by omega)
  have hsubRel : (f64ValRat s' - (f64ValRat s - f64ValRat prod)).abs ≤
      u64 * (f64ValRat s - f64ValRat prod).abs := by
    rw [hs'Eq]; exact fsub_exact_subnormal_relErr hsF hpF (hs'Eq ▸ hs'F)
  refine ⟨hpF, hs'F, ?_⟩
  change (f64ValRat s' - (yi - S1)).abs ≤ (ratPow (1 + u64) (cnt + 2) - 1) * A1 +
    ((cnt + 1 : Nat) : Rat) * ratPow (1 + u64) (cnt + 1) * eta64
  have htri := rat_abs_add_le (f64ValRat s' - (f64ValRat s - f64ValRat prod))
    (f64ValRat s - f64ValRat prod - (yi - S1))
  rw [show f64ValRat s' - (f64ValRat s - f64ValRat prod) +
    (f64ValRat s - f64ValRat prod - (yi - S1)) = f64ValRat s' - (yi - S1) by grind] at htri
  have hm := Rat.mul_le_mul_of_nonneg_left hmidAbs (Rat.le_of_lt u64_pos)
  have hcast : ((cnt + 1 : Nat) : Rat) = (cnt : Rat) + 1 := by simp [Rat.natCast_add]
  have h1le : (cnt : Rat) * ratPow (1 + u64) cnt + 1 ≤
      ((cnt : Rat) + 1) * ratPow (1 + u64) cnt := by grind
  have hetaStep := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left h1le (by have := u64_pos; grind : 0 ≤ 1 + u64))
    (Rat.le_of_lt eta64_pos)
  have hrp1 : ratPow (1 + u64) (cnt + 2) = (1 + u64) * ratPow (1 + u64) (cnt + 1) := by
    rw [show cnt + 2 = (cnt + 1) + 1 by omega, ratPow_succ]
  have hrp2 : ratPow (1 + u64) (cnt + 1) = (1 + u64) * ratPow (1 + u64) cnt := ratPow_succ _ _
  have hmulA : (ratPow (1 + u64) (cnt + 1) - 1) * A1 + u64 * (ratPow (1 + u64) (cnt + 1) * A1) =
      (ratPow (1 + u64) (cnt + 2) - 1) * A1 := by rw [hrp1]; grind
  have hmulE : ((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64 +
      u64 * (((cnt : Rat) * ratPow (1 + u64) cnt + 1) * eta64) ≤
      ((cnt + 1 : Nat) : Rat) * ratPow (1 + u64) (cnt + 1) * eta64 := by
    rw [hrp2, hcast]; grind
  grind

theorem card_refresh_skip_cnt {p j cnt : Nat} {yi : Rat} {xRow β : RVec p}
    (hj : j < p) (hβ0 : β ⟨j, hj⟩ = 0) {s : BitVec 64}
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64) :
    (f64ValRat s - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64 := by
  have hSstep : rangeSum 0 (j + 1) (fun k => xRow k * β k) =
      rangeSum 0 j (fun k => xRow k * β k) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0]; grind
  have hAstep : rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) =
      rangeSum 0 j (fun k => (xRow k * β k).abs) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0]
    have : (xRow ⟨j, hj⟩ * 0).abs = 0 := by rw [show xRow ⟨j, hj⟩ * 0 = 0 by grind]; decide
    grind
  rwa [hSstep, hAstep]

theorem card_refresh_finish {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) {β : RVec p} (hβBox : B.BoxFeas β) (i : Fin n) {s : BitVec 64}
    (hsErr : (f64ValRat s - (B.y i - rangeSum 0 p (fun k => B.X i k * β k))).abs ≤
      (ratPow (1 + u64) (p + 1) - 1) *
        ((B.y i).abs + rangeSum 0 p (fun k => (B.X i k * β k).abs)) +
        (p : Rat) * ratPow (1 + u64) p * eta64) :
    (f64ValRat s - B.res β i).abs ≤ l0LeafDeltaR0 R := by
  have hfullS : rangeSum 0 p (fun k => B.X i k * β k) = B.matVec β i := by
    unfold rangeSum BwenProblem.matVec; exact finSum_congr fun k => by simp [k.isLt]
  have hfullA : rangeSum 0 p (fun k => (B.X i k * β k).abs) =
      finSum (fun k => (B.X i k * β k).abs) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  rw [hfullS, hfullA] at hsErr
  have hALeMr : (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) ≤ R.M_r := by
    have hsum : finSum (fun k : Fin p => (B.X i k * β k).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
      have hc : (p : Rat) * R.M_X * R.M_β = (p : Rat) * (R.M_X * R.M_β) := by grind
      rw [hc, ← finSum_const (n := p)]
      refine finSum_le fun k => by
        rw [rat_abs_mul]
        exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i k)
          (R.boxFeas_abs_le hβBox k)
    unfold BwenBoxRegime.M_r; have := R.hy i; grind
  have hp1 := R.hDims.2.2.1
  have hp21 : p + 1 ≤ 2 ^ 21 := by unfold l0CardMaxP at hpM; omega
  have hpowSub := ratPow_one_add_u64_sub_one_le hp21
  have hpowLe2 := ratPow_one_add_u64_le_two (show p ≤ 2 ^ 21 by omega)
  have h2p1 : 2 * ((p + 1 : Nat) : Rat) * u64 ≤ 4 * (p : Rat) * u64 := by
    have hpLe : ((p + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
      rw [Rat.natCast_add]
      have : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp1; grind
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hpLe
      (by decide : (0 : Rat) ≤ 2)) (Rat.le_of_lt u64_pos)
    grind
  have hAnn : 0 ≤ (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) := by
    have := rat_abs_nonneg (B.y i)
    have := finSum_nonneg (fun k : Fin p => rat_abs_nonneg (B.X i k * β k)); grind
  have h1 := rat_mul_le_mul (by have := card_ratPow_ge_one (p + 1); grind) hAnn
    (Rat.le_trans hpowSub h2p1) hALeMr
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left hpowLe2 (Rat.natCast_nonneg (a := p))) (Rat.le_of_lt eta64_pos)
  have hpEta : 0 ≤ (p : Rat) * eta64 :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
  unfold BwenProblem.res vecSub l0LeafDeltaR0; grind

/-- Support-`K` row residual refresh finish (`|s - B.res β i| ≤ l0LeafDeltaR0K K`, ZERO `p`!). -/
theorem card_refresh_finish_K {n p K cnt : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0CardMaxP) (hKpos : 1 ≤ K) (hcntK : cnt ≤ K) (hKLeP : K ≤ p)
    {β : RVec p} (hβBox : B.BoxFeas β) (hSupp : supportCount β ≤ K)
    (i : Fin n) {s : BitVec 64}
    (hsErr : (f64ValRat s - (B.y i - rangeSum 0 p (fun k => B.X i k * β k))).abs ≤
      (ratPow (1 + u64) (cnt + 1) - 1) *
        ((B.y i).abs + rangeSum 0 p (fun k => (B.X i k * β k).abs)) +
        (cnt : Rat) * ratPow (1 + u64) cnt * eta64) :
    (f64ValRat s - B.res β i).abs ≤ l0LeafDeltaR0K K R.M_y R.M_X R.M_β := by
  have hfullS : rangeSum 0 p (fun k => B.X i k * β k) = B.matVec β i := by
    unfold rangeSum BwenProblem.matVec; exact finSum_congr fun k => by simp [k.isLt]
  have hfullA : rangeSum 0 p (fun k => (B.X i k * β k).abs) =
      finSum (fun k => (B.X i k * β k).abs) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  rw [hfullS, hfullA] at hsErr
  have hALeMrK : (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) ≤
      l0LeafMrK K R.M_y R.M_X R.M_β := by
    have hsum : finSum (fun k : Fin p => (B.X i k * β k).abs) ≤ (K : Rat) * R.M_X * R.M_β := by
      have h1 := finSum_le (f := fun k : Fin p => (B.X i k * β k).abs)
        (g := fun k : Fin p => if decide (β k ≠ 0) then R.M_X * R.M_β else 0) fun k => by
          by_cases hz : β k = 0
          · simp [hz]
          · simp only [ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte]
            rw [rat_abs_mul]
            exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i k)
              (R.boxFeas_abs_le hβBox k)
      rw [finSum_ite_bool_const] at h1
      have hfc : finCount (fun k : Fin p => decide (β k ≠ 0)) = supportCount β := by
        unfold supportCount
        exact finCount_congr fun k => by by_cases h : β k = 0 <;> simp [h]
      rw [hfc] at h1
      have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hSupp)
        (Rat.mul_nonneg R.hMX R.hMβ)
      grind
    unfold l0LeafMrK; have := R.hy i; grind
  have hc21 : cnt + 1 ≤ 2 ^ 21 := by unfold l0CardMaxP at hpM; omega
  have hpowSub := ratPow_one_add_u64_sub_one_le hc21
  have hpowLe2 := ratPow_one_add_u64_le_two (show cnt ≤ 2 ^ 21 by omega)
  have h2c1 : 2 * ((cnt + 1 : Nat) : Rat) * u64 ≤ 4 * (K : Rat) * u64 := by
    have hLe : ((cnt + 1 : Nat) : Rat) ≤ 2 * (K : Rat) := by
      have : cnt + 1 ≤ 2 * K := by omega
      have h1 : ((cnt + 1 : Nat) : Rat) ≤ ((2 * K : Nat) : Rat) := Rat.natCast_le_natCast.mpr this
      rw [Rat.natCast_mul] at h1; exact h1
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hLe
      (by decide : (0 : Rat) ≤ 2)) (Rat.le_of_lt u64_pos)
    grind
  have hAnn : 0 ≤ (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) := by
    have := rat_abs_nonneg (B.y i)
    have := finSum_nonneg (fun k : Fin p => rat_abs_nonneg (B.X i k * β k)); grind
  have h1 := rat_mul_le_mul (by have := card_ratPow_ge_one (cnt + 1); grind) hAnn
    (Rat.le_trans hpowSub h2c1) hALeMrK
  have hcLeK : (cnt : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hcntK
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (rat_mul_le_mul Rat.natCast_nonneg (by have := card_ratPow_ge_one cnt; grind)
      hcLeK hpowLe2) (Rat.le_of_lt eta64_pos)
  have hKEta : 0 ≤ (K : Rat) * eta64 :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt eta64_pos)
  unfold BwenProblem.res vecSub l0LeafDeltaR0K; grind

#assert_std3 l0CardDriftBound_le_max
#assert_std3 l0_card_base_pow2_bounds
#assert_std3 card_refresh_step
#assert_std3 card_refresh_finish
#assert_std3 card_refresh_finish_K
#assert_std3 l0_card_regime_pow2_bounds
#assert_std3 l0_card_coord_curv_g_prox
#assert_std3 l0_card_res_add_step
#assert_std3 l0_card_cycle_contraction

end

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
