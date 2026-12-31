/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.Examples.QuakeRsqrt.Core
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# QuakeRsqrt.FP64: Machine-Checked Proof of Modern FP64 `Q_rsqrt64` (`0x5fe6eb50c7b537a9`)

Faithful `NondetNormalFloat` WP transcription and purely algebraic accuracy proofs for 64-bit
`binary64` fast inverse square root (Chris Lomont's magic constant `0x5fe6eb50c7b537a9`) across
all 6 IEEE 754 rounding modes, both tininess rules, and all MXCSR/FPCR FTZ/DAZ states:
- `Q_rsqrt64_accurate` (`≤ 0.18%`), `_2_accurate` (`≤ 5 × 10^-6`), `_3_accurate` (`≤ 4 × 10^-11`),
  `_4_accurate` (`≤ 1.4 × 10^-15`) on `2 * minNormal binary64 ≤ xv ≤ maxFinite binary64`.
- `Q_rsqrt64_right_accurate` (`≤ 0.18%`) & `_right_2_accurate` (`≤ 5 × 10^-6`) on `[2^-1021, 2^1021]`.
-/

namespace QuakeRsqrt.FP64

open Float.Model
open NondetFloatCore hiding Format
open NondetNormalFloat
open QuakeRsqrt

/-- Chris Lomont's classic 64-bit magic constant `0x5fe6eb50c7b537a9`. -/
def lomontMagic64 : BitVec Format.binary64.numBits := 0x5fe6eb50c7b537a9#64

/-- Exact FP64 `0.5` (`0x3fe0000000000000`). -/
def half64 : F64 := ⟨0x3fe0000000000000#64⟩

/-- Exact FP64 `1.5` (`0x3ff8000000000000`). -/
def threeHalfs64 : F64 := ⟨0x3ff8000000000000#64⟩

theorem half64_eq : half64 = halfBits Format.binary64 := by decide
theorem threeHalfs64_eq : threeHalfs64 = threeHalfsBits Format.binary64 := by decide

/-- Modern FP64 `Q_rsqrt64` with `n` Newton-Raphson iterations in C left-associative order. -/
def Q_rsqrt64_n (n : Nat) (x : F64) : WP F64 := fun Q =>
  mul x half64 fun x2 =>
    let y0 : F64 := bitHack lomontMagic64 x
    newtonSteps x2 threeHalfs64 n y0 Q

/-- Modern FP64 `Q_rsqrt64` (1 Newton-Raphson step). -/
abbrev Q_rsqrt64 (x : F64) : WP F64 := Q_rsqrt64_n 1 x

/-- Modern FP64 `Q_rsqrt64` (2 Newton-Raphson steps). -/
abbrev Q_rsqrt64_2 (x : F64) : WP F64 := Q_rsqrt64_n 2 x

/-- Modern FP64 `Q_rsqrt64` (3 Newton-Raphson steps). -/
abbrev Q_rsqrt64_3 (x : F64) : WP F64 := Q_rsqrt64_n 3 x

/-- Modern FP64 `Q_rsqrt64` (4 Newton-Raphson steps). -/
abbrev Q_rsqrt64_4 (x : F64) : WP F64 := Q_rsqrt64_n 4 x

/-- Right-associated FP64 variant (`y * (1.5 - (x2 * (y * y)))`) with `n` Newton steps. -/
def Q_rsqrt64_right_n (n : Nat) (x : F64) : WP F64 := fun Q =>
  mul x half64 fun x2 =>
    let y0 : F64 := bitHack lomontMagic64 x
    newtonStepsRight x2 threeHalfs64 n y0 Q

abbrev Q_rsqrt64_right (x : F64) : WP F64 := Q_rsqrt64_right_n 1 x
abbrev Q_rsqrt64_right_2 (x : F64) : WP F64 := Q_rsqrt64_right_n 2 x

private theorem unitUlp_f64 : unitUlp Format.binary64 = 1 / 4503599627370496 := by
  change (2 : Rat) ^ (-52 : Int) = 1 / 4503599627370496
  rw [Rat.zpow_neg, show (2 : Rat) ^ (52 : Int) = 4503599627370496 by decide]; grind

private theorem threeHalfs64_normVal? : threeHalfs64.normVal? = some (.fin false (3 / 2)) :=
  threeHalfs64_eq ▸ threeHalfsBits_normVal? Format.binary64 (by decide) (by decide)

/-- Initial bit-hack accuracy for `0x5fe6eb50c7b537a9#64`: relative error `≤ 344 / 10000` (`3.44%`). -/
theorem Q_rsqrt64_init_acc {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv)) (hxpos : 0 < xv) :
    ∃ y0v : Rat,
      (bitHack lomontMagic64 x).normVal? = some (.fin false y0v) ∧
      RelAcc xv y0v (344 / 10000) := by
  obtain ⟨y0v, hy0, hy0_pos, hlo, hhi⟩ := bitHack_bounds (f := Format.binary64)
    (by decide) (by decide) lomontMagic64 (by decide) (by decide) hx hxpos
  rw [show ((lomontMagic64.toNat % 2 ^ Format.binary64.mantissaBitsWithoutImplicit : Nat) : Rat) /
      ((2 ^ Format.binary64.mantissaBitsWithoutImplicit : Nat) : Rat) = 1947582040717225 / 4503599627370496 by
      rw [show lomontMagic64.toNat % 2 ^ Format.binary64.mantissaBitsWithoutImplicit = 1947582040717225 by decide,
        show 2 ^ Format.binary64.mantissaBitsWithoutImplicit = 4503599627370496 by decide]; rfl] at hlo hhi
  rw [unitUlp_f64] at hhi
  exact ⟨y0v, hy0, hy0_pos,
    Rat.le_trans (by unfold bitHackGMin; simp only [min]; split <;> split <;> grind) hlo,
    Rat.le_trans hhi (by unfold bitHackGMax; simp only [max]; split <;> split <;> grind)⟩

private theorem q64_init {x : F64} {xv : Rat} {K : F64 → Prop}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv) (hhi : xv ≤ maxFinite Format.binary64)
    (hK : ∀ x2 y0v, x2.normVal? = some (.fin false (xv / 2)) →
      (bitHack lomontMagic64 x).normVal? = some (.fin false y0v) →
      RelAcc xv y0v (344 / 10000) → K x2) :
    mul x half64 K := by
  rw [half64_eq]
  wp_step using mul_half_exact (f := Format.binary64) (by decide) hx hlo hhi
  intro x2 hx2
  obtain ⟨y0v, hy0, hacc0⟩ := Q_rsqrt64_init_acc hx (by have := minNormal_pos Format.binary64; grind)
  exact hK x2 y0v hx2 hy0 hacc0

private def ErrStep64 (ε ε' : Rat) : Prop :=
  0 ≤ ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ newtonNextErr (unitUlp Format.binary64) ε ∧
    newtonNextErr (unitUlp Format.binary64) ε ≤ ε' ∧ ε' ≤ 1

private theorem q64_step {x2 y : F64} {xv yv ε ε' : Rat} {Q : F64 → Prop}
    (hx2 : x2.normVal? = some (.fin false (xv / 2)))
    (hy : y.normVal? = some (.fin false yv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv) (hhi : xv ≤ maxFinite Format.binary64)
    (hacc : RelAcc xv yv ε) (hε : ErrStep64 ε ε')
    (hQ : ∀ y1 y1v, y1.normVal? = some (.fin false y1v) → RelAcc xv y1v ε' → Q y1) :
    newtonStep x2 threeHalfs64 y Q :=
  newtonStep_contract (f := Format.binary64) (by decide) (by decide)
    hx2 threeHalfs64_normVal? hy hlo hhi hε.1 hε.2.1 hacc fun y1 y1v hy1 h1 =>
      hQ y1 y1v hy1 (h1.mono hε.2.2.1 hε.2.2.2.1 hε.2.2.2.2)

private theorem q64_step_right {x2 y : F64} {xv yv ε ε' : Rat} {Q : F64 → Prop}
    (hx2 : x2.normVal? = some (.fin false (xv / 2)))
    (hy : y.normVal? = some (.fin false yv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv) (hhi : xv ≤ (2 : Rat) ^ (emax Format.binary64 - 2))
    (hacc : RelAcc xv yv ε) (hε : ErrStep64 ε ε')
    (hQ : ∀ y1 y1v, y1.normVal? = some (.fin false y1v) → RelAcc xv y1v ε' → Q y1) :
    newtonStepRight x2 threeHalfs64 y Q :=
  newtonStepRight_contract (f := Format.binary64) (by decide) (by decide)
    hx2 threeHalfs64_normVal? hy hlo hhi hε.1 hε.2.1 hacc fun y1 y1v hy1 h1 =>
      hQ y1 y1v hy1 (h1.mono hε.2.2.1 hε.2.2.2.1 hε.2.2.2.2)

private theorem q64_err1 : ErrStep64 (344 / 10000) (18 / 10000) := by
  unfold ErrStep64 newtonNextErr; rw [unitUlp_f64]; refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem q64_err2 : ErrStep64 (18 / 10000) (5 / 1000000) := by
  unfold ErrStep64 newtonNextErr; rw [unitUlp_f64]; refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem q64_err3 : ErrStep64 (5 / 1000000) (4 / 100000000000) := by
  unfold ErrStep64 newtonNextErr; rw [unitUlp_f64]; refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem q64_err4 : ErrStep64 (4 / 100000000000) (14 / 10000000000000000) := by
  unfold ErrStep64 newtonNextErr; rw [unitUlp_f64]; refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- **Main Theorem 1 (FP64 `Q_rsqrt64`, 1 Newton-Raphson step, `< 0.18% < 0.2%`).** -/
theorem Q_rsqrt64_accurate {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary64) :
    Q_rsqrt64 x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (18 / 10000)) := by
  wp_step using q64_init hx hlo hhi; intro x2 y0v hx2 hy0 h0; dsimp only [newtonSteps]
  exact q64_step hx2 hy0 hlo hhi h0 q64_err1 fun _ y1v hy1 h1 => ⟨y1v, hy1, h1⟩

/-- **Main Theorem 2 (FP64 `Q_rsqrt64_2`, 2 Newton-Raphson steps, `< 5 × 10^-6 < 10^-5`).** -/
theorem Q_rsqrt64_2_accurate {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary64) :
    Q_rsqrt64_2 x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (5 / 1000000)) := by
  wp_step using q64_init hx hlo hhi; intro x2 y0v hx2 hy0 h0; dsimp only [newtonSteps]
  wp_step using q64_step hx2 hy0 hlo hhi h0 q64_err1; intro y1 y1v hy1 h1
  exact q64_step hx2 hy1 hlo hhi h1 q64_err2 fun _ y2v hy2 h2 => ⟨y2v, hy2, h2⟩

/-- **Bonus Theorem 3 (FP64 `Q_rsqrt64_3`, 3 Newton-Raphson steps, `< 4 × 10^-11`).** -/
theorem Q_rsqrt64_3_accurate {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary64) :
    Q_rsqrt64_3 x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (4 / 100000000000)) := by
  wp_step using q64_init hx hlo hhi; intro x2 y0v hx2 hy0 h0; dsimp only [newtonSteps]
  wp_step using q64_step hx2 hy0 hlo hhi h0 q64_err1; intro y1 y1v hy1 h1
  wp_step using q64_step hx2 hy1 hlo hhi h1 q64_err2; intro y2 y2v hy2 h2
  exact q64_step hx2 hy2 hlo hhi h2 q64_err3 fun _ y3v hy3 h3 => ⟨y3v, hy3, h3⟩

/-- **Bonus Theorem 4 (FP64 `Q_rsqrt64_4`, 4 Newton-Raphson steps, `< 1.4 × 10^-15`).** -/
theorem Q_rsqrt64_4_accurate {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary64) :
    Q_rsqrt64_4 x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (14 / 10000000000000000)) := by
  wp_step using q64_init hx hlo hhi; intro x2 y0v hx2 hy0 h0; dsimp only [newtonSteps]
  wp_step using q64_step hx2 hy0 hlo hhi h0 q64_err1; intro y1 y1v hy1 h1
  wp_step using q64_step hx2 hy1 hlo hhi h1 q64_err2; intro y2 y2v hy2 h2
  wp_step using q64_step hx2 hy2 hlo hhi h2 q64_err3; intro y3 y3v hy3 h3
  exact q64_step hx2 hy3 hlo hhi h3 q64_err4 fun _ y4v hy4 h4 => ⟨y4v, hy4, h4⟩

private theorem right_hhi_max {xv : Rat} (hhi : xv ≤ (2 : Rat) ^ (1021 : Int)) :
    xv ≤ maxFinite Format.binary64 :=
  Rat.le_trans hhi (Rat.le_trans (rat_zpow_mono (by decide)) (two_pow_emax_le_maxFinite Format.binary64))

/-- **Right-Associated FP64 Variant (1 step, `< 0.18% < 0.2%`, on `[2^-1021, 2^1021]`).** -/
theorem Q_rsqrt64_right_accurate {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv)
    (hhi : xv ≤ (2 : Rat) ^ (1021 : Int)) :
    Q_rsqrt64_right x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (18 / 10000)) := by
  wp_step using q64_init hx hlo (right_hhi_max hhi); intro x2 y0v hx2 hy0 h0; dsimp only [newtonStepsRight]
  exact q64_step_right hx2 hy0 hlo hhi h0 q64_err1 fun _ y1v hy1 h1 => ⟨y1v, hy1, h1⟩

/-- **Right-Associated FP64 Variant (2 steps, `< 5 × 10^-6 < 10^-5`, on `[2^-1021, 2^1021]`).** -/
theorem Q_rsqrt64_right_2_accurate {x : F64} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary64 ≤ xv)
    (hhi : xv ≤ (2 : Rat) ^ (1021 : Int)) :
    Q_rsqrt64_right_2 x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (5 / 1000000)) := by
  wp_step using q64_init hx hlo (right_hhi_max hhi); intro x2 y0v hx2 hy0 h0; dsimp only [newtonStepsRight]
  wp_step using q64_step_right hx2 hy0 hlo hhi h0 q64_err1; intro y1 y1v hy1 h1
  exact q64_step_right hx2 hy1 hlo hhi h1 q64_err2 fun _ y2v hy2 h2 => ⟨y2v, hy2, h2⟩

end QuakeRsqrt.FP64
