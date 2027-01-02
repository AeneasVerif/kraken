/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.Examples.QuakeRsqrt.Core
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# QuakeRsqrt.FP32: Machine-Checked Proof of Quake III Arena `Q_rsqrt` (`0x5f3759df`)

Faithful `NondetNormalFloat` WP transcription and accuracy proofs for Quake III Arena `Q_rsqrt`
across all 6 IEEE 754 rounding modes, both tininess rules, and all MXCSR/FPCR FTZ/DAZ states:
- `Q_rsqrt_accurate` (`≤ 0.18%`), `Q_rsqrt_accurate_002` (`≤ 0.2%`), `Q_rsqrt_2_accurate`
  (`≤ 6 × 10^-6`) on `2 * minNormal binary32 ≤ xv ≤ maxFinite binary32`.
- `Q_rsqrt_right_accurate` (`≤ 0.18%`) on `2^-125 ≤ xv ≤ 2^125`.
-/

namespace QuakeRsqrt.FP32

open Float.Model
open NondetFloatCore hiding Format
open NondetNormalFloat
open QuakeRsqrt

/-- The iconic Quake III Arena magic constant `0x5f3759df`. -/
def quakeMagic32 : BitVec Format.binary32.numBits := 0x5f3759df#32

/-- Exact FP32 `0.5f` (`0x3f000000`). -/
def half32 : F32 := ⟨0x3f000000#32⟩

/-- Exact FP32 `1.5f` (`0x3fc00000`). -/
def threeHalfs32 : F32 := ⟨0x3fc00000#32⟩

theorem half32_eq : half32 = halfBits Format.binary32 := by decide
theorem threeHalfs32_eq : threeHalfs32 = threeHalfsBits Format.binary32 := by decide

/-- Faithful WP transcription of Quake III Arena `Q_rsqrt` (1 Newton-Raphson step, exact C
left-associative evaluation order `y * (1.5f - ((x2 * y) * y))`). -/
def Q_rsqrt (x : F32) : WP F32 := fun Q =>
  mul x half32 fun x2 =>
    let y0 : F32 := bitHack quakeMagic32 x
    newtonStep x2 threeHalfs32 y0 Q

/-- Quake III Arena `Q_rsqrt` with 2 Newton-Raphson iterations. -/
def Q_rsqrt_2 (x : F32) : WP F32 := fun Q =>
  mul x half32 fun x2 =>
    let y0 : F32 := bitHack quakeMagic32 x
    newtonSteps x2 threeHalfs32 2 y0 Q

/-- Right-associated variant `y0 * (1.5f - (x2 * (y0 * y0)))` (1 Newton-Raphson step). -/
def Q_rsqrt_right (x : F32) : WP F32 := fun Q =>
  mul x half32 fun x2 =>
    let y0 : F32 := bitHack quakeMagic32 x
    newtonStepRight x2 threeHalfs32 y0 Q

private theorem unitUlp_f32 : unitUlp Format.binary32 = 1 / 8388608 := by
  change (2 : Rat) ^ (-23 : Int) = 1 / 8388608
  rw [Rat.zpow_neg, show (2 : Rat) ^ (23 : Int) = 8388608 by decide]; grind

private theorem threeHalfs32_normVal? : threeHalfs32.normVal? = some (.fin false (3 / 2)) :=
  threeHalfs32_eq ▸ threeHalfsBits_normVal? Format.binary32 (by decide) (by decide)

/-- Initial bit-hack accuracy for `0x5f3759df#32`: relative error `≤ 344 / 10000` (`3.44%`). -/
theorem Q_rsqrt_init_acc {x : F32} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv)) (hxpos : 0 < xv) :
    ∃ y0v : Rat,
      (bitHack quakeMagic32 x).normVal? = some (.fin false y0v) ∧
      RelAcc xv y0v (344 / 10000) := by
  obtain ⟨y0v, hy0, hy0_pos, hlo, hhi⟩ := bitHack_bounds (f := Format.binary32)
    (by decide) (by decide) quakeMagic32 (by decide) (by decide) hx hxpos
  rw [show ((quakeMagic32.toNat % 2 ^ Format.binary32.mantissaBitsWithoutImplicit : Nat) : Rat) /
      ((2 ^ Format.binary32.mantissaBitsWithoutImplicit : Nat) : Rat) = 3627487 / 8388608 by
      rw [show quakeMagic32.toNat % 2 ^ Format.binary32.mantissaBitsWithoutImplicit = 3627487 by decide,
        show 2 ^ Format.binary32.mantissaBitsWithoutImplicit = 8388608 by decide]; rfl] at hlo hhi
  rw [unitUlp_f32] at hhi
  exact ⟨y0v, hy0, hy0_pos,
    Rat.le_trans (by unfold bitHackGMin; simp only [min]; split <;> split <;> grind) hlo,
    Rat.le_trans hhi (by unfold bitHackGMax; simp only [max]; split <;> split <;> grind)⟩

private theorem q32_init {x : F32} {xv : Rat} {K : F32 → Prop}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary32 ≤ xv) (hhi : xv ≤ maxFinite Format.binary32)
    (hK : ∀ x2 y0v, x2.normVal? = some (.fin false (xv / 2)) →
      (bitHack quakeMagic32 x).normVal? = some (.fin false y0v) →
      RelAcc xv y0v (344 / 10000) → K x2) :
    mul x half32 K := by
  rw [half32_eq]
  wp_step using mul_half_exact (f := Format.binary32) (by decide) hx hlo hhi
  intro x2 hx2
  obtain ⟨y0v, hy0, hacc0⟩ := Q_rsqrt_init_acc hx (by have := minNormal_pos Format.binary32; grind)
  exact hK x2 y0v hx2 hy0 hacc0

private def ErrStep32 (ε ε' : Rat) : Prop :=
  0 ≤ ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ newtonNextErr (unitUlp Format.binary32) ε ∧
    newtonNextErr (unitUlp Format.binary32) ε ≤ ε' ∧ ε' ≤ 1

private theorem q32_step {x2 y : F32} {xv yv ε ε' : Rat} {Q : F32 → Prop}
    (hx2 : x2.normVal? = some (.fin false (xv / 2)))
    (hy : y.normVal? = some (.fin false yv))
    (hlo : 2 * minNormal Format.binary32 ≤ xv) (hhi : xv ≤ maxFinite Format.binary32)
    (hacc : RelAcc xv yv ε) (hε : ErrStep32 ε ε')
    (hQ : ∀ y1 y1v, y1.normVal? = some (.fin false y1v) → RelAcc xv y1v ε' → Q y1) :
    newtonStep x2 threeHalfs32 y Q :=
  newtonStep_contract (f := Format.binary32) (by decide) (by decide)
    hx2 threeHalfs32_normVal? hy hlo hhi hε.1 hε.2.1 hacc fun y1 y1v hy1 h1 =>
      hQ y1 y1v hy1 (h1.mono hε.2.2.1 hε.2.2.2.1 hε.2.2.2.2)

private theorem q32_err1 : ErrStep32 (344 / 10000) (18 / 10000) := by
  unfold ErrStep32 newtonNextErr; rw [unitUlp_f32]; refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem q32_err2 : ErrStep32 (18 / 10000) (6 / 1000000) := by
  unfold ErrStep32 newtonNextErr; rw [unitUlp_f32]; refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- **Main Theorem (Quake III Arena FP32 `Q_rsqrt`, 1 Newton step, `< 0.18%` relative error).** -/
theorem Q_rsqrt_accurate {x : F32} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary32 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary32) :
    Q_rsqrt x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (18 / 10000)) := by
  wp_step using q32_init hx hlo hhi
  exact fun _ _ hx2 hy0 h0 => q32_step hx2 hy0 hlo hhi h0 q32_err1 fun _ y1v hy1 h1 => ⟨y1v, hy1, h1⟩

/-- Corollary with clean `< 0.2%` (`2 / 1000`) relative error bound. -/
theorem Q_rsqrt_accurate_002 {x : F32} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary32 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary32) :
    Q_rsqrt x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (2 / 1000)) := by
  have hmono : ∀ {P Q : F32 → Prop}, (∀ y, P y → Q y) → Q_rsqrt x P → Q_rsqrt x Q := by wp_mono
  exact hmono (fun _ ⟨yv, hy, hacc⟩ => ⟨yv, hy, hacc.mono (by grind) (by grind) (by grind)⟩)
    (Q_rsqrt_accurate hx hlo hhi)

/-- **2-Iteration Quake III FP32 Theorem (`≤ 6 × 10^-6 < 10^-5` relative error).** -/
theorem Q_rsqrt_2_accurate {x : F32} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary32 ≤ xv)
    (hhi : xv ≤ maxFinite Format.binary32) :
    Q_rsqrt_2 x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (6 / 1000000)) := by
  wp_step using q32_init hx hlo hhi; intro x2 y0v hx2 hy0 h0; dsimp only [newtonSteps]
  wp_step using q32_step hx2 hy0 hlo hhi h0 q32_err1; intro y1 y1v hy1 h1
  exact q32_step hx2 hy1 hlo hhi h1 q32_err2 fun _ y2v hy2 h2 => ⟨y2v, hy2, h2⟩

/-- **Right-Associated Variant Theorem (`y0 * (1.5f - (x2 * (y0 * y0)))`, `< 0.18%` on `[2^-125, 2^125]`).** -/
theorem Q_rsqrt_right_accurate {x : F32} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal Format.binary32 ≤ xv)
    (hhi : xv ≤ (2 : Rat) ^ (125 : Int)) :
    Q_rsqrt_right x (fun y => ∃ yv : Rat,
      y.normVal? = some (.fin false yv) ∧ RelAcc xv yv (18 / 10000)) := by
  have hhi_max : xv ≤ maxFinite Format.binary32 :=
    Rat.le_trans hhi (Rat.le_trans (rat_zpow_mono (by decide)) (two_pow_emax_le_maxFinite Format.binary32))
  wp_step using q32_init hx hlo hhi_max; intro x2 y0v hx2 hy0 h0
  exact newtonStepRight_contract (f := Format.binary32) (by decide) (by decide)
    hx2 threeHalfs32_normVal? hy0 hlo hhi q32_err1.1 q32_err1.2.1 h0 fun _ y1v hy1 h1 =>
      ⟨y1v, hy1, h1.mono q32_err1.2.2.1 q32_err1.2.2.2.1 q32_err1.2.2.2.2⟩

end QuakeRsqrt.FP32
