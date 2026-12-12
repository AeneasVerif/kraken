/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proof for `ca_root_of_unity` (`Flint/Proofs/CaSqrtUnity.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fn 44 (`ca_root_of_unity`) of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure Cyclotomic & Trigonometric Soundness Lemmas -/

theorem caRoot_exp_add_two_pi_int (hT : CaTransLaws) (θ : CReal) (k : Int) :
    caComplexExp (0, θ + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) =
      caComplexExp (0, θ) := by
  have h1 : (0, θ + CReal.ofRat (k : Rat) * (CReal.ofRat 2 * cPi)) =
      CComplex.cAdd (0, θ) (CComplex.cMul (CReal.ofRat (k : Rat), 0) (0, CReal.ofRat 2 * cPi)) := by
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  rw [h1, hT.caComplexExp_add, hT.caComplexExp_mul_int]
  have h2pi : caComplexExp (0, CReal.ofRat 2 * cPi) = (1, 0) := by
    unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, hT.cSin_cCos_two_pi.1, hT.cSin_cCos_two_pi.2]
    apply CComplex.ext <;> dsimp only <;> grind
  rw [h2pi]
  have hpow1 : ∀ n : Nat, caComplexPow ((1 : CReal), (0 : CReal)) n = (1, 0) := fun n => by
    induction n with
    | zero => rfl
    | succ t iht => simp only [caComplexPow, iht, one_cMul_pair]
  have hinv1 : caComplexInv ((1 : CReal), (0 : CReal)) = (1, 0) := by
    rw [caComplexInv_eq]; unfold CComplex.cInv CComplex.normSq
    apply CComplex.ext <;> dsimp only <;> grind
  have hz1 : caComplexZPow ((1 : CReal), (0 : CReal)) k = (1, 0) := by
    unfold caComplexZPow; split <;> simp only [hpow1, hinv1]
  rw [hz1, cMul_one_pair]

private theorem caRoot_half_pi_lt_pi (hT : CaTransLaws) : CReal.ofRat (1 / 2) * cPi < cPi := by
  have hp2 : (0 : CReal) < CReal.ofRat (1 / 2) * cPi :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 2)).mpr (by grind)) hT.cPi_pos
  have hsum : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by
    rw [← CReal.add_mul, ← CReal.ofRat_add, show (1 / 2 : Rat) + 1 / 2 = 1 by grind,
      CReal.ofRat_one, CReal.one_mul]
  exact ⟨by grind, fun heq => hp2.2 (by grind)⟩

private theorem caRoot_cos_pos_of_pos_lt_half_pi (hT : CaTransLaws) {θ : CReal}
    (h0 : (0 : CReal) < θ) (hlt : θ < CReal.ofRat (1 / 2) * cPi) : (0 : CReal) < cCos θ := by
  have hsub : cSin (CReal.ofRat (1 / 2) * cPi - θ) = cCos θ := by
    have ha := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (-θ)
    rw [← CReal.sub_eq_add_neg, hT.cSin_neg, hT.cCos_neg,
      hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2] at ha
    grind
  rw [← hsub]
  refine hT.cSin_pos_of_pos_lt_pi _ ?_ ?_
  · exact ⟨by grind, fun heq => hlt.2 (by grind)⟩
  · have hpi := hT.cPi_pos
    have hlt2 : CReal.ofRat (1 / 2) * cPi < cPi := by
      have : CReal.ofRat (1 / 2) * cPi + CReal.ofRat (1 / 2) * cPi = cPi := by grind
      have hp2 : (0 : CReal) < CReal.ofRat (1 / 2) * cPi :=
        cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 2)).mpr (by grind)) hpi
      exact ⟨by grind, fun heq => hp2.2 (by grind)⟩
    exact ⟨by grind, fun heq => h0.2 (by grind)⟩

private theorem caRoot_cos_sin_third_pi (hT : CaTransLaws) :
    cCos (CReal.ofRat (1 / 3) * cPi) = CReal.ofRat (1 / 2) ∧
    cSin (CReal.ofRat (1 / 3) * cPi) = cSqrt (CReal.ofRat 3) / CReal.ofRat 2 := by
  let α := CReal.ofRat (1 / 3) * cPi
  have hpi := hT.cPi_pos
  have hα0 : (0 : CReal) < α :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 3)).mpr (by grind)) hpi
  have hαHalf : α < CReal.ofRat (1 / 2) * cPi := by
    have h16 : (0 : CReal) < CReal.ofRat (1 / 6) * cPi :=
      cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 6)).mpr (by grind)) hpi
    have hsum : α + CReal.ofRat (1 / 6) * cPi = CReal.ofRat (1 / 2) * cPi := by
      dsimp only [α]; rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1; grind
    exact ⟨by grind, fun heq => h16.2 (by grind)⟩
  have hαPi : α < cPi := by
    have h23 : (0 : CReal) < CReal.ofRat (2 / 3) * cPi :=
      cReal_mul_pos ((cReal_ofRat_lt_iff 0 (2 / 3)).mpr (by grind)) hpi
    have hsum : α + CReal.ofRat (2 / 3) * cPi = cPi := by
      dsimp only [α]; rw [← CReal.add_mul, ← CReal.ofRat_add]
      have : (1 / 3 : Rat) + 2 / 3 = 1 := by grind
      rw [this, CReal.ofRat_one, CReal.one_mul]
    exact ⟨by grind, fun heq => h23.2 (by grind)⟩
  have hcPos : (0 : CReal) < cCos α := caRoot_cos_pos_of_pos_lt_half_pi hT hα0 hαHalf
  have hsPos : (0 : CReal) < cSin α := hT.cSin_pos_of_pos_lt_pi α hα0 hαPi
  have h2 := hT.cSin_cCos_add α α
  have h3 := (hT.cSin_cCos_add (α + α) α).2
  have h3α : (α + α) + α = cPi := by
    dsimp only [α]
    have : (1 / 3 : Rat) + (1 / 3) + (1 / 3) = 1 := by grind
    calc
      (CReal.ofRat (1 / 3) * cPi + CReal.ofRat (1 / 3) * cPi) + CReal.ofRat (1 / 3) * cPi
          = ((CReal.ofRat (1 / 3) + CReal.ofRat (1 / 3)) + CReal.ofRat (1 / 3)) * cPi := by grind
      _ = CReal.ofRat ((1 / 3 : Rat) + 1 / 3 + 1 / 3) * cPi := by
            rw [← CReal.ofRat_add, ← CReal.ofRat_add]
      _ = cPi := by rw [this, CReal.ofRat_one, CReal.one_mul]
  rw [h3α, hT.cSin_cCos_pi.2, h2.1, h2.2] at h3
  have hpy := hT.cSin_sq_add_cCos_sq α
  have hfac : (CReal.ofRat 2 * cCos α - 1) * (CReal.ofRat 2 * cCos α - 1) * (cCos α + 1) = 0 := by
    have hs2 : cSin α * cSin α = 1 - cCos α * cCos α := by grind
    have h4 : CReal.ofRat 4 * (cCos α * cCos α * cCos α) - CReal.ofRat 3 * cCos α + 1 = 0 := by
      have : CReal.ofRat 2 * cCos α * (cSin α * cSin α) =
          CReal.ofRat 2 * cCos α * (1 - cCos α * cCos α) := by rw [hs2]
      grind
    grind
  have hc1Ne : cCos α + 1 ≠ 0 := by
    have h01 : (0 : CReal) < 1 := (cReal_ofRat_lt_iff 0 1).mpr (by decide)
    intro h0; exact h01.2 (by grind)
  have hcEq : cCos α = CReal.ofRat (1 / 2) := by
    have hsq0 : (CReal.ofRat 2 * cCos α - 1) * (CReal.ofRat 2 * cCos α - 1) = 0 := by grind
    have hlin : CReal.ofRat 2 * cCos α - 1 = 0 := by grind
    grind
  have hsEq : cSin α = cSqrt (CReal.ofRat 3) / CReal.ofRat 2 := by
    have h2nn : (0 : CReal) ≤ CReal.ofRat 2 := (CReal.ofRat_le_iff 0 2).mpr (by decide)
    have h2pos : (0 : CReal) < CReal.ofRat 2 := (cReal_ofRat_lt_iff 0 2).mpr (by decide)
    have hrnn : 0 ≤ cSqrt (CReal.ofRat 3) / CReal.ofRat 2 := by
      rw [CReal.div_eq_mul_inv]
      exact CReal.mul_nonneg (cSqrt_nonneg _)
        ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat 2)).mpr h2pos).1
    apply CReal.eq_of_sq_eq hsPos.1 hrnn
    have hs3 : cSqrt (CReal.ofRat 3) * cSqrt (CReal.ofRat 3) = CReal.ofRat 3 :=
      cSqrt_mul_self ((CReal.ofRat_le_iff 0 3).mpr (by decide))
    have hsqL : cSin α * cSin α = CReal.ofRat (3 / 4) := by
      rw [hcEq] at hpy; grind
    have hsqR : (cSqrt (CReal.ofRat 3) / CReal.ofRat 2) *
        (cSqrt (CReal.ofRat 3) / CReal.ofRat 2) = CReal.ofRat (3 / 4) := by
      have : (cSqrt (CReal.ofRat 3) / CReal.ofRat 2) *
          (cSqrt (CReal.ofRat 3) / CReal.ofRat 2) =
          (cSqrt (CReal.ofRat 3) * cSqrt (CReal.ofRat 3)) /
          (CReal.ofRat 2 * CReal.ofRat 2) := by grind
      rw [this, hs3]; grind
    rw [hsqL, hsqR]
  exact ⟨hcEq, hsEq⟩

private theorem caRoot_cos_sin_quarter_pi (hT : CaTransLaws) :
    cCos (CReal.ofRat (1 / 4) * cPi) = 1 / cSqrt (CReal.ofRat 2) ∧
    cSin (CReal.ofRat (1 / 4) * cPi) = 1 / cSqrt (CReal.ofRat 2) := by
  let β := CReal.ofRat (1 / 4) * cPi
  have hpi := hT.cPi_pos
  have hβ0 : (0 : CReal) < β :=
    cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 4)).mpr (by grind)) hpi
  have hβHalf : β < CReal.ofRat (1 / 2) * cPi := by
    have hsum : β + β = CReal.ofRat (1 / 2) * cPi := by
      dsimp only [β]; rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1; grind
    exact ⟨by grind, fun heq => hβ0.2 (by grind)⟩
  have hβPi : β < cPi := by
    have h34 : (0 : CReal) < CReal.ofRat (3 / 4) * cPi :=
      cReal_mul_pos ((cReal_ofRat_lt_iff 0 (3 / 4)).mpr (by grind)) hpi
    have hsum : β + CReal.ofRat (3 / 4) * cPi = cPi := by
      dsimp only [β]; rw [← CReal.add_mul, ← CReal.ofRat_add]
      have : (1 / 4 : Rat) + 3 / 4 = 1 := by grind
      rw [this, CReal.ofRat_one, CReal.one_mul]
    exact ⟨by grind, fun heq => h34.2 (by grind)⟩
  have hcPos := caRoot_cos_pos_of_pos_lt_half_pi hT hβ0 hβHalf
  have hsPos := hT.cSin_pos_of_pos_lt_pi β hβ0 hβPi
  have h2 := (hT.cSin_cCos_add β β).2
  rw [show β + β = CReal.ofRat (1 / 2) * cPi by
    dsimp only [β]; rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1; grind,
    hT.cSin_cCos_half_pi.2] at h2
  have hpy := hT.cSin_sq_add_cCos_sq β
  have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = CReal.ofRat 2 :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 2).mpr (by decide))
  have hs2Pos : (0 : CReal) < cSqrt (CReal.ofRat 2) := by
    refine ⟨cSqrt_nonneg _, fun h0 => ?_⟩
    have h2p : (0 : CReal) < CReal.ofRat 2 := (cReal_ofRat_lt_iff 0 2).mpr (by decide)
    rw [← h0, CReal.zero_mul] at hs2; exact h2p.2 hs2
  have hrnn : 0 ≤ 1 / cSqrt (CReal.ofRat 2) := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]
    exact ((Lean.Grind.Field.IsOrdered.inv_pos_iff (a := cSqrt (CReal.ofRat 2))).mpr hs2Pos).1
  have hsqR : (1 / cSqrt (CReal.ofRat 2)) * (1 / cSqrt (CReal.ofRat 2)) = CReal.ofRat (1 / 2) := by
    have : (1 / cSqrt (CReal.ofRat 2)) * (1 / cSqrt (CReal.ofRat 2)) =
        1 / (cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2)) := by grind
    rw [this, hs2]; grind
  exact ⟨CReal.eq_of_sq_eq hcPos.1 hrnn (by rw [hsqR]; grind),
    CReal.eq_of_sq_eq hsPos.1 hrnn (by rw [hsqR]; grind)⟩

private theorem caRoot_cos_sin_sixth_pi (hT : CaTransLaws) :
    cCos (CReal.ofRat (1 / 6) * cPi) = cSqrt (CReal.ofRat 3) / CReal.ofRat 2 ∧
    cSin (CReal.ofRat (1 / 6) * cPi) = CReal.ofRat (1 / 2) := by
  have h3 := caRoot_cos_sin_third_pi hT
  have hsub : CReal.ofRat (1 / 6) * cPi =
      CReal.ofRat (1 / 2) * cPi + (-(CReal.ofRat (1 / 3) * cPi)) := by
    have : (1 / 2 : Rat) + (-(1 / 3 : Rat)) = 1 / 6 := by grind
    calc
      CReal.ofRat (1 / 6) * cPi = CReal.ofRat ((1 / 2 : Rat) + (-(1 / 3 : Rat))) * cPi := by
        rw [this]
      _ = (CReal.ofRat (1 / 2) + (-CReal.ofRat (1 / 3))) * cPi := by
        rw [CReal.ofRat_add, CReal.ofRat_neg]
      _ = _ := by grind
  rw [hsub]
  have ha := hT.cSin_cCos_add (CReal.ofRat (1 / 2) * cPi) (-(CReal.ofRat (1 / 3) * cPi))
  rw [hT.cSin_neg, hT.cCos_neg, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2, h3.1, h3.2] at ha
  exact ⟨by grind, by grind⟩

private theorem caRoot_exact_q36 (hT : CaTransLaws) {p q : Nat}
    (hq : q = 3 ∨ q = 6) (hp : p < q) (hgcd : Nat.gcd p q = 1) :
    let p6 := if q = 3 then 2 * p else p
    let reS : Int := if p6 = 1 ∨ p6 = 5 then 1 else -1
    let imS : Int := if p6 = 1 ∨ p6 = 2 then 1 else -1
    caComplexDiv
      (CComplex.cAdd
        (CComplex.cMul (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1))
          (CReal.ofRat (imS : Rat), 0))
        (CReal.ofRat (reS : Rat), 0))
      (CReal.ofRat 2, 0) =
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi) := by
  intro p6 reS imS
  have h2nz : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind
  rw [cComplex_cDiv_eq_iff h2nz]
  have h3 := caRoot_cos_sin_third_pi hT
  have hpi := hT.cSin_cCos_pi
  have h2pi := hT.cSin_cCos_two_pi
  have hp6 : (q = 3 ∧ p = 1) ∨ (q = 3 ∧ p = 2) ∨ (q = 6 ∧ p = 1) ∨ (q = 6 ∧ p = 5) := by
    rcases hq with rfl | rfl
    · have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp at hgcd
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hgcd
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact absurd hgcd (by decide)
      · exact absurd hgcd (by decide)
      · exact absurd hgcd (by decide)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rcases hp6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- q = 3, p = 1: 2/3 pi = pi - 1/3 pi
    have hre : reS = -1 := by decide
    have him : imS = 1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((1 : Nat) : Rat) / ((3 : Nat) : Rat)) = 1 + (-(1 / 3 : Rat)) by
        grind,
      CReal.ofRat_add, CReal.ofRat_one, CReal.ofRat_neg, CReal.add_mul, CReal.one_mul,
        CReal.one_mul, CReal.neg_mul]
    have ha := hT.cSin_cCos_add cPi (-(CReal.ofRat (1 / 3) * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, hpi.1, hpi.2, h3.1, h3.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · -- q = 3, p = 2: 4/3 pi = pi + 1/3 pi
    have hre : reS = -1 := by decide
    have him : imS = -1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((2 : Nat) : Rat) / ((3 : Nat) : Rat)) = 1 + (1 / 3 : Rat) by grind,
      CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul, CReal.one_mul]
    have ha := hT.cSin_cCos_add cPi (CReal.ofRat (1 / 3) * cPi)
    rw [hpi.1, hpi.2, h3.1, h3.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · -- q = 6, p = 1: 1/3 pi
    have hre : reS = 1 := by decide
    have him : imS = 1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((1 : Nat) : Rat) / ((6 : Nat) : Rat)) = 1 / 3 by grind, h3.1, h3.2]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · -- q = 6, p = 5: 5/3 pi = 2 pi - 1/3 pi
    have hre : reS = 1 := by decide
    have him : imS = -1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((5 : Nat) : Rat) / ((6 : Nat) : Rat)) = 2 + (-(1 / 3 : Rat)) by
        grind,
      CReal.ofRat_add, CReal.ofRat_neg, CReal.add_mul, CReal.neg_mul]
    have ha := hT.cSin_cCos_add (CReal.ofRat 2 * cPi) (-(CReal.ofRat (1 / 3) * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, h2pi.1, h2pi.2, h3.1, h3.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem caRoot_exact_q8 (hT : CaTransLaws) {p : Nat}
    (hp : p < 8) (hgcd : Nat.gcd p 8 = 1) :
    let reS : Int := if p = 1 ∨ p = 7 then 1 else -1
    let imS : Int := if p = 1 ∨ p = 3 then 1 else -1
    caComplexDiv
      (CComplex.cAdd (CComplex.cMul (0, 1) (CReal.ofRat (imS : Rat), 0))
        (CReal.ofRat (reS : Rat), 0))
      (cSqrt (CReal.ofRat 2), 0) =
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (8 : Rat)) * cPi) := by
  intro reS imS
  have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = CReal.ofRat 2 :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 2).mpr (by decide))
  have hs2Ne : cSqrt (CReal.ofRat 2) ≠ 0 := fun h0 => by
    have h2p : (0 : CReal) < CReal.ofRat 2 := (cReal_ofRat_lt_iff 0 2).mpr (by decide)
    rw [h0, CReal.zero_mul] at hs2; exact h2p.2 hs2
  have hs2CNe : (cSqrt (CReal.ofRat 2), (0 : CReal)) ≠ (0, 0) := fun h =>
    hs2Ne (congrArg Prod.fst h)
  rw [cComplex_cDiv_eq_iff hs2CNe]
  have h4 := caRoot_cos_sin_quarter_pi hT
  have hpi := hT.cSin_cCos_pi
  have h2pi := hT.cSin_cCos_two_pi
  have hp8 : p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hgcd
    · exact Or.inl rfl
    · exact absurd hgcd (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hgcd (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hgcd (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hp8 with rfl | rfl | rfl | rfl
  · have hre : reS = 1 := by decide
    have him : imS = 1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((1 : Nat) : Rat) / (8 : Rat)) = 1 / 4 by grind, h4.1, h4.2]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · have hre : reS = -1 := by decide
    have him : imS = 1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((3 : Nat) : Rat) / (8 : Rat)) = 1 + (-(1 / 4 : Rat)) by grind,
      CReal.ofRat_add, CReal.ofRat_one, CReal.ofRat_neg, CReal.add_mul, CReal.one_mul,
        CReal.one_mul, CReal.neg_mul]
    have ha := hT.cSin_cCos_add cPi (-(CReal.ofRat (1 / 4) * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, hpi.1, hpi.2, h4.1, h4.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · have hre : reS = -1 := by decide
    have him : imS = -1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((5 : Nat) : Rat) / (8 : Rat)) = 1 + (1 / 4 : Rat) by grind,
      CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul, CReal.one_mul]
    have ha := hT.cSin_cCos_add cPi (CReal.ofRat (1 / 4) * cPi)
    rw [hpi.1, hpi.2, h4.1, h4.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · have hre : reS = 1 := by decide
    have him : imS = -1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((7 : Nat) : Rat) / (8 : Rat)) = 2 + (-(1 / 4 : Rat)) by grind,
      CReal.ofRat_add, CReal.ofRat_neg, CReal.add_mul, CReal.neg_mul]
    have ha := hT.cSin_cCos_add (CReal.ofRat 2 * cPi) (-(CReal.ofRat (1 / 4) * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, h2pi.1, h2pi.2, h4.1, h4.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem caRoot_exact_q12 (hT : CaTransLaws) {p : Nat}
    (hp : p < 12) (hgcd : Nat.gcd p 12 = 1) :
    let reS : Int := if p = 1 ∨ p = 11 then 1 else -1
    let imS : Int := if p = 1 ∨ p = 5 then 1 else -1
    caComplexDiv
      (CComplex.cAdd
        (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (CReal.ofRat (reS : Rat), 0))
        (CComplex.cMul (0, 1) (CReal.ofRat (imS : Rat), 0)))
      (CReal.ofRat 2, 0) =
    caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (12 : Rat)) * cPi) := by
  intro reS imS
  have h2nz : (CReal.ofRat 2, (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 2) (q := 0)).mp (congrArg Prod.fst h); grind
  rw [cComplex_cDiv_eq_iff h2nz]
  have h6 := caRoot_cos_sin_sixth_pi hT
  have hpi := hT.cSin_cCos_pi
  have h2pi := hT.cSin_cCos_two_pi
  have hp12 : p = 1 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
        p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hgcd
    · exact Or.inl rfl
    · exact absurd hgcd (by decide)
    · exact absurd hgcd (by decide)
    · exact absurd hgcd (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hgcd (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hgcd (by decide)
    · exact absurd hgcd (by decide)
    · exact absurd hgcd (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hp12 with rfl | rfl | rfl | rfl
  · have hre : reS = 1 := by decide
    have him : imS = 1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((1 : Nat) : Rat) / (12 : Rat)) = 1 / 6 by grind, h6.1, h6.2]
    apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · have hre : reS = -1 := by decide
    have him : imS = 1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((5 : Nat) : Rat) / (12 : Rat)) = 1 + (-(1 / 6 : Rat)) by grind,
      CReal.ofRat_add, CReal.ofRat_one, CReal.ofRat_neg, CReal.add_mul, CReal.one_mul,
        CReal.one_mul, CReal.neg_mul]
    have ha := hT.cSin_cCos_add cPi (-(CReal.ofRat (1 / 6) * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, hpi.1, hpi.2, h6.1, h6.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · have hre : reS = -1 := by decide
    have him : imS = -1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((7 : Nat) : Rat) / (12 : Rat)) = 1 + (1 / 6 : Rat) by grind,
      CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul, CReal.one_mul]
    have ha := hT.cSin_cCos_add cPi (CReal.ofRat (1 / 6) * cPi)
    rw [hpi.1, hpi.2, h6.1, h6.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind
  · have hre : reS = 1 := by decide
    have him : imS = -1 := by decide
    rw [hre, him]; unfold caComplexExp; dsimp only
    rw [hT.cExp_zero, show (2 * ((11 : Nat) : Rat) / (12 : Rat)) = 2 + (-(1 / 6 : Rat)) by grind,
      CReal.ofRat_add, CReal.ofRat_neg, CReal.add_mul, CReal.neg_mul]
    have ha := hT.cSin_cCos_add (CReal.ofRat 2 * cPi) (-(CReal.ofRat (1 / 6) * cPi))
    rw [hT.cSin_neg, hT.cCos_neg, h2pi.1, h2pi.2, h6.1, h6.2] at ha
    rw [ha.1, ha.2]; apply CComplex.ext <;> dsimp only [CComplex.cAdd, CComplex.cMul] <;> grind

private theorem caRoot_sin_doubling (hT : CaTransLaws) :
    ∀ (n : Nat) (x : CReal), (0 : CReal) < x →
      CReal.ofRat ((2 ^ n : Nat) : Rat) * x ≤ CReal.ofRat (1 / 2) * cPi →
      cSin (CReal.ofRat ((2 ^ n : Nat) : Rat) * x) ≤
        CReal.ofRat ((2 ^ n : Nat) : Rat) * cSin x := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    simp only [Nat.pow_zero, show ((1 : Nat) : Rat) = 1 from rfl, CReal.ofRat_one, CReal.one_mul]
    exact CReal.le_refl _
  | succ k ih =>
    intro x hx0 hle
    have hpow_eq : ((2 ^ (k + 1) : Nat) : Rat) = 2 * ((2 ^ k : Nat) : Rat) := by
      rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]; rfl
    have h2k_pos : (0 : CReal) < CReal.ofRat ((2 ^ k : Nat) : Rat) :=
      (cReal_ofRat_lt_iff 0 _).mpr (Rat.natCast_pos.mpr (Nat.two_pow_pos k))
    let y := CReal.ofRat ((2 ^ k : Nat) : Rat) * x
    have hy_pos : (0 : CReal) < y := cReal_mul_pos h2k_pos hx0
    have h2y_le : y + y ≤ CReal.ofRat (1 / 2) * cPi := by
      have : CReal.ofRat ((2 ^ (k + 1) : Nat) : Rat) * x = y + y := by
        rw [hpow_eq, CReal.ofRat_mul]; dsimp only [y]; grind
      rwa [← this]
    have hy_le : y ≤ CReal.ofRat (1 / 2) * cPi := by grind
    have hy_lt_pi : y < cPi := by
      have hhalf := caRoot_half_pi_lt_pi hT
      exact
        ⟨CReal.le_trans hy_le hhalf.1, fun heq => hhalf.2 (CReal.le_antisymm hhalf.1 (heq ▸ hy_le))⟩
    have hsin_y_nn : (0 : CReal) ≤ cSin y := (hT.cSin_pos_of_pos_lt_pi y hy_pos hy_lt_pi).1
    have hcos_y_le1 : cCos y ≤ 1 := by
      have hpy := hT.cSin_sq_add_cCos_sq y
      have hcsq : cCos y * cCos y ≤ 1 := by have := CReal.sq_nonneg (cSin y); grind
      have h01 : (0 : CReal) ≤ 1 := (CReal.ofRat_le_iff 0 1).mpr (by decide)
      rcases CReal.le_total (cCos y) 1 with h | h
      · exact h
      · have hgt : 1 * 1 ≤ cCos y * cCos y :=
          CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h h01)
            (CReal.mul_le_mul_of_nonneg_right h (CReal.le_trans h01 h))
        rw [CReal.one_mul] at hgt
        have h1 : cCos y * cCos y = 1 * 1 := by rw [CReal.one_mul]; exact CReal.le_antisymm hcsq hgt
        have hc_eq := CReal.eq_of_sq_eq (CReal.le_trans h01 h) h01 h1
        rw [hc_eq]; exact CReal.le_refl 1
    have hdbl : cSin (y + y) ≤ CReal.ofRat 2 * cSin y := by
      rw [(hT.cSin_cCos_add y y).1]
      have hm := CReal.mul_le_mul_of_nonneg_left hcos_y_le1 hsin_y_nn
      rw [CReal.mul_one] at hm
      have h2s : cSin y + cSin y = CReal.ofRat 2 * cSin y := by grind
      rw [← h2s, CReal.mul_comm (cCos y) (cSin y)]
      grind
    have hih := ih x hx0 hy_le
    have hstep := CReal.mul_le_mul_of_nonneg_left hih ((CReal.ofRat_le_iff 0 2).mpr (by decide))
    have hL : CReal.ofRat ((2 ^ (k + 1) : Nat) : Rat) * x = y + y := by
      rw [hpow_eq, CReal.ofRat_mul]; dsimp only [y]; grind
    have hR : CReal.ofRat ((2 ^ (k + 1) : Nat) : Rat) * cSin x =
        CReal.ofRat 2 * (CReal.ofRat ((2 ^ k : Nat) : Rat) * cSin x) := by
      rw [hpow_eq, CReal.ofRat_mul]; grind
    rw [hL, hR]
    exact CReal.le_trans hdbl hstep

private theorem caRoot_sin_ge_half_of_quarter_half (hT : CaTransLaws) {ψ : CReal}
    (hlo : CReal.ofRat (1 / 4) * cPi ≤ ψ) (hhi : ψ ≤ CReal.ofRat (1 / 2) * cPi) :
    CReal.ofRat (1 / 2) < cSin ψ := by
  let α := ψ - CReal.ofRat (1 / 4) * cPi
  have hpi := hT.cPi_pos
  have hα_nn : (0 : CReal) ≤ α := by dsimp only [α]; grind
  have h14_add : CReal.ofRat (1 / 4) * cPi + CReal.ofRat (1 / 4) * cPi = CReal.ofRat (1 / 2) *
    cPi := by
    rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1; grind
  have h14_34 : CReal.ofRat (1 / 4) * cPi + CReal.ofRat (3 / 4) * cPi = cPi := by
    rw [← CReal.add_mul, ← CReal.ofRat_add, show (1 / 4 : Rat) + 3 / 4 = 1 by grind,
      CReal.ofRat_one, CReal.one_mul]
  have hα_le : α ≤ CReal.ofRat (1 / 4) * cPi := by dsimp only [α]; grind
  have hq4 := caRoot_cos_sin_quarter_pi hT
  have hsin_α_nn : (0 : CReal) ≤ cSin α := by
    by_cases h0 : α = 0
    · rw [h0, hT.cSin_zero]; exact CReal.le_refl 0
    · have hlt : α < cPi := by
        have h34 : (0 : CReal) < CReal.ofRat (3 / 4) * cPi :=
          cReal_mul_pos ((cReal_ofRat_lt_iff 0 (3 / 4)).mpr (by grind)) hpi
        exact ⟨by grind, fun heq => h34.2 (by grind)⟩
      exact (hT.cSin_pos_of_pos_lt_pi α ⟨hα_nn, fun h => h0 h.symm⟩ hlt).1
  have hcos_α_nn : (0 : CReal) ≤ cCos α := by
    by_cases h0 : α = 0
    · rw [h0, hT.cCos_zero]; exact (CReal.ofRat_le_iff 0 1).mpr (by decide)
    · have hlt : α < CReal.ofRat (1 / 2) * cPi := by
        have h14 : (0 : CReal) < CReal.ofRat (1 / 4) * cPi :=
          cReal_mul_pos ((cReal_ofRat_lt_iff 0 (1 / 4)).mpr (by grind)) hpi
        exact ⟨by grind, fun heq => h14.2 (by grind)⟩
      exact (caRoot_cos_pos_of_pos_lt_half_pi hT ⟨hα_nn, fun h => h0 h.symm⟩ hlt).1
  have hsum_ge1 : (1 : CReal) ≤ cCos α + cSin α := by
    have hsq : 1 ≤ (cCos α + cSin α) * (cCos α + cSin α) := by
      have hpy := hT.cSin_sq_add_cCos_sq α
      have hcs : 0 ≤ cCos α * cSin α := CReal.mul_nonneg hcos_α_nn hsin_α_nn
      grind
    have h01 : (0 : CReal) ≤ 1 := (CReal.ofRat_le_iff 0 1).mpr (by decide)
    rcases CReal.le_total 1 (cCos α + cSin α) with h | h
    · exact h
    · have hle1 : (cCos α + cSin α) * (cCos α + cSin α) ≤ 1 * 1 :=
        CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h (CReal.add_nonneg hcos_α_nn hsin_α_nn))
          (CReal.mul_le_mul_of_nonneg_right h h01)
      rw [CReal.one_mul] at hle1
      have heq : (cCos α + cSin α) * (cCos α + cSin α) = 1 * 1 := by
        rw [CReal.one_mul]; exact CReal.le_antisymm hle1 hsq
      have hc := CReal.eq_of_sq_eq (CReal.add_nonneg hcos_α_nn hsin_α_nn) h01 heq
      rw [hc]; exact CReal.le_refl 1
  have hψ_eq : ψ = CReal.ofRat (1 / 4) * cPi + α := by dsimp only [α]; grind
  have hsin_ψ : cSin ψ = (1 / cSqrt (CReal.ofRat 2)) * (cCos α + cSin α) := by
    rw [hψ_eq, (hT.cSin_cCos_add _ _).1, hq4.1, hq4.2]; grind
  have hs2 : cSqrt (CReal.ofRat 2) * cSqrt (CReal.ofRat 2) = CReal.ofRat 2 :=
    cSqrt_mul_self ((CReal.ofRat_le_iff 0 2).mpr (by decide))
  have hs2Pos : (0 : CReal) < cSqrt (CReal.ofRat 2) := by
    refine ⟨cSqrt_nonneg _, fun h0 => ?_⟩
    have h2p : (0 : CReal) < CReal.ofRat 2 := (cReal_ofRat_lt_iff 0 2).mpr (by decide)
    rw [← h0, CReal.zero_mul] at hs2; exact h2p.2 hs2
  have hinv_pos : (0 : CReal) < 1 / cSqrt (CReal.ofRat 2) := by
    rw [CReal.div_eq_mul_inv, CReal.one_mul]
    exact (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := cSqrt (CReal.ofRat 2))).mpr hs2Pos
  have hinv_gt_half : CReal.ofRat (1 / 2) < 1 / cSqrt (CReal.ofRat 2) := by
    have h4eq : CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2 := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    have hlt2 : cSqrt (CReal.ofRat 2) < CReal.ofRat 2 := by
      rcases CReal.le_total (cSqrt (CReal.ofRat 2)) (CReal.ofRat 2) with h | h
      · refine ⟨h, fun heq => ?_⟩
        rw [heq, ← h4eq] at hs2
        have := (CReal.ofRat_inj (p := 4) (q := 2)).mp hs2
        grind
      · have hsq4 : CReal.ofRat 4 ≤ CReal.ofRat 2 := by
          have := CReal.le_trans
            (CReal.mul_le_mul_of_nonneg_left h ((CReal.ofRat_le_iff 0 2).mpr (by decide)))
            (CReal.mul_le_mul_of_nonneg_right h hs2Pos.1)
          rw [hs2, ← h4eq] at this; exact this
        have := (CReal.ofRat_le_iff 4 2).mp hsq4; grind
    have h2p : (0 : CReal) < CReal.ofRat 2 := (cReal_ofRat_lt_iff 0 2).mpr (by decide)
    have hinv2 : (0 : CReal) < (CReal.ofRat 2)⁻¹ :=
      (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := CReal.ofRat 2)).mpr h2p
    have hm1 := CReal.mul_le_mul_of_nonneg_right hlt2.1 hinv_pos.1
    have hm2 := CReal.mul_le_mul_of_nonneg_left hm1 hinv2.1
    have hL : (CReal.ofRat 2)⁻¹ * (cSqrt (CReal.ofRat 2) * (1 / cSqrt (CReal.ofRat 2))) =
        CReal.ofRat (1 / 2) := by
      have : cSqrt (CReal.ofRat 2) ≠ 0 := hs2Pos.2.symm
      grind
    have hR : (CReal.ofRat 2)⁻¹ * (CReal.ofRat 2 * (1 / cSqrt (CReal.ofRat 2))) =
        1 / cSqrt (CReal.ofRat 2) := by
      have : CReal.ofRat 2 ≠ 0 := h2p.2.symm
      grind
    rw [hL, hR] at hm2
    refine ⟨hm2, fun heq => hlt2.2 ?_⟩
    have : cSqrt (CReal.ofRat 2) ≠ 0 := hs2Pos.2.symm
    grind
  have hge := CReal.mul_le_mul_of_nonneg_left hsum_ge1 hinv_pos.1
  rw [CReal.mul_one, ← hsin_ψ] at hge
  exact
    ⟨CReal.le_trans hinv_gt_half.1 hge, fun heq =>
      hinv_gt_half.2 (CReal.le_antisymm hinv_gt_half.1 (heq ▸ hge))⟩

private theorem caRoot_exists_double_band (d q : Nat) (hd : 1 ≤ d) (h2d : 2 * d ≤ q)
  (hq : q < 2 ^ 62) :
    ∃ n : Nat, n ≤ 62 ∧ 2 ^ n * (2 * d) ≤ q ∧ q < 2 ^ (n + 1) * (2 * d) := by
  have haux : ∀ (k : Nat), 2 ^ k * (2 * d) ≤ q →
      ∃ n : Nat, k ≤ n ∧ n ≤ 62 ∧ 2 ^ n * (2 * d) ≤ q ∧ q < 2 ^ (n + 1) * (2 * d) := by
    intro k
    induction hrem : 62 - k generalizing k with
    | zero =>
      intro hle
      have hk62 : 62 ≤ k := by omega
      have hpow : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk62
      have : 2 ^ 62 ≤ 2 ^ k * (2 * d) := Nat.le_trans hpow (Nat.le_mul_of_pos_right _ (by omega))
      omega
    | succ r ih =>
      intro hle
      by_cases hnext : 2 ^ (k + 1) * (2 * d) ≤ q
      · obtain ⟨n, hkn, hn62, h1, h2⟩ := ih (k + 1) (by omega) hnext
        exact ⟨n, by omega, hn62, h1, h2⟩
      · exact ⟨k, Nat.le_refl k, by omega, hle, Nat.lt_of_not_ge hnext⟩
  obtain ⟨n, _, hn62, h1, h2⟩ := haux 0 (by simpa using h2d)
  exact ⟨n, hn62, h1, h2⟩

private theorem rat_natCast_sub {a b : Nat} (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have h1 := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel h)
  rw [Rat.natCast_add] at h1; grind

theorem caRoot_qsep (hT : CaTransLaws) {P : FmpzPoly} {p q : Nat} {bc bs : RatBall}
    (hq : 1 ≤ q) (hqLt : q < 2 ^ 62) (hp : p < q)
    (hRoots : ∀ w : CComplex, evalZPolyC P w = (0, 0) → ∃ k : Nat, k < q ∧ Nat.gcd k q = 1 ∧
      w = caComplexExp (0, CReal.ofRat (2 * (k : Rat) / (q : Rat)) * cPi))
    (hCont : AcbVal.contains
      (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi))
      (.ball bc, .ball bs))
    (hbcR : bc.rad ≤ 1 / 2 ^ 90) (hbsR : bs.rad ≤ 1 / 2 ^ 90) :
    CaQqbarQSep P (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi))
      (.ball bc, .ball bs) := by
  let z := caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi)
  refine ⟨bc, bs, rfl, hCont, fun w hPw hwNe => ?_⟩
  obtain ⟨k, hkLt, _, rfl⟩ := hRoots w hPw
  have hkp : k ≠ p := fun h => hwNe (by subst h; rfl)
  let diff := if k < p then p - k else k - p
  have hdiffPos : 1 ≤ diff := by dsimp only [diff]; split <;> omega
  have hdiffLt : diff < q := by dsimp only [diff]; split <;> omega
  let d := if 2 * diff ≤ q then diff else q - diff
  have hdPos : 1 ≤ d := by dsimp only [d]; split <;> omega
  have h2dLe : 2 * d ≤ q := by dsimp only [d]; split <;> omega
  have hqPos : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr hq
  have hqNe : (q : Rat) ≠ 0 := Rat.ne_of_gt hqPos
  let θp := CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi
  let θk := CReal.ofRat (2 * (k : Rat) / (q : Rat)) * cPi
  let φ := CReal.ofRat ((d : Rat) / (q : Rat)) * cPi
  -- Show `cCos (θp - θk) = cCos (2 * φ)`
  have hcos_eq : cCos (θp - θk) = cCos (φ + φ) := by
    have hdiff_cos : cCos (θp - θk) = cCos (CReal.ofRat (2 * (diff : Rat) / (q : Rat)) * cPi) := by
      dsimp only [θp, θk, diff]
      by_cases hkpLt : k < p
      · simp only [hkpLt, ↓reduceIte]
        congr 1; rw [← CReal.sub_mul, ← CReal.ofRat_sub]; congr 1
        have hsub : ((p - k : Nat) : Rat) = (p : Rat) - (k : Rat) :=
          rat_natCast_sub (Nat.le_of_lt hkpLt)
        rw [hsub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      · simp only [hkpLt, ↓reduceIte]
        rw [← hT.cCos_neg, show -(CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi -
          CReal.ofRat (2 * (k : Rat) / (q : Rat)) * cPi) =
          CReal.ofRat (2 * (k : Rat) / (q : Rat)) * cPi -
          CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi by grind]
        congr 1; rw [← CReal.sub_mul, ← CReal.ofRat_sub]; congr 1
        have hsub : ((k - p : Nat) : Rat) = (k : Rat) - (p : Rat) :=
          rat_natCast_sub (by omega)
        rw [hsub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hdiff_cos]
    have h2φ : φ + φ = CReal.ofRat (2 * (d : Rat) / (q : Rat)) * cPi := by
      dsimp only [φ]; rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1
      rw [Rat.div_def, Rat.div_def]; grind
    rw [h2φ]; dsimp only [d]
    by_cases hle : 2 * diff ≤ q
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have h2pi := hT.cSin_cCos_two_pi
      have hsub : CReal.ofRat (2 * ((q - diff : Nat) : Rat) / (q : Rat)) * cPi =
          CReal.ofRat 2 * cPi + (-(CReal.ofRat (2 * (diff : Rat) / (q : Rat)) * cPi)) := by
        have hqsub : ((q - diff : Nat) : Rat) = (q : Rat) - (diff : Rat) :=
          rat_natCast_sub (Nat.le_of_lt hdiffLt)
        rw [← CReal.neg_mul, ← CReal.add_mul, ← CReal.ofRat_neg, ← CReal.ofRat_add]
        congr 1; rw [hqsub, Rat.div_def, Rat.div_def]; grind
      rw [hsub, (hT.cSin_cCos_add _ _).2, hT.cCos_neg, hT.cSin_neg, h2pi.1, h2pi.2]
      grind
  -- `|z - w|^2 = 4 * (cSin φ)^2`
  have hdistSq : (z.1 - (caComplexExp (0, θk)).1) * (z.1 - (caComplexExp (0, θk)).1) +
      (z.2 - (caComplexExp (0, θk)).2) * (z.2 - (caComplexExp (0, θk)).2) =
      CReal.ofRat 4 * (cSin φ * cSin φ) := by
    have hz1 : z.1 = cCos θp := by
      dsimp only [z, θp, caComplexExp]; rw [hT.cExp_zero, CReal.one_mul]
    have hz2 : z.2 = cSin θp := by
      dsimp only [z, θp, caComplexExp]; rw [hT.cExp_zero, CReal.one_mul]
    have hw1 : (caComplexExp (0, θk)).1 = cCos θk := by
      dsimp only [caComplexExp]; rw [hT.cExp_zero, CReal.one_mul]
    have hw2 : (caComplexExp (0, θk)).2 = cSin θk := by
      dsimp only [caComplexExp]; rw [hT.cExp_zero, CReal.one_mul]
    rw [hz1, hz2, hw1, hw2]
    have hpyP := hT.cSin_sq_add_cCos_sq θp
    have hpyK := hT.cSin_sq_add_cCos_sq θk
    have hsubC := (hT.cSin_cCos_add θp (-θk)).2
    rw [← CReal.sub_eq_add_neg, hT.cCos_neg, hT.cSin_neg, hcos_eq,
      (hT.cSin_cCos_add φ φ).2] at hsubC
    have hpyΦ := hT.cSin_sq_add_cCos_sq φ
    grind
  -- Lower bound `cSin φ > 1 / 2^63` via doubling!
  obtain ⟨n, hn62, hnLo, hnHi⟩ := caRoot_exists_double_band d q hdPos h2dLe hqLt
  have hφ0 : (0 : CReal) < φ := by
    refine cReal_mul_pos ((cReal_ofRat_lt_iff 0 _).mpr ?_) hT.cPi_pos
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr hdPos) (Rat.inv_pos.mpr hqPos)
  have h2nφ_le : CReal.ofRat ((2 ^ n : Nat) : Rat) * φ ≤ CReal.ofRat (1 / 2) * cPi := by
    dsimp only [φ]; rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
    refine CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff _ _).mpr ?_) hT.cPi_pos.1
    have hle : (((2 ^ n * (2 * d) : Nat) : Rat)) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hnLo
    rw [Rat.natCast_mul, Rat.natCast_mul] at hle
    have : ((2 ^ n : Nat) : Rat) * ((d : Rat) / (q : Rat)) * (2 * (q : Rat)) ≤ (1 / 2 : Rat) *
      (2 * (q : Rat)) := by
      rw [Rat.div_def]; grind
    have h2qPos : (0 : Rat) < 2 * (q : Rat) := by grind
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (Rat.inv_pos.mpr h2qPos))
    grind
  have h2nφ_ge : CReal.ofRat (1 / 4) * cPi ≤ CReal.ofRat ((2 ^ n : Nat) : Rat) * φ := by
    dsimp only [φ]; rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
    refine CReal.mul_le_mul_of_nonneg_right ((CReal.ofRat_le_iff _ _).mpr ?_) hT.cPi_pos.1
    have hnat : q < 4 * 2 ^ n * d := by rw [Nat.pow_succ] at hnHi; grind
    have h4q : (q : Rat) < 4 * ((2 ^ n : Nat) : Rat) * (d : Rat) := by
      have h := Rat.natCast_lt_natCast.mpr hnat
      simp only [Rat.natCast_mul] at h
      have h4r : ((4 : Nat) : Rat) = 4 := rfl
      rw [h4r] at h; exact h
    have h4q' : (1 / 4 : Rat) * (4 * (q : Rat)) = (q : Rat) := by grind
    have hR' : ((2 ^ n : Nat) : Rat) * ((d : Rat) / (q : Rat)) * (4 * (q : Rat)) =
        4 * ((2 ^ n : Nat) : Rat) * (d : Rat) := by rw [Rat.div_def]; grind
    have hle4 : (1 / 4 : Rat) * (4 * (q : Rat)) ≤
        ((2 ^ n : Nat) : Rat) * ((d : Rat) / (q : Rat)) * (4 * (q : Rat)) := by
      rw [h4q', hR']; exact Rat.le_of_lt h4q
    have h4qPos : (0 : Rat) < 4 * (q : Rat) := by grind
    have := Rat.mul_le_mul_of_nonneg_right hle4 (Rat.le_of_lt (Rat.inv_pos.mpr h4qPos))
    grind
  have hdbl := caRoot_sin_doubling hT n φ hφ0 h2nφ_le
  have hgtHalf := caRoot_sin_ge_half_of_quarter_half hT h2nφ_ge h2nφ_le
  have hsin_φ_pos : (0 : CReal) < cSin φ := by
    have hφ_lt_pi : φ < cPi := by
      have h12 : (1 : Nat) ≤ 2 ^ n := Nat.one_le_two_pow
      have hφ_le_half : φ ≤ CReal.ofRat (1 / 2) * cPi := by
        have h1 : (1 : CReal) ≤ CReal.ofRat ((2 ^ n : Nat) : Rat) :=
          (CReal.ofRat_le_iff 1 _).mpr (Rat.natCast_le_natCast.mpr h12)
        have h2 := CReal.mul_le_mul_of_nonneg_right h1 hφ0.1
        rw [CReal.one_mul] at h2; exact CReal.le_trans h2 h2nφ_le
      have hhalf_lt := caRoot_half_pi_lt_pi hT
      exact ⟨CReal.le_trans hφ_le_half hhalf_lt.1,
        fun heq => hhalf_lt.2 (CReal.le_antisymm hhalf_lt.1 (heq ▸ hφ_le_half))⟩
    exact hT.cSin_pos_of_pos_lt_pi φ hφ0 hφ_lt_pi
  have h262_ge : CReal.ofRat ((2 ^ n : Nat) : Rat) ≤ CReal.ofRat ((2 ^ 62 : Nat) : Rat) :=
    (CReal.ofRat_le_iff _ _).mpr
      (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) hn62))
  have hsin_lb : CReal.ofRat (1 / 2) < CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ := by
    have hm := CReal.mul_le_mul_of_nonneg_right h262_ge hsin_φ_pos.1
    have hle := CReal.le_trans hdbl hm
    exact
      ⟨CReal.le_trans hgtHalf.1 hle, fun heq => hgtHalf.2 (CReal.le_antisymm hgtHalf.1 (heq ▸ hle))⟩
  -- `r := 4 * max bc.rad bs.rad ≤ 1 / 2^88`
  let r : Rat := 4 * max bc.rad bs.rad
  have hpow90 : (2 : Rat) ^ 90 = 4 * (2 : Rat) ^ 88 := by
    rw [show (90 : Nat) = 88 + 1 + 1 by rfl, Rat.pow_succ, Rat.pow_succ]; grind
  have hpow88_pos : (0 : Rat) < (2 : Rat) ^ 88 := by
    have haux : ∀ k : Nat, (0 : Rat) < (2 : Rat) ^ k := fun k => by
      induction k with
      | zero => rw [Rat.pow_zero]; decide
      | succ t iht => rw [Rat.pow_succ]; grind
    exact haux 88
  have hrLe : r ≤ 1 / 2 ^ 88 := by
    dsimp only [r]
    have hmax : max bc.rad bs.rad ≤ 1 / 2 ^ 90 := by
      change (if bc.rad ≤ bs.rad then bs.rad else bc.rad) ≤ 1 / 2 ^ 90
      split <;> grind
    have h4 : (4 : Rat) * (1 / 2 ^ 90) = 1 / 2 ^ 88 := by
      rw [hpow90, Rat.div_def, Rat.div_def]; grind
    grind
  have hrNn : (0 : Rat) ≤ r := by
    dsimp only [r]; have h0 : (0 : Rat) ≤ max bc.rad bs.rad := by
      change (0 : Rat) ≤ (if bc.rad ≤ bs.rad then bs.rad else bc.rad)
      split
      · exact bs.rad_nonneg
      · exact bc.rad_nonneg
    grind
  apply Classical.byContradiction; intro hnot
  have hnot1 : ¬ caDistGt (CReal.ofRat r) z.1 (caComplexExp (0, θk)).1 := fun h => hnot (Or.inl h)
  have hnot2 : ¬ caDistGt (CReal.ofRat r) z.2 (caComplexExp (0, θk)).2 := fun h => hnot (Or.inr h)
  have hsq_le : ∀ (a b : CReal), ¬ caDistGt (CReal.ofRat r) a b →
      (a - b) * (a - b) ≤ CReal.ofRat r * CReal.ofRat r := by
    intro a b hnd
    have h1 : a - b ≤ CReal.ofRat r := by
      rcases CReal.le_total (a - b) (CReal.ofRat r) with h | h
      · exact h
      · by_cases heq : CReal.ofRat r = a - b
        · rw [heq]; exact CReal.le_refl _
        · exact absurd (Or.inl ⟨h, heq⟩) hnd
    have h2 : b - a ≤ CReal.ofRat r := by
      rcases CReal.le_total (b - a) (CReal.ofRat r) with h | h
      · exact h
      · by_cases heq : CReal.ofRat r = b - a
        · rw [heq]; exact CReal.le_refl _
        · exact absurd (Or.inr ⟨h, heq⟩) hnd
    have hnn : (0 : CReal) ≤ CReal.ofRat r := (CReal.ofRat_le_iff 0 r).mpr hrNn
    rcases CReal.le_total 0 (a - b) with hp' | hn'
    · exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h1 hp')
        (CReal.mul_le_mul_of_nonneg_right h1 hnn)
    · have hba : 0 ≤ b - a := by grind
      have hsqeq : (a - b) * (a - b) = (b - a) * (b - a) := by grind
      rw [hsqeq]
      exact CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h2 hba)
        (CReal.mul_le_mul_of_nonneg_right h2 hnn)
  have hsum_ub : CReal.ofRat 4 * (cSin φ * cSin φ) ≤
      CReal.ofRat 2 * (CReal.ofRat r * CReal.ofRat r) := by
    rw [← hdistSq]
    have h1 := hsq_le _ _ hnot1
    have h2 := hsq_le _ _ hnot2
    have h2r : CReal.ofRat r * CReal.ofRat r + CReal.ofRat r * CReal.ofRat r =
        CReal.ofRat 2 * (CReal.ofRat r * CReal.ofRat r) := by grind
    rw [← h2r]; grind
  -- Multiply by `(2^62)^2`: LHS > 4 * (1/2)^2 = 1, RHS ≤ 2 * (2^62 / 2^88)^2 < 1!
  have h262_nn : (0 : CReal) ≤ CReal.ofRat ((2 ^ 62 : Nat) : Rat) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.natCast_nonneg)
  have hsq_lb : CReal.ofRat (1 / 4) <
      (CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ) *
      (CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ) := by
    have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 _).mpr (by grind)
    have hle1 := CReal.le_trans
      (CReal.mul_le_mul_of_nonneg_left hsin_lb.1 hhalf_nn)
      (CReal.mul_le_mul_of_nonneg_right hsin_lb.1 (CReal.mul_nonneg h262_nn hsin_φ_pos.1))
    have h14 : CReal.ofRat (1 / 4) = CReal.ofRat (1 / 2) * CReal.ofRat (1 / 2) := by
      rw [← CReal.ofRat_mul]; congr 1; grind
    rw [h14]
    refine ⟨hle1, fun heq => hsin_lb.2 ?_⟩
    exact CReal.eq_of_sq_eq hhalf_nn (CReal.mul_nonneg h262_nn hsin_φ_pos.1) heq
  have h262sq_nn : (0 : CReal) ≤ CReal.ofRat (((2 ^ 62 : Nat) : Rat) * ((2 ^ 62 : Nat) : Rat)) :=
    (CReal.ofRat_le_iff 0 _).mpr (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  have hm_ub := CReal.mul_le_mul_of_nonneg_left hsum_ub h262sq_nn
  have hL_eq : CReal.ofRat (((2 ^ 62 : Nat) : Rat) * ((2 ^ 62 : Nat) : Rat)) *
      (CReal.ofRat 4 * (cSin φ * cSin φ)) =
      CReal.ofRat 4 * ((CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ) *
        (CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ)) := by
    rw [CReal.ofRat_mul]; grind
  have h1_lt : (1 : CReal) < CReal.ofRat 4 * ((CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ) *
      (CReal.ofRat ((2 ^ 62 : Nat) : Rat) * cSin φ)) := by
    have h4nn : (0 : CReal) ≤ CReal.ofRat 4 := (CReal.ofRat_le_iff 0 4).mpr (by decide)
    have hm := CReal.mul_le_mul_of_nonneg_left hsq_lb.1 h4nn
    have h414 : CReal.ofRat 4 * CReal.ofRat (1 / 4) = 1 := by
      rw [← CReal.ofRat_mul, show (4 : Rat) * (1 / 4) = 1 by grind, CReal.ofRat_one]
    rw [h414] at hm
    refine ⟨hm, fun heq => hsq_lb.2 ?_⟩
    have : CReal.ofRat 4 * CReal.ofRat (1 / 4) = 1 := h414
    grind
  have hR_le : CReal.ofRat (((2 ^ 62 : Nat) : Rat) * ((2 ^ 62 : Nat) : Rat)) *
      (CReal.ofRat 2 * (CReal.ofRat r * CReal.ofRat r)) ≤ 1 := by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_mul]
    refine (CReal.ofRat_le_iff _ 1).mpr ?_
    have hinv88_nn : (0 : Rat) ≤ 1 / 2 ^ 88 := by
      rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr hpow88_pos))
    have hr2 : r * r ≤ (1 / 2 ^ 88) * (1 / 2 ^ 88) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrLe hrNn)
        (Rat.mul_le_mul_of_nonneg_right hrLe hinv88_nn)
    have hconst : (((2 ^ 62 : Nat) : Rat) * ((2 ^ 62 : Nat) : Rat)) *
        (2 * ((1 / 2 ^ 88 : Rat) * (1 / 2 ^ 88))) ≤ 1 := by
      have hnat : 2 * (2 ^ 62 * 2 ^ 62) ≤ 2 ^ 88 * 2 ^ 88 := by decide
      have hrat := Rat.natCast_le_natCast.mpr hnat
      simp only [Rat.natCast_mul, Rat.natCast_pow] at hrat
      have hdenPos : (0 : Rat) < ((2 : Rat) ^ 88) * ((2 : Rat) ^ 88) :=
        Rat.mul_pos hpow88_pos hpow88_pos
      have hm := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr hdenPos))
      rw [Rat.div_def]
      simp only [Rat.natCast_pow] at hm ⊢
      grind
    have hcNn : (0 : Rat) ≤ ((2 ^ 62 : Nat) : Rat) * ((2 ^ 62 : Nat) : Rat) :=
      Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_left hr2 (by decide : (0 : Rat) ≤ 2)) hcNn
    exact Rat.le_trans h1 hconst
  rw [hL_eq] at hm_ub
  exact h1_lt.2 (CReal.le_antisymm h1_lt.1 (CReal.le_trans hm_ub hR_le))

theorem caRoot_cyc_not_canon_quad (hT : CaTransLaws) {P : FmpzPoly} {q : Nat}
    (hq5 : 5 ≤ q)
    (h1Root : evalZPolyC P (caComplexExp (0, CReal.ofRat (2 * (1 : Rat) / (q : Rat)) * cPi)) =
      (0, 0)) :
    (P = [1, 0, 1] → False) ∧ (∀ d : Int, 0 < d → P = [-d, 0, 1] → False) := by
  let z1 := caComplexExp (0, CReal.ofRat (2 * (1 : Rat) / (q : Rat)) * cPi)
  have hpi := hT.cPi_pos
  have hqPos : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr (by omega)
  have h2qPos : (0 : CReal) < CReal.ofRat (2 / (q : Rat)) * cPi := by
    refine cReal_mul_pos ((cReal_ofRat_lt_iff 0 _).mpr ?_) hpi
    rw [Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr hqPos)
  have h2qHalf : CReal.ofRat (2 / (q : Rat)) * cPi < CReal.ofRat (1 / 2) * cPi := by
    have hlt : (2 / (q : Rat)) < 1 / 2 := by
      have hq5r : (5 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hq5
      have h2q : (2 / (q : Rat)) * (2 * (q : Rat)) = 4 := by
        rw [Rat.div_def]; have := Rat.ne_of_gt hqPos; grind
      have h12 : (1 / 2 : Rat) * (2 * (q : Rat)) = (q : Rat) := by grind
      have h4q : (4 : Rat) < (q : Rat) := by grind
      have hpos : (0 : Rat) < 2 * (q : Rat) := by grind
      have hm := Rat.mul_lt_mul_of_pos_right h4q (Rat.inv_pos.mpr hpos)
      rw [← h2q, ← h12] at hm; grind
    have hsub : (0 : CReal) < CReal.ofRat (1 / 2 - 2 / (q : Rat)) * cPi :=
      cReal_mul_pos ((cReal_ofRat_lt_iff 0 _).mpr (by grind)) hpi
    have heq : CReal.ofRat (2 / (q : Rat)) * cPi + CReal.ofRat (1 / 2 - 2 / (q : Rat)) * cPi =
        CReal.ofRat (1 / 2) * cPi := by
      rw [← CReal.add_mul, ← CReal.ofRat_add]; congr 1; grind
    exact ⟨by grind, fun h => hsub.2 (by grind)⟩
  have hcos_pos : (0 : CReal) < cCos (CReal.ofRat (2 / (q : Rat)) * cPi) :=
    caRoot_cos_pos_of_pos_lt_half_pi hT h2qPos h2qHalf
  have hz1_re : z1.1 = cCos (CReal.ofRat (2 / (q : Rat)) * cPi) := by
    dsimp only [z1, caComplexExp]; rw [hT.cExp_zero, CReal.one_mul, Rat.mul_one]
  have hz1_im : z1.2 = cSin (CReal.ofRat (2 / (q : Rat)) * cPi) := by
    dsimp only [z1, caComplexExp]; rw [hT.cExp_zero, CReal.one_mul, Rat.mul_one]
  have h2qPi : CReal.ofRat (2 / (q : Rat)) * cPi < cPi := by
    have hhalf_lt := caRoot_half_pi_lt_pi hT
    refine
      ⟨CReal.le_trans h2qHalf.1 hhalf_lt.1, fun h => hhalf_lt.2 (CReal.le_antisymm hhalf_lt.1 ?_)⟩
    calc
      cPi = CReal.ofRat (2 / (q : Rat)) * cPi := h.symm
      _ ≤ CReal.ofRat (1 / 2) * cPi := h2qHalf.1
  have hsin_pos : (0 : CReal) < cSin (CReal.ofRat (2 / (q : Rat)) * cPi) :=
    hT.cSin_pos_of_pos_lt_pi _ h2qPos h2qPi
  constructor
  · rintro rfl
    simp only
      [evalZPolyC, Rat.intCast_one, Rat.intCast_zero, CReal.ofRat_one, CReal.ofRat_zero] at h1Root
    have hsq : CComplex.cMul z1 z1 = (-1, 0) := by
      apply CComplex.ext
      · have := congrArg Prod.fst h1Root; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢; grind
      · have := congrArg Prod.snd h1Root; dsimp only [CComplex.cAdd, CComplex.cMul] at this ⊢; grind
    have him0 : z1.1 * z1.2 = 0 := by
      have := congrArg Prod.snd hsq; dsimp only [CComplex.cMul] at this; grind
    rw [hz1_re, hz1_im] at him0
    have h0 := cReal_mul_pos hcos_pos hsin_pos
    exact h0.2 him0.symm
  · rintro d _ rfl
    simp only
      [evalZPolyC, Rat.intCast_one, Rat.intCast_zero, CReal.ofRat_one, CReal.ofRat_zero] at h1Root
    have him0 : z1.1 * z1.2 = 0 := by
      have := congrArg Prod.snd h1Root; dsimp only [CComplex.cAdd, CComplex.cMul] at this; grind
    rw [hz1_re, hz1_im] at him0
    have h0 := cReal_mul_pos hcos_pos hsin_pos
    exact h0.2 him0.symm

/-! ## 2. Sub-branch WP Helpers for `ca_root_of_unity` -/

private theorem caFullAt_to_unaryPre_self {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {p : BitVec 64} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullAt st p x ⋆ R) m) : CaUnaryPre L st cs p p x R m := by
  unfold CaUnaryPre; simp only [↓reduceIte]
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, fun h => absurd rfl h, h2⟩

theorem caRoot_q36_wp (Γ : Env) (hT : CaTransLaws)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAddSi : Γ.Has "ca_add_si" caAddSiFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p q : Nat} {reW imW : BitVec 32}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hq : q = 3 ∨ q = 6) (hp : p < q) (hgcd : Nat.gcd p q = 1)
    (hRe : (BitVec.signExtend 64 reW).toInt =
      if (if q = 3 then 2 * p else p) = 1 ∨ (if q = 3 then 2 * p else p) = 5 then 1 else -1)
    (hIm : (BitVec.signExtend 64 imW).toInt =
      if (if q = 3 then 2 * p else p) = 1 ∨ (if q = 3 then 2 * p else p) = 2 then 1 else -1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (caDen cs'.toRef xr = some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi)) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    let reS := BitVec.signExtend 64 reW
    let imS := BitVec.signExtend 64 imW
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
         (Arg.var ctx, Arg.var t, Arg.var (BitVec.signExtend 64 (3#32)), ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
            (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
               (Arg.var ctx, Arg.var ic, ()) fun r3 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                  (Arg.var ctx, Arg.var s, Arg.var s, Arg.var ic, ()) fun r4 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
                     (Arg.var ctx, Arg.var s, Arg.var s, Arg.var imS, ()) fun r5 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                       fun b5 =>
                   .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add_si"
                        (Arg.var ctx, Arg.var s, Arg.var s, Arg.var reS, ()) fun r6 =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var r6.1, Arg.imm 0, ()) }
                          fun b6 =>
                      .jnz (Arg.var b6.1) (.ret (Arg.imm 0, ()))
                        (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
                         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                           (Arg.var ctx, Arg.var resPtr, Arg.var s, Arg.var p2.1, ()) fun r7 =>
                         .ret (Arg.var r7.1, ())))))))) m0 := by
  intro reS imS
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  have hNeST : s ≠ t :=
    caFullSlot_ne_caFullSlot_sm (by framecalc using hm0 : (CaFullSlot s ⋆ CaFullSlot t ⋆ _) m0)
  have hNeSIc : s ≠ ic :=
    caFullSlot_ne_caFullSlot_sm (by framecalc using hm0 : (CaFullSlot s ⋆ CaFullSlot ic ⋆ _) m0)
  have hNeResS : resPtr ≠ s :=
    caFullSlot_ne_caFullSlot_sm (by framecalc using hm0 : (CaFullSlot resPtr ⋆ CaFullSlot s ⋆ _) m0)
  refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, _, hst, har1, by framecalc using hm0, fun rc1 st1 ar2 m1 hrc1 hP1 => ?_⟩
  have hStep1 := CaStep.trans hStep01 (CaStep.of_poly hP1)
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hcsWf : cs.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar2 cs ⋆ _) m1)).1
    have h3eq : (BitVec.signExtend 64 (3#32)).toInt = 3 := by decide
    rw [h3eq] at hm1
    have hSqPre : (CaCtxFullAt L ctx st1 ar2 cs ⋆ CaFullSlot s ⋆
        (fun mR => CaReads st1 mR t (.rat 3) ∧
          (CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R) mR)) m1 := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm1 :
        ((CaCtxFullAt L ctx st1 ar2 cs ⋆ CaFullSlot s) ⋆
         (CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R)) m1)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
        ⟨caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R) (by framecalc using hO),
          hO⟩⟩
    refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs, .rat 3, _, hStep1.1, hStep1.2.2.1, trivial, caFieldScale_zero hcsWf,
      hNeST, Or.inl ⟨_, rfl⟩, hSqPre, fun rc2 st2 ar3 cs2 sE m2 hrc2 hStep2 => ?_⟩
    have hStep12 := CaStep.trans hStep1 hStep2
    dsimp only; refine ⟨fun h12 hwfS hscS hRatS _ _ hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hscS1 := hscS (caFieldScale_zero hcsWf)
      have hDenS : caDen cs2.toRef sE = some (cSqrt (CReal.ofRat 3), 0) := by
        rw [hRatS 3 rfl, caComplexSqrt_real_nonneg ((CReal.ofRat_le_iff 0 3).mpr (by decide))]
      refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar3, cs2, _, hStep12.1, hStep12.2.2.1, by framecalc using hm2,
        fun rc3 st3 ar4 cs3 icE m3 hrc3 hStep3 => ?_⟩
      have hStep13 := CaStep.trans hStep12 hStep3
      dsimp only; refine ⟨fun h13 hwfI hscI hDenI hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hcs2Wf : cs2.Wf L :=
          (caCtxFullAt_unpack (by framecalc using hm2 : (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ _) m2)).1
        have hm3S := sep_mono (P' := CaFullAt st3 s sE) (fun _ h => CaFullAt.mono hStep3.2.1 h)
          (by framecalc using hm3 : (CaFullAt st2 s sE ⋆ _) m3)
        have hMulPre : (CaCtxFullAt L ctx st3 ar4 cs3 ⋆
            CaBinPre L st3 cs3 s s ic sE icE
              (CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)) m3 := by
          obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm3S :
            (CaCtxFullAt L ctx st3 ar4 cs3 ⋆ (CaFullAt st3 s sE ⋆
              (CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R))) m3)
          exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
            caFullAt_caReads_to_binPre_self (L := L) (st := st3) (cs := cs3) hO
              (fun _ hR =>
                caFullAt_to_caReads (R := CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)
                (by framecalc using hR))⟩
        have hwfS3 := caElemWf_mono_ctx hStep3.2.2.2.2.1 hwfS
        have hscS3 : caFieldScale cs3 (caElemFieldIdx sE) = 1 := by
          rw [caFieldScale_elem_mono hcs2Wf hStep3.2.2.2.2.1 hwfS]; exact hscS1
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar4, cs3, sE, icE, _, hStep13.1, hStep13.2.2.1, hwfS3, hwfI, hMulPre,
          fun rc4 st4 ar5 cs4 s4 m4 hrc4 hStep4 => ?_⟩
        have hStep14 := CaStep.trans hStep13 hStep4
        dsimp only; refine ⟨fun h14 hwf4 hsc4 hDen4 _ hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hsc4_1 := hsc4 hscS3 hscI
          have hDen4' : caDen cs4.toRef s4 =
            some (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1)) :=
            (hDen4 (caFieldCompatible_of_scale_one hscS3 hscI)).1 _ _
              (caDen_mono_ctx hcs2Wf hStep3.2.2.2.2.1 hDenS) hDenI
          have hMsPre : (CaCtxFullAt L ctx st4 ar5 cs4 ⋆
              CaUnaryPre L st4 cs4 s s s4
                (CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)) m4 := by
            obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm4 :
              (CaCtxFullAt L ctx st4 ar5 cs4 ⋆ (CaFullAt st4 s s4 ⋆
                (CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R))) m4)
            exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
          refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar5, cs4, s4, _, hStep14.1, hStep14.2.2.1, hwf4, trivial, hMsPre,
            fun rc5 st5 ar6 cs5 s5 m5 hrc5 hStep5 => ?_⟩
          have hStep15 := CaStep.trans hStep14 hStep5
          dsimp only; refine ⟨fun h15 hwf5 hsc5 hDen5 _ hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            have hsc5_1 := hsc5 hsc4_1
            have hDen5' : caDen cs5.toRef s5 =
                some (CComplex.cMul (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1))
                  (CReal.ofRat (imS.toInt : Rat), 0)) :=
              hDen5 _ hDen4' (fun _ => ⟨by
                intro h0; have := congrArg Prod.snd h0
                dsimp only [CComplex.cMul] at this
                have hs3 : cSqrt (CReal.ofRat 3) * cSqrt (CReal.ofRat 3) = CReal.ofRat 3 :=
                  cSqrt_mul_self ((CReal.ofRat_le_iff 0 3).mpr (by decide))
                have h3p : (0 : CReal) < CReal.ofRat 3 := (cReal_ofRat_lt_iff 0 3).mpr (by decide)
                have hzero : cSqrt (CReal.ofRat 3) = 0 := by grind
                rw [hzero, CReal.zero_mul] at hs3; exact h3p.2 hs3, hsc4_1⟩)
            have hAsPre : (CaCtxFullAt L ctx st5 ar6 cs5 ⋆
                CaUnaryPre L st5 cs5 s s s5
                  (CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)) m5 := by
              obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm5 :
                (CaCtxFullAt L ctx st5 ar6 cs5 ⋆ (CaFullAt st5 s s5 ⋆
                  (CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R))) m5)
              exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
            refine wp_call_spec hAddSi ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar6, cs5, s5, _, hStep15.1, hStep15.2.2.1, hwf5, trivial, hAsPre,
              fun rc6 st6 ar7 cs6 s6 m6 hrc6 hStep6 => ?_⟩
            have hStep16 := CaStep.trans hStep15 hStep6
            dsimp only; refine ⟨fun h16 hwf6 hsc6 hDen6 _ hm6 => ?_, fun h06 hm6 => ?_⟩
            · subst h16; fbranch hbad6 _hok6; · exact absurd hbad6 (by decide)
              wp_unfold
              have hsc6_1 := hsc6 hsc5_1
              have hDen6' : caDen cs6.toRef s6 =
                  some (CComplex.cAdd
                    (CComplex.cMul (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (0, 1))
                      (CReal.ofRat (imS.toInt : Rat), 0))
                    (CReal.ofRat (reS.toInt : Rat), 0)) :=
                hDen6 _ hDen5' (fun _ => ⟨by
                  intro h0; have := congrArg Prod.snd h0
                  dsimp only [CComplex.cMul] at this
                  have himNz : CReal.ofRat (imS.toInt : Rat) ≠ 0 := by
                    have hIm' : imS.toInt = 1 ∨ imS.toInt = -1 := by
                      rw [hIm]; split
                      · split
                        · exact Or.inl rfl
                        · exact Or.inr rfl
                      · split
                        · exact Or.inl rfl
                        · exact Or.inr rfl
                    rcases hIm' with h1 | h1
                    · rw [h1]; intro h; have h2 := (CReal.ofRat_inj (q := 0)).mp h; grind
                    · rw [h1]; intro h; have h2 := (CReal.ofRat_inj (q := 0)).mp h; grind
                  have hs3 : cSqrt (CReal.ofRat 3) * cSqrt (CReal.ofRat 3) = CReal.ofRat 3 :=
                    cSqrt_mul_self ((CReal.ofRat_le_iff 0 3).mpr (by decide))
                  have h3p : (0 : CReal) < CReal.ofRat 3 := (cReal_ofRat_lt_iff 0 3).mpr (by decide)
                  have hzero : cSqrt (CReal.ofRat 3) = 0 := by grind
                  rw [hzero, CReal.zero_mul] at hs3; exact h3p.2 hs3, hsc5_1⟩)
              have hDsPre : (CaCtxFullAt L ctx st6 ar7 cs6 ⋆
                  CaUnaryPre L st6 cs6 resPtr s s6
                    (CaFullAt st6 s s6 ⋆ CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ R)) m6 :=
                caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm6)
                  (fun _ hR => Or.inl (caFullAt_to_caReads
                    (R := CaFullAt st3 ic icE ⋆ CaFullAt st1 t (.rat 3) ⋆ R)
                      (by framecalc using hR)))
              refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st6, ar7, cs6, s6, _, hStep16.1, hStep16.2.2.1, hwf6, by decide, hDsPre,
                fun rc7 st7 ar8 cs7 xr m7 hrc7 hStep7 => ?_⟩
              have hStep17 := CaStep.trans hStep16 hStep7
              dsimp only; refine ⟨fun h17 hwfR hscR hDenR _ hm7 => ?_, fun h07 hm7 => ?_⟩
              · subst h17; wp_unfold
                refine hSucc st7 ar8 cs7 xr _ m7 hStep17 hwfR (hscR hsc6_1) (Or.inl ?_)
                  (by framecalc using hm7)
                have h2i : (BitVec.signExtend 64 (2#32)).toInt = 2 := by decide
                have hD := hDenR _ hDen6' (fun h => by rw [h2i] at h; omega)
                rw [h2i, hRe, hIm] at hD
                exact hD.trans (congrArg some (caRoot_exact_q36 hT hq hp hgcd))
              · subst h07; wp_unfold; exact hFail st7 ar8 cs7 _ m7 hStep17 (by framecalc using hm7)
            · subst h06; fbranch _hok6 hbad6
              · wp_unfold; exact hFail st6 ar7 cs6 _ m6 hStep16 (by framecalc using hm6)
              · exact absurd rfl hbad6
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold; exact hFail st5 ar6 cs5 _ m5 hStep15 (by framecalc using hm5)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar5 cs4 _ m4 hStep14 (by framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar4 cs3 _ m3 hStep13 (by framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold; exact hFail st2 ar3 cs2 _ m2 hStep12 (by framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFail st1 ar2 cs _ m1 hStep1 (by framecalc using hm1)
    · exact absurd rfl hbad1

theorem caRoot_q8_wp (Γ : Env) (hT : CaTransLaws)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAddSi : Γ.Has "ca_add_si" caAddSiFullSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p : Nat} {reW imW : BitVec 32}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hp : p < 8) (hgcd : Nat.gcd p 8 = 1)
    (hRe : (BitVec.signExtend 64 reW).toInt = if p = 1 ∨ p = 7 then 1 else -1)
    (hIm : (BitVec.signExtend 64 imW).toInt = if p = 1 ∨ p = 3 then 1 else -1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (caDen cs'.toRef xr = some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (8 : Rat)) * cPi)) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    let reS := BitVec.signExtend 64 reW
    let imS := BitVec.signExtend 64 imW
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_i" (Arg.var ctx, Arg.var ic, ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
            (Arg.var ctx, Arg.var ic, Arg.var ic, Arg.var imS, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add_si"
               (Arg.var ctx, Arg.var ic, Arg.var ic, Arg.var reS, ()) fun r3 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
               (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
                  (Arg.var ctx, Arg.var t, Arg.var p2.1, ()) fun r4 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
                     (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r5 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                       fun b5 =>
                   .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                        (Arg.var ctx, Arg.var resPtr, Arg.var ic, Arg.var s, ()) fun r6 =>
                      .ret (Arg.var r6.1, ()))))))) m0 := by
  intro reS imS
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  have hNeST : s ≠ t :=
    caFullSlot_ne_caFullSlot_sm (by framecalc using hm0 : (CaFullSlot s ⋆ CaFullSlot t ⋆ _) m0)
  refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, _, hst, har1, by framecalc using hm0,
    fun rc1 st1 ar2 cs1 ic1 m1 hrc1 hStep1 => ?_⟩
  have hStep02 := CaStep.trans hStep01 hStep1
  dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hMsPre : (CaCtxFullAt L ctx st1 ar2 cs1 ⋆
        CaUnaryPre L st1 cs1 ic ic ic1 (CaFullSlot resPtr ⋆ CaFullSlot s ⋆ CaFullSlot t ⋆ R)) m1 :=
          by
      obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm1 :
        (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ (CaFullAt st1 ic ic1 ⋆
          (CaFullSlot resPtr ⋆ CaFullSlot s ⋆ CaFullSlot t ⋆ R))) m1)
      exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
    refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs1, ic1, _, hStep02.1, hStep02.2.2.1, hwf1, trivial, hMsPre,
      fun rc2 st2 ar3 cs2 ic2 m2 hrc2 hStep2 => ?_⟩
    have hStep03 := CaStep.trans hStep02 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 _ hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hsc2_1 := hsc2 hsc1
      have hDen2' : caDen cs2.toRef ic2 =
          some (CComplex.cMul (0, 1) (CReal.ofRat (imS.toInt : Rat), 0)) :=
        hDen2 _ hDen1 (fun _ => ⟨by intro h; have := congrArg Prod.snd h; grind, hsc1⟩)
      have hAsPre : (CaCtxFullAt L ctx st2 ar3 cs2 ⋆
          CaUnaryPre L st2 cs2 ic ic ic2
            (CaFullSlot resPtr ⋆ CaFullSlot s ⋆ CaFullSlot t ⋆ R)) m2 := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm2 :
          (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ (CaFullAt st2 ic ic2 ⋆
            (CaFullSlot resPtr ⋆ CaFullSlot s ⋆ CaFullSlot t ⋆ R))) m2)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
      refine wp_call_spec hAddSi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar3, cs2, ic2, _, hStep03.1, hStep03.2.2.1, hwf2, trivial, hAsPre,
        fun rc3 st3 ar4 cs3 ic3 m3 hrc3 hStep3 => ?_⟩
      have hStep04 := CaStep.trans hStep03 hStep3
      dsimp only; refine ⟨fun h13 hwf3 hsc3 hDen3 _ hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        wp_unfold
        have hsc3_1 := hsc3 hsc2_1
        have hDen3' : caDen cs3.toRef ic3 =
            some (CComplex.cAdd (CComplex.cMul (0, 1) (CReal.ofRat (imS.toInt : Rat), 0))
              (CReal.ofRat (reS.toInt : Rat), 0)) :=
          hDen3 _ hDen2' (fun _ => ⟨by
            intro h; have := congrArg Prod.snd h; dsimp only [CComplex.cMul] at this
            rw [hIm] at this; split at this
            · exact (by grind : ((1 : Int) : Rat) ≠ 0)
                ((CReal.ofRat_inj (q := 0)).mp (by grind : CReal.ofRat ((1 : Int) : Rat) = 0))
            · exact (by grind : ((-1 : Int) : Rat) ≠ 0)
                ((CReal.ofRat_inj (q := 0)).mp (by grind : CReal.ofRat ((-1 : Int) : Rat) = 0)),
                  hsc2_1⟩)
        refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar4, cs3, _, hStep04.1, hStep04.2.2.1, by framecalc using hm3,
          fun rc4 st4 ar5 m4 hrc4 hP4 => ?_⟩
        have hStep05 := CaStep.trans hStep04 (CaStep.of_poly hP4)
        dsimp only; refine ⟨fun h14 hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have h2eq : (BitVec.signExtend 64 (2#32)).toInt = 2 := by decide
          rw [h2eq] at hm4
          have hcs3Wf : cs3.Wf L :=
            (caCtxFullAt_unpack (by framecalc using hm4 : (CaCtxFullAt L ctx st4 ar5 cs3 ⋆ _) m4)).1
          have hSqPre : (CaCtxFullAt L ctx st4 ar5 cs3 ⋆ CaFullSlot s ⋆
              (fun mR => CaReads st4 mR t (.rat 2) ∧
                (CaFullAt st4 t (.rat 2) ⋆ CaFullAt st3 ic ic3 ⋆ CaFullSlot resPtr ⋆ R) mR)) m4 :=
                  by
            obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm4 :
              ((CaCtxFullAt L ctx st4 ar5 cs3 ⋆ CaFullSlot s) ⋆
               (CaFullAt st4 t (.rat 2) ⋆ CaFullAt st3 ic ic3 ⋆ CaFullSlot resPtr ⋆ R)) m4)
            exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
              ⟨caFullAt_to_caReads (R := CaFullAt st3 ic ic3 ⋆ CaFullSlot resPtr ⋆ R)
                (by framecalc using hO), hO⟩⟩
          refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar5, cs3, .rat 2, _, hStep05.1, hStep05.2.2.1, trivial,
            caFieldScale_zero hcs3Wf, hNeST, Or.inl ⟨_, rfl⟩, hSqPre,
            fun rc5 st5 ar6 cs5 sE m5 hrc5 hStep5 => ?_⟩
          have hStep06 := CaStep.trans hStep05 hStep5
          dsimp only; refine ⟨fun h15 hwfS hscS hRatS _ _ hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            have hscS1 := hscS (caFieldScale_zero hcs3Wf)
            have hDenS : caDen cs5.toRef sE = some (cSqrt (CReal.ofRat 2), 0) := by
              rw [hRatS 2 rfl, caComplexSqrt_real_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide))]
            have hm5Ic := sep_mono (P' := CaFullAt st5 ic ic3)
              (fun _ h => CaFullAt.mono (PoolState.Extends.trans hP4.2.1 hStep5.2.1) h)
              (by framecalc using hm5 : (CaFullAt st3 ic ic3 ⋆ _) m5)
            have hDivPre : (CaCtxFullAt L ctx st5 ar6 cs5 ⋆
                CaBinPre L st5 cs5 resPtr ic s ic3 sE
                  (CaFullAt st5 ic ic3 ⋆ CaFullAt st5 s sE ⋆ CaFullAt st4 t (.rat 2) ⋆ R)) m5 :=
              caFullSlot_readable_to_binPre_ctx (by framecalc using hm5Ic)
                (fun _ hR => Or.inl (caFullAt_to_caReads
                  (R := CaFullAt st5 s sE ⋆ CaFullAt st4 t (.rat 2) ⋆ R) (by framecalc using hR)))
                (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt st5 ic ic3 ⋆
                  CaFullAt st4 t (.rat 2) ⋆ R) (by framecalc using hR)))
            have hwfIc5 := caElemWf_mono_ctx hStep5.2.2.2.2.1 hwf3
            have hscIc5 : caFieldScale cs5 (caElemFieldIdx ic3) = 1 := by
              rw [caFieldScale_elem_mono hcs3Wf hStep5.2.2.2.2.1 hwf3]; exact hsc3_1
            refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar6, cs5, ic3, sE, _, hStep06.1, hStep06.2.2.1, hwfIc5, hwfS, hDivPre,
              fun rc6 st6 ar7 cs6 xr m6 hrc6 hStep6 => ?_⟩
            have hStep07 := CaStep.trans hStep06 hStep6
            dsimp only; refine ⟨fun h16 hwfR hscR hDenR _ hm6 => ?_, fun h06 hm6 => ?_⟩
            · subst h16; wp_unfold
              refine hSucc st6 ar7 cs6 xr _ m6 hStep07 hwfR (hscR hscIc5 hscS1) ?_
                (by framecalc using hm6)
              have hs2Ne : (cSqrt (CReal.ofRat 2), (0 : CReal)) ≠ (0, 0) := fun h => by
                have h0 : cSqrt (CReal.ofRat 2) = 0 := congrArg Prod.fst h
                have hs2 := cSqrt_mul_self ((CReal.ofRat_le_iff 0 2).mpr (by decide))
                rw [h0, CReal.zero_mul] at hs2
                exact ((cReal_ofRat_lt_iff 0 2).mpr (by decide)).2 hs2
              rcases (hDenR (caFieldCompatible_of_scale_one hscIc5 hscS1) hscS1).2.1 _ _
                (caDen_mono_ctx hcs3Wf hStep5.2.2.2.2.1 hDen3') hDenS hs2Ne with hEq | hSp
              · left; rw [hRe, hIm] at hEq
                exact hEq.trans (congrArg some (caRoot_exact_q8 hT hp hgcd))
              · exact Or.inr hSp
            · subst h06; wp_unfold; exact hFail st6 ar7 cs6 _ m6 hStep07 (by framecalc using hm6)
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold; exact hFail st5 ar6 cs5 _ m5 hStep06 (by framecalc using hm5)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar5 cs3 _ m4 hStep05 (by framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar4 cs3 _ m3 hStep04 (by framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold; exact hFail st2 ar3 cs2 _ m2 hStep03 (by framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFail st1 ar2 cs1 _ m1 hStep02 (by framecalc using hm1)
    · exact absurd rfl hbad1

theorem caRoot_q12_wp (Γ : Env) (hT : CaTransLaws)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic s t : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p : Nat} {reW imW : BitVec 32}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hp : p < 12) (hgcd : Nat.gcd p 12 = 1)
    (hRe : (BitVec.signExtend 64 reW).toInt = if p = 1 ∨ p = 11 then 1 else -1)
    (hIm : (BitVec.signExtend 64 imW).toInt = if p = 1 ∨ p = 5 then 1 else -1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
            CaFullSlot s ⋆ CaFullSlot t ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      (caDen cs'.toRef xr =
        some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (12 : Rat)) * cPi)) ∨
        ∃ tag, xr = .special tag) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    let reS := BitVec.signExtend 64 reW
    let imS := BitVec.signExtend 64 imW
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_si"
         (Arg.var ctx, Arg.var t, Arg.var (BitVec.signExtend 64 (3#32)), ()) fun r1 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
       .jnz (Arg.var b1.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_sqrt"
            (Arg.var ctx, Arg.var s, Arg.var t, ()) fun r2 =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
          .jnz (Arg.var b2.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
               (Arg.var ctx, Arg.var s, Arg.var s, Arg.var reS, ()) fun r3 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var r3.1, Arg.imm 0, ()) } fun b3 =>
             .jnz (Arg.var b3.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
                  (Arg.var ctx, Arg.var ic, ()) fun r4 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var r4.1, Arg.imm 0, ()) }
                    fun b4 =>
                .jnz (Arg.var b4.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
                     (Arg.var ctx, Arg.var ic, Arg.var ic, Arg.var imS, ()) fun r5 =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var r5.1, Arg.imm 0, ()) }
                       fun b5 =>
                   .jnz (Arg.var b5.1) (.ret (Arg.imm 0, ()))
                     (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                        (Arg.var ctx, Arg.var s, Arg.var s, Arg.var ic, ()) fun r6 =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var r6.1, Arg.imm 0, ()) }
                          fun b6 =>
                      .jnz (Arg.var b6.1) (.ret (Arg.imm 0, ()))
                        (.let_ { code := .sext 32 64, args := (Arg.imm (2#32), ()) } fun p2 =>
                         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                           (Arg.var ctx, Arg.var resPtr, Arg.var s, Arg.var p2.1, ()) fun r7 =>
                         .ret (Arg.var r7.1, ())))))))) m0 := by
  intro reS imS
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  have hNeST : s ≠ t :=
    caFullSlot_ne_caFullSlot_sm (by framecalc using hm0 : (CaFullSlot s ⋆ CaFullSlot t ⋆ _) m0)
  refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, _, hst, har1, by framecalc using hm0, fun rc1 st1 ar2 m1 hrc1 hP1 => ?_⟩
  have hStep1 := CaStep.trans hStep01 (CaStep.of_poly hP1)
  dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
  · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
    have hcsWf : cs.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar2 cs ⋆ _) m1)).1
    have h3eq : (BitVec.signExtend 64 (3#32)).toInt = 3 := by decide
    rw [h3eq] at hm1
    have hSqPre : (CaCtxFullAt L ctx st1 ar2 cs ⋆ CaFullSlot s ⋆
        (fun mR => CaReads st1 mR t (.rat 3) ∧
          (CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R) mR)) m1 := by
      obtain ⟨mL, mO, hu, hd, hL, hO⟩ := sep_iff.mp (by framecalc using hm1 :
        ((CaCtxFullAt L ctx st1 ar2 cs ⋆ CaFullSlot s) ⋆
         (CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R)) m1)
      exact sep_iff.mpr ⟨mL, mO, hu, hd, hL,
        ⟨caFullAt_to_caReads (R := CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R) (by framecalc using hO),
          hO⟩⟩
    refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar2, cs, .rat 3, _, hStep1.1, hStep1.2.2.1, trivial, caFieldScale_zero hcsWf,
      hNeST, Or.inl ⟨_, rfl⟩, hSqPre, fun rc2 st2 ar3 cs2 s2 m2 hrc2 hStep2 => ?_⟩
    have hStep12 := CaStep.trans hStep1 hStep2
    dsimp only; refine ⟨fun h12 hwf2 hsc2 hRat2 _ _ hm2 => ?_, fun h02 hm2 => ?_⟩
    · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
      have hsc2_1 := hsc2 (caFieldScale_zero hcsWf)
      have hDen2 : caDen cs2.toRef s2 = some (cSqrt (CReal.ofRat 3), 0) := by
        rw [hRat2 3 rfl, caComplexSqrt_real_nonneg ((CReal.ofRat_le_iff 0 3).mpr (by decide))]
      have hMs1Pre : (CaCtxFullAt L ctx st2 ar3 cs2 ⋆
          CaUnaryPre L st2 cs2 s s s2
            (CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R)) m2 := by
        obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm2 :
          (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ (CaFullAt st2 s s2 ⋆
            (CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆ R))) m2)
        exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
      refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st2, ar3, cs2, s2, _, hStep12.1, hStep12.2.2.1, hwf2, trivial, hMs1Pre,
        fun rc3 st3 ar4 cs3 s3 m3 hrc3 hStep3 => ?_⟩
      have hStep13 := CaStep.trans hStep12 hStep3
      dsimp only; refine ⟨fun h13 hwf3 hsc3 hDen3 _ hm3 => ?_, fun h03 hm3 => ?_⟩
      · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
        have hsc3_1 := hsc3 hsc2_1
        have hDen3' : caDen cs3.toRef s3 =
            some (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (CReal.ofRat (reS.toInt : Rat), 0)) :=
          hDen3 _ hDen2 (fun _ => ⟨by
            intro h0; have h1 : cSqrt (CReal.ofRat 3) = 0 := congrArg Prod.fst h0
            have hs3 := cSqrt_mul_self ((CReal.ofRat_le_iff 0 3).mpr (by decide))
            rw [h1, CReal.zero_mul] at hs3
            exact ((cReal_ofRat_lt_iff 0 3).mpr (by decide)).2 hs3, hsc2_1⟩)
        refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st3, ar4, cs3, _, hStep13.1, hStep13.2.2.1, by framecalc using hm3,
          fun rc4 st4 ar5 cs4 ic4 m4 hrc4 hStep4 => ?_⟩
        have hStep14 := CaStep.trans hStep13 hStep4
        dsimp only; refine ⟨fun h14 hwf4 hsc4 hDen4 hm4 => ?_, fun h04 hm4 => ?_⟩
        · subst h14; fbranch hbad4 _hok4; · exact absurd hbad4 (by decide)
          have hMs2Pre : (CaCtxFullAt L ctx st4 ar5 cs4 ⋆
              CaUnaryPre L st4 cs4 ic ic ic4
                (CaFullAt st3 s s3 ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)) m4 := by
            obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm4 :
              (CaCtxFullAt L ctx st4 ar5 cs4 ⋆ (CaFullAt st4 ic ic4 ⋆
                (CaFullAt st3 s s3 ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R))) m4)
            exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caFullAt_to_unaryPre_self hO⟩
          refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st4, ar5, cs4, ic4, _, hStep14.1, hStep14.2.2.1, hwf4, trivial, hMs2Pre,
            fun rc5 st5 ar6 cs5 ic5 m5 hrc5 hStep5 => ?_⟩
          have hStep15 := CaStep.trans hStep14 hStep5
          dsimp only; refine ⟨fun h15 hwf5 hsc5 hDen5 _ hm5 => ?_, fun h05 hm5 => ?_⟩
          · subst h15; fbranch hbad5 _hok5; · exact absurd hbad5 (by decide)
            have hsc5_1 := hsc5 hsc4
            have hDen5' : caDen cs5.toRef ic5 =
                some (CComplex.cMul (0, 1) (CReal.ofRat (imS.toInt : Rat), 0)) :=
              hDen5 _ hDen4 (fun _ => ⟨by intro h; have := congrArg Prod.snd h; grind, hsc4⟩)
            have hcs3Wf : cs3.Wf L :=
              (caCtxFullAt_unpack
                (by framecalc using hm3 : (CaCtxFullAt L ctx st3 ar4 cs3 ⋆ _) m3)).1
            have hcs35 := CaCtxState.Extends.trans hStep4.2.2.2.2.1 hStep5.2.2.2.2.1
            have hm5S := sep_mono (P' := CaFullAt st5 s s3)
              (fun _ h => CaFullAt.mono (PoolState.Extends.trans hStep4.2.1 hStep5.2.1) h)
              (by framecalc using hm5 : (CaFullAt st3 s s3 ⋆ _) m5)
            have hAddPre : (CaCtxFullAt L ctx st5 ar6 cs5 ⋆
                CaBinPre L st5 cs5 s s ic s3 ic5
                  (CaFullAt st5 ic ic5 ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)) m5 := by
              obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hm5S :
                (CaCtxFullAt L ctx st5 ar6 cs5 ⋆ (CaFullAt st5 s s3 ⋆
                  (CaFullAt st5 ic ic5 ⋆ CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R))) m5)
              exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
                caFullAt_caReads_to_binPre_self (L := L) (st := st5) (cs := cs5) hO
                  (fun _ hR =>
                    caFullAt_to_caReads (R := CaFullAt st1 t (.rat 3) ⋆ CaFullSlot resPtr ⋆ R)
                    (by framecalc using hR))⟩
            have hwfS5 := caElemWf_mono_ctx hcs35 hwf3
            have hscS5 : caFieldScale cs5 (caElemFieldIdx s3) = 1 := by
              rw [caFieldScale_elem_mono hcs3Wf hcs35 hwf3]; exact hsc3_1
            refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st5, ar6, cs5, s3, ic5, _, hStep15.1, hStep15.2.2.1, hwfS5, hwf5, hAddPre,
              fun rc6 st6 ar7 cs6 s6 m6 hrc6 hStep6 => ?_⟩
            have hStep16 := CaStep.trans hStep15 hStep6
            dsimp only; refine ⟨fun h16 hwf6 hsc6 hDen6 _ hm6 => ?_, fun h06 hm6 => ?_⟩
            · subst h16; fbranch hbad6 _hok6; · exact absurd hbad6 (by decide)
              wp_unfold
              have hsc6_1 := hsc6 hscS5 hsc5_1
              have hDen6' : caDen cs6.toRef s6 =
                  some (CComplex.cAdd
                    (CComplex.cMul (cSqrt (CReal.ofRat 3), 0) (CReal.ofRat (reS.toInt : Rat), 0))
                    (CComplex.cMul (0, 1) (CReal.ofRat (imS.toInt : Rat), 0))) :=
                hDen6 (caFieldCompatible_of_scale_one hscS5 hsc5_1) _ _
                  (caDen_mono_ctx hcs3Wf hcs35 hDen3') hDen5' trivial
              have hDsPre : (CaCtxFullAt L ctx st6 ar7 cs6 ⋆
                  CaUnaryPre L st6 cs6 resPtr s s6
                    (CaFullAt st6 s s6 ⋆ CaFullAt st5 ic ic5 ⋆ CaFullAt st1 t (.rat 3) ⋆ R)) m6 :=
                caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm6)
                  (fun _ hR => Or.inl (caFullAt_to_caReads
                    (R := CaFullAt st5 ic ic5 ⋆ CaFullAt st1 t (.rat 3) ⋆ R)
                      (by framecalc using hR)))
              refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st6, ar7, cs6, s6, _, hStep16.1, hStep16.2.2.1, hwf6, by decide, hDsPre,
                fun rc7 st7 ar8 cs7 xr m7 hrc7 hStep7 => ?_⟩
              have hStep17 := CaStep.trans hStep16 hStep7
              dsimp only; refine ⟨fun h17 hwfR hscR hDenR _ hm7 => ?_, fun h07 hm7 => ?_⟩
              · subst h17; wp_unfold
                refine hSucc st7 ar8 cs7 xr _ m7 hStep17 hwfR (hscR hsc6_1) (Or.inl ?_)
                  (by framecalc using hm7)
                have h2i : (BitVec.signExtend 64 (2#32)).toInt = 2 := by decide
                have hD := hDenR _ hDen6' (fun h => by rw [h2i] at h; omega)
                rw [h2i, hRe, hIm] at hD
                exact hD.trans (congrArg some (caRoot_exact_q12 hT hp hgcd))
              · subst h07; wp_unfold; exact hFail st7 ar8 cs7 _ m7 hStep17 (by framecalc using hm7)
            · subst h06; fbranch _hok6 hbad6
              · wp_unfold; exact hFail st6 ar7 cs6 _ m6 hStep16 (by framecalc using hm6)
              · exact absurd rfl hbad6
          · subst h05; fbranch _hok5 hbad5
            · wp_unfold; exact hFail st5 ar6 cs5 _ m5 hStep15 (by framecalc using hm5)
            · exact absurd rfl hbad5
        · subst h04; fbranch _hok4 hbad4
          · wp_unfold; exact hFail st4 ar5 cs4 _ m4 hStep14 (by framecalc using hm4)
          · exact absurd rfl hbad4
      · subst h03; fbranch _hok3 hbad3
        · wp_unfold; exact hFail st3 ar4 cs3 _ m3 hStep13 (by framecalc using hm3)
        · exact absurd rfl hbad3
    · subst h02; fbranch _hok2 hbad2
      · wp_unfold; exact hFail st2 ar3 cs2 _ m2 hStep12 (by framecalc using hm2)
      · exact absurd rfl hbad2
  · subst h01; fbranch _hok1 hbad1
    · wp_unfold; exact hFail st1 ar2 cs _ m1 hStep1 (by framecalc using hm1)
    · exact absurd rfl hbad1

theorem caRoot_rad_bound {p q : Nat} {r0 r1 r2 : Rat}
    (hq5 : 5 ≤ q) (hp : p < q) (hgcd : Nat.gcd p q = 1)
    (hr0 : r0 ≤ 1 / (2 : Rat) ^ 120)
    (hr1 : r1 ≤ ((2 * p : Nat) : Rat) * r0 + max (1 : Rat) ((2 * p : Nat) : Rat) / (2 : Rat) ^ 116)
    (hr2 : r2 ≤ r1 / (q : Rat) + 1 / (2 : Rat) ^ 116) :
    r2 ≤ 1 / (2 : Rat) ^ 100 := by
  have hpPos : 1 ≤ p := by
    by_cases hp0 : p = 0
    · subst hp0; simp at hgcd; omega
    · omega
  have h1le2p : (1 : Rat) ≤ ((2 * p : Nat) : Rat) := by
    change ((1 : Nat) : Rat) ≤ ((2 * p : Nat) : Rat)
    exact Rat.natCast_le_natCast.mpr (by omega)
  have hmaxEq : max (1 : Rat) ((2 * p : Nat) : Rat) = ((2 * p : Nat) : Rat) := by
    change (if (1 : Rat) ≤ ((2 * p : Nat) : Rat) then ((2 * p : Nat) : Rat) else 1) = _
    simp only [h1le2p, ↓reduceIte]
  rw [hmaxEq] at hr1
  have hqPos : (0 : Rat) < (q : Rat) := Rat.natCast_pos.mpr (by omega)
  have h2pq : ((2 * p : Nat) : Rat) / (q : Rat) ≤ 2 := by
    have hlt : ((2 * p : Nat) : Rat) ≤ 2 * (q : Rat) := calc
      ((2 * p : Nat) : Rat) ≤ ((2 * q : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      _ = 2 * (q : Rat) := Rat.natCast_mul 2 q
    have hm := Rat.mul_le_mul_of_nonneg_right hlt (Rat.le_of_lt (Rat.inv_pos.mpr hqPos))
    have hqNe : (q : Rat) ≠ 0 := Rat.ne_of_gt hqPos
    rw [Rat.div_def]; grind
  have hpowPos : ∀ k : Nat, (0 : Rat) < (2 : Rat) ^ k := fun k => by
    induction k with
    | zero => rw [Rat.pow_zero]; decide
    | succ t iht => rw [Rat.pow_succ]; grind
  have hpowAdd : ∀ a b : Nat, (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b := by
    intro a b; induction b with
    | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
    | succ t iht => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, iht]; grind
  have h120_pos : (0 : Rat) < 1 / (2 : Rat) ^ 120 := by
    rw [Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (hpowPos 120))
  have h116_pos : (0 : Rat) < 1 / (2 : Rat) ^ 116 := by
    rw [Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (hpowPos 116))
  have hr1' : r1 ≤ ((2 * p : Nat) : Rat) * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hr0 (Rat.natCast_nonneg (a := 2 * p))
    have h2 : ((2 * p : Nat) : Rat) / (2 : Rat) ^ 116 = ((2 * p : Nat) : Rat) *
      (1 / (2 : Rat) ^ 116) := by
      rw [Rat.div_def, Rat.div_def]; grind
    have h3 : ((2 * p : Nat) : Rat) * (1 / (2 : Rat) ^ 120) +
        ((2 * p : Nat) : Rat) * (1 / (2 : Rat) ^ 116) =
        ((2 * p : Nat) : Rat) * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) := by grind
    rw [h2] at hr1
    exact Rat.le_trans hr1 (by rw [← h3]; exact Rat.add_le_add_right.mpr h1)
  have hr2' : r1 / (q : Rat) ≤ 2 * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) := by
    rw [Rat.div_def]
    have h1 := Rat.mul_le_mul_of_nonneg_right hr1' (Rat.le_of_lt (Rat.inv_pos.mpr hqPos))
    have h2 : ((2 * p : Nat) : Rat) * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) * (q : Rat)⁻¹ =
        (((2 * p : Nat) : Rat) / (q : Rat)) * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) := by
      rw [Rat.div_def]; grind
    rw [h2] at h1
    have hnn : (0 : Rat) ≤ 1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116 := by grind
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right h2pq hnn)
  have hnum : 2 * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) + 1 / (2 : Rat) ^ 116 ≤
      1 / (2 : Rat) ^ 100 := by
    have hp120 : (2 : Rat) ^ 120 = (2 : Rat) ^ 100 * (2 : Rat) ^ 20 := hpowAdd 100 20
    have hp116 : (2 : Rat) ^ 116 = (2 : Rat) ^ 100 * (2 : Rat) ^ 16 := hpowAdd 100 16
    have h16 : (2 : Rat) ^ 16 = 65536 := by
      change ((2 : Nat) : Rat) ^ 16 = 65536; rw [← Rat.natCast_pow]; rfl
    have h20 : (2 : Rat) ^ 20 = 1048576 := by
      change ((2 : Nat) : Rat) ^ 20 = 1048576; rw [← Rat.natCast_pow]; rfl
    have h100p := hpowPos 100
    have h100i : (0 : Rat) ≤ ((2 : Rat) ^ 100)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h100p)
    have hc : (2 : Rat) * (1 / 1048576 + 1 / 65536) + 1 / 65536 ≤ 1 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hc h100i
    have hL : ((2 : Rat) ^ 100)⁻¹ * (2 * (1 / 1048576 + 1 / 65536) + 1 / 65536) =
        2 * (1 / (2 : Rat) ^ 120 + 1 / (2 : Rat) ^ 116) + 1 / (2 : Rat) ^ 116 := by
      rw [hp120, hp116, h16, h20, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
      have hne := Rat.ne_of_gt h100p; grind
    have hR : ((2 : Rat) ^ 100)⁻¹ * 1 = 1 / (2 : Rat) ^ 100 := by
      rw [Rat.mul_one, Rat.div_def, Rat.one_mul]
    rwa [hL, hR] at hm
  exact Rat.le_trans hr2 (Rat.le_trans (Rat.add_le_add_right.mpr hr2') hnum)

set_option maxHeartbeats 400000 in

end

end LeanQbe.T.Examples.Flint.Proofs
