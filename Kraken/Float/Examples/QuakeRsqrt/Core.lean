/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# QuakeRsqrt.Core: Format-Parametric Bit-Hack & Newton-Raphson Theory over `NondetNormalFloat`

Shared verification library for IEEE 754 fast inverse square root (`Q_rsqrt`) parameterized over
any IEEE binary floating-point format `f : Format` under `NondetNormalFloat` (sound across all 6
rounding modes, both tininess rules, and all MXCSR/FPCR FTZ/DAZ states).
-/

namespace QuakeRsqrt

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format
open NondetNormalFloat
open Rat (le_trans le_of_lt mul_nonneg mul_pos le_of_mul_le_mul_right)

abbrev Format := Float.Model.Format

/-- Unit roundoff proxy `2^(-p)` where `p = f.mantissaBitsWithoutImplicit`. -/
def unitUlp (f : Format) : Rat := (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int))

/-- Exact `0.5` in IEEE format `f`. -/
def halfBits (f : Format) : Bits f :=
  ⟨BitVec.ofNat f.numBits ((f.exponentBias - 1) * 2 ^ f.mantissaBitsWithoutImplicit)⟩

/-- Exact `1.5` in IEEE format `f`. -/
def threeHalfsBits (f : Format) : Bits f :=
  ⟨BitVec.ofNat f.numBits
    (f.exponentBias * 2 ^ f.mantissaBitsWithoutImplicit +
      2 ^ (f.mantissaBitsWithoutImplicit - 1))⟩

/-- Iconic Quake III bit-level initial guess `i := K - (x.raw >>> 1)`. -/
def bitHack {f : Format} (K : BitVec f.numBits) (x : Bits f) : Bits f :=
  ⟨K - (x.raw >>> 1)⟩

/-- Single Newton-Raphson iteration in C left-associative order: `y * (1.5 - ((x2 * y) * y))`. -/
def newtonStep {f : Format} (x2 threehalfs y : Bits f) : WP (Bits f) :=
  fun Q =>
    mul x2 y fun xy =>
      mul xy y fun t =>
        sub threehalfs t fun d =>
          mul y d Q

/-- Single Newton-Raphson iteration in right-associated order: `y * (1.5 - (x2 * (y * y)))`. -/
def newtonStepRight {f : Format} (x2 threehalfs y : Bits f) : WP (Bits f) :=
  fun Q =>
    mul y y fun yy =>
      mul x2 yy fun t =>
        sub threehalfs t fun d =>
          mul y d Q

/-- `n` sequential Newton-Raphson iterations in C left-associative order. -/
def newtonSteps {f : Format} (x2 threehalfs : Bits f) : Nat → Bits f → WP (Bits f)
  | 0, y => fun Q => Q y
  | n + 1, y => fun Q => newtonStep x2 threehalfs y fun y' => newtonSteps x2 threehalfs n y' Q

/-- `n` sequential Newton-Raphson iterations in right-associated order. -/
def newtonStepsRight {f : Format} (x2 threehalfs : Bits f) : Nat → Bits f → WP (Bits f)
  | 0, y => fun Q => Q y
  | n + 1, y => fun Q =>
      newtonStepRight x2 threehalfs y fun y' => newtonStepsRight x2 threehalfs n y' Q

/-- Quadratic Newton-Raphson error recurrence: `ε' = (3/2) ε² + (1/2) ε³ + 6 * 2^(-p)`. -/
def newtonNextErr (u ε : Rat) : Rat :=
  (3 / 2 : Rat) * ε * ε + (1 / 2 : Rat) * ε * ε * ε + 6 * u

/-- Relative accuracy predicate for `y ≈ 1 / √x` in `Rat`: `0 < yv ∧ (1 - ε)² ≤ yv² * xv ≤ (1 + ε)²`. -/
def RelAcc (xv yv ε : Rat) : Prop :=
  0 < yv ∧ (1 - ε) * (1 - ε) ≤ yv * yv * xv ∧ yv * yv * xv ≤ (1 + ε) * (1 + ε)

/-! ## Section 1: Basic `Rat` Algebra & Bit-Field Helpers -/

theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e :=
  Rat.zpow_pos (by decide : (0 : Rat) < 2)

private theorem zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

private theorem two_pow_nat (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by
  simp [Rat.zpow_natCast]

private theorem nat_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h
private theorem nat_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr h
private theorem mul_le_l {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc
private theorem mul_le_r {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right h hc
private theorem mul_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_trans (mul_le_r h1 hc) (mul_le_l h2 hb)
private theorem sq_le {a b : Rat} (h : a ≤ b) (ha : 0 ≤ a) : a * a ≤ b * b := mul_le h h ha (le_trans ha h)

theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (k : Int) := by simpa [Rat.zpow_natCast] using nat_le (Nat.one_le_two_pow (n := k))
  rw [show e2 = e1 + k by omega, zpow_add]
  simpa using mul_le_l h1 (le_of_lt (rat_zpow_pos e1))

private theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact mul_nonneg h h
  · have := mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -a by grind); grind

private theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  rcases Rat.le_iff_eq_or_lt.mp hb with hp | he
  · exact mul_nonneg ha (le_of_lt (Rat.inv_pos.mpr hp))
  · rw [← he]; simp [Rat.inv_zero]

private theorem div_mul_cancel {a b : Rat} (h : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b h, Rat.mul_one]

private theorem mul_inv (a b : Rat) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  by_cases ha : a = 0; · subst ha; simp [Rat.inv_zero]
  by_cases hb : b = 0; · subst hb; simp [Rat.inv_zero]
  have hab : a * b ≠ 0 := fun h => ha <| by
    simpa [Rat.mul_assoc, Rat.mul_inv_cancel b hb] using congrArg (· * b⁻¹) h
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc b, Rat.mul_inv_cancel b hb, Rat.one_mul, Rat.mul_inv_cancel a ha]
  simpa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, eq_comm] using congrArg ((a * b)⁻¹ * ·) h1

private theorem min_le_l (a b : Rat) : min a b ≤ a := by simp only [min]; split <;> grind
private theorem min_le_r (a b : Rat) : min a b ≤ b := by simp only [min]; split <;> grind
private theorem le_max_l (a b : Rat) : a ≤ max a b := by simp only [max]; split <;> grind
private theorem le_max_r (a b : Rat) : b ≤ max a b := by simp only [max]; split <;> grind

private theorem le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  refine ⟨fun h => by simpa [div_mul_cancel hne] using mul_le_r h (le_of_lt hc), fun h => ?_⟩
  have := mul_le_r h (le_of_lt (Rat.inv_pos.mpr hc))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at this

private theorem div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := by grind
  refine ⟨fun h => by simpa [div_mul_cancel hne] using mul_le_r h (le_of_lt hb), fun h => ?_⟩
  have := mul_le_r h (le_of_lt (Rat.inv_pos.mpr hb))
  rwa [Rat.mul_assoc, Rat.mul_inv_cancel b hne, Rat.mul_one, ← Rat.div_def] at this

private theorem le_of_sq {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases Rat.le_total (a := a) (b := b) with hle | hge; · exact hle
  rcases Rat.le_iff_lt_or_eq.mp hge with hlt | _
  · have := mul_le_l (le_of_lt hlt) hb; have := Rat.mul_lt_mul_of_pos_right hlt (by grind : 0 < a); grind
  · grind

private theorem two_pow_pred {n : Nat} (hn : 1 ≤ n) : 2 ^ (n - 1) * 2 = 2 ^ n := by
  rw [← Nat.pow_succ]; congr 1; omega

theorem minNormal_pos (f : Format) : (0 : Rat) < minNormal f := rat_zpow_pos (emin f)

theorem maxFinite_pos (f : Format) : (0 : Rat) < maxFinite f := by
  unfold maxFinite
  have := Nat.one_lt_two_pow (n := f.mantissaBits) (by unfold Format.mantissaBits; omega)
  exact mul_pos (Rat.natCast_pos.mpr (by omega)) (rat_zpow_pos _)

theorem two_pow_emax_le_maxFinite (f : Format) : (2 : Rat) ^ (emax f) ≤ maxFinite f := by
  let p := f.mantissaBitsWithoutImplicit; unfold maxFinite Format.mantissaBits emax
  have hpow : 2 ^ p ≤ 2 ^ (1 + p) - 1 := by rw [Nat.pow_add, Nat.pow_one]; have := Nat.one_le_two_pow (n := p); omega
  have h1 : ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ ((f.exponentBias : Int) - p) = (2 : Rat) ^ (f.exponentBias : Int) := by
    rw [two_pow_nat, ← zpow_add]; congr 1; omega
  exact h1 ▸ mul_le_r (nat_le hpow) (le_of_lt (rat_zpow_pos _))

private theorem maxFinite_lt_two_pow_emax_succ (f : Format) : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  let p := f.mantissaBitsWithoutImplicit; unfold maxFinite Format.mantissaBits emax
  have hlt : ((2 ^ (1 + p) - 1 : Nat) : Rat) < (2 : Rat) ^ ((1 + p : Nat) : Int) := by
    rw [← two_pow_nat]; have := Nat.two_pow_pos (1 + p); exact nat_lt (by omega)
  have hmul := Rat.mul_lt_mul_of_pos_right hlt (rat_zpow_pos ((f.exponentBias : Int) - p))
  have heq : (2 : Rat) ^ ((1 + p : Nat) : Int) * (2 : Rat) ^ ((f.exponentBias : Int) - p) = (2 : Rat) ^ ((f.exponentBias : Int) + 1) := by
    rw [← zpow_add]; congr 1; omega
  exact heq ▸ hmul

theorem minNormal_le_maxFinite (f : Format) : minNormal f ≤ maxFinite f :=
  le_trans (rat_zpow_mono (by
    unfold emin emax Format.exponentBias
    have := f.he; have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by omega); omega))
    (two_pow_emax_le_maxFinite f)

/-- Construct a `Bits f` from sign `false`, biased exponent `E`, and mantissa `m`. -/
def mkPosBits (f : Format) (E m : Nat) : Bits f :=
  ⟨BitVec.ofNat f.numBits (E * 2 ^ f.mantissaBitsWithoutImplicit + m)⟩

theorem mkPosBits_fields (f : Format) (E m : Nat)
    (hE : E < 2 ^ f.exponentBits) (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    let a := mkPosBits f E m
    a.sign = false ∧ a.exp.toNat = E ∧ a.mant.toNat = m ∧
    a.raw.toNat = E * 2 ^ f.mantissaBitsWithoutImplicit + m := by
  let p := f.mantissaBitsWithoutImplicit; have hm' : m < 2 ^ p := hm
  have hnum : f.numBits = 1 + (f.exponentBits + p) := by unfold Format.numBits; omega
  have hlt_ep : E * 2 ^ p + m < 2 ^ (f.exponentBits + p) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ hE)
  have hraw : (mkPosBits f E m).raw.toNat = E * 2 ^ p + m := by
    simp [mkPosBits, p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show E * 2 ^ p + m < 2 ^ f.numBits by rw [hnum, Nat.pow_add, Nat.pow_one]; omega)]
  refine ⟨?_, ?_, ?_, hraw⟩
  · simp only [Bits.sign, BitVec.msb_eq_decide, hraw, decide_eq_false_iff_not]
    rw [show f.numBits - 1 = f.exponentBits + p by omega]; omega
  · simp only [Bits.exp, unpackExponent, BitVec.extractLsb'_toNat, hraw, Nat.shiftRight_eq_div_pow]
    rw [Nat.mul_comm E, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, Nat.add_zero, Nat.mod_eq_of_lt hE]
  · simp only [Bits.mant, unpackMantissa, BitVec.extractLsb'_toNat, hraw, p,
      Nat.shiftRight_zero, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]

theorem mkPosBits_normVal? (f : Format) (E m : Nat)
    (hE1 : 1 ≤ E) (hE2 : E < 2 ^ f.exponentBits - 1)
    (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    (mkPosBits f E m).normVal? =
      some (.fin false
        (((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
          (2 : Rat) ^ ((E : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit))) := by
  obtain ⟨hs, he, hm', _⟩ := mkPosBits_fields f E m (by omega) hm
  simp [Bits.normVal?, hs, he, hm', BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj,
    show E ≠ 2 ^ f.exponentBits - 1 by omega, show E ≠ 0 by omega]

theorem normalRep_mkPos (f : Format) (E m : Nat)
    (hE1 : 1 ≤ E) (hE2 : E < 2 ^ f.exponentBits - 1)
    (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    NormalRep f
      (((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
        (2 : Rat) ^ ((E : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)) :=
  ⟨mkPosBits f E m, by simp [Bits.toNormalRat?, mkPosBits_normVal? f E m hE1 hE2 hm]⟩

/-- Decompose a positive normal float `a : Bits f` into its exact bit-fields `E` and `m`. -/
theorem pos_normal_fields {f : Format} {a : Bits f} {q : Rat}
    (ha : a.normVal? = some (.fin false q)) (hq : 0 < q) :
    a.sign = false ∧
    1 ≤ a.exp.toNat ∧ a.exp.toNat < 2 ^ f.exponentBits - 1 ∧
    a.mant.toNat < 2 ^ f.mantissaBitsWithoutImplicit ∧
    a.raw.toNat = a.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat ∧
    q = ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
      (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) := by
  let p := f.mantissaBitsWithoutImplicit
  have hm := a.mant.isLt; unfold Bits.normVal? at ha
  split at ha
  · split at ha <;> cases ha
  · rename_i hne_all; split at ha
    · split at ha
      · simp only [Option.some.injEq, Val.fin.injEq] at ha; rcases ha with ⟨_, rfl⟩; exact absurd hq (by decide)
      · cases ha
    · rename_i hne_zero; simp only [Option.some.injEq, Val.fin.injEq] at ha; rcases ha with ⟨hsign, hqeq⟩
      have hE1 : 1 ≤ a.exp.toNat := by
        have : a.exp.toNat ≠ 0 := fun h0 => hne_zero (by rw [beq_iff_eq, ← BitVec.toNat_inj]; simp [h0])
        omega
      have hE2 : a.exp.toNat < 2 ^ f.exponentBits - 1 := by
        have := a.exp.isLt
        have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := fun h =>
          hne_all (by rw [beq_iff_eq, BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj]; simp [h])
        omega
      have hraw_lt : a.raw.toNat < 2 ^ (f.exponentBits + p) := by
        have hmsb : a.raw.msb = false := hsign
        rw [BitVec.msb_eq_decide, decide_eq_false_iff_not,
          show f.numBits - 1 = f.exponentBits + p by unfold Format.numBits; omega] at hmsb; omega
      have hraw_eq : a.raw.toNat = a.exp.toNat * 2 ^ p + a.mant.toNat := by
        have hdiv_lt : a.raw.toNat / 2 ^ p < 2 ^ f.exponentBits := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact hraw_lt
        have h1 : a.mant.toNat = a.raw.toNat % 2 ^ p := by
          simp only [Bits.mant, unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, p]
        have h2 : a.exp.toNat = a.raw.toNat / 2 ^ p := by
          simp only [Bits.exp, unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, p, Nat.mod_eq_of_lt hdiv_lt]
        rw [h1, h2, Nat.mul_comm]; exact (Nat.div_add_mod a.raw.toNat (2 ^ p)).symm
      rw [hsign] at hqeq; simp only [Bool.false_eq_true, ↓reduceIte] at hqeq
      exact ⟨hsign, hE1, hE2, hm, hraw_eq, hqeq.symm⟩

theorem halfBits_normVal? (f : Format) (he : 3 ≤ f.exponentBits) :
    (halfBits f).normVal? = some (.fin false (1 / 2 : Rat)) := by
  let p := f.mantissaBitsWithoutImplicit
  have := two_pow_pred (by omega : 1 ≤ f.exponentBits)
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ f.exponentBits - 1)
  have hB : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  rw [show halfBits f = mkPosBits f (f.exponentBias - 1) 0 by simp [halfBits, mkPosBits],
    mkPosBits_normVal? f (f.exponentBias - 1) 0 (by omega) (by omega) (Nat.two_pow_pos _)]
  congr 2
  rw [show ((f.exponentBias - 1 : Nat) : Int) - f.exponentBias - p = (-1 : Int) - p by omega,
    Nat.add_zero, two_pow_nat, ← zpow_add, show (p : Int) + (-1 - p) = -1 by omega, Rat.zpow_neg, Rat.zpow_one]; grind

theorem threeHalfsBits_normVal? (f : Format) (he : 3 ≤ f.exponentBits)
    (hp : 1 ≤ f.mantissaBitsWithoutImplicit) :
    (threeHalfsBits f).normVal? = some (.fin false (3 / 2 : Rat)) := by
  let p := f.mantissaBitsWithoutImplicit; have hp' : 1 ≤ p := hp
  have := two_pow_pred (by omega : 1 ≤ f.exponentBits)
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ f.exponentBits - 1)
  have hB : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  rw [show threeHalfsBits f = mkPosBits f f.exponentBias (2 ^ (p - 1)) by simp [threeHalfsBits, mkPosBits, p],
    mkPosBits_normVal? f f.exponentBias (2 ^ (p - 1)) (by omega) (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))]
  congr 2
  rw [show 2 ^ p + 2 ^ (p - 1) = 3 * 2 ^ (p - 1) by have := two_pow_pred hp'; omega,
    show (f.exponentBias : Int) - f.exponentBias - p = -1 - ((p - 1 : Nat) : Int) by omega,
    Rat.natCast_mul, two_pow_nat, Rat.mul_assoc, ← zpow_add,
    show ((p - 1 : Nat) : Int) + (-1 - ((p - 1 : Nat) : Int)) = -1 by omega, Rat.zpow_neg, Rat.zpow_one]; grind

/-! ## Section 2: `NondetNormalFloat` Faithful-Rounding & Exactness Rules -/

/-- Exact rounding of any positive normal-representable rational in `[minNormal f, maxFinite f]`. -/
theorem rounds_exact_of_normalRep {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : NormalRep f q) (hlo : minNormal f ≤ q) (_hhi : q ≤ maxFinite f)
    (hr : Rounds f q zs r) :
    r.normVal? = some (.fin false q) := by
  have hqpos : 0 < q := by have := minNormal_pos f; grind
  obtain ⟨_, hs⟩ := WPTactic.Normal.normVal?_of_toNormalRat? (WPTactic.rounds_exact hrep hr)
  simp only [Rounds, hs] at hr; exact hr.1.2.1 hqpos ▸ hs

private theorem exists_binade {q : Rat} (hq : 0 < q) :
    ∃ k : Int, (2 : Rat) ^ k ≤ q ∧ q < (2 : Rat) ^ (k + 1) := by
  have hnd : (q.num : Rat) / (q.den : Rat) = q := by
    rw [Rat.div_def, show (q.num : Rat) = Rat.divInt q.num 1 by apply Rat.ext <;> simp [Rat.num_divInt, Rat.den_divInt],
      show (q.den : Rat)⁻¹ = Rat.divInt 1 (q.den : Int) by rw [Rat.inv_def]; rfl,
      Rat.divInt_mul_divInt, Int.mul_one, Int.one_mul, Rat.num_divInt_den]
  have hdp : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
  have hnp : 0 < q.num := Rat.intCast_lt_intCast.mp <| by
    have h1 : (0 : Rat) < ((q.num : Rat) / (q.den : Rat)) * (q.den : Rat) := hnd.symm ▸ mul_pos hq hdp
    rwa [div_mul_cancel (by grind)] at h1
  let n := q.num.toNat; let e0 : Int := (n.log2 : Int) - (q.den.log2 : Int) - 1
  have hq_eq : q = (n : Rat) / (q.den : Rat) := by
    have : (q.num : Rat) = (n : Rat) := by rw [← Rat.intCast_natCast]; congr 1; omega
    rw [← this, hnd]
  have hlow : (2 : Rat) ^ e0 < q := by
    rw [hq_eq, Rat.lt_div_iff hdp]
    have h2 := Rat.mul_lt_mul_of_pos_left (two_pow_nat (q.den.log2 + 1) ▸ nat_lt (Nat.lt_log2_self (n := q.den))) (rat_zpow_pos e0)
    rw [← zpow_add, show e0 + ((q.den.log2 + 1 : Nat) : Int) = n.log2 by omega, ← two_pow_nat] at h2
    have := nat_le (Nat.log2_self_le (n := n) (by omega)); grind
  have hhigh : q < (2 : Rat) ^ (e0 + 2) := by
    rw [hq_eq, Rat.div_lt_iff hdp]
    have h2 := mul_le_l (two_pow_nat q.den.log2 ▸ nat_le (Nat.log2_self_le (by have := q.den_pos; omega)))
      (le_of_lt (rat_zpow_pos (e0 + 2)))
    rw [← zpow_add, show e0 + 2 + q.den.log2 = ((n.log2 + 1 : Nat) : Int) by omega, ← two_pow_nat] at h2
    have := nat_lt (Nat.lt_log2_self (n := n)); grind
  by_cases hmid : (2 : Rat) ^ (e0 + 1) ≤ q
  · exact ⟨e0 + 1, hmid, by simpa [Int.add_assoc] using hhigh⟩
  · exact ⟨e0, le_of_lt hlow, by grind⟩

private theorem normalRep_grid_point (f : Format) (k : Int) (t : Nat)
    (hk1 : emin f ≤ k) (hk2 : k ≤ emax f)
    (ht1 : 2 ^ f.mantissaBitsWithoutImplicit ≤ t)
    (ht2 : t ≤ 2 ^ (f.mantissaBitsWithoutImplicit + 1))
    (hmax : k = emax f → t < 2 ^ (f.mantissaBitsWithoutImplicit + 1)) :
    NormalRep f ((t : Rat) * (2 : Rat) ^ (k - f.mantissaBitsWithoutImplicit)) := by
  let p := f.mantissaBitsWithoutImplicit; have ht1' : 2 ^ p ≤ t := ht1; have ht2' : t ≤ 2 ^ (p + 1) := ht2
  have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ]; omega
  have h2e := two_pow_pred (by have := f.he; omega : 1 ≤ f.exponentBits)
  have hB : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  unfold emin at hk1; unfold emax at hk2 hmax
  by_cases htop : t = 2 ^ (p + 1)
  · have hk_lt : k < (f.exponentBias : Int) := by
      by_cases hke : k = (f.exponentBias : Int); · exact absurd htop (Nat.ne_of_lt (hmax hke))
      · omega
    let E := (k + 1 + f.exponentBias).toNat
    have hval : ((2 ^ p + 0 : Nat) : Rat) * (2 : Rat) ^ ((E : Int) - f.exponentBias - p) = (t : Rat) * (2 : Rat) ^ (k - p) := by
      rw [Nat.add_zero, htop, two_pow_nat, two_pow_nat, ← zpow_add, ← zpow_add]; congr 1; omega
    exact hval ▸ normalRep_mkPos f E 0 (by omega) (by dsimp [E]; omega) (Nat.two_pow_pos _)
  · let E := (k + f.exponentBias).toNat; let m := t - 2 ^ p
    have hval : ((2 ^ p + m : Nat) : Rat) * (2 : Rat) ^ ((E : Int) - f.exponentBias - p) = (t : Rat) * (2 : Rat) ^ (k - p) := by
      rw [show 2 ^ p + m = t by omega, show (E : Int) - f.exponentBias - p = k - p by omega]
    exact hval ▸ normalRep_mkPos f E m (by omega) (by dsimp [E]; omega) (by omega)

/-- **Fundamental faithful-rounding theorem for `NondetNormalFloat`**:
every rounding of `q ∈ [minNormal f, maxFinite f]` is a positive normal float in
`[minNormal f, maxFinite f]` within relative error `unitUlp f = 2^(-p)`. -/
theorem rounds_faithful {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q) (hhi : q ≤ maxFinite f) (hr : Rounds f q zs r) :
    ∃ rv : Rat,
      r.normVal? = some (.fin false rv) ∧
      minNormal f ≤ rv ∧ rv ≤ maxFinite f ∧
      (1 - unitUlp f) * q ≤ rv ∧ rv ≤ (1 + unitUlp f) * q := by
  have hqpos : 0 < q := by have := minNormal_pos f; grind
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_binade hqpos
  have hk_emin : emin f ≤ k := by
    by_cases h : emin f ≤ k; exact h
    have := rat_zpow_mono (show k + 1 ≤ emin f by omega); unfold minNormal at hlo; grind
  have hk_emax : k ≤ emax f := by
    by_cases h : k ≤ emax f; exact h
    have := maxFinite_lt_two_pow_emax_succ f; have := rat_zpow_mono (show emax f + 1 ≤ k by omega); grind
  let p := f.mantissaBitsWithoutImplicit; let ulp : Rat := (2 : Rat) ^ (k - (p : Int))
  have hulp_pos : 0 < ulp := rat_zpow_pos _
  let n_int := (q / ulp).floor
  have h2p_mul : ((2 ^ p : Nat) : Rat) * ulp = (2 : Rat) ^ k := by
    rw [two_pow_nat]; dsimp [ulp]; rw [← zpow_add]; congr 1; omega
  have h2p1_mul : ((2 ^ (p + 1) : Nat) : Rat) * ulp = (2 : Rat) ^ (k + 1) := by
    rw [two_pow_nat]; dsimp [ulp]; rw [← zpow_add]; congr 1; omega
  have hn_nn : ((2 ^ p : Nat) : Int) ≤ n_int := by
    rw [Rat.le_floor_iff, Rat.intCast_natCast, le_div_iff hulp_pos, h2p_mul]; exact hk_lo
  let n := n_int.toNat
  have hn_eq : (n : Int) = n_int := by have := Int.natCast_nonneg (2 ^ p); omega
  have hn_ge : 2 ^ p ≤ n := by omega
  have hn_lt : n < 2 ^ (p + 1) := Rat.natCast_lt_natCast.mp <| by
    have : (n : Rat) ≤ q / ulp := by rw [← Rat.intCast_natCast, hn_eq]; exact Rat.floor_le _
    have : q / ulp < ((2 ^ (p + 1) : Nat) : Rat) := (Rat.div_lt_iff hulp_pos).mpr (h2p1_mul ▸ hk_hi)
    grind
  let lo := (n : Rat) * ulp; let hi := ((n + 1 : Nat) : Rat) * ulp
  have hlo_le_q : lo ≤ q := (le_div_iff hulp_pos).mp (by rw [← Rat.intCast_natCast, hn_eq]; exact Rat.floor_le _)
  have hq_lt_hi : q < hi := (Rat.div_lt_iff hulp_pos).mp <| by
    rw [← Rat.intCast_natCast, show ((n + 1 : Nat) : Int) = n_int + 1 by omega]; exact Rat.lt_floor_add_one _
  have hlo_rep : NormalRep f lo := normalRep_grid_point f k n hk_emin hk_emax hn_ge (Nat.le_of_lt hn_lt) (fun _ => hn_lt)
  have hlo_min : minNormal f ≤ lo := le_trans (rat_zpow_mono hk_emin) (h2p_mul ▸ mul_le_r (nat_le hn_ge) (le_of_lt hulp_pos))
  unfold Rounds at hr
  cases hrv : r.normVal? with
  | none => rw [hrv] at hr; split at hr <;> grind
  | some v =>
    rw [hrv] at hr; cases v with
    | nan => exact hr.elim
    | inf _ => have := maxFinite_pos f; grind
    | fin s rv =>
      rcases hr with ⟨⟨_, hpos_s, _⟩, hbr⟩; cases hpos_s hqpos
      have hrv_lo : lo ≤ rv := (hbr lo hlo_rep).1 hlo_le_q
      have hrv_hi_max : rv ≤ hi ∧ rv ≤ maxFinite f := by
        by_cases hqe : q = lo
        · have hle : rv ≤ lo := (hbr lo hlo_rep).2 (hqe ▸ Rat.le_refl)
          exact ⟨le_trans hle (le_of_lt (hqe ▸ hq_lt_hi)), le_trans hle (hqe ▸ hhi)⟩
        · have hn1_max : k = emax f → n + 1 < 2 ^ (p + 1) := fun hke => by
            by_cases hlt : n + 1 < 2 ^ (p + 1); exact hlt
            have : lo = maxFinite f := by
              dsimp [lo, ulp]; rw [show n = 2 ^ (p + 1) - 1 by omega, hke]
              unfold maxFinite Format.mantissaBits; rw [show 1 + p = p + 1 by omega]
            grind
          have hrv_hi : rv ≤ hi :=
            (hbr _ (normalRep_grid_point f k (n + 1) hk_emin hk_emax (by dsimp [p] at *; omega) (by dsimp [p] at *; omega) hn1_max)).2
              (le_of_lt hq_lt_hi)
          have hhi_max : hi ≤ maxFinite f := by
            by_cases hke : k = emax f
            · have := hn1_max hke; dsimp [hi]; unfold maxFinite Format.mantissaBits
              rw [show 1 + f.mantissaBitsWithoutImplicit = p + 1 by dsimp [p]; omega,
                show ulp = (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) by dsimp [ulp, p]; rw [hke]]
              exact mul_le_r (nat_le (by omega)) (le_of_lt (rat_zpow_pos _))
            · exact le_trans (h2p1_mul ▸ mul_le_r (nat_le (show n + 1 ≤ 2 ^ (p + 1) by omega)) (le_of_lt hulp_pos))
                (le_trans (rat_zpow_mono (by omega)) (two_pow_emax_le_maxFinite f))
          exact ⟨hrv_hi, le_trans hrv_hi hhi_max⟩
      have hulp_le : ulp ≤ unitUlp f * q :=
        (show ulp = unitUlp f * (2 : Rat) ^ k by dsimp [ulp, unitUlp]; rw [← zpow_add]; congr 1; omega) ▸
          mul_le_l hk_lo (le_of_lt (rat_zpow_pos _))
      have : hi = lo + ulp := by dsimp [hi, lo]; rw [Rat.natCast_add]; grind
      exact ⟨rv, rfl, le_trans hlo_min hrv_lo, hrv_hi_max.2, by grind, by grind⟩

theorem mul_faithful {f : Format} {a b : Bits f} {av bv : Rat} {Q : Bits f → Prop}
    (ha : a.normVal? = some (.fin false av)) (hb : b.normVal? = some (.fin false bv))
    (hlo : minNormal f ≤ av * bv) (hhi : av * bv ≤ maxFinite f)
    (hQ : ∀ r rv, r.normVal? = some (.fin false rv) →
      minNormal f ≤ rv → rv ≤ maxFinite f →
      (1 - unitUlp f) * (av * bv) ≤ rv → rv ≤ (1 + unitUlp f) * (av * bv) → Q r) :
    mul a b Q := by
  wp_step; obtain ⟨rv, hrv, h1, h2, h3, h4⟩ := rounds_faithful hlo hhi hr; exact hQ r rv hrv h1 h2 h3 h4

theorem sub_faithful {f : Format} {a b : Bits f} {av bv : Rat} {Q : Bits f → Prop}
    (ha : a.normVal? = some (.fin false av)) (hb : b.normVal? = some (.fin false bv))
    (hlo : minNormal f ≤ av - bv) (hhi : av - bv ≤ maxFinite f)
    (hQ : ∀ r rv, r.normVal? = some (.fin false rv) →
      minNormal f ≤ rv → rv ≤ maxFinite f →
      (1 - unitUlp f) * (av - bv) ≤ rv → rv ≤ (1 + unitUlp f) * (av - bv) → Q r) :
    sub a b Q := by
  obtain ⟨_, _⟩ := WPTactic.Normal.normVal?_of_toNormalRat?
    (WPTactic.bits_neg_toNormalRat? (a := b) (q := bv) (by simp [Bits.toNormalRat?, hb]))
  unfold NondetNormalFloat.sub; wp_step
  obtain ⟨rv, hrv, h1, h2, h3, h4⟩ := rounds_faithful hlo hhi (by simpa [show av + -bv = av - bv by grind] using hr)
  exact hQ r rv hrv h1 h2 h3 h4

/-- Exact multiplication by `0.5` in `NondetNormalFloat` for `2 * minNormal f ≤ xv ≤ maxFinite f`. -/
theorem mul_half_exact {f : Format} (he : 3 ≤ f.exponentBits)
    {x : Bits f} {xv : Rat} {Q : Bits f → Prop}
    (hx : x.normVal? = some (.fin false xv))
    (hlo : 2 * minNormal f ≤ xv) (hhi : xv ≤ maxFinite f)
    (hQ : ∀ x2, x2.normVal? = some (.fin false (xv / 2)) → Q x2) :
    mul x (halfBits f) Q := by
  let p := f.mantissaBitsWithoutImplicit
  have hxpos : 0 < xv := by have := minNormal_pos f; grind
  obtain ⟨_, hE1, hE2, hm, _, hxv_eq⟩ := pos_normal_fields hx hxpos
  have hm' : x.mant.toNat < 2 ^ p := hm
  have hE2' : 2 ≤ x.exp.toNat := by
    by_cases h : 2 ≤ x.exp.toNat; exact h
    have hmul := Rat.mul_lt_mul_of_pos_right
      (nat_lt (show 2 ^ p + x.mant.toNat < 2 ^ (p + 1) by rw [Nat.pow_succ]; omega))
      (rat_zpow_pos ((1 : Int) - f.exponentBias - p))
    have hpow : ((2 ^ (p + 1) : Nat) : Rat) * (2 : Rat) ^ ((1 : Int) - f.exponentBias - p) = 2 * minNormal f := by
      rw [two_pow_nat, ← zpow_add, show minNormal f = (2 : Rat) ^ emin f from rfl,
        show (2 : Rat) * (2 : Rat) ^ emin f = (2 : Rat) ^ (1 + emin f) by rw [zpow_add, Rat.zpow_one]]
      congr 1; unfold emin; omega
    rw [show x.exp.toNat = 1 by omega] at hxv_eq; grind
  have hrep : NormalRep f (xv / 2) := by
    have h2m1 : (2 : Rat) ^ (-1 : Int) = 1 / 2 := by rw [Rat.zpow_neg, Rat.zpow_one]; grind
    have heq : ((2 ^ p + x.mant.toNat : Nat) : Rat) * (2 : Rat) ^ (((x.exp.toNat - 1 : Nat) : Int) - f.exponentBias - p) = xv / 2 := by
      rw [hxv_eq, show (((2 ^ p + x.mant.toNat : Nat) : Rat) * (2 : Rat) ^ ((x.exp.toNat : Int) - f.exponentBias - p)) / 2 =
          ((2 ^ p + x.mant.toNat : Nat) : Rat) * ((2 : Rat) ^ ((x.exp.toNat : Int) - f.exponentBias - p) * (2 : Rat) ^ (-1 : Int)) by grind,
        ← zpow_add]
      congr 2; omega
    exact heq ▸ normalRep_mkPos f (x.exp.toNat - 1) x.mant.toNat (by omega) (by omega) hm
  have _ := halfBits_normVal? f he
  wp_step; have := maxFinite_pos f
  exact hQ r (rounds_exact_of_normalRep hrep (by grind) (by grind) (by simpa [show xv * (1 / 2 : Rat) = xv / 2 by grind] using hr))

/-! ## Section 3: Format-Parametric Bit-Hack Cubic Analysis -/

private theorem cubic_bounds_gen {A u lo hi : Rat}
    (hlo : lo ≤ u) (hhi : u ≤ hi)
    (hC0 : 0 ≤ (2 * A + 1) / 3)
    (hhi_lim : 2 * hi ≤ 2 * A + 1 + 2 * ((2 / 3 : Rat) * (A - 1))) :
    let g : Rat → Rat := fun t => (A - t / 2) * (A - t / 2) * (1 + t)
    let C : Rat := (2 * A + 1) / 3
    min (g lo) (g hi) ≤ g u ∧ g u ≤ C * C * C := by
  intro g C; let uStar : Rat := (2 / 3 : Rat) * (A - 1)
  have hid (x : Rat) : C * C * C - g x = (1 / 4 : Rat) * (x - uStar) * (x - uStar) * (3 * C - (x - uStar)) := by
    dsimp [g, C, uStar]; grind
  have hub : g u ≤ C * C * C := by
    have := mul_nonneg (mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (sq_nonneg (u - uStar)))
      (by dsimp [C, uStar] at hC0 hhi_lim ⊢; grind : 0 ≤ 3 * C - (u - uStar))
    have := hid u; grind
  refine ⟨?_, hub⟩
  by_cases hle : u ≤ uStar
  · let du := uStar - u; let dl := uStar - lo
    have hfac : g u - g lo = (1 / 4 : Rat) * (u - lo) * (3 * C * (du + dl) + (du * du + du * dl + dl * dl)) := by
      have := hid u; have := hid lo; dsimp [du, dl]; grind
    have h1 := mul_nonneg (by grind : 0 ≤ 3 * C) (by dsimp [du, dl]; grind : 0 ≤ du + dl)
    have h2 := mul_nonneg (by dsimp [du]; grind : 0 ≤ du) (by dsimp [du]; grind : 0 ≤ du)
    have h3 := mul_nonneg (by dsimp [du]; grind : 0 ≤ du) (by dsimp [dl]; grind : 0 ≤ dl)
    have h4 := mul_nonneg (by dsimp [dl]; grind : 0 ≤ dl) (by dsimp [dl]; grind : 0 ≤ dl)
    have := mul_nonneg (mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (by grind : 0 ≤ u - lo))
      (by grind : 0 ≤ 3 * C * (du + dl) + (du * du + du * dl + dl * dl))
    exact le_trans (min_le_l _ _) (by grind)
  · let t := u - uStar; let t2 := hi - uStar
    have hfac : g u - g hi = (1 / 4 : Rat) * (t2 - t) * (t2 * (3 * C - t2 - t) + t * (3 * C - t)) := by
      have := hid u; have := hid hi; dsimp [t, t2]; grind
    have h1 := mul_nonneg (by dsimp [t2]; grind : 0 ≤ t2) (by dsimp [C, t, t2, uStar] at hhi_lim ⊢; grind : 0 ≤ 3 * C - t2 - t)
    have h2 := mul_nonneg (by dsimp [t]; grind : 0 ≤ t) (by dsimp [C, t, t2, uStar] at hhi_lim ⊢; grind : 0 ≤ 3 * C - t)
    have := mul_nonneg (mul_nonneg (by grind : (0 : Rat) ≤ 1 / 4) (by dsimp [t, t2]; grind : 0 ≤ t2 - t))
      (by grind : 0 ≤ t2 * (3 * C - t2 - t) + t * (3 * C - t))
    exact le_trans (min_le_r _ _) (by grind)

/-- Pure algebraic extremum theorem for `g(u) = (A - u / 2)² * (1 + u)` on `[lo, hi]`. -/
theorem cubic_bounds {A u lo hi : Rat}
    (hlo : lo ≤ u) (hhi : u ≤ hi)
    (hA : 1 ≤ A) (_hlo0 : 0 ≤ lo) (hhi1 : hi ≤ 1) :
    let g : Rat → Rat := fun t => (A - t / 2) * (A - t / 2) * (1 + t)
    let C : Rat := (2 * A + 1) / 3
    min (g lo) (g hi) ≤ g u ∧ g u ≤ C * C * C :=
  cubic_bounds_gen hlo hhi (by grind) (by grind)

/-- Closed-form lower bound on `y0² * x` from magic-constant mantissa fraction `μ = m_K / 2^p`. -/
def bitHackGMin (μ : Rat) : Rat :=
  min (min ((1 + μ) * (1 + μ) / 2) ((1 / 2 : Rat) + μ))
      (((3 / 2 : Rat) + μ) * ((3 / 2 : Rat) + μ) / 4)

/-- Closed-form upper bound (before the `(1 + 2^(-p))` 1-bit shift factor) on `y0² * x`. -/
def bitHackGMax (μ : Rat) : Rat :=
  let c1 := (3 + 2 * μ) / 3
  let c2 := (5 + 2 * μ) / 3
  let c3 := (4 + 2 * μ) / 3
  max (max (c1 * c1 * c1 / 2) (c2 * c2 * c2 / 8)) (c3 * c3 * c3 / 4)

/-- **Format-parametric bit-hack accuracy & normality theorem**:
for ANY IEEE binary format `f` (`4 ≤ f.exponentBits`, `2 ≤ f.mantissaBitsWithoutImplicit`) and
magic constant `K`, EVERY positive normal `x` maps via `bitHack K x` to a positive normal float
with `bitHackGMin μ ≤ yv² * xv ≤ bitHackGMax μ * (1 + unitUlp f)`. -/
theorem bitHack_bounds {f : Format} (he : 4 ≤ f.exponentBits)
    (hp : 2 ≤ f.mantissaBitsWithoutImplicit)
    (K : BitVec f.numBits)
    (hEK : 2 * (K.toNat / 2 ^ f.mantissaBitsWithoutImplicit) = 3 * f.exponentBias - 1)
    (hmK : K.toNat % 2 ^ f.mantissaBitsWithoutImplicit <
      2 ^ (f.mantissaBitsWithoutImplicit - 1))
    {x : Bits f} {xv : Rat}
    (hx : x.normVal? = some (.fin false xv)) (hxpos : 0 < xv) :
    let μ : Rat := ((K.toNat % 2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) /
      ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat)
    ∃ yv : Rat,
      (bitHack K x).normVal? = some (.fin false yv) ∧
      0 < yv ∧
      bitHackGMin μ ≤ yv * yv * xv ∧
      yv * yv * xv ≤ bitHackGMax μ * (1 + unitUlp f) := by
  intro μ
  let p := f.mantissaBitsWithoutImplicit; let M := 2 ^ p; let B := f.exponentBias
  let EK := K.toNat / M; let mK := K.toNat % M
  have hM_pos : 0 < M := Nat.two_pow_pos p
  have hM_rpos : (0 : Rat) < (M : Rat) := Rat.natCast_pos.mpr hM_pos
  have hM_half : M = 2 * 2 ^ (p - 1) := by have := two_pow_pred (by omega : 1 ≤ p); dsimp [M]; omega
  have hB_ge : 7 ≤ B := by
    dsimp [B]; unfold Format.exponentBias
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ f.exponentBits - 1); omega
  have h2e : 2 ^ f.exponentBits = 2 * (B + 1) := by
    dsimp [B]; unfold Format.exponentBias
    have := two_pow_pred (by omega : 1 ≤ f.exponentBits); have := Nat.two_pow_pos (f.exponentBits - 1); omega
  have hEK_eq : 2 * EK = 3 * B - 1 := hEK
  have hmK_lt : mK < 2 ^ (p - 1) := hmK
  have hK_eq : K.toNat = EK * M + mK := by dsimp [EK, mK]; rw [Nat.mul_comm]; exact (Nat.div_add_mod K.toNat M).symm
  obtain ⟨_, hE1, hE2, hm, hraw, hxv_eq⟩ := pos_normal_fields hx hxpos
  let E := x.exp.toNat; let m := x.mant.toNat; let q := m / 2
  have hm_lt : m < M := hm; have hE1' : 1 ≤ E := hE1; have hE2' : E < 2 ^ f.exponentBits - 1 := hE2
  have hshift_le : x.raw.toNat / 2 ≤ K.toNat := by
    have hx_lt : x.raw.toNat < (2 * B + 1) * M := by
      rw [hraw]; exact Nat.lt_of_lt_of_le (show E * M + m < (E + 1) * M by rw [Nat.add_mul, Nat.one_mul]; omega)
        (Nat.mul_le_mul_right M (by omega))
    have hK_ge : (B + 1) * M ≤ K.toNat := by rw [hK_eq]; have := Nat.mul_le_mul_right M (show B + 1 ≤ EK by omega); omega
    have : 2 * ((B + 1) * M) = (2 * B + 2) * M := by rw [← Nat.mul_assoc, show 2 * (B + 1) = 2 * B + 2 by omega]
    have := Nat.mul_le_mul_right M (show 2 * B + 1 ≤ 2 * B + 2 by omega); omega
  have hbitHack_toNat : (bitHack K x).raw.toNat = K.toNat - x.raw.toNat / 2 := by
    have := K.isLt
    simp only [bitHack, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [show 2 ^ f.numBits - x.raw.toNat / 2 + K.toNat = (K.toNat - x.raw.toNat / 2) + 2 ^ f.numBits by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let u0 : Rat := ((2 * q : Nat) : Rat) / (M : Rat)
  have hu0_nn : 0 ≤ u0 := div_nonneg Rat.natCast_nonneg (le_of_lt hM_rpos)
  have hu0_le1 : u0 ≤ 1 := by dsimp [u0]; rw [div_le_iff hM_rpos, Rat.one_mul]; exact nat_le (by omega)
  have h1_m_lo : 1 + u0 ≤ ((M + m : Nat) : Rat) / (M : Rat) := by
    rw [le_div_iff hM_rpos, show (1 + u0) * (M : Rat) = ((M + 2 * q : Nat) : Rat) by
      dsimp [u0]; rw [Rat.add_mul, Rat.one_mul, div_mul_cancel (by grind), Rat.natCast_add]]
    exact nat_le (by omega)
  have h1_m_hi : ((M + m : Nat) : Rat) / (M : Rat) ≤ (1 + u0) * (1 + unitUlp f) := by
    have hu_eq : unitUlp f = 1 / (M : Rat) := by dsimp [unitUlp, M]; rw [Rat.zpow_neg, ← two_pow_nat, Rat.div_def, Rat.one_mul]
    have h1 : ((M + m : Nat) : Rat) / (M : Rat) ≤ (1 + u0) + 1 / (M : Rat) := by
      rw [div_le_iff hM_rpos, Rat.add_mul, Rat.add_mul, Rat.one_mul,
        show u0 * (M : Rat) = ((2 * q : Nat) : Rat) by dsimp [u0]; exact div_mul_cancel (by grind), div_mul_cancel (by grind)]
      have hle := nat_le (show M + m ≤ M + 2 * q + 1 by omega); simp only [Rat.natCast_add] at hle; grind
    have := mul_nonneg hu0_nn (div_nonneg (by decide : (0 : Rat) ≤ 1) (le_of_lt hM_rpos))
    rw [hu_eq]; grind
  have hμ_nn : 0 ≤ μ := div_nonneg Rat.natCast_nonneg (le_of_lt hM_rpos)
  have h2μ_eq : 2 * μ = ((2 * mK : Nat) : Rat) / (M : Rat) := by dsimp [μ]; rw [Rat.natCast_mul]; grind
  have hμ_half : 2 * μ ≤ 1 := by rw [h2μ_eq, div_le_iff hM_rpos, Rat.one_mul]; exact nat_le (by omega)
  have hu_pos : 0 ≤ 1 + unitUlp f := by have := rat_zpow_pos (-(p : Int)); dsimp [unitUlp]; grind
  let g (A t : Rat) := (A - t / 2) * (A - t / 2) * (1 + t)
  let cub (A : Rat) := let c := (2 * A + 1) / 3; c * c * c
  have hcase (Ey my : Nat) (A scale lo hi : Rat)
      (hEy1 : 1 ≤ Ey) (hEy2 : Ey < 2 ^ f.exponentBits - 1) (hmy : my < M)
      (hdiff : K.toNat - x.raw.toNat / 2 = Ey * M + my)
      (hA_eq : ((M + my : Nat) : Rat) / (M : Rat) = A - u0 / 2)
      (hscale_eq : (2 : Rat) ^ (2 * ((Ey : Int) - B) + ((E : Int) - B)) = scale)
      (hscale0 : 0 ≤ scale) (hlo_u : lo ≤ u0) (hhi_u : u0 ≤ hi) (hA1 : 1 ≤ A) (hlo0 : 0 ≤ lo) (hhi1 : hi ≤ 1)
      (hg1 : bitHackGMin μ ≤ g A lo * scale) (hg2 : bitHackGMin μ ≤ g A hi * scale)
      (hgm : cub A * scale ≤ bitHackGMax μ) :
      ∃ yv : Rat, (bitHack K x).normVal? = some (.fin false yv) ∧ 0 < yv ∧
        bitHackGMin μ ≤ yv * yv * xv ∧ yv * yv * xv ≤ bitHackGMax μ * (1 + unitUlp f) := by
    have hbh : bitHack K x = mkPosBits f Ey my := by
      have hf := mkPosBits_fields f Ey my (by omega) hmy
      cases hy : bitHack K x with
      | mk rv =>
        unfold mkPosBits at hf ⊢; congr 1; apply BitVec.eq_of_toNat_eq
        have h1 : rv.toNat = K.toNat - x.raw.toNat / 2 := by simpa [hy] using hbitHack_toNat
        have h2 : (BitVec.ofNat f.numBits (Ey * M + my)).toNat = Ey * M + my := hf.2.2.2
        rw [h1, h2, hdiff]
    let yv : Rat := ((M + my : Nat) : Rat) * (2 : Rat) ^ ((Ey : Int) - B - p)
    have hprod : yv * yv * xv = (A - u0 / 2) * (A - u0 / 2) * (((M + m : Nat) : Rat) / (M : Rat)) * scale := by
      have hsplit (k e : Nat) : ((M + k : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - B - p) =
          (((M + k : Nat) : Rat) / (M : Rat)) * (2 : Rat) ^ ((e : Int) - B) := by
        rw [Rat.div_def, two_pow_nat, ← Rat.zpow_neg, Rat.mul_assoc, ← zpow_add]; congr 2; omega
      have : (2 : Rat) ^ ((Ey : Int) - B) * (2 : Rat) ^ ((Ey : Int) - B) * (2 : Rat) ^ ((E : Int) - B) = scale := by
        rw [← zpow_add, ← zpow_add, ← hscale_eq]; congr 1; omega
      dsimp [yv]; rw [hxv_eq, hsplit my Ey, hsplit m E, hA_eq]; grind
    obtain ⟨hlb_c, hub_c⟩ := cubic_bounds (A := A) (lo := lo) (hi := hi) hlo_u hhi_u hA1 hlo0 hhi1
    have hsq := sq_nonneg (A - u0 / 2)
    have hlo_y : g A u0 * scale ≤ yv * yv * xv := by
      rw [hprod]; have := mul_le_r (mul_le_l h1_m_lo hsq) hscale0; dsimp [g]; grind
    have hhi_y : yv * yv * xv ≤ g A u0 * scale * (1 + unitUlp f) := by
      rw [hprod]; have := mul_le_r (mul_le_l h1_m_hi hsq) hscale0; dsimp [g]; grind
    refine ⟨yv, hbh ▸ mkPosBits_normVal? f Ey my hEy1 hEy2 hmy,
      mul_pos (Rat.natCast_pos.mpr (by omega)) (rat_zpow_pos _), ?_, ?_⟩
    · have hs := mul_le_r hlb_c hscale0; dsimp [g] at *; simp only [min] at hs; split at hs <;> grind
    · exact le_trans hhi_y (mul_le_r (le_trans (mul_le_r hub_c hscale0) hgm) hu_pos)
  have hM_div : (M : Rat) / (M : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
  have h2q_cast : ((2 * q : Nat) : Rat) = 2 * (q : Rat) := by rw [Rat.natCast_mul]; rfl
  have hmul_sub (a b : Nat) (h : b ≤ a) : (a - b) * M + b * M = a * M := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
  have hnat_sub (a b : Nat) (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
    have : ((a - b + b : Nat) : Rat) = (a : Rat) := by congr 1; omega
    rw [Rat.natCast_add] at this; grind
  have hgmin_1 : bitHackGMin μ ≤ (1 + μ) * (1 + μ) / 2 := le_trans (min_le_l _ _) (min_le_l _ _)
  have hgmin_2 : bitHackGMin μ ≤ (1 / 2 : Rat) + μ := le_trans (min_le_l _ _) (min_le_r _ _)
  have hgmin_3 : bitHackGMin μ ≤ ((3 / 2 : Rat) + μ) * ((3 / 2 : Rat) + μ) / 4 := min_le_r _ _
  let c1 := (3 + 2 * μ) / 3; let c2 := (5 + 2 * μ) / 3; let c3 := (4 + 2 * μ) / 3
  have hgmax_1 : c1 * c1 * c1 / 2 ≤ bitHackGMax μ := le_trans (le_max_l _ _) (le_max_l _ _)
  have hgmax_2 : c2 * c2 * c2 / 8 ≤ bitHackGMax μ := le_trans (le_max_r _ _) (le_max_l _ _)
  have hgmax_3 : c3 * c3 * c3 / 4 ≤ bitHackGMax μ := le_max_r _ _
  let j := E / 2
  by_cases hE_even : E % 2 = 0
  · have hshift : x.raw.toNat / 2 = j * M + q := by
      rw [hraw, show x.exp.toNat = 2 * j by dsimp [E, j]; omega]
      change (2 * j * M + m) / 2 = j * M + m / 2; rw [Nat.mul_assoc 2 j M, Nat.mul_add_div (by omega)]
    by_cases hq_le : q ≤ mK
    · refine hcase (EK - j) (mK - q) (1 + μ) (1 / 2) 0 (2 * μ) (by omega) (by omega) (by omega) ?_ ?_ ?_
        (by grind) hu0_nn ?_ (by grind) Rat.le_refl hμ_half (by dsimp [g]; grind) (by dsimp [g]; grind) (by dsimp [cub]; grind)
      · have := hmul_sub EK j (by omega); omega
      · rw [Rat.natCast_add, hnat_sub _ _ hq_le]; dsimp [μ, u0]; rw [h2q_cast]; grind
      · rw [show 2 * (((EK - j : Nat) : Int) - B) + ((E : Int) - B) = -1 by omega, Rat.zpow_neg, Rat.zpow_one]; grind
      · rw [h2μ_eq]; dsimp [u0]; rw [div_le_iff hM_rpos, div_mul_cancel (by grind)]; exact nat_le (by omega)
    · refine hcase (EK - j - 1) (M + mK - q) (2 + μ) (1 / 8) (2 * μ) 1 (by omega) (by omega) (by omega) ?_ ?_ ?_
        (by grind) ?_ hu0_le1 (by grind) (by grind) Rat.le_refl (by dsimp [g]; grind) (by dsimp [g]; grind) (by dsimp [cub]; grind)
      · have h1 := hmul_sub EK (j + 1) (by omega)
        rw [show EK - (j + 1) = EK - j - 1 by omega, Nat.add_mul, Nat.one_mul] at h1; omega
      · rw [Rat.natCast_add, hnat_sub _ _ (by omega), Rat.natCast_add]; dsimp [μ, u0]; rw [h2q_cast]; grind
      · rw [show 2 * (((EK - j - 1 : Nat) : Int) - B) + ((E : Int) - B) = -3 by omega,
          Rat.zpow_neg, show (2 : Rat) ^ (3 : Int) = 8 by decide]; grind
      · rw [h2μ_eq]; dsimp [u0]; rw [div_le_iff hM_rpos, div_mul_cancel (by grind)]; exact nat_le (by omega)
  · have hshift : x.raw.toNat / 2 = j * M + 2 ^ (p - 1) + q := by
      rw [hraw, show x.exp.toNat = 2 * j + 1 by dsimp [E, j]; omega]
      change ((2 * j + 1) * M + m) / 2 = j * M + 2 ^ (p - 1) + m / 2
      rw [show (2 * j + 1) * M = 2 * (j * M + 2 ^ (p - 1)) by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc, ← hM_half], Nat.mul_add_div (by omega)]
    refine hcase (EK - j - 1) (2 ^ (p - 1) + mK - q) ((3 / 2 : Rat) + μ) (1 / 4) 0 1
      (by omega) (by omega) (by omega) ?_ ?_ ?_ (by grind) hu0_nn hu0_le1 (by grind) Rat.le_refl Rat.le_refl
      (by dsimp [g]; grind) (by dsimp [g]; grind) (by dsimp [cub]; grind)
    · have h1 := hmul_sub EK (j + 1) (by omega)
      rw [show EK - (j + 1) = EK - j - 1 by omega, Nat.add_mul, Nat.one_mul] at h1; omega
    · have h2p : ((2 * 2 ^ (p - 1) : Nat) : Rat) = (M : Rat) := by congr 1; omega
      rw [Rat.natCast_mul] at h2p; rw [Rat.natCast_add, hnat_sub _ _ (by omega), Rat.natCast_add]
      dsimp [μ, u0]; rw [h2q_cast]; grind
    · rw [show 2 * (((EK - j - 1 : Nat) : Int) - B) + ((E : Int) - B) = -2 by omega,
        Rat.zpow_neg, show (2 : Rat) ^ (2 : Int) = 4 by decide]; grind

/-! ## Section 4: Reusable Generic Newton-Raphson Contraction Theorem -/

/-- Pure rational core of Newton-Raphson quadratic contraction for `1 / √x`. -/
theorem newton_cubic_contract {s e : Rat}
    (he0 : 0 ≤ e) (he_hi : e ≤ 1 / 2)
    (hlo : (1 - e) * (1 - e) ≤ s) (hhi : s ≤ (1 + e) * (1 + e)) :
    let q : Rat := 1 - (3 / 2 : Rat) * e * e - (1 / 2 : Rat) * e * e * e
    q * q ≤ s * ((3 / 2 : Rat) - s / 2) * ((3 / 2 : Rat) - s / 2) ∧
    s * ((3 / 2 : Rat) - s / 2) * ((3 / 2 : Rat) - s / 2) ≤ 1 := by
  intro q
  have h1e : (1 + e) * (1 + e) ≤ 9 / 4 := by have := sq_le (by grind : 1 + e ≤ 3 / 2) (by grind); grind
  obtain ⟨hlb, hub⟩ := cubic_bounds_gen (A := 1) (u := s - 1)
    (lo := (1 - e) * (1 - e) - 1) (hi := (1 + e) * (1 + e) - 1) (by grind) (by grind) (by grind) (by grind)
  have he2 : e * e ≤ 1 / 4 := by have := sq_le he_hi he0; grind
  have he3 : e * e * e ≤ 1 / 8 := by have := mul_le he2 he_hi he0 (by grind); grind
  have he3_nn : 0 ≤ e * e * e := mul_nonneg (mul_nonneg he0 he0) he0
  let q' : Rat := 1 - (3 / 2 : Rat) * e * e + (1 / 2 : Rat) * e * e * e
  have hq_sq : q * q ≤ q' * q' := sq_le (by dsimp [q, q']; grind) (by dsimp [q]; grind)
  have hFs : (1 - (s - 1) / 2) * (1 - (s - 1) / 2) * (1 + (s - 1)) = s * ((3 / 2 : Rat) - s / 2) * ((3 / 2 : Rat) - s / 2) := by grind
  have hFlo : (1 - ((1 - e) * (1 - e) - 1) / 2) * (1 - ((1 - e) * (1 - e) - 1) / 2) * (1 + ((1 - e) * (1 - e) - 1)) = q' * q' := by dsimp [q']; grind
  have hFhi : (1 - ((1 + e) * (1 + e) - 1) / 2) * (1 - ((1 + e) * (1 + e) - 1) / 2) * (1 + ((1 + e) * (1 + e) - 1)) = q * q := by dsimp [q]; grind
  dsimp only at hlb hub; rw [hFs, hFlo, hFhi] at hlb; rw [hFs] at hub
  exact ⟨by simp only [min] at hlb; split at hlb <;> grind, by grind⟩

/-- Pure algebraic contraction theorem combining `newton_cubic_contract` with 4 faithful roundings. -/
theorem newton_algebra_contract {xv yv tv dv y1v u ε : Rat}
    (hu_pos : 0 < u) (hu_hi : u ≤ 1 / 1024)
    (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 4)
    (hxpos : 0 < xv) (hypos : 0 < yv)
    (hacc : (1 - ε) * (1 - ε) ≤ yv * yv * xv ∧ yv * yv * xv ≤ (1 + ε) * (1 + ε))
    (ht_lo : (1 - u) * (1 - u) * (xv / 2 * (yv * yv)) ≤ tv)
    (ht_hi : tv ≤ (1 + u) * (1 + u) * (xv / 2 * (yv * yv)))
    (hd_lo : (1 - u) * ((3 / 2 : Rat) - tv) ≤ dv)
    (hd_hi : dv ≤ (1 + u) * ((3 / 2 : Rat) - tv))
    (hy1_lo : (1 - u) * (yv * dv) ≤ y1v)
    (hy1_hi : y1v ≤ (1 + u) * (yv * dv)) :
    RelAcc xv y1v (newtonNextErr u ε) := by
  let g := yv * yv * xv; let s := 2 * tv; let α := s / g; let e := ε + 2 * u; let ε' := newtonNextErr u ε
  let u1 := 1 - u; let u2 := 1 + u; let v1 := u1 * u1; let v2 := u2 * u2
  let d0 := (3 / 2 : Rat) - tv; let F := s * ((3 / 2 : Rat) - s / 2) * ((3 / 2 : Rat) - s / 2)
  have hg_pos : 0 < g := mul_pos (mul_pos hypos hypos) hxpos
  have hα_lo : v1 ≤ α := (le_div_iff hg_pos).mpr (by dsimp [s, g, v1, u1]; grind)
  have hα_hi : α ≤ v2 := (div_le_iff hg_pos).mpr (by dsimp [s, g, v2, u2]; grind)
  have hs_eq : s = α * g := by dsimp [α]; exact (div_mul_cancel (by grind)).symm
  have hu1_p : 0 < u1 := by dsimp [u1]; grind
  have hu2_p : 0 < u2 := by dsimp [u2]; grind
  have hv1_p : 0 < v1 := mul_pos hu1_p hu1_p
  have hv2_p : 0 < v2 := mul_pos hu2_p hu2_p
  have hα_pos : 0 < α := by grind
  have hs_lo : (1 - e) * (1 - e) ≤ s := by
    have := mul_nonneg (by grind : 0 ≤ u) (by grind : 0 ≤ 1 + ε)
    have h1 := sq_le (by dsimp [e, u1]; grind : 1 - e ≤ u1 * (1 - ε)) (by dsimp [e]; grind)
    have h2 := mul_le hα_lo hacc.1 (mul_nonneg (by grind) (by grind)) (by grind)
    rw [hs_eq]; dsimp [v1] at h2; grind
  have hs_hi : s ≤ (1 + e) * (1 + e) := by
    have := mul_le_l (by grind : ε ≤ 1) (by grind : 0 ≤ u)
    have h1 := sq_le (by dsimp [e, u2]; grind : u2 * (1 + ε) ≤ 1 + e) (mul_nonneg (by grind) (by grind))
    have h2 := mul_le hα_hi hacc.2 (by grind) (by grind)
    rw [hs_eq]; dsimp [v2] at h2; grind
  obtain ⟨hF_lo, hF_hi⟩ := newton_cubic_contract (by dsimp [e]; grind) (by dsimp [e]; grind) hs_lo hs_hi
  have htv_lt : tv < 3 / 2 := by have := sq_le (by dsimp [e]; grind : 1 + e ≤ 3 / 2) (by dsimp [e]; grind); dsimp [s] at hs_hi; grind
  have hdv_pos : 0 < dv := by have := mul_pos hu1_p (by dsimp [d0]; grind : 0 < d0); dsimp [u1, d0] at this; grind
  have hy1_pos : 0 < y1v := by have := mul_pos hu1_p (mul_pos hypos hdv_pos); dsimp [u1] at this; grind
  have hy1_lo_b : v1 * (yv * d0) ≤ y1v := by
    have := mul_le_l (mul_le_l hd_lo (by grind : 0 ≤ yv)) (by grind : 0 ≤ u1); dsimp [v1, u1, d0] at *; grind
  have hy1_hi_b : y1v ≤ v2 * (yv * d0) := by
    have := mul_le_l (mul_le_l hd_hi (by grind : 0 ≤ yv)) (by grind : 0 ≤ u2); dsimp [v2, u2, d0] at *; grind
  have hbase_eq : (yv * d0) * (yv * d0) * xv = F / α := by
    have : (yv * d0) * (yv * d0) * xv = g * ((3 / 2 : Rat) - s / 2) * ((3 / 2 : Rat) - s / 2) := by dsimp [g, s, d0]; grind
    rw [this, Rat.div_def]; dsimp [F]; rw [hs_eq]; have := Rat.mul_inv_cancel α (by grind); grind
  have hε2 : ε * ε ≤ 1 / 16 := by have := sq_le hε_hi hε0; grind
  have hε3 : ε * ε * ε ≤ 1 / 64 := by have := mul_le hε2 hε_hi hε0 (by grind); grind
  have hε2_nn : 0 ≤ ε * ε := mul_nonneg hε0 hε0; have hε3_nn : 0 ≤ ε * ε * ε := mul_nonneg hε2_nn hε0
  refine ⟨hy1_pos, ?_, ?_⟩
  · let q : Rat := 1 - (3 / 2 : Rat) * e * e - (1 / 2 : Rat) * e * e * e
    have he2 : e * e ≤ 1 / 4 := by have := sq_le (by dsimp [e]; grind : e ≤ 1 / 2) (by dsimp [e]; grind); grind
    have he3 : e * e * e ≤ 1 / 8 := by have := mul_le he2 (by dsimp [e]; grind : e ≤ 1 / 2) (by dsimp [e]; grind) (by grind); grind
    have hq_nn : 0 ≤ q := by dsimp [q]; grind
    have hr : 1 - 3 * u ≤ v1 / u2 := (le_div_iff hu2_p).mpr <| by
      have := mul_nonneg (by grind : 0 ≤ 4 * u) (by grind : 0 ≤ u); dsimp [v1, u1, u2]; grind
    have h3 : 1 - ε' ≤ (1 - 3 * u) * q := by
      have hu2 : u * u ≤ u / 1024 := by have := mul_le_l hu_hi (by grind : 0 ≤ u); grind
      have huε : u * ε ≤ u / 4 := by have := mul_le_l hε_hi (by grind : 0 ≤ u); grind
      have huε2 : u * (ε * ε) ≤ u / 16 := by have := mul_le_l hε2 (by grind : 0 ≤ u); grind
      have hu2ε : u * u * ε ≤ u / 4096 := by have := mul_le hu2 hε_hi hε0 (by grind : 0 ≤ u / 1024); grind
      have hu3 : u * u * u ≤ u / 1048576 := by have := mul_le hu2 hu_hi (by grind) (by grind : 0 ≤ u / 1024); grind
      have he2_nn : 0 ≤ e * e := mul_nonneg (by dsimp [e]; grind) (by dsimp [e]; grind)
      have he3_nn : 0 ≤ e * e * e := mul_nonneg he2_nn (by dsimp [e]; grind)
      have := mul_nonneg (by grind : 0 ≤ 3 * u) (by grind : 0 ≤ (3 / 2 : Rat) * e * e + (1 / 2 : Rat) * e * e * e)
      dsimp [ε', newtonNextErr, q, e] at *; grind
    have h5 := sq_le (le_trans h3 (mul_le_r hr hq_nn)) (by dsimp [ε', newtonNextErr]; grind)
    have hdiv : q * q / v2 ≤ F / α := (le_div_iff hα_pos).mpr <| le_trans
      (mul_le_l hα_hi (div_nonneg (mul_nonneg hq_nn hq_nn) (by grind))) (by rwa [div_mul_cancel (by grind)])
    have hmul := mul_le_l hdiv (mul_nonneg (by grind : 0 ≤ v1) (by grind : 0 ≤ v1))
    have h1 := mul_le_r (sq_le hy1_lo_b (mul_nonneg (by grind) (mul_nonneg (by grind) (by dsimp [d0]; grind)))) (by grind : 0 ≤ xv)
    have hlhs : (v1 / u2 * q) * (v1 / u2 * q) = v1 * v1 * (q * q / v2) := by
      dsimp [v2]; rw [Rat.div_def, Rat.div_def, mul_inv]; grind
    have hfac : (v1 * (yv * d0)) * (v1 * (yv * d0)) * xv = v1 * v1 * ((yv * d0) * (yv * d0) * xv) := by grind
    rw [hfac, hbase_eq] at h1; rw [hlhs] at h5; exact le_trans h5 (le_trans hmul h1)
  · have h3 : v2 / u1 ≤ 1 + ε' := by
      have h4u : v2 / u1 ≤ 1 + 4 * u := (div_le_iff hu1_p).mpr <| by
        have := mul_le_l (by grind : 5 * u ≤ 1) (by grind : 0 ≤ u); dsimp [v2, u1, u2]; grind
      dsimp [ε', newtonNextErr]; grind
    have h4 := sq_le h3 (div_nonneg (by grind) (by grind))
    have hdiv : F / α ≤ 1 / v1 := (div_le_iff hα_pos).mpr <| le_trans hF_hi <| by
      have := mul_le_l hα_lo (div_nonneg (by decide : (0 : Rat) ≤ 1) (by grind : 0 ≤ v1))
      rwa [div_mul_cancel (by grind)] at this
    have hmul := mul_le_l hdiv (mul_nonneg (by grind : 0 ≤ v2) (by grind : 0 ≤ v2))
    have h1 := mul_le_r (sq_le hy1_hi_b (by grind)) (by grind : 0 ≤ xv)
    have hrhs : v2 * v2 * (1 / v1) = (v2 / u1) * (v2 / u1) := by
      dsimp [v1]; rw [Rat.div_def, Rat.div_def, mul_inv]; grind
    have hfac : (v2 * (yv * d0)) * (v2 * (yv * d0)) * xv = v2 * v2 * ((yv * d0) * (yv * d0) * xv) := by grind
    rw [hfac, hbase_eq] at h1; rw [hrhs] at hmul; exact le_trans h1 (le_trans hmul h4)

/-! ### Format Range Helpers for `newtonStep` and `newtonStepRight` -/

private theorem format_range_bounds (f : Format) (he : 5 ≤ f.exponentBits)
    (hp : 10 ≤ f.mantissaBitsWithoutImplicit) :
    unitUlp f ≤ 1 / 1024 ∧
    minNormal f ≤ 1 / 64 ∧
    (2 : Rat) ≤ maxFinite f ∧
    maxFinite f * (minNormal f * minNormal f) ≤ 9 / 256 ∧
    25 / 8 ≤ maxFinite f * maxFinite f * minNormal f := by
  have hB : 15 ≤ f.exponentBias := by
    unfold Format.exponentBias; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ f.exponentBits - 1); omega
  have h2B := two_pow_emax_le_maxFinite f
  have hneg (k : Nat) (v : Rat) (hv : (2 : Rat) ^ (k : Int) = v) : (2 : Rat) ^ (-(k : Int)) = 1 / v := by
    rw [Rat.zpow_neg, hv]; grind
  refine ⟨hneg 10 1024 (by decide) ▸ rat_zpow_mono (by omega),
    hneg 6 64 (by decide) ▸ rat_zpow_mono (by unfold emin; omega),
    le_trans ((by decide : (2 : Rat) = (2 : Rat) ^ (1 : Int)) ▸ rat_zpow_mono (by unfold emax; omega)) h2B, ?_, ?_⟩
  · have h1 := mul_le_r (le_of_lt (maxFinite_lt_two_pow_emax_succ f)) (mul_nonneg (le_of_lt (minNormal_pos f)) (le_of_lt (minNormal_pos f)))
    have h2 : (2 : Rat) ^ (emax f + 1) * (minNormal f * minNormal f) = (2 : Rat) ^ (3 - (f.exponentBias : Int)) := by
      unfold minNormal emin emax; rw [← zpow_add, ← zpow_add]; congr 1; omega
    have h3 : (2 : Rat) ^ (3 - (f.exponentBias : Int)) ≤ 1 / 4096 := hneg 12 4096 (by decide) ▸ rat_zpow_mono (by omega)
    grind
  · have h1 := mul_le_r (sq_le h2B (le_of_lt (rat_zpow_pos _))) (le_of_lt (minNormal_pos f))
    have h2 : (2 : Rat) ^ emax f * (2 : Rat) ^ emax f * minNormal f = (2 : Rat) ^ ((f.exponentBias : Int) + 1) := by
      unfold minNormal emin emax; rw [← zpow_add, ← zpow_add]; congr 1; omega
    have h3 : (65536 : Rat) ≤ (2 : Rat) ^ ((f.exponentBias : Int) + 1) := (by decide : (2 : Rat) ^ (16 : Int) = 65536) ▸ rat_zpow_mono (by omega)
    grind

private theorem relAcc_9_25 {xv yv ε : Rat} (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 4) (hacc : RelAcc xv yv ε) :
    9 / 16 ≤ yv * yv * xv ∧ yv * yv * xv ≤ 25 / 16 :=
  ⟨le_trans (by have := sq_le (by grind : 3 / 4 ≤ 1 - ε) (by grind); grind) hacc.2.1,
   le_trans hacc.2.2 (by have := sq_le (by grind : 1 + ε ≤ 5 / 4) (by grind); grind)⟩

/-- Shared steps 2–4 (`t := a * b; d := 1.5 - t; y1 := y * d`) for both Newton step orders. -/
private theorem newtonStep_from_mul1 {f : Format} (he : 5 ≤ f.exponentBits)
    (hp : 10 ≤ f.mantissaBitsWithoutImplicit)
    {threehalfs y a b : Bits f} {xv yv av bv ε : Rat} {Q : Bits f → Prop}
    (h32 : threehalfs.normVal? = some (.fin false (3 / 2)))
    (hy : y.normVal? = some (.fin false yv))
    (ha : a.normVal? = some (.fin false av))
    (hb : b.normVal? = some (.fin false bv))
    (hx_lo : 2 * minNormal f ≤ xv) (hx_hi : xv ≤ maxFinite f)
    (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 4)
    (hacc : RelAcc xv yv ε)
    (hab_lo : (1 - unitUlp f) * (xv / 2 * (yv * yv)) ≤ av * bv)
    (hab_hi : av * bv ≤ (1 + unitUlp f) * (xv / 2 * (yv * yv)))
    (hQ : ∀ y1 y1v, y1.normVal? = some (.fin false y1v) →
      RelAcc xv y1v (newtonNextErr (unitUlp f) ε) → Q y1) :
    mul a b fun t => sub threehalfs t fun d => mul y d Q := by
  let u := unitUlp f; let u1 := 1 - u; let u2 := 1 + u; let xy2 := xv / 2 * (yv * yv)
  obtain ⟨hu_hi, hmin_le, hmax_ge, hprod1, hprod2⟩ := format_range_bounds f he hp
  have hu_pos : 0 < u := rat_zpow_pos _
  have hmin_pos := minNormal_pos f; have hmax_pos := maxFinite_pos f; have hxpos : 0 < xv := by grind
  obtain ⟨hg_9, hg_25⟩ := relAcc_9_25 hε0 hε_hi hacc
  obtain ⟨hypos, hg_lo, hg_hi⟩ := hacc
  have ht_lo : minNormal f ≤ av * bv := by
    have := mul_le (by dsimp [u1]; grind : 1 - 1 / 1024 ≤ u1) (by dsimp [xy2]; grind : 9 / 32 ≤ xy2) (by grind) (by dsimp [u1]; grind)
    dsimp [u1, xy2] at *; grind
  have ht_hi : av * bv ≤ maxFinite f := by
    have := mul_le (by dsimp [u2]; grind : u2 ≤ 1 + 1 / 1024) (by dsimp [xy2]; grind : xy2 ≤ 25 / 32) (by dsimp [xy2]; grind) (by grind)
    dsimp [u2, xy2] at *; grind
  wp_step using mul_faithful ha hb ht_lo ht_hi
  intro t tv ht _ _ htv_lo htv_hi
  have ht2_lo : u1 * u1 * xy2 ≤ tv := by have := mul_le_l hab_lo (by dsimp [u1]; grind : 0 ≤ u1); dsimp [u1, u, xy2] at *; grind
  have ht2_hi : tv ≤ u2 * u2 * xy2 := by have := mul_le_l hab_hi (by dsimp [u2]; grind : 0 ≤ u2); dsimp [u2, u, xy2] at *; grind
  have htv_lo_num : 1 / 4 ≤ tv := by
    have := mul_le (sq_le (by dsimp [u1]; grind : 1 - 1 / 1024 ≤ u1) (by grind)) (by dsimp [xy2]; grind : 9 / 32 ≤ xy2)
      (by grind) (mul_nonneg (by dsimp [u1]; grind) (by dsimp [u1]; grind)); grind
  have htv_hi_num : tv ≤ 1 := by
    have := mul_le (sq_le (by dsimp [u2]; grind : u2 ≤ 1 + 1 / 1024) (by dsimp [u2]; grind)) (by dsimp [xy2]; grind : xy2 ≤ 25 / 32)
      (by dsimp [xy2]; grind) (by grind); grind
  wp_step using sub_faithful h32 ht (by grind) (by grind)
  intro d dv hd _ _ hdv_lo hdv_hi
  have hdv_lo_num : 1 / 4 ≤ dv := by have := mul_le (by dsimp [u1]; grind : 1 / 2 ≤ u1) (by grind : 1 / 2 ≤ (3 / 2 : Rat) - tv) (by grind) (by dsimp [u1]; grind); dsimp [u1] at *; grind
  have hdv_hi_num : dv ≤ 2 := by have := mul_le (by dsimp [u2]; grind : u2 ≤ 3 / 2) (by grind : (3 / 2 : Rat) - tv ≤ 5 / 4) (by grind) (by grind); dsimp [u2] at *; grind
  have hy1_lo : minNormal f ≤ yv * dv := by
    refine le_of_sq (mul_nonneg (by grind) (by grind)) (le_of_mul_le_mul_right ?_ hxpos)
    have := mul_le hg_9 (sq_le hdv_lo_num (by grind)) (by grind) (by grind)
    have := mul_le_l hx_hi (mul_nonneg (by grind : 0 ≤ minNormal f) (by grind : 0 ≤ minNormal f)); grind
  have hy1_hi : yv * dv ≤ maxFinite f := by
    refine le_of_sq (by grind) (le_of_mul_le_mul_right ?_ hxpos)
    have := mul_le hg_25 (sq_le hdv_hi_num (by grind)) (mul_nonneg (by grind) (by grind)) (by grind)
    have := mul_le_l hx_lo (mul_nonneg (by grind : 0 ≤ maxFinite f) (by grind : 0 ≤ maxFinite f)); grind
  wp_step using mul_faithful hy hd hy1_lo hy1_hi
  intro y1 y1v hy1 _ _ hy1_lo' hy1_hi'
  exact hQ y1 y1v hy1 (newton_algebra_contract hu_pos hu_hi hε0 hε_hi hxpos hypos
    ⟨hg_lo, hg_hi⟩ ht2_lo ht2_hi hdv_lo hdv_hi hy1_lo' hy1_hi')

/-- **Reusable Newton-Raphson contraction theorem (exact C left-associative order
`y * (1.5 - ((x2 * y) * y))`)**: valid on `2 * minNormal f ≤ xv ≤ maxFinite f`. -/
theorem newtonStep_contract {f : Format} (he : 5 ≤ f.exponentBits)
    (hp : 10 ≤ f.mantissaBitsWithoutImplicit)
    {x2 threehalfs y : Bits f} {xv yv ε : Rat} {Q : Bits f → Prop}
    (hx2 : x2.normVal? = some (.fin false (xv / 2)))
    (h32 : threehalfs.normVal? = some (.fin false (3 / 2)))
    (hy : y.normVal? = some (.fin false yv))
    (hx_lo : 2 * minNormal f ≤ xv) (hx_hi : xv ≤ maxFinite f)
    (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 4)
    (hacc : RelAcc xv yv ε)
    (hQ : ∀ y1 y1v, y1.normVal? = some (.fin false y1v) →
      RelAcc xv y1v (newtonNextErr (unitUlp f) ε) → Q y1) :
    newtonStep x2 threehalfs y Q := by
  obtain ⟨_, hmin_le, hmax_ge, _, _⟩ := format_range_bounds f he hp
  have hmin_pos := minNormal_pos f; have hmax_pos := maxFinite_pos f; have hxpos : 0 < xv := by grind
  obtain ⟨hg_9, hg_25⟩ := relAcc_9_25 hε0 hε_hi hacc; have hypos := hacc.1
  have hxy_lo : minNormal f ≤ xv / 2 * yv := by
    apply le_of_sq (mul_nonneg (by grind) (by grind))
    have := mul_le (by grind : 2 * minNormal f / 4 ≤ xv / 4) hg_9 (by grind) (by grind)
    have := mul_le_l hmin_le (by grind : 0 ≤ minNormal f); grind
  have hxy_hi : xv / 2 * yv ≤ maxFinite f := by
    apply le_of_sq (by grind)
    have := mul_le (by grind : xv / 4 ≤ maxFinite f / 4) hg_25 (by grind) (by grind)
    have := mul_le_l hmax_ge (by grind : 0 ≤ maxFinite f); grind
  wp_step using mul_faithful hx2 hy hxy_lo hxy_hi
  intro xy xyv hxy _ _ hxy_lo' hxy_hi'
  exact newtonStep_from_mul1 he hp h32 hy hxy hy hx_lo hx_hi hε0 hε_hi hacc
    (by have := mul_le_r hxy_lo' (by grind : 0 ≤ yv); grind)
    (by have := mul_le_r hxy_hi' (by grind : 0 ≤ yv); grind) hQ

/-- **Reusable Newton-Raphson contraction theorem (right-associated order
`y * (1.5 - (x2 * (y * y)))`)**: valid on `2 * minNormal f ≤ xv ≤ 2^(emax f - 2)`. -/
theorem newtonStepRight_contract {f : Format} (he : 5 ≤ f.exponentBits)
    (hp : 10 ≤ f.mantissaBitsWithoutImplicit)
    {x2 threehalfs y : Bits f} {xv yv ε : Rat} {Q : Bits f → Prop}
    (hx2 : x2.normVal? = some (.fin false (xv / 2)))
    (h32 : threehalfs.normVal? = some (.fin false (3 / 2)))
    (hy : y.normVal? = some (.fin false yv))
    (hx_lo : 2 * minNormal f ≤ xv) (hx_hi : xv ≤ (2 : Rat) ^ (emax f - 2))
    (hε0 : 0 ≤ ε) (hε_hi : ε ≤ 1 / 4)
    (hacc : RelAcc xv yv ε)
    (hQ : ∀ y1 y1v, y1.normVal? = some (.fin false y1v) →
      RelAcc xv y1v (newtonNextErr (unitUlp f) ε) → Q y1) :
    newtonStepRight x2 threehalfs y Q := by
  have hmin_pos := minNormal_pos f; have hxpos : 0 < xv := by grind
  have h2B := two_pow_emax_le_maxFinite f
  have hx_le_max : xv ≤ maxFinite f := le_trans hx_hi (le_trans (rat_zpow_mono (by omega)) h2B)
  obtain ⟨hg_9, hg_25⟩ := relAcc_9_25 hε0 hε_hi hacc
  have hyy_lo : minNormal f ≤ yv * yv := by
    refine le_of_mul_le_mul_right ?_ hxpos
    have : minNormal f * (2 : Rat) ^ (emax f - 2) = 1 / 2 := by
      unfold minNormal emin emax; rw [← zpow_add,
        show (1 - (f.exponentBias : Int)) + ((f.exponentBias : Int) - 2) = -1 by omega, Rat.zpow_neg, Rat.zpow_one]; grind
    have := mul_le_l hx_hi (by grind : 0 ≤ minNormal f); grind
  have hyy_hi : yv * yv ≤ maxFinite f := by
    have : (2 : Rat) ^ emax f * minNormal f = 2 := by
      unfold minNormal emin emax; rw [← zpow_add, show (f.exponentBias : Int) + (1 - (f.exponentBias : Int)) = 1 by omega, Rat.zpow_one]
    have := mul_le_l hx_lo (le_of_lt (rat_zpow_pos (emax f)))
    exact le_trans (le_of_mul_le_mul_right (by grind) hxpos) h2B
  wp_step using mul_faithful hy hy hyy_lo hyy_hi
  intro yy yyv hyy _ _ hyy_lo' hyy_hi'
  exact newtonStep_from_mul1 he hp h32 hy hx2 hyy hx_lo hx_le_max hε0 hε_hi hacc
    (by have := mul_le_l hyy_lo' (by grind : 0 ≤ xv / 2); grind)
    (by have := mul_le_l hyy_hi' (by grind : 0 ≤ xv / 2); grind) hQ

/-- Monotonicity of `RelAcc` in the error tolerance `ε`. -/
theorem RelAcc.mono {xv yv ε1 ε2 : Rat}
    (h : RelAcc xv yv ε1) (h0 : 0 ≤ ε1) (h12 : ε1 ≤ ε2) (hε2 : ε2 ≤ 1) :
    RelAcc xv yv ε2 :=
  ⟨h.1, le_trans (sq_le (by grind) (by grind)) h.2.1,
   le_trans h.2.2 (sq_le (by grind) (by grind))⟩

end QuakeRsqrt
