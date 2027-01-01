/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Verified Overflow/Underflow-Safe `hypot(x, y) = sqrt(x² + y²)` in `NondetNormalFloat`

Format-generic machine-checked verification of the scaled Euclidean norm algorithm
(C99 `hypot` / Rust `f64::hypot` / LAPACK `DLAPY2`) over `NondetNormalFloat` — valid
simultaneously across all 6 IEEE 754 rounding modes and all MXCSR / FPCR subnormal-flushing
states (zero rounding-mode or MXCSR/FPCR assumptions):

1. **No overflow / no underflow / no NaN** for all normal-or-zero `(x, y)` with
   `max(|x|, |y|) ≤ maxFinite f / 2`, including extreme inputs (`2^664 ≈ 10^200` and
   `2^(-664) ≈ 10^(-200)` in `F64`) where naive `sqrt(x² + y²)` overflows or underflows.
2. **Exactness on axes**: `hypot x (±0)` pins `|x|` exactly, `hypot (±0) y` pins `|y|` exactly,
   and `hypot (±0) (±0)` pins `+0` (`Bits.zero f false`).
3. **Monotonicity & triangle bounds**: `max(|x|, |y|) ≤ h` and
   `h ≤ (1 + hypotEps f) * (|x| + |y|)`.
4. **Sharp relative error bound** (stated purely in `Rat`, no `Real.sqrt` required):
   `0 ≤ h ∧ (1 - hypotEps f)^2 * (x^2 + y^2) ≤ h^2 ∧ h^2 ≤ (1 + hypotEps f)^2 * (x^2 + y^2)`
   with `hypotEps f = (15/4) * 2^(-m) < 4 * 2^(-m)` (`< 4 * 2^(-52) ≈ 8.9e-16` for `F64`
   and `< 4 * 2^(-23) ≈ 4.8e-7` for `F32`).
-/

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format abs neg copysign
open NondetNormalFloat
open WPTactic WPTactic.Normal

namespace Hypot

/-! ## Algorithm Definition & Error Constant -/

/-- Scaled overflow/underflow-safe Euclidean norm `hypot(x, y) = sqrt(x² + y²)`
(C99 `hypot` / Rust `f64::hypot` / LAPACK `DLAPY2`) in `NondetNormalFloat`. -/
def hypot {f : Format} (x y : Bits f) : WP (Bits f) := fun Q =>
  abs x fun ax =>
  abs y fun ay =>
  cmpPred .eq ax (Bits.zero f false) fun axZero =>
  cmpPred .eq ay (Bits.zero f false) fun ayZero =>
  if axZero && ayZero then
    Q (Bits.zero f false)
  else
    cmpPred .le ax ay fun axLeAy =>
    let m := if axLeAy then ay else ax
    let s := if axLeAy then ax else ay
    div s m fun r =>
    mul r r fun r2 =>
    ofRat (f := f) 1 fun one =>
    add one r2 fun t =>
    sqrt t fun q =>
    mul m q Q

/-- One ULP at `1.0` (`2^(-m)` where `m = f.mantissaBitsWithoutImplicit`). -/
abbrev ulp1 (f : Format) : Rat :=
  (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int))

/-- Sharp relative error bound `(15/4) * 2^(-m) < 4 * 2^(-m)` valid simultaneously across
all 6 IEEE 754 rounding modes and all MXCSR/FPCR subnormal-flushing states. -/
abbrev hypotEps (f : Format) : Rat :=
  ((15 : Rat) / 4) * ulp1 f

local macro "scaledBranch%" f:term:max m:term:max s:term:max Q:term:max : term =>
  `(div $s $m fun r => mul r r fun r2 => ofRat (f := $f) 1 fun one =>
    add one r2 fun t => sqrt t fun q => mul $m q $Q)

local macro "hypotPost%" f:term:max vx:term:max vy:term:max out:term:max : term =>
  `(∃ h : Rat,
      ($out).normVal? = some (.fin false h) ∧
      ($out).isNaN = false ∧
      ($out).isSubnormal = false ∧
      0 ≤ h ∧
      max ($vx).abs ($vy).abs ≤ h ∧
      h ≤ (1 + hypotEps $f) * (($vx).abs + ($vy).abs) ∧
      (1 - hypotEps $f) ^ 2 * (($vx) ^ 2 + ($vy) ^ 2) ≤ h ^ 2 ∧
      h ^ 2 ≤ (1 + hypotEps $f) ^ 2 * (($vx) ^ 2 + ($vy) ^ 2))

/-! ## Postcondition Monotonicity & Private Helpers -/

/-- Postcondition monotonicity of `hypot`. -/
theorem hypot_mono {f : Format} {x y : Bits f} {Q Q' : Bits f → Prop}
    (h : ∀ r, Q r → Q' r) (hQ : hypot x y Q) : hypot x y Q' := by
  revert hQ; unfold hypot
  refine abs_mono fun _ => abs_mono fun _ => cmpPred_mono fun _ => cmpPred_mono fun _ =>
    wp_ite_mono (h _) (cmpPred_mono fun _ => ?_)
  dsimp only; wp_mono

section Helpers
variable {f : Format} {a b c d q lo hi u : Rat} {e e1 e2 : Int} {zs : Option Bool}
  {m s r x y : Bits f} {Q Q' : Bits f → Prop}

private theorem scaled_branch_mono (h : ∀ r, Q r → Q' r) :
    scaledBranch% f m s Q → scaledBranch% f m s Q' := by wp_mono

private theorem exists_step (P : Nat → Prop) {a b : Nat} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ k, a ≤ k ∧ k < b ∧ P k ∧ ¬ P (k + 1) := by
  induction b with
  | zero => cases Nat.le_zero.mp hab; exact absurd ha hb
  | succ n ih =>
    have : a ≠ n + 1 := fun h => hb (h ▸ ha)
    by_cases hn : P n
    · exact ⟨n, by omega, by omega, hn, hb⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) hn; exact ⟨k, h1, by omega, h3, h4⟩

private theorem zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
private theorem zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = (2 : Rat) ^ a * (2 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b
private theorem pow2_zpow (n : Nat) (e : Int) :
    ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ ((n : Int) + e) := by
  rw [Rat.natCast_pow, Rat.natCast_ofNat, ← Rat.zpow_natCast, ← zpow_add]
private theorem zpow_mono (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  rw [show e2 = e1 + (e2 - e1).toNat by omega, zpow_add, Rat.zpow_natCast]
  simpa [Rat.natCast_pow] using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := (e2 - e1).toNat)))
    (Rat.le_of_lt (zpow_pos e1))
private theorem zpow_sq (e : Int) : ((2 : Rat) ^ e) ^ 2 = (2 : Rat) ^ (e + e) := by
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, ← zpow_add]
private theorem ulp1_inv (n : Nat) : (2 : Rat) ^ (-(n : Int)) = (2 ^ n : Rat)⁻¹ := by
  rw [Rat.zpow_neg, Rat.zpow_natCast]

private theorem mul_nn (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem mul_l (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc
private theorem mul_r (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right h hc
private theorem mul_le (ha : 0 ≤ a) (hd : 0 ≤ d) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Rat.le_trans (mul_l h2 ha) (mul_r h1 hd)
private theorem sq_le (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  mul_le ha (Rat.le_trans ha h) h h
private theorem le_of_sq_le (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have := mul_l (by grind : b ≤ a) hb
    have := Rat.mul_lt_mul_of_pos_right (by grind : b < a) (by grind : 0 < a); grind

private theorem zero_normVal? (f : Format) (s : Bool) : (Bits.zero f s).normVal? = some (.fin s 0) := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hne := Nat.one_lt_two_pow (Nat.ne_zero_of_lt f.he)
  have he : (Bits.zero f s).exp = 0#_ := by
    cases s <;> ext i hi <;>
      simp [Bits.zero, Bits.signMask, Bits.exp, unpackExponent, BitVec.getLsbD_intMin] <;> omega
  have hm : (Bits.zero f s).mant = 0#_ := by
    cases s <;> ext i hi <;>
      simp [Bits.zero, Bits.signMask, Bits.mant, unpackMantissa, BitVec.getLsbD_intMin] <;> omega
  have hs : (Bits.zero f s).sign = s := by
    cases s <;> simp [Bits.zero, Bits.sign, Bits.signMask, BitVec.msb_intMin]; omega
  simp [Bits.normVal?, he, hm, hs, BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj]; omega

private theorem zero_toNormalRat? (f : Format) (s : Bool) : (Bits.zero f s).toNormalRat? = some 0 := by
  simp [Bits.toNormalRat?, zero_normVal?]

private theorem normalRep_zero (f : Format) : NormalRep f 0 := ⟨Bits.zero f false, zero_toNormalRat? f false⟩

private theorem abs_normVal? (ha : x.toNormalRat? = some q) : x.abs.normVal? = some (.fin false q.abs) := by
  have hto := bits_abs_toNormalRat? ha
  have hpos : 0 < f.numBits := by change 0 < 1 + f.exponentBits + f.mantissaBitsWithoutImplicit; omega
  have : x.abs.sign = false := by
    simp [Bits.abs, Bits.sign, Bits.signMask, BitVec.msb_and, BitVec.msb_not, BitVec.msb_intMin, hpos]
  grind [Bits.toNormalRat?, Bits.normVal?]

/-! ## Normal Grid Construction & Representability -/

private theorem expBits_pow2 (f : Format) : 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  have := f.he; have := Nat.one_le_two_pow (n := f.exponentBits - 1)
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold Format.exponentBias; omega

private theorem mantBits_pow2 (f : Format) : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
  rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]

private theorem normalRep_binade (f : Format) (e : Int) (k : Nat)
    (helo : emin f ≤ e) (hehi : e ≤ emax f)
    (hklo : 2 ^ f.mantissaBitsWithoutImplicit ≤ k) (hkhi : k < 2 ^ f.mantissaBits) :
    NormalRep f ((k : Rat) * (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int))) := by
  have := expBits_pow2 f; have := mantBits_pow2 f
  let expNat := (e + f.exponentBias).toNat
  let mantNat := k - 2 ^ f.mantissaBitsWithoutImplicit
  let raw := packComponents f .positive (.ofNat _ expNat) (.ofNat _ mantNat)
  have hmsb : raw.msb = false := by simp [raw, packComponents, BitVec.msb_append, Sign.toBitVec]
  unfold emin at helo; unfold emax at hehi
  refine ⟨⟨raw⟩, ?_⟩
  simp [Bits.toNormalRat?, Bits.normVal?, Bits.sign, Bits.exp, Bits.mant, raw, hmsb,
    BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj,
    Nat.mod_eq_of_lt (show expNat < 2 ^ f.exponentBits by omega),
    Nat.mod_eq_of_lt (show mantNat < 2 ^ f.mantissaBitsWithoutImplicit by omega),
    show expNat ≠ 2 ^ f.exponentBits - 1 by omega, show expNat ≠ 0 by omega,
    show 2 ^ f.mantissaBitsWithoutImplicit + mantNat = k by omega,
    show (expNat : Int) - f.exponentBias = e by omega]

private theorem normalRep_two_pow (f : Format) (e : Int) (helo : emin f ≤ e) (hehi : e ≤ emax f) :
    NormalRep f ((2 : Rat) ^ e) := by
  have := mantBits_pow2 f; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have h := normalRep_binade f e (2 ^ f.mantissaBitsWithoutImplicit) helo hehi (Nat.le_refl _) (by omega)
  rwa [pow2_zpow, show (f.mantissaBitsWithoutImplicit : Int) + (e - f.mantissaBitsWithoutImplicit) = e by omega] at h

private theorem one_le_emax (f : Format) : 1 ≤ emax f := by
  have := f.he; have := Nat.le_self_pow (show f.exponentBits - 1 ≠ 0 by omega) 2
  unfold emax Format.exponentBias; omega

private theorem emin_le_zero (f : Format) : emin f ≤ 0 := by
  have := one_le_emax f; unfold emin emax at *; omega

private theorem minNormal_le_one (f : Format) : minNormal f ≤ 1 := by
  simpa [minNormal] using zpow_mono (emin_le_zero f)

private theorem normalRep_minNormal (f : Format) : NormalRep f (minNormal f) :=
  normalRep_two_pow f (emin f) (Int.le_refl _) (by have := emin_le_zero f; have := one_le_emax f; omega)
private theorem normalRep_one (f : Format) : NormalRep f 1 := by
  simpa using normalRep_two_pow f 0 (emin_le_zero f) (by have := one_le_emax f; omega)
private theorem normalRep_two (f : Format) : NormalRep f 2 := by
  simpa using normalRep_two_pow f 1 (by have := emin_le_zero f; omega) (one_le_emax f)

private theorem pow2_m_ulp1 (f : Format) :
    ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * ulp1 f = 1 := by
  rw [ulp1, pow2_zpow,
    show (f.mantissaBitsWithoutImplicit : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 0 by omega]
  simp

private theorem pow2_m1_ulp1 (f : Format) : ((2 ^ f.mantissaBits : Nat) : Rat) * ulp1 f = 2 := by
  rw [ulp1, pow2_zpow,
    show (f.mantissaBits : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 1 by
      unfold Format.mantissaBits; omega]
  simp

private theorem normalRep_unit_grid (f : Format) (k : Nat)
    (hklo : 2 ^ f.mantissaBitsWithoutImplicit ≤ k) (hkhi : k ≤ 2 ^ f.mantissaBits) :
    NormalRep f ((k : Rat) * ulp1 f) := by
  by_cases hlt : k < 2 ^ f.mantissaBits
  · simpa [ulp1] using normalRep_binade f 0 k (emin_le_zero f) (by have := one_le_emax f; omega) hklo hlt
  · rw [show k = 2 ^ f.mantissaBits by omega, pow2_m1_ulp1]; exact normalRep_two f

private theorem maxFinite_lt_two_pow_succ (f : Format) : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  have hmul := Rat.mul_lt_mul_of_pos_right
    (Rat.natCast_lt_natCast.mpr (by have := Nat.two_pow_pos f.mantissaBits; omega : 2 ^ f.mantissaBits - 1 < 2 ^ f.mantissaBits))
    (zpow_pos (emax f - f.mantissaBitsWithoutImplicit))
  rwa [pow2_zpow, show (f.mantissaBits : Int) + (emax f - f.mantissaBitsWithoutImplicit) = emax f + 1 by
    unfold Format.mantissaBits; omega] at hmul

private theorem normalRep_bounds (h : NormalRep f q) :
    (q = 0 ∨ minNormal f ≤ q.abs) ∧ q.abs ≤ maxFinite f := by
  obtain ⟨a, ha⟩ := h
  have : (0 : Rat) ≤ maxFinite f := mul_nn Rat.natCast_nonneg (Rat.le_of_lt (zpow_pos _))
  let p := f.mantissaBitsWithoutImplicit; have hp : p = f.mantissaBitsWithoutImplicit := rfl
  let mag : Rat := ((2 ^ p + a.mant.toNat : Nat) : Rat) * (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - p)
  have hnb (h1 : a.exp ≠ -1#_) (h2 : a.exp ≠ 0#_) : minNormal f ≤ mag ∧ mag ≤ maxFinite f := by
    simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] at h1 h2
    have := expBits_pow2 f; have := mantBits_pow2 f
    have := a.exp.isLt; have : a.mant.toNat < 2 ^ p := a.mant.isLt
    have hle {x y : Nat} {u v : Int} (hxy : x ≤ y) (huv : u ≤ v) :
        (x : Rat) * (2 : Rat) ^ u ≤ (y : Rat) * (2 : Rat) ^ v :=
      mul_le Rat.natCast_nonneg (Rat.le_of_lt (zpow_pos _)) (Rat.natCast_le_natCast.mpr hxy) (zpow_mono huv)
    refine ⟨?_, by unfold maxFinite emax; exact hle (by rw [hp]; omega) (by omega)⟩
    rw [show minNormal f = ((2 ^ p : Nat) : Rat) * (2 : Rat) ^ (emin f - p) by
      rw [minNormal, pow2_zpow]; congr 1; omega]
    exact hle (by omega) (by unfold emin; omega)
  have : 0 ≤ mag := mul_nn Rat.natCast_nonneg (Rat.le_of_lt (zpow_pos _))
  grind [Bits.toNormalRat?, Bits.normVal?, Rat.abs]

/-! ## Rounding Exactness, Bracketing, & Relative Error Lemmas -/

private theorem rounds_exact_pos (hrep : NormalRep f q) (hpos : 0 < q) (hr : Rounds f q zs r) :
    r.normVal? = some (.fin false q) := by
  obtain ⟨s, hs⟩ := normVal?_of_toNormalRat? (rounds_exact hrep hr)
  unfold Rounds at hr; rw [hs] at hr; rwa [hr.1.2.1 hpos] at hs

private theorem sqrtRounds_one (hr : SqrtRounds f 1 r) : r.normVal? = some (.fin false 1) := by
  have : minNormal f * minNormal f ≤ 1 := by
    simpa [minNormal] using sq_le (Rat.le_of_lt (zpow_pos (emin f))) (minNormal_le_one f)
  unfold SqrtRounds at hr; split at hr
  · next rv hnv =>
    have ⟨h1, h2⟩ := hr 1 (normalRep_one f)
    have : rv = 1 := by grind [h1 (Or.inr (by grind)), h2 ⟨by decide, by grind⟩]
    simpa [this] using hnv
  · grind
  · exact hr.elim

private theorem rounds_mem_Icc (hlo : NormalRep f lo) (hhi : NormalRep f hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : Rounds f q zs r) :
    ∀ v, InVal r v → ∃ rv : Rat, v = .fin r.sign rv ∧ lo ≤ rv ∧ rv ≤ hi := by
  have ⟨hlo_n, hlo_m⟩ := normalRep_bounds hlo; have ⟨hhi_n, hhi_m⟩ := normalRep_bounds hhi
  intro v hv; unfold Rounds at hr; unfold InVal at hv
  cases hn : r.normVal? <;> rw [hn] at hr hv
  · obtain ⟨rv, rfl, hrv⟩ := hv
    exact ⟨rv, rfl, by cases hs : r.sign <;> simp [hs] at hr hrv <;> grind [Rat.abs],
                    by cases hs : r.sign <;> simp [hs] at hr hrv <;> grind [Rat.abs]⟩
  · subst hv; cases v with
    | nan => exact hr.elim
    | inf _ => grind [Rat.abs, hr.2]
    | fin s rv =>
      have : r.sign = s := by grind [Bits.normVal?]
      exact ⟨rv, by rw [this], (hr.2 lo hlo).1 h1, (hr.2 hi hhi).2 h2⟩

private theorem rounds_normal_rel_err (hlo : minNormal f ≤ q) (hhi : q ≤ maxFinite f)
    (hr : Rounds f q zs r) :
    ∃ rv : Rat, r.normVal? = some (.fin false rv) ∧ Brackets f (· ≤ q) (q ≤ ·) rv ∧
      (1 - ulp1 f) * q ≤ rv ∧ rv ≤ (1 + ulp1 f) * q := by
  have : 0 < minNormal f := zpow_pos (emin f)
  have ⟨rv, hnv, hbr⟩ : ∃ rv, r.normVal? = some (.fin false rv) ∧ Brackets f (· ≤ q) (q ≤ ·) rv := by
    unfold Rounds at hr; cases hv : r.normVal? <;> rw [hv] at hr
    · cases hs : r.sign <;> simp [hs] at hr <;> grind
    · rename_i v; cases v with
      | nan => exact hr.elim
      | inf _ => grind
      | fin s rv => exact ⟨rv, by rw [← hr.1.2.1 (by grind)], hr.2⟩
  have := emin_le_zero f; have := one_le_emax f
  let N := (emax f + 1 - emin f).toNat
  have hbin_hi : ¬ ((2 : Rat) ^ (emin f + (N : Int)) ≤ q) := by
    rw [show emin f + (N : Int) = emax f + 1 by omega]; have := maxFinite_lt_two_pow_succ f; grind
  obtain ⟨i, _, hiN, h2e_le, hi_gt⟩ := exists_step (fun j => (2 : Rat) ^ (emin f + (j : Int)) ≤ q)
    (Nat.zero_le N) (by simpa [minNormal] using hlo) hbin_hi
  let e : Int := emin f + i
  have hq_lt : q < (2 : Rat) ^ (e + 1) := by
    rw [show emin f + ((i + 1 : Nat) : Int) = e + 1 by omega] at hi_gt; grind
  let p := f.mantissaBitsWithoutImplicit
  have hp : p = f.mantissaBitsWithoutImplicit := rfl
  let step : Rat := (2 : Rat) ^ (e - p)
  have hstep_le : step ≤ ulp1 f * q := by
    rw [show step = ulp1 f * (2 : Rat) ^ e by dsimp only [step]; rw [ulp1, ← zpow_add]; congr 1; omega]
    exact mul_l h2e_le (Rat.le_of_lt (zpow_pos _))
  have h2m_s : ((2 ^ p : Nat) : Rat) * step = (2 : Rat) ^ e := by rw [pow2_zpow]; congr 1; omega
  have h2m1_s : ((2 ^ f.mantissaBits : Nat) : Rat) * step = (2 : Rat) ^ (e + 1) := by
    rw [pow2_zpow]; congr 1; unfold Format.mantissaBits; omega
  have : 2 ^ f.mantissaBits = 2 * 2 ^ p := mantBits_pow2 f
  obtain ⟨k, hklo, hkhi, hk_le, hk_gt⟩ := exists_step (fun j => (j : Rat) * step ≤ q)
    (a := 2 ^ p) (b := 2 ^ f.mantissaBits) (by omega) (h2m_s.symm ▸ h2e_le) (by rw [h2m1_s]; grind)
  let ylo : Rat := (k : Rat) * step
  have hylo_rep : NormalRep f ylo := normalRep_binade f e k (by omega) (by omega) hklo hkhi
  have := (hbr ylo hylo_rep).1 hk_le
  have hk1_s : ((k + 1 : Nat) : Rat) * step = ylo + step := by simp [ylo, Rat.add_mul]
  have hrv_hi : rv ≤ (1 + ulp1 f) * q := by
    by_cases hk1 : k + 1 < 2 ^ f.mantissaBits
    · have := (hbr _ (normalRep_binade f e (k + 1) (by omega) (by omega) (by rw [← hp]; omega) hk1)).2 (by grind); grind
    · by_cases he_lt : e < emax f
      · have := (hbr _ (normalRep_two_pow f (e + 1) (by omega) (by omega))).2 (Rat.le_of_lt hq_lt)
        have : (2 : Rat) ^ (e + 1) = ylo + step := by
          rw [← h2m1_s, show 2 ^ f.mantissaBits = k + 1 by omega, hk1_s]
        grind
      · have : ylo = maxFinite f := by
          dsimp only [ylo, step]; rw [show k = 2 ^ f.mantissaBits - 1 by omega, show e = emax f by omega]; rfl
        have := (hbr ylo hylo_rep).2 (this ▸ hhi); have := zpow_pos (e - p); grind
  exact ⟨rv, hnv, hbr, by grind, hrv_hi⟩

private theorem sqrtRounds_unit_rel_err (h1 : 1 ≤ a) (h2 : a ≤ 2) (hr : SqrtRounds f a r) :
    ∃ rv : Rat, r.normVal? = some (.fin false rv) ∧ 1 ≤ rv ∧ rv ≤ 2 ∧
      (1 - ulp1 f) * (1 - ulp1 f) * a ≤ rv * rv ∧ rv * rv ≤ (1 + ulp1 f) * (1 + ulp1 f) * a := by
  have : minNormal f * minNormal f ≤ 1 := by
    simpa [minNormal] using sq_le (Rat.le_of_lt (zpow_pos (emin f))) (minNormal_le_one f)
  unfold SqrtRounds at hr; split at hr
  · next rv hnv =>
    have hrv1 : 1 ≤ rv := (hr 1 (normalRep_one f)).1 (Or.inr (by grind))
    have hrv2 : rv ≤ 2 := (hr 2 (normalRep_two f)).2 ⟨by decide, by grind⟩
    let u := ulp1 f; have := mantBits_pow2 f
    have h2m_u := pow2_m_ulp1 f; have h2m1_u := pow2_m1_ulp1 f
    obtain ⟨k, hklo, hkhi, hk_le, hk_gt⟩ :=
      exists_step (fun j => ((j : Rat) * u) * ((j : Rat) * u) ≤ a)
        (a := 2 ^ f.mantissaBitsWithoutImplicit) (b := 2 ^ f.mantissaBits)
        (by omega) (by rw [h2m_u]; grind) (by rw [h2m1_u]; grind)
    let ylo : Rat := (k : Rat) * u; let yhi : Rat := ((k + 1 : Nat) : Rat) * u
    have hu0 : 0 ≤ u := Rat.le_of_lt (zpow_pos _)
    have hu1 : u ≤ 1 := by simpa [u, ulp1] using zpow_mono (show -(f.mantissaBitsWithoutImplicit : Int) ≤ 0 by omega)
    have hylo1 : 1 ≤ ylo := h2m_u ▸ mul_r (Rat.natCast_le_natCast.mpr hklo) hu0
    have hyhi : yhi = ylo + u := by simp [yhi, ylo, Rat.add_mul]
    have := (hr ylo (normalRep_unit_grid f k hklo (by omega))).1 (Or.inr hk_le)
    have := (hr yhi (normalRep_unit_grid f (k + 1) (by omega) (by omega))).2 ⟨by grind, by grind⟩
    have hrv_hi : rv ≤ (1 + u) * ylo := by have := mul_l hylo1 hu0; grind
    have hrv_lo : (1 - u) * yhi ≤ rv := by have := mul_l (by grind : 1 ≤ yhi) hu0; grind
    have h1pu : 0 ≤ 1 + u := by grind
    have h1mu : 0 ≤ 1 - u := by grind
    have hsq_hi : rv * rv ≤ (1 + u) * (1 + u) * a := by
      have := sq_le (by grind) hrv_hi; have := mul_l hk_le (mul_nn h1pu h1pu); grind
    have hsq_lo : (1 - u) * (1 - u) * a ≤ rv * rv := by
      have := sq_le (mul_nn h1mu (by grind)) hrv_lo
      have := mul_l (by grind : a ≤ yhi * yhi) (mul_nn h1mu h1mu); grind
    exact ⟨rv, hnv, hrv1, hrv2, hsq_lo, hsq_hi⟩
  · grind
  · exact hr.elim

/-! ## Pure Rational Polynomial & Chaining Bounds -/

private theorem poly_upper_bound (h0 : 0 ≤ u) (h16 : u ≤ 1 / 16) :
    (1 + u) * (1 + u) * ((1 + u) * (1 + u)) * ((1 + u) * (1 + 2 * u)) ≤
      (1 + (15 / 4) * u) * (1 + (15 / 4) * u) := by
  have hp {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + u * y := by have := mul_nn h0 hy; grind
  have hq : 0 ≤ 259289 / 32768 + u * (64729 / 2048 + u * (3289 / 128 + u * (89 / 8 + u * 2))) :=
    hp (by grind) (hp (by grind) (hp (by grind) (hp (by grind) (by grind))))
  have : 0 ≤ u * (2855 / 524288 + (1 / 16 - u) *
      (259289 / 32768 + u * (64729 / 2048 + u * (3289 / 128 + u * (89 / 8 + u * 2))))) :=
    mul_nn h0 (Rat.add_nonneg (by grind) (mul_nn (by grind) hq))
  grind

private theorem poly_lower_bound (h0 : 0 ≤ u) (h16 : u ≤ 1 / 16) :
    (1 - (15 / 4) * u) * (1 - (15 / 4) * u) ≤
      (1 - u) * (1 - u) * ((1 - u) * (1 - u)) * ((1 - u) * (1 - 2 * u)) := by
  have := mul_nn (by grind : 0 ≤ 30 * u) (by grind : 0 ≤ 1 / 16 - u)
  have := mul_nn (mul_nn (mul_nn h0 h0) h0)
    (Rat.add_nonneg (by grind : 0 ≤ 25 - 11 * u) (mul_nn (by grind : 0 ≤ 2 * u) h0))
  have := mul_nn h0 (show 0 ≤ 1 / 2 + (65 / 16) * u + 30 * u * (1 / 16 - u) +
    u * u * u * (25 - 11 * u + 2 * u * u) by grind)
  grind

private theorem bound_sq_le {h q t m2 w2 c1 c2 c3 k : Rat}
    (hh : h ≤ c1 * (m2 * q)) (hq : q ≤ c2 * t) (ht : t ≤ c3 * w2)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hm2 : 0 ≤ m2) (hw2 : 0 ≤ w2) (hk : c1 * c2 * c3 ≤ k) :
    h ≤ k * (m2 * w2) := by
  have := mul_l (Rat.le_trans hq (mul_l ht hc2)) (mul_nn hc1 hm2)
  have := mul_r hk (mul_nn hm2 hw2); grind

private theorem bound_sq_ge {h q t m2 w2 c1 c2 c3 k : Rat}
    (hh : c1 * (m2 * q) ≤ h) (hq : c2 * t ≤ q) (ht : c3 * w2 ≤ t)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hm2 : 0 ≤ m2) (hw2 : 0 ≤ w2) (hk : k ≤ c1 * c2 * c3) :
    k * (m2 * w2) ≤ h := by
  have := mul_l (Rat.le_trans (mul_l ht hc2) hq) (mul_nn hc1 hm2)
  have := mul_r hk (mul_nn hm2 hw2); grind

/-! ## Core Scaled-Branch Analysis -/

private theorem mul_sq_Icc_step
    (hx : ∀ v, InVal x v → ∃ rv : Rat, v = .fin x.sign rv ∧ lo ≤ rv ∧ rv ≤ hi)
    (hQ : ∀ rv1 rv2, lo ≤ rv1 → rv1 ≤ hi → lo ≤ rv2 → rv2 ≤ hi →
      InVal x (.fin x.sign rv1) → InVal x (.fin x.sign rv2) →
      ∀ r, Rounds f (rv1 * rv2) (some false) r → Q r) :
    mul x x Q := fun v1 v2 h1 h2 => by
  obtain ⟨rv1, rfl, h10, h11⟩ := hx v1 h1; obtain ⟨rv2, rfl, h20, h21⟩ := hx v2 h2
  simpa [Val.mul, Val.exact, realize] using hQ rv1 rv2 h10 h11 h20 h21 h1 h2

private theorem add_norm_Icc_step {sa : Bool}
    (ha : x.normVal? = some (.fin sa q))
    (hb : ∀ v, InVal y v → ∃ rv : Rat, v = .fin y.sign rv ∧ lo ≤ rv ∧ rv ≤ hi)
    (hQ : ∀ rv, lo ≤ rv → rv ≤ hi → InVal y (.fin y.sign rv) →
      ∀ r, Rounds f (q + rv) (if sa = y.sign then some sa else none) r → Q r) :
    add x y Q := fun v1 v2 h1 h2 => by
  rw [(inVal_iff_of_normVal? ha).mp h1]; obtain ⟨rv, rfl, h0, h1'⟩ := hb v2 h2; exact hQ rv h0 h1' h2

private theorem scaled_branch_zero_minor {mv : Rat}
    (hm : m.normVal? = some (.fin false mv)) (hm_pos : 0 < mv)
    (hs : s.normVal? = some (.fin false 0)) :
    scaledBranch% f m s (fun out => out.normVal? = some (.fin false mv)) := by
  have hm_rep : NormalRep f mv := ⟨m, by simp [Bits.toNormalRat?, hm]⟩
  wp_step; · grind
  obtain ⟨_, hr_nv⟩ := normVal?_of_toNormalRat? (rounds_exact (normalRep_zero f) (by simpa [Rat.div_def] using hr))
  wp_step
  obtain ⟨_, hr2_nv⟩ := normVal?_of_toNormalRat? (rounds_exact (normalRep_zero f) (by simpa using hr2))
  wp_step
  have hone1 := rounds_exact_pos (normalRep_one f) (by decide) hone
  wp_step
  rw [Rat.add_zero] at ht
  have ht1 := rounds_exact_pos (normalRep_one f) (by decide) ht
  wp_step; · decide
  have hq1 := sqrtRounds_one hq
  wp_step
  exact rounds_exact_pos hm_rep hm_pos (by simpa using hout)

private theorem scaled_branch_spec {mv sv : Rat}
    (h_m : 4 ≤ f.mantissaBitsWithoutImplicit)
    (h_bias : f.mantissaBitsWithoutImplicit + 1 ≤ f.exponentBias)
    (hm : m.normVal? = some (.fin false mv)) (hs : s.normVal? = some (.fin false sv))
    (hm_ge_mn : minNormal f ≤ mv) (hs_nn : 0 ≤ sv) (hs_le : sv ≤ mv) (hm_half : mv ≤ maxFinite f / 2) :
    scaledBranch% f m s (fun out =>
      ∃ h : Rat, out.normVal? = some (.fin false h) ∧ mv ≤ h ∧
        (1 - hypotEps f) * (1 - hypotEps f) * (mv * mv + sv * sv) ≤ h * h ∧
        h * h ≤ (1 + hypotEps f) * (1 + hypotEps f) * (mv * mv + sv * sv)) := by
  have hu_pos : 0 < ulp1 f := zpow_pos _
  have hu16 : ulp1 f ≤ 1 / 16 := by
    have h1 := zpow_mono (show -(f.mantissaBitsWithoutImplicit : Int) ≤ -4 by omega)
    have h4 : (2 : Rat) ^ (-4 : Int) = 1 / 16 := by
      rw [show (-4 : Int) = -(4 : Nat) from rfl, ulp1_inv]; grind
    simpa [ulp1, h4] using h1
  have hmn_u : minNormal f ≤ ulp1 f := zpow_mono (by unfold emin; omega)
  generalize hu_def : ulp1 f = u at hu_pos hu16 hmn_u
  have hu0 : 0 ≤ u := Rat.le_of_lt hu_pos
  have h1mu : 0 ≤ 1 - u := by grind
  have h1pu : 0 ≤ 1 + u := by grind
  have hmn_pos : 0 < minNormal f := zpow_pos (emin f)
  have hmn1 : minNormal f ≤ 1 := minNormal_le_one f
  have hm_pos : 0 < mv := by grind
  have hm0 : 0 ≤ mv := Rat.le_of_lt hm_pos
  have hm_ne : mv ≠ 0 := by grind
  have hm_rep : NormalRep f mv := ⟨m, by simp [Bits.toNormalRat?, hm]⟩
  have h2_max : (2 : Rat) ≤ maxFinite f := by have := (normalRep_bounds (normalRep_two f)).2; grind [Rat.abs]
  have hm_inv : 0 < mv⁻¹ := by
    by_cases h : mv⁻¹ ≤ 0
    · have := mul_l h hm0; have := Rat.mul_inv_cancel mv hm_ne; grind
    · grind
  let w : Rat := sv / mv
  have hw0 : 0 ≤ w := by dsimp only [w]; rw [Rat.div_def]; exact mul_nn hs_nn (Rat.le_of_lt hm_inv)
  have hw1 : w ≤ 1 := by
    dsimp only [w]; rw [Rat.div_def, ← Rat.mul_inv_cancel mv hm_ne]; exact mul_r hs_le (Rat.le_of_lt hm_inv)
  have hw2_0 : 0 ≤ w * w := mul_nn hw0 hw0
  have hw2_1 : w * w ≤ 1 := by simpa using sq_le hw0 hw1
  have hsum : mv * mv + sv * sv = mv * mv * (1 + w * w) := by
    have := Rat.mul_inv_cancel mv hm_ne; have : w = sv * mv⁻¹ := Rat.div_def sv mv; grind
  have eq_nv {a : Bits f} {x y : Rat} (h : a.normVal? = some (.fin false y)) (hi : InVal a (.fin a.sign x)) :
      x = y := (Val.fin.inj ((inVal_iff_of_normVal? h).mp hi)).2
  -- Step 1: `r := div s m`
  wp_step; · exact hm_ne
  have hr_Icc := rounds_mem_Icc (normalRep_zero f) (normalRep_one f) hw0 hw1 hr
  -- Step 2: `r2 := mul r r`
  wp_step using mul_sq_Icc_step hr_Icc
  intro rv1 rv2 hrv1_0 hrv1_1 hrv2_0 hrv2_1 hvr1 hvr2 r2 hr2
  have hp0 : 0 ≤ rv1 * rv2 := mul_nn hrv1_0 hrv2_0
  have hp1 : rv1 * rv2 ≤ 1 := by simpa using mul_le hrv1_0 (by decide) hrv1_1 hrv2_1
  have hr2_Icc := rounds_mem_Icc (normalRep_zero f) (normalRep_one f) hp0 hp1 hr2
  -- Step 3: `one := ofRat 1`
  wp_step
  have hone1 := rounds_exact_pos (normalRep_one f) (by decide) hone
  -- Step 4: `t := add one r2`
  wp_step using add_norm_Icc_step hone1 hr2_Icc
  intro r2v hr2v_0 hr2v_1 hvr2' t ht
  obtain ⟨tv, htnv, htbr, htv_lo, htv_hi⟩ :=
    rounds_normal_rel_err (by grind : minNormal f ≤ 1 + r2v) (by grind : 1 + r2v ≤ maxFinite f) ht
  rw [hu_def] at htv_lo htv_hi
  have htv1 : 1 ≤ tv := (htbr 1 (normalRep_one f)).1 (by grind)
  have htv2 : tv ≤ 2 := (htbr 2 (normalRep_two f)).2 (by grind)
  have hr2_b : (1 - 2 * u) * (1 + w * w) ≤ 1 + r2v ∧ 1 + r2v ≤ (1 + 2 * u) * (1 + w * w) := by
    have hrv_norm (hg : minNormal f ≤ w) :
        (1 - u) * w ≤ rv1 ∧ rv1 ≤ (1 + u) * w ∧ (1 - u) * w ≤ rv2 ∧ rv2 ≤ (1 + u) * w := by
      obtain ⟨rv, hrnv, _, hlo, hhi⟩ := rounds_normal_rel_err hg (by grind) hr
      rw [hu_def] at hlo hhi; rw [eq_nv hrnv hvr1, eq_nv hrnv hvr2]; exact ⟨hlo, hhi, hlo, hhi⟩
    by_cases hpg : minNormal f ≤ rv1 * rv2
    · have hwg : minNormal f ≤ w := by
        by_cases hlt : w < minNormal f
        · have huf := rounds_mem_Icc (normalRep_zero f) (normalRep_minNormal f) hw0 (Rat.le_of_lt hlt) hr
          obtain ⟨_, hx1, _, h1m⟩ := huf _ hvr1; obtain ⟨_, hx2, _, h2m⟩ := huf _ hvr2
          cases hx1; cases hx2
          have := mul_le hrv1_0 (Rat.le_of_lt hmn_pos) h1m h2m
          have : minNormal f * minNormal f < minNormal f := by
            simpa using Rat.mul_lt_mul_of_pos_left (by grind : minNormal f < 1) hmn_pos
          grind
        · grind
      obtain ⟨h1l, h1h, h2l, h2h⟩ := hrv_norm hwg
      obtain ⟨r2v', hr2nv, _, hr2l, hr2h⟩ := rounds_normal_rel_err hpg (by grind) hr2
      rw [hu_def] at hr2l hr2h; rw [eq_nv hr2nv hvr2']
      have := mul_l (mul_le (mul_nn h1mu hw0) hrv2_0 h1l h2l) h1mu
      have := mul_l (mul_le hrv1_0 (mul_nn h1pu hw0) h1h h2h) h1pu
      have hcu : (1 + u) * (1 + u) * (1 + u) ≤ 1 + 4 * u := by
        have := sq_le hu0 hu16; have := mul_nn hu0 (show 0 ≤ 1 - 3 * u - u * u by grind); grind
      have hcl : 1 - 3 * u ≤ (1 - u) * (1 - u) * (1 - u) := by
        have := mul_nn (mul_nn hu0 hu0) (by grind : 0 ≤ 3 - u); grind
      have := mul_r hcl hw2_0; have := mul_r hcu hw2_0
      have := mul_l (by grind : 2 * (w * w) ≤ 1 + w * w) (by grind : 0 ≤ 2 * u)
      have := mul_r (by grind : 3 * u ≤ 4 * u) hw2_0
      constructor <;> grind
    · have huf2 := rounds_mem_Icc (normalRep_zero f) (normalRep_minNormal f) hp0 (by grind) hr2
      obtain ⟨_, hx2, _, hx2_hi⟩ := huf2 _ hvr2'; cases hx2
      have hw2_2u : w * w ≤ 2 * u := by
        by_cases hwg : minNormal f ≤ w
        · obtain ⟨h1l, _, h2l, _⟩ := hrv_norm hwg
          have := mul_le (mul_nn h1mu hw0) hrv2_0 h1l h2l
          have := mul_r (Rat.le_trans (by grind : (1 / 2 : Rat) ≤ (15 / 16) * (15 / 16))
            (sq_le (by grind) (by grind : (15 / 16 : Rat) ≤ 1 - u))) hw2_0
          grind
        · have := sq_le hw0 (Rat.le_trans (by grind : w ≤ minNormal f) hmn_u)
          have : u * u ≤ u := by simpa using mul_l (by grind : u ≤ 1) hu0
          grind
      have := mul_nn (by grind : 0 ≤ 2 * u) hw2_0; constructor <;> grind
  have htv_lo' : ((1 - u) * (1 - 2 * u)) * (1 + w * w) ≤ tv := by have := mul_l hr2_b.1 h1mu; grind
  have htv_hi' : tv ≤ ((1 + u) * (1 + 2 * u)) * (1 + w * w) := by have := mul_l hr2_b.2 h1pu; grind
  -- Step 5: `q := sqrt t`
  wp_step; · grind
  obtain ⟨qv, hqnv, hqv1, hqv2, hqv_lo, hqv_hi⟩ := sqrtRounds_unit_rel_err htv1 htv2 hq
  -- Step 6: `out := mul m q`
  wp_step
  have hmq_m : mv ≤ mv * qv := by simpa using mul_l hqv1 hm0
  have hmq_max : mv * qv ≤ maxFinite f := by
    have := mul_l hqv2 hm0; have := mul_r hm_half (by decide : (0 : Rat) ≤ 2); grind
  obtain ⟨hv, hnv, hbr_out, hlo_out, hhi_out⟩ :=
    rounds_normal_rel_err (Rat.le_trans hm_ge_mn hmq_m) hmq_max hout
  rw [hu_def] at hlo_out hhi_out
  have hmv2 : 0 ≤ mv * mv := mul_nn hm0 hm0
  have hmv_hv : mv ≤ hv := (hbr_out mv hm_rep).1 hmq_m
  refine ⟨hv, hnv, hmv_hv, ?_, ?_⟩
  · rw [hsum, hypotEps, hu_def]
    have := sq_le (mul_nn h1mu (mul_nn hm0 (by grind))) hlo_out
    exact bound_sq_ge (by grind) (hu_def ▸ hqv_lo) htv_lo' (mul_nn h1mu h1mu) (mul_nn h1mu h1mu)
      hmv2 (by grind) (poly_lower_bound hu0 hu16)
  · rw [hsum, hypotEps, hu_def]
    have := sq_le (by grind) hhi_out
    exact bound_sq_le (by grind) (hu_def ▸ hqv_hi) htv_hi' (mul_nn h1pu h1pu) (mul_nn h1pu h1pu)
      hmv2 (by grind) (poly_upper_bound hu0 hu16)

private theorem hypot_peel {vx vy : Rat}
    (hx : x.toNormalRat? = some vx) (hy : y.toNormalRat? = some vy)
    (h0 : vx.abs = 0 ∧ vy.abs = 0 → Q (Bits.zero f false))
    (h1 : ¬ (vx.abs = 0 ∧ vy.abs = 0) →
      let m := if vx.abs ≤ vy.abs then y.abs else x.abs
      let s := if vx.abs ≤ vy.abs then x.abs else y.abs
      scaledBranch% f m s Q) :
    hypot x y Q := by
  have hax := abs_normVal? hx; have hay := abs_normVal? hy; have hz0 := zero_normVal? f false
  have heq (v : Rat) : CmpPred.eq.holds (Val.cmp (.fin false v) (.fin false 0)) = decide (v = 0) := by
    grind [Val.cmp, CmpPred.holds, CmpPred.eq]
  have hle : CmpPred.le.holds (Val.cmp (.fin false vx.abs) (.fin false vy.abs)) = decide (vx.abs ≤ vy.abs) := by
    grind [Val.cmp, CmpPred.holds, CmpPred.le]
  unfold hypot
  wp_step using abs_step
  wp_step using abs_step
  wp_step using cmpPred_of_normVal? hax hz0
  wp_step using cmpPred_of_normVal? hay hz0
  rw [heq, heq]
  by_cases hb : vx.abs = 0 ∧ vy.abs = 0
  · simpa [hb.1, hb.2] using h0 hb
  · have : (decide (vx.abs = 0) && decide (vy.abs = 0)) = false := by grind
    rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
    wp_step using cmpPred_of_normVal? hax hay
    simpa [hle] using h1 hb

private theorem hypot_axis_post {v : Rat}
    (hm : m.normVal? = some (.fin false v)) (hv : 0 < v) (hs : s.normVal? = some (.fin false 0)) :
    scaledBranch% f m s (fun out => out.normVal? = some (.fin false v) ∧ out.toNormalRat? = some v) :=
  scaled_branch_mono (fun _ hnv => ⟨hnv, by simp [Bits.toNormalRat?, hnv]⟩)
    (scaled_branch_zero_minor hm hv hs)

end Helpers

/-! ## Public Theorems -/

/-- Exactness at the origin: `hypot (±0) (±0)` returns `+0` (`Bits.zero f false`) unconditionally
across all formats, rounding modes, and flush states. -/
theorem hypot_zero_zero {f : Format} (sx sy : Bool) :
    hypot (Bits.zero f sx) (Bits.zero f sy) (fun out =>
      out = Bits.zero f false ∧ out.normVal? = some (.fin false 0)) :=
  hypot_peel (vx := 0) (vy := 0) (zero_toNormalRat? f sx) (zero_toNormalRat? f sy)
    (fun _ => ⟨rfl, zero_normVal? f false⟩) (fun h => absurd ⟨by decide, by decide⟩ h)

/-- Exactness on the horizontal axis: `hypot x (±0)` pins `|x|` exactly (no upper bound on `|x|`
required!) across all formats, rounding modes, and flush states. -/
theorem hypot_axis_right {f : Format} {x : Bits f} {vx : Rat} (sy : Bool)
    (hx : x.toNormalRat? = some vx) :
    hypot x (Bits.zero f sy) (fun out =>
      out.normVal? = some (.fin false vx.abs) ∧
      out.toNormalRat? = some vx.abs) := by
  have hzy := zero_toNormalRat? f sy
  refine hypot_peel hx hzy (fun ⟨h0, _⟩ => by simp [h0, zero_normVal?, Bits.toNormalRat?]) fun hne => ?_
  have hpos : 0 < vx.abs := by grind [Rat.abs]
  simpa [show (0 : Rat).abs = 0 by decide, show ¬ (vx.abs ≤ 0) by grind] using
    hypot_axis_post (abs_normVal? hx) hpos (by simpa using abs_normVal? hzy)

/-- Exactness on the vertical axis: `hypot (±0) y` pins `|y|` exactly (no upper bound on `|y|`
required!) across all formats, rounding modes, and flush states. -/
theorem hypot_axis_left {f : Format} {y : Bits f} {vy : Rat} (sx : Bool)
    (hy : y.toNormalRat? = some vy) :
    hypot (Bits.zero f sx) y (fun out =>
      out.normVal? = some (.fin false vy.abs) ∧
      out.toNormalRat? = some vy.abs) := by
  have hzx := zero_toNormalRat? f sx
  refine hypot_peel hzx hy (fun ⟨_, h0⟩ => by simp [h0, zero_normVal?, Bits.toNormalRat?]) fun hne => ?_
  have hpos : 0 < vy.abs := by grind [Rat.abs]
  simpa [show (0 : Rat).abs = 0 by decide, show (0 : Rat) ≤ vy.abs by grind] using
    hypot_axis_post (abs_normVal? hy) hpos (by simpa using abs_normVal? hzx)

/-- **Master format-generic specification for `hypot(x, y)`** over `NondetNormalFloat`:
valid simultaneously across all 6 IEEE 754 rounding modes and all MXCSR/FPCR states!

For any IEEE format `f` with `4 ≤ f.mantissaBitsWithoutImplicit` and
`f.mantissaBitsWithoutImplicit + 1 ≤ f.exponentBias` (satisfied by `binary16`, `bfloat16`,
`binary32`, `binary64`, `binary128`), and any normal-or-zero inputs `(x, y)` with
`max(|x|, |y|) ≤ maxFinite f / 2`:
- No overflow, no underflow, no NaN (`out.normVal? = some (.fin false h)`,
  `out.isNaN = false`, `out.isSubnormal = false`)
- Non-negativity (`0 ≤ h`)
- Monotonicity & triangle bounds: `max(|x|, |y|) ≤ h` and `h ≤ (1 + hypotEps f) * (|x| + |y|)`
- Sharp relative error bound purely in `Rat`:
  `(1 - hypotEps f)^2 * (x^2 + y^2) ≤ h^2 ≤ (1 + hypotEps f)^2 * (x^2 + y^2)`
  where `hypotEps f = (15/4) * 2^(-m) < 4 * 2^(-m)`. -/
theorem hypot_spec {f : Format} {x y : Bits f} {vx vy : Rat}
    (h_m : 4 ≤ f.mantissaBitsWithoutImplicit)
    (h_bias : f.mantissaBitsWithoutImplicit + 1 ≤ f.exponentBias)
    (hx : x.toNormalRat? = some vx)
    (hy : y.toNormalRat? = some vy)
    (hmax : max vx.abs vy.abs ≤ maxFinite f / 2) :
    hypot x y fun out => hypotPost% f vx vy out := by
  have hx_nn : 0 ≤ vx.abs := by grind [Rat.abs]
  have hy_nn : 0 ≤ vy.abs := by grind [Rat.abs]
  have : vx.abs * vx.abs = vx * vx := by grind [Rat.abs]
  have : vy.abs * vy.abs = vy * vy := by grind [Rat.abs]
  have heps : 0 ≤ hypotEps f := by
    have := zpow_pos (-(f.mantissaBitsWithoutImplicit : Int)); unfold hypotEps ulp1; grind
  have mk_post (out : Bits f) (h : Rat) (hnv : out.normVal? = some (.fin false h))
      (hge : max vx.abs vy.abs ≤ h)
      (hlo : (1 - hypotEps f) * (1 - hypotEps f) * (vx * vx + vy * vy) ≤ h * h)
      (hhi : h * h ≤ (1 + hypotEps f) * (1 + hypotEps f) * (vx * vx + vy * vy)) :
      hypotPost% f vx vy out := by
    have htri_sq : vx * vx + vy * vy ≤ (vx.abs + vy.abs) * (vx.abs + vy.abs) := by
      have := mul_nn hx_nn hy_nn; grind
    have htri_hi : h * h ≤ ((1 + hypotEps f) * (vx.abs + vy.abs)) * ((1 + hypotEps f) * (vx.abs + vy.abs)) := by
      have := mul_l htri_sq (mul_nn (by grind : 0 ≤ 1 + hypotEps f) (by grind : 0 ≤ 1 + hypotEps f)); grind
    refine ⟨h, hnv, by grind [Bits.normVal?, Bits.isNaN], by grind [Bits.normVal?, Bits.isSubnormal],
      by grind [max], hge, le_of_sq_le (mul_nn (by grind) (by grind)) htri_hi, ?_, ?_⟩ <;>
      simpa [Rat.pow_succ]
  refine hypot_peel hx hy (fun ⟨hx0, hy0⟩ =>
    mk_post (Bits.zero f false) 0 (zero_normVal? f false) (by grind [max])
      (by grind [Rat.abs]) (by grind [Rat.abs])) fun hne => ?_
  have run {m s : Bits f} {vm vs : Rat}
      (hm : m.toNormalRat? = some vm) (hs : s.toNormalRat? = some vs)
      (hle : vs.abs ≤ vm.abs) (hne_m : vm ≠ 0) (hmx : max vx.abs vy.abs = vm.abs)
      (hsm : vm.abs * vm.abs + vs.abs * vs.abs = vx * vx + vy * vy) :=
    scaled_branch_mono
      (fun out ⟨h, hnv, hge, hlo, hhi⟩ => mk_post out h hnv (hmx ▸ hge) (hsm ▸ hlo) (hsm ▸ hhi))
      (scaled_branch_spec h_m h_bias (abs_normVal? hm) (abs_normVal? hs)
        (by have := (normalRep_bounds ⟨m, hm⟩).1; grind) (by grind [Rat.abs]) hle (by grind))
  by_cases hle : vx.abs ≤ vy.abs
  · simpa [hle] using run hy hx hle (by grind [Rat.abs]) (by grind [max]) (by grind)
  · simpa [hle] using run hx hy (by grind) (by grind [Rat.abs]) (by grind [max]) (by grind)

/-- `hypotEps f < 4 * 2^(-m)` for every format `f`. -/
theorem hypotEps_lt_four_ulp1 (f : Format) : hypotEps f < 4 * ulp1 f := by
  have := zpow_pos (-(f.mantissaBitsWithoutImplicit : Int)); unfold hypotEps ulp1; grind

/-! ## Concrete Format Corollaries -/

theorem hypotEps_f64_lt : hypotEps Format.binary64 < 4 * (2 : Rat) ^ (-52 : Int) :=
  hypotEps_lt_four_ulp1 Format.binary64

theorem hypotEps_f64_lt_1e15 : hypotEps Format.binary64 < 1 / (10 ^ 15 : Rat) := by
  rw [hypotEps, ulp1, ulp1_inv]; grind

theorem hypotEps_f32_lt : hypotEps Format.binary32 < 4 * (2 : Rat) ^ (-23 : Int) :=
  hypotEps_lt_four_ulp1 Format.binary32

theorem hypotEps_f32_lt_5e7 : hypotEps Format.binary32 < 5 / (10 ^ 7 : Rat) := by
  rw [hypotEps, ulp1, ulp1_inv]; grind

/-- Concrete IEEE 754 `binary64` (`F64`) specification: valid across all 6 rounding modes and all
MXCSR/FPCR states with `ε = (15/4) * 2^(-52) < 4 * 2^(-52) < 10^(-15)`. -/
theorem hypot_f64_spec {x y : F64} {vx vy : Rat}
    (hx : x.toNormalRat? = some vx) (hy : y.toNormalRat? = some vy)
    (hmax : max vx.abs vy.abs ≤ maxFinite Format.binary64 / 2) :
    hypot x y fun out => hypotPost% Format.binary64 vx vy out :=
  hypot_spec (by decide) (by decide) hx hy hmax

/-- Concrete IEEE 754 `binary32` (`F32`) specification: valid across all 6 rounding modes and all
MXCSR/FPCR states with `ε = (15/4) * 2^(-23) < 4 * 2^(-23) < 5 * 10^(-7)`. -/
theorem hypot_f32_spec {x y : F32} {vx vy : Rat}
    (hx : x.toNormalRat? = some vx) (hy : y.toNormalRat? = some vy)
    (hmax : max vx.abs vy.abs ≤ maxFinite Format.binary32 / 2) :
    hypot x y fun out => hypotPost% Format.binary32 vx vy out :=
  hypot_spec (by decide) (by decide) hx hy hmax

/-- Concrete IEEE 754 `binary16` (`F16`) specification. -/
theorem hypot_f16_spec {x y : F16} {vx vy : Rat}
    (hx : x.toNormalRat? = some vx) (hy : y.toNormalRat? = some vy)
    (hmax : max vx.abs vy.abs ≤ maxFinite binary16 / 2) :
    hypot x y fun out => hypotPost% binary16 vx vy out :=
  hypot_spec (by decide) (by decide) hx hy hmax

/-- Concrete `bfloat16` (`BF16`) specification. -/
theorem hypot_bf16_spec {x y : BF16} {vx vy : Rat}
    (hx : x.toNormalRat? = some vx) (hy : y.toNormalRat? = some vy)
    (hmax : max vx.abs vy.abs ≤ maxFinite bfloat16 / 2) :
    hypot x y fun out => hypotPost% bfloat16 vx vy out :=
  hypot_spec (by decide) (by decide) hx hy hmax

/-- Concrete IEEE 754 `binary128` (`F128`) specification. -/
theorem hypot_f128_spec {x y : F128} {vx vy : Rat}
    (hx : x.toNormalRat? = some vx) (hy : y.toNormalRat? = some vy)
    (hmax : max vx.abs vy.abs ≤ maxFinite binary128 / 2) :
    hypot x y fun out => hypotPost% binary128 vx vy out :=
  hypot_spec (by decide) (by decide) hx hy hmax

local macro "hypotPow2Post%" e:term:max out:term:max : term =>
  `(∃ h : Rat,
      ($out).normVal? = some (.fin false h) ∧
      ($out).isNaN = false ∧
      ($out).isSubnormal = false ∧
      (2 : Rat) ^ ($e : Int) ≤ h ∧
      (1 - hypotEps Format.binary64) ^ 2 * (2 * ((2 : Rat) ^ ($e : Int)) ^ 2) ≤ h ^ 2 ∧
      h ^ 2 ≤ (1 + hypotEps Format.binary64) ^ 2 * (2 * ((2 : Rat) ^ ($e : Int)) ^ 2))

private theorem hypot_f64_pow2_eq {x y : F64} (e : Int) (he : e ≤ 1022)
    (hx : x.toNormalRat? = some ((2 : Rat) ^ e)) (hy : y.toNormalRat? = some ((2 : Rat) ^ e)) :
    hypot x y fun out => hypotPow2Post% e out := by
  have habs : ((2 : Rat) ^ e).abs = (2 : Rat) ^ e := Rat.abs_of_nonneg (Rat.le_of_lt (zpow_pos e))
  have hhalf : (2 : Rat) ^ (1022 : Int) ≤ maxFinite Format.binary64 / 2 := by
    have := (normalRep_bounds (normalRep_two_pow Format.binary64 1023 (by decide) (by decide))).2
    have := Rat.abs_of_nonneg (Rat.le_of_lt (zpow_pos 1023))
    have : (2 : Rat) ^ (1022 : Int) * 2 = (2 : Rat) ^ (1023 : Int) := by
      rw [show (1023 : Int) = 1022 + 1 from rfl, zpow_add, Rat.zpow_one]
    grind
  have hmax : max ((2 : Rat) ^ e).abs ((2 : Rat) ^ e).abs ≤ maxFinite Format.binary64 / 2 := by
    have := zpow_mono he; rw [habs]; grind [max]
  refine hypot_mono ?_ (hypot_f64_spec hx hy hmax)
  rintro out ⟨h, hnv, hnan, hsub, _, hge, _, hlo, hhi⟩
  rw [habs] at hge; exact ⟨h, hnv, hnan, hsub, by grind [max], by grind, by grind⟩

/-- Non-vacuity witness: `2^664` (`≈ 7.8e199`) is a normal `F64`. -/
theorem normalRep_f64_huge : NormalRep Format.binary64 ((2 : Rat) ^ (664 : Int)) :=
  normalRep_two_pow Format.binary64 664 (by decide) (by decide)

/-- Non-vacuity witness: `2^(-664)` (`≈ 1.3e-200`) is a normal `F64`. -/
theorem normalRep_f64_tiny : NormalRep Format.binary64 ((2 : Rat) ^ (-664 : Int)) :=
  normalRep_two_pow Format.binary64 (-664) (by decide) (by decide)

/-- Overflow immunity witness in `F64`: for huge inputs `x = y` with value `2^664 > 10^199`
(where naive `x^2 = 2^1328 > maxFinite binary64` overflows to `+∞`!), `hypot x y` produces a
finite normal `F64` with relative error `< 4 * 2^(-52)` across all rounding modes & MXCSR states. -/
theorem hypot_f64_huge_no_overflow {x y : F64}
    (hx : x.toNormalRat? = some ((2 : Rat) ^ (664 : Int)))
    (hy : y.toNormalRat? = some ((2 : Rat) ^ (664 : Int))) :
    maxFinite Format.binary64 < ((2 : Rat) ^ (664 : Int)) ^ 2 ∧
    hypot x y fun out => hypotPow2Post% 664 out :=
  ⟨by have := maxFinite_lt_two_pow_succ Format.binary64
      have : (2 : Rat) ^ (emax Format.binary64 + 1) ≤ (2 : Rat) ^ (1328 : Int) := zpow_mono (by decide)
      have := zpow_sq 664; grind,
   hypot_f64_pow2_eq 664 (by decide) hx hy⟩

/-- Underflow immunity witness in `F64`: for tiny normal inputs `x = y` with value `2^(-664) < 10^(-199)`
(where naive `x^2 = 2^(-1328) < minNormal binary64` underflows to subnormal/zero!), `hypot x y`
produces a normal `F64` with relative error `< 4 * 2^(-52)` across all rounding modes & MXCSR states. -/
theorem hypot_f64_tiny_no_underflow {x y : F64}
    (hx : x.toNormalRat? = some ((2 : Rat) ^ (-664 : Int)))
    (hy : y.toNormalRat? = some ((2 : Rat) ^ (-664 : Int))) :
    ((2 : Rat) ^ (-664 : Int)) ^ 2 < minNormal Format.binary64 ∧
    hypot x y fun out => hypotPow2Post% (-664) out :=
  ⟨by have := zpow_sq (-664); have := zpow_pos (-1328)
      have : (2 : Rat) ^ (-1328 + 1 : Int) = (2 : Rat) ^ (-1328 : Int) * 2 := by rw [zpow_add, Rat.zpow_one]
      have : (2 : Rat) ^ (-1328 + 1 : Int) ≤ minNormal Format.binary64 := zpow_mono (by decide)
      grind,
   hypot_f64_pow2_eq (-664) (by decide) hx hy⟩

end Hypot
