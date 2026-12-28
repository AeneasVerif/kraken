module

public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# Kahan's Numerically Stable Heron Formula (`NondetFloat` & `NondetNormalFloat`)

Machine-checked verification of W. Kahan's 1986 algorithm (*"Miscalculating Area and Angles of a
Needle-like Triangle"*) for computing the area of a triangle with sorted positive sides
`a ≥ b ≥ c > 0` satisfying the triangle inequality `c ≥ a - b`:

```
t1   := a + (b + c)
d    := a - b
t2   := c - d
t3   := c + d
t4   := a + (b - c)
prod := ((t1 * t2) * t3) * t4
area := (sqrt prod) * 0.25
```

Proved format-generically across **all 6 IEEE 754 rounding modes** simultaneously (with `F64` and
`F32` corollaries), under both:
- `NondetFloat` (`DAZ = FTZ = 0`, gradual underflow), including full-grid Sterbenz exactness and
  unconditional nonnegativity / no-NaN of `prod` even for subnormal or degenerate triangles; and
- `NondetNormalFloat` (all 6 rounding modes **and** arbitrary DAZ/FTZ flushing), showing that under
  the safe range hypothesis every intermediate is strictly normal or exact zero, achieving the same
  sharp relative accuracy bound `ε = 6 · 2^(-m)` (`≈ 1.33 × 10^(-15)` in `F64`, `≈ 7.15 × 10^(-7)`
  in `F32`) — even for extreme needle-like triangles with `a ≈ b ≫ c`.
-/

namespace KahanHeron

open Float.Model UnpackedFloat
open NondetFloatCore hiding Format

/-! ## Section 1: Exact Algebraic Heron Identity -/

/-- Exact squared area of a triangle with sides `a, b, c`. -/
def exactAreaSq (a b c : Rat) : Rat :=
  ((a + b + c) * (b + c - a) * (a + c - b) * (a + b - c)) / 16

/-- Exact algebraic equivalence between Kahan's parenthesized product and classical Heron's formula
`16 · s · (s - a) · (s - b) · (s - c)` with `s = (a + b + c) / 2`. -/
theorem heron_algebraic_identity (a b c : Rat) :
    let s := (a + b + c) / 2
    (a + (b + c)) * (c - (a - b)) * (c + (a - b)) * (a + (b - c)) =
      16 * s * (s - a) * (s - b) * (s - c) := by
  dsimp only
  grind

theorem heron_prod_eq_sixteen_exactAreaSq (a b c : Rat) :
    (a + (b + c)) * (c - (a - b)) * (c + (a - b)) * (a + (b - c)) =
      16 * exactAreaSq a b c := by
  unfold exactAreaSq
  grind

/-! ## Section 2: `Rat`, `Bits`, `Representable`, and `NormalRep` Foundation -/

/-- One-ULP relative spacing `2^(-m)` at `1` for format `f` (`m = f.mantissaBitsWithoutImplicit`). -/
def ulpUnit (f : Format) : Rat := (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int))

private theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e :=
  Rat.zpow_pos (by decide : (0 : Rat) < 2)

private theorem rat_zpow_nonneg (e : Int) : (0 : Rat) ≤ (2 : Rat) ^ e :=
  Rat.le_of_lt (rat_zpow_pos e)

private theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (k : Int) := by
    simpa [Rat.zpow_natCast] using Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  simpa using Rat.mul_le_mul_of_nonneg_left h1 (rat_zpow_nonneg e1)

private theorem rat_zpow_strictMono {e1 e2 : Int} (h : e1 < e2) : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  have hk : 1 ≤ k := by omega
  have h1 : (1 : Rat) < (2 : Rat) ^ (k : Int) := by
    have : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    simpa [Rat.zpow_natCast] using Rat.natCast_lt_natCast.mpr this
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  have := Rat.mul_lt_mul_of_pos_left h1 (rat_zpow_pos e1)
  simpa using this

private theorem rat_zpow_succ (e : Int) : (2 : Rat) ^ (e + 1) = 2 * (2 : Rat) ^ e := by
  rw [Rat.zpow_add (by decide), Rat.zpow_one, Rat.mul_comm]

private theorem rat_zpow_sub_one (e : Int) : (2 : Rat) ^ (e - 1) * 2 = (2 : Rat) ^ e := by
  have h := rat_zpow_succ (e - 1)
  rw [show e - 1 + 1 = e by omega] at h
  grind

private theorem rat_pow_eq_zpow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

private theorem val_sign_eq {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.sign = s := by
  unfold Bits.val at h; split at h <;> (try split at h) <;> simp_all

private theorem normVal?_sign_eq {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.normVal? = some (.fin s q)) : a.sign = s := by
  unfold Bits.normVal? at h; split at h <;> (try split at h) <;> (try split at h) <;> simp_all

theorem bits_toRat?_eq_some_iff {f : Format} {a : Bits f} {q : Rat} :
    a.toRat? = some q ↔ a.val = .fin a.sign q := by
  unfold Bits.toRat?; cases hv : a.val with
  | fin s x => rw [val_sign_eq hv]; simp [eq_comm]
  | _ => simp

theorem bits_toNormalRat?_eq_some_iff {f : Format} {a : Bits f} {q : Rat} :
    a.toNormalRat? = some q ↔ a.normVal? = some (.fin a.sign q) := by
  unfold Bits.toNormalRat?; cases hv : a.normVal? with
  | some v =>
    cases v with
    | fin s x => rw [normVal?_sign_eq hv]; simp [eq_comm]
    | _ => simp
  | none => simp

theorem bits_val_eq_of_normVal?_eq_some {f : Format} {a : Bits f} {v : Val}
    (h : a.normVal? = some v) : a.val = v := by
  unfold Bits.normVal? at h
  unfold Bits.val
  split at h
  · simp_all
  · split at h
    · split at h
      · rename_i hne he0 hm0
        simp only [Option.some.injEq] at h
        have hm0' : a.mant.toNat = 0 := by simpa [← BitVec.toNat_inj] using hm0
        simp [hne, he0, hm0', ← h]
      · cases h
    · simp_all

theorem normalRep_to_representable {f : Format} {q : Rat} (h : NormalRep f q) :
    Representable f q := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  rw [bits_toRat?_eq_some_iff]
  exact bits_val_eq_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp ha)

theorem bits_toNormalRat?_zero (f : Format) (s : Bool) :
    (Bits.zero f s).toNormalRat? = some 0 := by
  have hf : f.exponentBits ≠ 0 := by have := f.he; omega
  have hzero (start len : Nat) (h : start + len < f.numBits) :
      (Bits.zero f s).raw.extractLsb' start len = 0#_ := by
    ext i hi
    cases s <;> simp [Bits.zero, Bits.signMask, BitVec.getLsbD_intMin]
    omega
  have h1 : (Bits.zero f s).exp = 0#_ := hzero _ _ (by unfold Format.numBits; omega)
  have h2 : (Bits.zero f s).mant = 0#_ := hzero _ _ (by unfold Format.numBits; omega)
  have hne : ((0#f.exponentBits) == -1#_) = false := by
    rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.zero_mod]
    have := Nat.one_lt_two_pow hf; omega
  simp [Bits.toNormalRat?, Bits.normVal?, h1, h2, hne]

theorem bits_toRat?_zero (f : Format) (s : Bool) :
    (Bits.zero f s).toRat? = some 0 := by
  rw [bits_toRat?_eq_some_iff]
  exact bits_val_eq_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp (bits_toNormalRat?_zero f s))

theorem normalRep_zero (f : Format) : NormalRep f 0 :=
  ⟨Bits.zero f false, bits_toNormalRat?_zero f false⟩

theorem representable_zero (f : Format) : Representable f 0 :=
  normalRep_to_representable (normalRep_zero f)

private theorem bits_neg_fields {f : Format} (a : Bits f) :
    a.neg.sign = !a.sign ∧ a.neg.exp = a.exp ∧ a.neg.mant = a.mant := by
  have hmsb : (Bits.signMask f).raw.msb = true := by
    have := f.he
    simp [Bits.signMask, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_intMin, Format.numBits]
    omega
  have hlow {i : Nat} (hi : i < f.exponentBits + f.mantissaBitsWithoutImplicit) :
      (Bits.signMask f).raw.getLsbD i = false := by
    simp [Bits.signMask, BitVec.getLsbD_intMin, Format.numBits]; omega
  refine ⟨by simp [Bits.sign, Bits.neg, hmsb], ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.exp, unpackExponent, Bits.neg, hi,
      hlow (i := f.mantissaBitsWithoutImplicit + i) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Bits.mant, unpackMantissa, Bits.neg, hi, hlow (i := i) (by omega)]

private theorem bits_val_neg_fin {f : Format} {a : Bits f} {s : Bool} {q : Rat}
    (h : a.val = .fin s q) : a.neg.val = .fin (!s) (-q) := by
  obtain ⟨hs, he, hm⟩ := bits_neg_fields a
  unfold Bits.val at h ⊢; split at h
  · split at h <;> cases h
  · rename_i he_ne; rw [he, hm, hs]; simp only [he_ne, Val.fin.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩; cases a.sign <;> simp

theorem representable_neg {f : Format} {q : Rat} (h : Representable f q) :
    Representable f (-q) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a.neg, ?_⟩
  have hv := bits_val_neg_fin (bits_toRat?_eq_some_iff.mp ha)
  simp [Bits.toRat?, hv]

theorem normalRep_neg {f : Format} {q : Rat} (h : NormalRep f q) :
    NormalRep f (-q) :=
  let ⟨a, ha⟩ := h; ⟨a.neg, WPTactic.bits_neg_toNormalRat? ha⟩

/-- Packing helper: sign, exponent, and mantissa fields of `packComponents`. -/
private theorem packComponents_fields (f : Format) (s : Sign)
    (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) :
    let b : Bits f := ⟨packComponents f s e m⟩
    b.sign = (s == .negative) ∧ b.exp = e ∧ b.mant = m := by
  intro b
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [b, Bits.sign, packComponents, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_append, show ¬(f.numBits - 1 < f.mantissaBitsWithoutImplicit) by omega,
      show ¬(f.numBits - 1 - f.mantissaBitsWithoutImplicit < f.exponentBits) by omega,
      show f.numBits - 1 - f.mantissaBitsWithoutImplicit - f.exponentBits = 0 by omega, ↓reduceIte]
    cases s <;> decide
  · simp [b, Bits.exp]
  · simp [b, Bits.mant]

/-- Format exponent relation: `f.minExponent = emin f - m`. -/
private theorem minExponent_eq_emin_sub_m (f : Format) :
    f.minExponent = emin f - (f.mantissaBitsWithoutImplicit : Int) := by
  unfold Format.minExponent Format.mantissaBits emin Format.exponentBias
  have : (2 : Int) ^ (f.exponentBits - 1) = ((2 ^ (f.exponentBits - 1) : Nat) : Int) := by simp
  have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
  omega

/-- Every normal-mantissa dyadic `k * 2^q` with `2^m ≤ k < 2^(m+1)` and
`f.minExponent ≤ q ≤ emax f - m` is in `NormalRep f`. -/
theorem normalRep_nat_mul_zpow (f : Format) (k : Nat) (q : Int)
    (hk_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ k)
    (hk_hi : k < 2 ^ f.mantissaBits)
    (hq_lo : f.minExponent ≤ q)
    (hq_hi : q ≤ emax f - (f.mantissaBitsWithoutImplicit : Int)) :
    NormalRep f ((k : Rat) * (2 : Rat) ^ q) := by
  have hmin := minExponent_eq_emin_sub_m f
  have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  have hpow : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := f.he; omega
  have h2 : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by have := f.he; omega)
  have hbias : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
  let eInt : Int := q + f.exponentBias + f.mantissaBitsWithoutImplicit
  have he_lo : 1 ≤ eInt := by unfold emin at hmin; omega
  have he_hi : eInt ≤ 2 * f.exponentBias := by unfold emax at hq_hi; omega
  let eNat : Nat := eInt.toNat
  have heNat_eq : (eNat : Int) = eInt := by omega
  have heNat_lt : eNat < 2 ^ f.exponentBits - 1 := by omega
  let mNat : Nat := k - 2 ^ f.mantissaBitsWithoutImplicit
  have hmNat_lt : mNat < 2 ^ f.mantissaBitsWithoutImplicit := by omega
  let eBV : BitVec f.exponentBits := BitVec.ofNat f.exponentBits eNat
  let mBV : BitVec f.mantissaBitsWithoutImplicit := BitVec.ofNat f.mantissaBitsWithoutImplicit mNat
  let b : Bits f := ⟨packComponents f .positive eBV mBV⟩
  have ⟨hs, he, hm⟩ := packComponents_fields f .positive eBV mBV
  have hs' : b.sign = false := hs
  have he_toNat : eBV.toNat = eNat := by
    simp [eBV, Nat.mod_eq_of_lt (show eNat < 2 ^ f.exponentBits by omega)]
  have hm_toNat : mBV.toNat = mNat := by
    simp [mBV, Nat.mod_eq_of_lt hmNat_lt]
  have he_ne_all1 : (eBV == -1#_) = false := by
    rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
    simp only [he_toNat, BitVec.toNat_allOnes]; omega
  have he_ne_0 : (eBV == 0#_) = false := by
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [he_toNat, BitVec.toNat_ofNat, Nat.zero_mod]; omega
  refine ⟨b, ?_⟩
  have hnorm : b.normVal? = some (.fin false ((k : Rat) * (2 : Rat) ^ q)) := by
    unfold Bits.normVal?
    rw [he, hm, hs', he_ne_all1, he_ne_0]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Val.fin.injEq, true_and]
    rw [he_toNat, hm_toNat]
    have hk_eq : 2 ^ f.mantissaBitsWithoutImplicit + mNat = k := by omega
    have hq_eq : (eNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = q := by omega
    rw [hk_eq, hq_eq]
  simp [Bits.toNormalRat?, hnorm]

/-- Every dyadic `k * 2^q` with `k < 2^(m+1)` and `f.minExponent ≤ q ≤ emax f - m` is in
`Representable f` (covering normals, subnormals, and `0`). -/
theorem representable_nat_mul_zpow (f : Format) (k : Nat) (q : Int)
    (hk : k < 2 ^ f.mantissaBits)
    (hq_lo : f.minExponent ≤ q)
    (hq_hi : q ≤ emax f - (f.mantissaBitsWithoutImplicit : Int)) :
    Representable f ((k : Rat) * (2 : Rat) ^ q) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using representable_zero f
  · -- Induct on `n = (q - f.minExponent).toNat`
    suffices ∀ n : Nat, ∀ k : Nat, ∀ q : Int,
        k < 2 ^ f.mantissaBits →
        f.minExponent ≤ q →
        q ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) →
        (q - f.minExponent).toNat = n →
        Representable f ((k : Rat) * (2 : Rat) ^ q) from
      this (q - f.minExponent).toNat k q hk hq_lo hq_hi rfl
    intro n
    induction n with
    | zero =>
      intro k q hk hq_lo hq_hi hn
      have hq_eq : q = f.minExponent := by omega
      subst hq_eq
      by_cases hkn : 2 ^ f.mantissaBitsWithoutImplicit ≤ k
      · exact normalRep_to_representable
          (normalRep_nat_mul_zpow f k f.minExponent hkn hk (Int.le_refl _) hq_hi)
      · -- Subnormal (or 0)
        have hk_lt : k < 2 ^ f.mantissaBitsWithoutImplicit := by omega
        let mBV : BitVec f.mantissaBitsWithoutImplicit := BitVec.ofNat f.mantissaBitsWithoutImplicit k
        let b : Bits f := ⟨packComponents f .positive 0#_ mBV⟩
        have ⟨hs, he, hm⟩ := packComponents_fields f .positive 0#_ mBV
        have hs' : b.sign = false := hs
        have he_ne_all1 : ((0#f.exponentBits) == -1#_) = false := by
          rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
          simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.zero_mod]
          have := Nat.one_lt_two_pow (n := f.exponentBits) (by have := f.he; omega); omega
        have hm_toNat : mBV.toNat = k := by simp [mBV, Nat.mod_eq_of_lt hk_lt]
        refine ⟨b, ?_⟩
        unfold Bits.toRat? Bits.val
        rw [he, hm, hs', he_ne_all1]
        simp [hm_toNat]
    | succ n ih =>
      intro k q hk hq_lo hq_hi hn
      by_cases hkn : 2 ^ f.mantissaBitsWithoutImplicit ≤ k
      · exact normalRep_to_representable
          (normalRep_nat_mul_zpow f k q hkn hk hq_lo hq_hi)
      · have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
          rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
        have h2k_lt : 2 * k < 2 ^ f.mantissaBits := by omega
        have hrec := ih (2 * k) (q - 1) h2k_lt (by omega) (by omega) (by omega)
        have heq : ((2 * k : Nat) : Rat) * (2 : Rat) ^ (q - 1) = (k : Rat) * (2 : Rat) ^ q := by
          rw [Rat.natCast_mul]
          have h2 : ((2 : Nat) : Rat) = 2 := by decide
          have hz := rat_zpow_sub_one q
          rw [h2]; grind
        rwa [heq] at hrec

/-- Every power of two `2^e` with `emin f ≤ e ≤ emax f` is in `NormalRep f`. -/
theorem normalRep_zpow (f : Format) (e : Int) (he_lo : emin f ≤ e) (he_hi : e ≤ emax f) :
    NormalRep f ((2 : Rat) ^ e) := by
  have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  have hpos : 0 < 2 ^ f.mantissaBitsWithoutImplicit := Nat.two_pow_pos _
  have hmin := minExponent_eq_emin_sub_m f
  have h := normalRep_nat_mul_zpow f (2 ^ f.mantissaBitsWithoutImplicit)
    (e - (f.mantissaBitsWithoutImplicit : Int))
    (Nat.le_refl _) (by omega) (by omega) (by omega)
  have heq : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) *
      (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int)) = (2 : Rat) ^ e := by
    rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]
    congr 1; omega
  rwa [heq] at h

theorem normalRep_maxFinite (f : Format) : NormalRep f (maxFinite f) := by
  unfold maxFinite
  have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  have hpos : 1 ≤ 2 ^ f.mantissaBitsWithoutImplicit := Nat.one_le_two_pow
  have hmin := minExponent_eq_emin_sub_m f
  have hle : emin f ≤ emax f := by
    unfold emin emax Format.exponentBias
    have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
    omega
  exact normalRep_nat_mul_zpow f (2 ^ f.mantissaBits - 1)
    (emax f - (f.mantissaBitsWithoutImplicit : Int))
    (by omega) (by omega) (by omega) (Int.le_refl _)

theorem representable_maxFinite (f : Format) : Representable f (maxFinite f) :=
  normalRep_to_representable (normalRep_maxFinite f)

theorem normalRep_minNormal (f : Format) : NormalRep f (minNormal f) := by
  unfold minNormal
  have hle : emin f ≤ emax f := by
    unfold emin emax Format.exponentBias
    have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
    omega
  exact normalRep_zpow f (emin f) (Int.le_refl _) hle

theorem representable_minNormal (f : Format) : Representable f (minNormal f) :=
  normalRep_to_representable (normalRep_minNormal f)

theorem representable_abs_le_maxFinite {f : Format} {q : Rat}
    (h : Representable f q) : q.abs ≤ maxFinite f := by
  have hf := f.he
  obtain ⟨a, ha⟩ := h
  have hv := bits_toRat?_eq_some_iff.mp ha
  unfold Bits.val at hv; split at hv
  · split at hv <;> cases hv
  · rename_i he_ne
    simp only [Val.fin.injEq, true_and] at hv; subst hv
    have hmant_lt := a.mant.isLt
    have hne_nat : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
      simpa [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] using he_ne
    have hpow : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have h2 : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by omega)
    have hbias : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
    have he_le : a.exp.toNat ≤ 2 * f.exponentBias := by have := a.exp.isLt; omega
    have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    have hbound {sig : Nat} {e : Int} (hs : sig ≤ 2 ^ f.mantissaBits - 1)
        (he : e ≤ emax f - (f.mantissaBitsWithoutImplicit : Int)) :
        ((sig : Rat) * (2 : Rat) ^ e).abs ≤ maxFinite f := by
      rw [Rat.abs_of_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (rat_zpow_nonneg _))]
      exact Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hs) (rat_zpow_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono he) Rat.natCast_nonneg)
    have habs {x : Rat} : (if a.sign = true then -x else x).abs = x.abs := by
      cases a.sign <;> simp
    rw [habs]; split
    · exact hbound (by omega) (by
        have hmin := minExponent_eq_emin_sub_m f
        unfold emin at hmin; unfold emax; omega)
    · exact hbound (by omega) (by unfold emax; omega)

/-- Canonical decomposition of a positive representable float into `k * 2^q`. -/
private theorem representable_pos_decomp {f : Format} {x : Rat}
    (hx : Representable f x) (hpos : 0 < x) :
    ∃ (k : Nat) (q : Int),
      0 < k ∧ k < 2 ^ f.mantissaBits ∧
      f.minExponent ≤ q ∧ q ≤ emax f - (f.mantissaBitsWithoutImplicit : Int) ∧
      (q = f.minExponent ∨ 2 ^ f.mantissaBitsWithoutImplicit ≤ k) ∧
      x = (k : Rat) * (2 : Rat) ^ q := by
  obtain ⟨a, ha⟩ := hx
  have hv := bits_toRat?_eq_some_iff.mp ha
  unfold Bits.val at hv; split at hv
  · split at hv <;> cases hv
  · rename_i he_ne
    simp only [Val.fin.injEq, true_and] at hv
    have hsign : a.sign = false := by
      cases hs : a.sign
      · rfl
      · exfalso
        rw [hs] at hv
        have hm_nonneg : (0 : Rat) ≤
            (if (a.exp == 0#_) = true then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
             else ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
               (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)) := by
          split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (rat_zpow_nonneg _)
        grind
    rw [hsign] at hv
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    have hmant_lt := a.mant.isLt
    have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    have hne_nat : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
      simpa [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] using he_ne
    have hpow : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
      rw [← Nat.pow_succ']; congr 1; have := f.he; omega
    have h2 : 1 < 2 ^ (f.exponentBits - 1) := Nat.one_lt_two_pow (by have := f.he; omega)
    have hbias : f.exponentBias = 2 ^ (f.exponentBits - 1) - 1 := rfl
    have he_le : a.exp.toNat ≤ 2 * f.exponentBias := by have := a.exp.isLt; omega
    have hmin := minExponent_eq_emin_sub_m f
    split at hv
    · refine ⟨a.mant.toNat, f.minExponent, ?_, by omega, Int.le_refl _,
        by unfold emin at hmin; unfold emax; omega, Or.inl rfl, hv.symm⟩
      exact Classical.byContradiction fun h0 => by
        have hm0 : a.mant.toNat = 0 := by omega
        rw [hm0] at hv; simp at hv; grind
    · rename_i he0
      have he_pos : 1 ≤ a.exp.toNat := by
        have : a.exp.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using he0
        omega
      refine ⟨2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat,
        (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit,
        by have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega,
        by omega,
        by unfold emin at hmin; omega,
        by unfold emax; omega,
        Or.inr (by omega),
        hv.symm⟩

/-- Every representable `x ≥ minNormal f` is actually in `NormalRep f`. -/
theorem normalRep_of_representable_ge_minNormal {f : Format} {x : Rat}
    (hx : Representable f x) (hge : minNormal f ≤ x) : NormalRep f x := by
  have hpos : 0 < x := by
    have := rat_zpow_pos (emin f); unfold minNormal at hge; grind
  obtain ⟨k, q, _, hk_hi, hq_lo, hq_hi, hcase, rfl⟩ := representable_pos_decomp hx hpos
  rcases hcase with rfl | hkn
  · by_cases hkn : 2 ^ f.mantissaBitsWithoutImplicit ≤ k
    · exact normalRep_nat_mul_zpow f k f.minExponent hkn hk_hi (Int.le_refl _) hq_hi
    · exfalso
      have hmin := minExponent_eq_emin_sub_m f
      have hk_lt : (k : Rat) < ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr (by omega)
      have hmul := Rat.mul_lt_mul_of_pos_right hk_lt (rat_zpow_pos f.minExponent)
      have heq : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ f.minExponent =
          minNormal f := by
        rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide), minNormal]
        congr 1; omega
      rw [heq] at hmul; grind
  · exact normalRep_nat_mul_zpow f k q hkn hk_hi hq_lo hq_hi

/-- Dividing a representable `x ≥ 4 * minNormal f` by 4 stays in `NormalRep f`. -/
theorem normalRep_mul_quarter {f : Format} {x : Rat}
    (hx : Representable f x) (hge : 4 * minNormal f ≤ x) :
    NormalRep f (x * (1 / 4)) := by
  have hpos : 0 < x := by
    have := rat_zpow_pos (emin f); unfold minNormal at hge; grind
  obtain ⟨k, q, _, hk_hi, hq_lo, hq_hi, hcase, rfl⟩ := representable_pos_decomp hx hpos
  have hmin := minExponent_eq_emin_sub_m f
  have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  -- Show `f.minExponent + 2 ≤ q` and `2^m ≤ k`
  have hq2 : f.minExponent + 2 ≤ q := by
    exact Classical.byContradiction fun hlt => by
      have hq_le : q ≤ f.minExponent + 1 := by omega
      have hk_lt : (k : Rat) < ((2 ^ f.mantissaBits : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hk_hi
      have h1 : (k : Rat) * (2 : Rat) ^ q <
          ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (f.minExponent + 1) := by
        have h1a := Rat.mul_lt_mul_of_pos_right hk_lt (rat_zpow_pos q)
        have h1b := Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono hq_le)
          (Rat.natCast_nonneg (a := 2 ^ f.mantissaBits))
        grind
      have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (f.minExponent + 1) =
          4 * minNormal f := by
        rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide), minNormal]
        have : ((f.mantissaBits : Int) + (f.minExponent + 1)) = emin f + 2 := by
          unfold Format.mantissaBits; omega
        rw [this, Rat.zpow_add (by decide)]
        have : (2 : Rat) ^ (2 : Int) = 4 := by decide
        rw [this, Rat.mul_comm]
      rw [h2] at h1; grind
  have hkn : 2 ^ f.mantissaBitsWithoutImplicit ≤ k := by
    rcases hcase with hq0 | hkn
    · omega
    · exact hkn
  have hrep := normalRep_nat_mul_zpow f k (q - 2) hkn hk_hi (by omega) (by omega)
  have heq : (k : Rat) * (2 : Rat) ^ (q - 2) = (k : Rat) * (2 : Rat) ^ q * (1 / 4) := by
    rw [Rat.mul_assoc, show q - 2 = q + (-2) by omega, Rat.zpow_add (by decide)]
    have h4 : (2 : Rat) ^ (-2 : Int) * 4 = 1 := by
      have h2 : (4 : Rat) = (2 : Rat) ^ (2 : Int) := by decide
      rw [h2, ← Rat.zpow_add (by decide)]
      simp
    grind
  rwa [heq] at hrep

/-- Discrete intermediate value lemma on `Nat`. -/
private theorem nat_discrete_ivt (P : Nat → Prop) [DecidablePred P] {lo hi : Nat}
    (hle : lo < hi) (hlo : P lo) (hhi : ¬ P hi) :
    ∃ k, lo ≤ k ∧ k < hi ∧ P k ∧ ¬ P (k + 1) := by
  suffices ∀ d : Nat, ∀ a : Nat, P a → ¬ P (a + d) →
      ∃ k, a ≤ k ∧ k < a + d ∧ P k ∧ ¬ P (k + 1) by
    have ⟨k, h1, h2, h3, h4⟩ := this (hi - lo) lo hlo (by rwa [Nat.add_sub_cancel' (by omega)])
    exact ⟨k, h1, by omega, h3, h4⟩
  intro d
  induction d with
  | zero => intro a ha hna; exact absurd ha hna
  | succ d ih =>
    intro a ha hna
    by_cases h1 : P (a + 1)
    · have ⟨k, hk1, hk2, hk3, hk4⟩ := ih (a + 1) h1 (by rwa [show a + 1 + d = a + (d + 1) by omega])
      exact ⟨k, by omega, by omega, hk3, hk4⟩
    · exact ⟨a, Nat.le_refl _, by omega, ha, h1⟩

/-- Every `x ∈ [minNormal f, maxFinite f]` lies in a unique binade `[2^e, 2^(e+1))` with
`emin f ≤ e ≤ emax f`. -/
private theorem exists_binade {f : Format} {x : Rat}
    (hlo : minNormal f ≤ x) (hhi : x ≤ maxFinite f) :
    ∃ e : Int, emin f ≤ e ∧ e ≤ emax f ∧ (2 : Rat) ^ e ≤ x ∧ x < (2 : Rat) ^ (e + 1) := by
  have hle : emin f ≤ emax f := by
    unfold emin emax Format.exponentBias
    have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
    omega
  have hmax_lt : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
    unfold maxFinite
    have hlt : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) < ((2 ^ f.mantissaBits : Nat) : Rat) := by
      have : 1 ≤ 2 ^ f.mantissaBits := Nat.one_le_two_pow
      exact Rat.natCast_lt_natCast.mpr (by omega)
    have h1 := Rat.mul_lt_mul_of_pos_right hlt (rat_zpow_pos (emax f - (f.mantissaBitsWithoutImplicit : Int)))
    have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) *
        (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) = (2 : Rat) ^ (emax f + 1) := by
      rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]
      congr 1; unfold Format.mantissaBits; omega
    rwa [h2] at h1
  let span : Nat := (emax f - emin f + 1).toNat
  have hspan_pos : 0 < span := by omega
  have h0 : (2 : Rat) ^ (emin f + (0 : Nat)) ≤ x := by simpa [minNormal] using hlo
  have htop : ¬ ((2 : Rat) ^ (emin f + (span : Nat)) ≤ x) := by
    have heq : emin f + (span : Nat) = emax f + 1 := by omega
    rw [heq]; grind
  obtain ⟨k, _, hk_lt, hk_le, hk_gt⟩ :=
    nat_discrete_ivt (fun j => (2 : Rat) ^ (emin f + (j : Nat)) ≤ x) hspan_pos h0 htop
  refine ⟨emin f + (k : Int), by omega, by omega, hk_le, ?_⟩
  have heq : emin f + (k : Int) + 1 = emin f + ((k + 1 : Nat) : Int) := by omega
  rw [heq]; grind

/-- Every `x ∈ [minNormal f ^ 2, maxFinite f ^ 2]` lies in a unique square binade
`[(2^e)^2, (2^(e+1))^2)` with `emin f ≤ e ≤ emax f`. -/
private theorem exists_sqrt_binade {f : Format} {x : Rat}
    (hlo : minNormal f * minNormal f ≤ x) (hhi : x ≤ maxFinite f * maxFinite f) :
    ∃ e : Int, emin f ≤ e ∧ e ≤ emax f ∧
      (2 : Rat) ^ e * (2 : Rat) ^ e ≤ x ∧ x < (2 : Rat) ^ (e + 1) * (2 : Rat) ^ (e + 1) := by
  have hle : emin f ≤ emax f := by
    unfold emin emax Format.exponentBias
    have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
    omega
  have hmax_lt : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
    unfold maxFinite
    have hlt : ((2 ^ f.mantissaBits - 1 : Nat) : Rat) < ((2 ^ f.mantissaBits : Nat) : Rat) := by
      have : 1 ≤ 2 ^ f.mantissaBits := Nat.one_le_two_pow
      exact Rat.natCast_lt_natCast.mpr (by omega)
    have h1 := Rat.mul_lt_mul_of_pos_right hlt (rat_zpow_pos (emax f - (f.mantissaBitsWithoutImplicit : Int)))
    have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) *
        (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) = (2 : Rat) ^ (emax f + 1) := by
      rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]
      congr 1; unfold Format.mantissaBits; omega
    rwa [h2] at h1
  have hmax_nonneg : (0 : Rat) ≤ maxFinite f := by
    unfold maxFinite; exact Rat.mul_nonneg Rat.natCast_nonneg (rat_zpow_nonneg _)
  have hmax_sq_lt : maxFinite f * maxFinite f <
      (2 : Rat) ^ (emax f + 1) * (2 : Rat) ^ (emax f + 1) := by
    have hpos : (0 : Rat) < (2 : Rat) ^ (emax f + 1) := rat_zpow_pos _
    have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hmax_lt) hmax_nonneg
    have h2 := Rat.mul_lt_mul_of_pos_right hmax_lt hpos
    grind
  let span : Nat := (emax f - emin f + 1).toNat
  have hspan_pos : 0 < span := by omega
  have h0 : (2 : Rat) ^ (emin f + (0 : Nat)) * (2 : Rat) ^ (emin f + (0 : Nat)) ≤ x := by
    simpa [minNormal] using hlo
  have htop : ¬ ((2 : Rat) ^ (emin f + (span : Nat)) * (2 : Rat) ^ (emin f + (span : Nat)) ≤ x) := by
    have heq : emin f + (span : Nat) = emax f + 1 := by omega
    rw [heq]; grind
  obtain ⟨k, _, hk_lt, hk_le, hk_gt⟩ :=
    nat_discrete_ivt
      (fun j => (2 : Rat) ^ (emin f + (j : Nat)) * (2 : Rat) ^ (emin f + (j : Nat)) ≤ x)
      hspan_pos h0 htop
  refine ⟨emin f + (k : Int), by omega, by omega, hk_le, ?_⟩
  have heq : emin f + (k : Int) + 1 = emin f + ((k + 1 : Nat) : Int) := by omega
  rw [heq]; grind

/-- Spacing lower bound between any normal float `x ≥ 2 * minNormal f` and any strictly smaller
representable float `y < x`: `x - y ≥ (x / 2) * ulpUnit f`. -/
theorem representable_gap_normal {f : Format} {x y : Rat}
    (hx : Representable f x) (hy : Representable f y)
    (hx_lo : 2 * minNormal f ≤ x) (hylt : y < x) :
    (x / 2) * ulpUnit f ≤ x - y := by
  have hx_pos : 0 < x := by
    have := rat_zpow_pos (emin f); unfold minNormal at hx_lo; grind
  have hulp_le_one : ulpUnit f ≤ 1 := by
    unfold ulpUnit
    simpa using rat_zpow_mono (show -(f.mantissaBitsWithoutImplicit : Int) ≤ 0 by omega)
  by_cases hy0 : y ≤ 0
  · have h1 : (x / 2) * ulpUnit f ≤ x / 2 := by
      simpa using Rat.mul_le_mul_of_nonneg_left hulp_le_one (by grind : (0 : Rat) ≤ x / 2)
    grind
  · have hy_pos : 0 < y := by grind
    obtain ⟨kx, qx, _, hkx_hi, hqx_lo, hqx_hi, hcasex, rfl⟩ := representable_pos_decomp hx hx_pos
    obtain ⟨ky, qy, _, hky_hi, hqy_lo, hqy_hi, hcasey, rfl⟩ := representable_pos_decomp hy hy_pos
    have hmin := minExponent_eq_emin_sub_m f
    have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    -- Since `2 * minNormal f ≤ kx * 2^qx`, we have `qx ≥ f.minExponent + 1` and `2^m ≤ kx`.
    have hqx1 : f.minExponent + 1 ≤ qx := by
      exact Classical.byContradiction fun hlt => by
        have hqx_eq : qx = f.minExponent := by omega
        subst hqx_eq
        have hlt_k : (kx : Rat) < ((2 ^ f.mantissaBits : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hkx_hi
        have h1 := Rat.mul_lt_mul_of_pos_right hlt_k (rat_zpow_pos f.minExponent)
        have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ f.minExponent = 2 * minNormal f := by
          rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide), minNormal]
          have : (f.mantissaBits : Int) + f.minExponent = emin f + 1 := by
            unfold Format.mantissaBits; omega
          rw [this, rat_zpow_succ]
        rw [h2] at h1; grind
    have hkx_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ kx := by
      rcases hcasex with h0 | hlo
      · omega
      · exact hlo
    -- Show `qy ≤ qx`
    have hqy_le_qx : qy ≤ qx := by
      exact Classical.byContradiction fun hgt => by
        have h1 : qx + 1 ≤ qy := by omega
        have hky_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ ky := by
          rcases hcasey with h0 | hlo
          · omega
          · exact hlo
        have hx_lt : (kx : Rat) * (2 : Rat) ^ qx <
            ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ qx :=
          Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hkx_hi) (rat_zpow_pos qx)
        have hmid : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ qx =
            ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ (qx + 1) := by
          rw [h2p, Rat.natCast_mul, rat_zpow_succ]; grind
        have hy_ge : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ (qx + 1) ≤
            (ky : Rat) * (2 : Rat) ^ qy :=
          Rat.le_trans
            (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hky_lo) (rat_zpow_nonneg _))
            (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono h1) Rat.natCast_nonneg)
        grind
    by_cases hkx_eq : kx = 2 ^ f.mantissaBitsWithoutImplicit
    · have hqy_le : qy ≤ qx - 1 := by
        exact Classical.byContradiction fun hgt => by
          have hqe : qy = qx := by omega
          have hky_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ ky := by
            rcases hcasey with h0 | hlo
            · omega
            · exact hlo
          have : (kx : Rat) * (2 : Rat) ^ qx ≤ (ky : Rat) * (2 : Rat) ^ qx :=
            Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (rat_zpow_nonneg qx)
          rw [hqe] at hylt; grind
      have hy_le : (ky : Rat) * (2 : Rat) ^ qy ≤
          ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (qx - 1) :=
        Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (rat_zpow_nonneg qy))
          (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono hqy_le) Rat.natCast_nonneg)
      have hx_eq : (kx : Rat) * (2 : Rat) ^ qx =
          ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (qx - 1) := by
        rw [hkx_eq, h2p, Rat.natCast_mul]
        have h2 : ((2 : Nat) : Rat) = 2 := by decide
        have hz := rat_zpow_sub_one qx
        rw [h2]; grind
      have hdiff : (2 : Rat) ^ (qx - 1) ≤ (kx : Rat) * (2 : Rat) ^ qx - (ky : Rat) * (2 : Rat) ^ qy := by
        have h1 : ((2 ^ f.mantissaBits : Nat) : Rat) - ((2 ^ f.mantissaBits - 1 : Nat) : Rat) = 1 := by
          have : 1 ≤ 2 ^ f.mantissaBits := Nat.one_le_two_pow
          have : (2 ^ f.mantissaBits : Nat) = (2 ^ f.mantissaBits - 1) + 1 := by omega
          rw [this, Rat.natCast_add]; grind
        have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (qx - 1) -
            ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ (qx - 1) = (2 : Rat) ^ (qx - 1) := by
          grind
        grind
      have htarget : ((kx : Rat) * (2 : Rat) ^ qx / 2) * ulpUnit f = (2 : Rat) ^ (qx - 1) := by
        rw [hkx_eq, rat_pow_eq_zpow, ulpUnit]
        have hmul1 : (2 : Rat) ^ (f.mantissaBitsWithoutImplicit : Int) * (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int)) = 1 := by
          rw [← Rat.zpow_add (by decide),
            show (f.mantissaBitsWithoutImplicit : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 0 by omega,
            Rat.zpow_zero]
        have hmul2 : (2 : Rat) ^ qx / 2 = (2 : Rat) ^ (qx - 1) := by
          have := rat_zpow_sub_one qx; grind
        grind
      grind
    · -- `kx > 2^m`; any smaller float `y` is `≤ (kx - 1) * 2^qx`, so `x - y ≥ 2^qx ≥ (x / 2) * ulpUnit f`.
      have hkx_gt : 2 ^ f.mantissaBitsWithoutImplicit < kx := by omega
      have hy_le : (ky : Rat) * (2 : Rat) ^ qy ≤ ((kx - 1 : Nat) : Rat) * (2 : Rat) ^ qx := by
        by_cases hqe : qy = qx
        · have hky_lt : ky < kx := by
            exact Classical.byContradiction fun hge => by
              have : (kx : Rat) * (2 : Rat) ^ qx ≤ (ky : Rat) * (2 : Rat) ^ qx :=
                Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (rat_zpow_nonneg qx)
              rw [hqe] at hylt; grind
          rw [hqe]
          exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (rat_zpow_nonneg qx)
        · have hqy_lt : qy ≤ qx - 1 := by omega
          have hy_lt : (ky : Rat) * (2 : Rat) ^ qy ≤
              ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (qx - 1) :=
            Rat.le_trans
              (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (rat_zpow_nonneg qy))
              (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono hqy_lt) Rat.natCast_nonneg)
          have hpow_eq : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ (qx - 1) =
              ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ qx := by
            rw [h2p, Rat.natCast_mul]
            have h2 : ((2 : Nat) : Rat) = 2 := by decide
            have hz := rat_zpow_sub_one qx
            rw [h2]; grind
          rw [hpow_eq] at hy_lt
          exact Rat.le_trans hy_lt
            (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (rat_zpow_nonneg qx))
      have hdiff : (2 : Rat) ^ qx ≤ (kx : Rat) * (2 : Rat) ^ qx - (ky : Rat) * (2 : Rat) ^ qy := by
        have hk1 : (kx : Rat) - ((kx - 1 : Nat) : Rat) = 1 := by
          have : kx = (kx - 1) + 1 := by omega
          rw [this, Rat.natCast_add]; grind
        have hsub : (kx : Rat) * (2 : Rat) ^ qx - ((kx - 1 : Nat) : Rat) * (2 : Rat) ^ qx = (2 : Rat) ^ qx := by
          grind
        grind
      have htarget : ((kx : Rat) * (2 : Rat) ^ qx / 2) * ulpUnit f ≤ (2 : Rat) ^ qx := by
        have hk_le : (kx : Rat) ≤ ((2 ^ f.mantissaBits : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (by omega)
        have h1 : (kx : Rat) / 2 * ulpUnit f ≤ 1 := by
          have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) / 2 * ulpUnit f = 1 := by
            rw [h2p, Rat.natCast_mul, rat_pow_eq_zpow, ulpUnit]
            have hmul1 : (2 : Rat) ^ (f.mantissaBitsWithoutImplicit : Int) *
                (2 : Rat) ^ (-(f.mantissaBitsWithoutImplicit : Int)) = 1 := by
              rw [← Rat.zpow_add (by decide),
                show (f.mantissaBitsWithoutImplicit : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 0 by omega,
                Rat.zpow_zero]
            have h2c : ((2 : Nat) : Rat) = 2 := by decide
            rw [h2c]; grind
          have h3 := Rat.mul_le_mul_of_nonneg_right (show (kx : Rat) / 2 ≤ ((2 ^ f.mantissaBits : Nat) : Rat) / 2 by grind)
            (rat_zpow_nonneg (-(f.mantissaBitsWithoutImplicit : Int)))
          unfold ulpUnit at h2 ⊢; grind
        have h4 := Rat.mul_le_mul_of_nonneg_right h1 (rat_zpow_nonneg qx)
        grind
      grind

/-! ## Section 3: Sterbenz's Lemma & Faithful Rounding Bounds (`NondetFloat`) -/

/-- **Sterbenz's Lemma (Grid Representability)**: under gradual underflow (`DAZ = FTZ = 0`), for
any representable `x, y` with `0 ≤ x` and `x / 2 ≤ y ≤ 2 * x`, the exact difference `x - y` is
representable in `f` (valid across all normal and subnormal values). -/
theorem sterbenz_representable {f : Format} {x y : Rat}
    (hx : Representable f x) (hy : Representable f y)
    (hx0 : 0 ≤ x) (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) :
    Representable f (x - y) := by
  -- Helper for the ordered case `0 < y ≤ x ≤ 2 * y`
  have hordered : ∀ u v : Rat, Representable f u → Representable f v →
      0 < v → v ≤ u → u ≤ 2 * v → Representable f (u - v) := by
    intro u v hu hv hv_pos hvu hu2v
    obtain ⟨ku, qu, _, hku_hi, hqu_lo, hqu_hi, hcaseu, rfl⟩ :=
      representable_pos_decomp hu (by grind)
    obtain ⟨kv, qv, _, hkv_hi, hqv_lo, hqv_hi, hcasev, rfl⟩ :=
      representable_pos_decomp hv hv_pos
    have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
      rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
    -- Show `qv ≤ qu`
    have hqv_le_qu : qv ≤ qu := by
      exact Classical.byContradiction fun hgt => by
        have h1 : qu + 1 ≤ qv := by omega
        have hkv_lo : 2 ^ f.mantissaBitsWithoutImplicit ≤ kv := by
          rcases hcasev with h0 | hlo'
          · omega
          · exact hlo'
        have hu_lt : (ku : Rat) * (2 : Rat) ^ qu <
            ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ qu :=
          Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hku_hi) (rat_zpow_pos qu)
        have hmid : ((2 ^ f.mantissaBits : Nat) : Rat) * (2 : Rat) ^ qu =
            ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ (qu + 1) := by
          rw [h2p, Rat.natCast_mul, rat_zpow_succ]; grind
        have hv_ge : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * (2 : Rat) ^ (qu + 1) ≤
            (kv : Rat) * (2 : Rat) ^ qv :=
          Rat.le_trans
            (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hkv_lo) (rat_zpow_nonneg _))
            (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono h1) Rat.natCast_nonneg)
        grind
    let shift : Nat := (qu - qv).toNat
    have hu_eq : (ku : Rat) * (2 : Rat) ^ qu = ((ku * 2 ^ shift : Nat) : Rat) * (2 : Rat) ^ qv := by
      rw [show qu = (shift : Int) + qv by omega, Rat.zpow_add (by decide),
        ← Rat.mul_assoc, Rat.natCast_mul, rat_pow_eq_zpow]
    have hdiff_ge : kv ≤ ku * 2 ^ shift := by
      exact Classical.byContradiction fun hlt => by
        have : ((ku * 2 ^ shift : Nat) : Rat) < (kv : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
        have := Rat.mul_lt_mul_of_pos_right this (rat_zpow_pos qv)
        rw [← hu_eq] at this; grind
    have hdiff_le : ku * 2 ^ shift - kv ≤ kv := by
      exact Classical.byContradiction fun hgt => by
        have : ((2 * kv : Nat) : Rat) < ((ku * 2 ^ shift : Nat) : Rat) :=
          Rat.natCast_lt_natCast.mpr (by omega)
        have h1 := Rat.mul_lt_mul_of_pos_right this (rat_zpow_pos qv)
        rw [← hu_eq, Rat.natCast_mul] at h1
        have : (2 : Rat) * (kv : Rat) * (2 : Rat) ^ qv = 2 * ((kv : Rat) * (2 : Rat) ^ qv) := by grind
        grind
    have hrep := representable_nat_mul_zpow f (ku * 2 ^ shift - kv) qv
      (by omega) hqv_lo hqv_hi
    have heq : ((ku * 2 ^ shift - kv : Nat) : Rat) * (2 : Rat) ^ qv =
        (ku : Rat) * (2 : Rat) ^ qu - (kv : Rat) * (2 : Rat) ^ qv := by
      have hsub : ((ku * 2 ^ shift - kv : Nat) : Rat) + (kv : Rat) = ((ku * 2 ^ shift : Nat) : Rat) := by
        rw [← Rat.natCast_add, Nat.sub_add_cancel hdiff_ge]
      rw [hu_eq]; grind
    rwa [heq] at hrep
  by_cases hxy : y ≤ x
  · by_cases hy0 : y = 0
    · have hx0' : x = 0 := by grind
      subst hy0; subst hx0'
      have h0 : (0 : Rat) - 0 = 0 := by grind
      rw [h0]; exact representable_zero f
    · exact hordered x y hx hy (by grind) hxy (by grind)
  · have hrep := hordered y x hy hx (by grind) (by grind) (by grind)
    have heq : -(y - x) = x - y := by grind
    rw [← heq]; exact representable_neg hrep

private theorem rounds_cases_bounded {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : -maxFinite f ≤ q) (hhi : q ≤ maxFinite f) (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ NondetFloat.Brackets f (· ≤ q) (q ≤ ·) rv := by
  unfold NondetFloat.Rounds at hr
  cases hv : r.val <;> rw [hv] at hr
  · exact hr.elim
  · grind [hr.2]
  · exact ⟨_, by simp [Bits.toRat?, hv], hr.2⟩

theorem rounds_exact {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hrep : Representable f q) (hr : NondetFloat.Rounds f q zs r) : r.toRat? = some q := by
  have habs := representable_abs_le_maxFinite hrep
  obtain ⟨rv, hrv, hbr⟩ := rounds_cases_bounded (by grind [Rat.abs]) (by grind [Rat.abs]) hr
  have ⟨h1, h2⟩ := hbr q hrep
  have : rv = q := by grind [h1 Rat.le_refl, h2 Rat.le_refl]
  rwa [this] at hrv

theorem rounds_mem_Icc {f : Format} {q lo hi : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi := by
  have hlo' := representable_abs_le_maxFinite hlo
  have hhi' := representable_abs_le_maxFinite hhi
  obtain ⟨rv, hrv, hbr⟩ := rounds_cases_bounded (by grind [Rat.abs]) (by grind [Rat.abs]) hr
  exact ⟨rv, hrv, (hbr lo hlo).1 h1, (hbr hi hhi).2 h2⟩

/-- **Sterbenz's Lemma (`NondetFloat`, all 6 rounding modes)**:
`x / 2 ≤ y ≤ 2 * x` (with `0 ≤ x`) implies `NondetFloat.sub a b` is exact! -/
theorem sub_sterbenz_exact {f : Format} {a b : Bits f} {x y : Rat}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hx0 : 0 ≤ x) (hlo : x / 2 ≤ y) (hhi : y ≤ 2 * x) :
    NondetFloat.sub a b (fun r => r.toRat? = some (x - y)) := by
  have ha' := bits_toRat?_eq_some_iff.mp ha
  have hb' := bits_val_neg_fin (bits_toRat?_eq_some_iff.mp hb)
  unfold NondetFloat.sub; wp_step
  have hrep := sterbenz_representable ⟨a, ha⟩ ⟨b, hb⟩ hx0 hlo hhi
  exact rounds_exact hrep (by simpa [show x + -y = x - y by grind] using hr)

/-- Bracketing on `NormalRep f` gives `(1 - ulpUnit f) * q ≤ rv ≤ (1 + ulpUnit f) * q`
for any `q ∈ [minNormal f, maxFinite f]`. Shared by both `NondetFloat` and `NondetNormalFloat`! -/
theorem brackets_normal_rel_err {f : Format} {q rv : Rat}
    (hlo : minNormal f ≤ q) (hhi : q ≤ maxFinite f)
    (hbr : BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) rv) :
    (1 - ulpUnit f) * q ≤ rv ∧ rv ≤ (1 + ulpUnit f) * q := by
  obtain ⟨e, he_lo, he_hi, h2e_le, hlt_2e1⟩ := exists_binade hlo hhi
  let step : Rat := (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int))
  have hstep_pos : 0 < step := rat_zpow_pos _
  have hmin := minExponent_eq_emin_sub_m f
  have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  -- `2^m * step = 2^e ≤ q < 2^(e+1) = 2^(m+1) * step`
  have hlow_eq : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * step = (2 : Rat) ^ e := by
    rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]; congr 1; omega
  have hhigh_eq : ((2 ^ f.mantissaBits : Nat) : Rat) * step = (2 : Rat) ^ (e + 1) := by
    rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]; congr 1; unfold Format.mantissaBits; omega
  have hstep_le : step ≤ ulpUnit f * q := by
    have h1 : step = ulpUnit f * (2 : Rat) ^ e := by
      unfold ulpUnit step
      rw [← Rat.zpow_add (by decide)]; congr 1; omega
    rw [h1]
    exact Rat.mul_le_mul_of_nonneg_left h2e_le (rat_zpow_nonneg _)
  -- Discrete IVT on `k ∈ [2^m, 2^(m+1)]`
  have hstart : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * step ≤ q := by rwa [hlow_eq]
  have hend : ¬ (((2 ^ f.mantissaBits : Nat) : Rat) * step ≤ q) := by rw [hhigh_eq]; grind
  obtain ⟨k, hk_lo, hk_lt, hkle, hkgt⟩ :=
    nat_discrete_ivt (fun j => (j : Rat) * step ≤ q)
      (by have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega) hstart hend
  have hlo_rep : NormalRep f ((k : Rat) * step) :=
    normalRep_nat_mul_zpow f k (e - (f.mantissaBitsWithoutImplicit : Int))
      hk_lo hk_lt (by omega) (by omega)
  have hrv_ge : (k : Rat) * step ≤ rv := (hbr _ hlo_rep).1 hkle
  by_cases htop : k + 1 = 2 ^ f.mantissaBits ∧ e = emax f
  · -- Then `k * step = maxFinite f ≥ q`, so `q = maxFinite f` and `rv = q`!
    rcases htop with ⟨hk_top, he_top⟩
    have hq_eq : (k : Rat) * step = maxFinite f := by
      unfold maxFinite step; rw [he_top, show k = 2 ^ f.mantissaBits - 1 by omega]
    have hq_exact : q = (k : Rat) * step := by grind
    have hrv_le : rv ≤ (k : Rat) * step := (hbr _ hlo_rep).2 (by grind)
    have hrv_eq : rv = q := by grind
    have hq_nonneg : 0 ≤ q := Rat.le_trans (rat_zpow_nonneg (emin f)) hlo
    have hu_nonneg : 0 ≤ ulpUnit f := rat_zpow_nonneg _
    have huq : 0 ≤ ulpUnit f * q := Rat.mul_nonneg hu_nonneg hq_nonneg
    grind
  · -- `(k + 1) * step` is ALSO in `NormalRep f`!
    have hhi_rep : NormalRep f (((k + 1 : Nat) : Rat) * step) := by
      by_cases hwrap : k + 1 = 2 ^ f.mantissaBits
      · have he_lt : e + 1 ≤ emax f := by omega
        have heq : ((k + 1 : Nat) : Rat) * step = (2 : Rat) ^ (e + 1) := by
          rw [hwrap, hhigh_eq]
        rw [heq]
        exact normalRep_zpow f (e + 1) (by omega) he_lt
      · exact normalRep_nat_mul_zpow f (k + 1) (e - (f.mantissaBitsWithoutImplicit : Int))
          (by omega) (by omega) (by omega) (by omega)
    have hrv_le : rv ≤ ((k + 1 : Nat) : Rat) * step := (hbr _ hhi_rep).2 (by grind)
    have hgap : ((k + 1 : Nat) : Rat) * step - (k : Rat) * step = step := by
      rw [Rat.natCast_add]; grind
    grind

private theorem neg_maxFinite_le_of_minNormal_le {f : Format} {q : Rat}
    (hlo : minNormal f ≤ q) : -maxFinite f ≤ q := by
  have h1 := rat_zpow_nonneg (emin f)
  have h2 : 0 ≤ maxFinite f := by
    unfold maxFinite; exact Rat.mul_nonneg Rat.natCast_nonneg (rat_zpow_nonneg _)
  unfold minNormal at hlo; grind

/-- Relative error bound for `NondetFloat.Rounds` on `[minNormal f, maxFinite f]`. -/
theorem rounds_rel_err {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q) (hhi : q ≤ maxFinite f)
    (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧
      (1 - ulpUnit f) * q ≤ rv ∧ rv ≤ (1 + ulpUnit f) * q := by
  obtain ⟨rv, hrv, hbr⟩ := rounds_cases_bounded (neg_maxFinite_le_of_minNormal_le hlo) hhi hr
  exact ⟨rv, hrv, brackets_normal_rel_err hlo hhi fun y hy => hbr y (normalRep_to_representable hy)⟩

/-- Bracketing on `NormalRep f` for `sqrt` gives `(1 - ulpUnit f)^2 * x ≤ rv^2 ≤ (1 + ulpUnit f)^2 * x`
purely in `Rat` (zero `Real.sqrt`!). Shared by both `NondetFloat` and `NondetNormalFloat`! -/
theorem sqrt_brackets_normal_rel_err {f : Format} {x rv : Rat}
    (hlo : minNormal f * minNormal f ≤ x) (hhi : x ≤ maxFinite f * maxFinite f)
    (hbr : BracketsOn (NormalRep f)
      (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv) :
    0 ≤ rv ∧
    (1 - ulpUnit f) * (1 - ulpUnit f) * x ≤ rv * rv ∧
    rv * rv ≤ (1 + ulpUnit f) * (1 + ulpUnit f) * x := by
  have hrv_nonneg : 0 ≤ rv := (hbr 0 (normalRep_zero f)).1 (Or.inl Rat.le_refl)
  obtain ⟨e, he_lo, he_hi, h2e_le, hlt_2e1⟩ := exists_sqrt_binade hlo hhi
  let step : Rat := (2 : Rat) ^ (e - (f.mantissaBitsWithoutImplicit : Int))
  have hstep_pos : 0 < step := rat_zpow_pos _
  have hmin := minExponent_eq_emin_sub_m f
  have h2p : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    rw [Format.mantissaBits, Nat.pow_add, Nat.pow_one]
  have hlow_eq : ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * step = (2 : Rat) ^ e := by
    rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]; congr 1; omega
  have hhigh_eq : ((2 ^ f.mantissaBits : Nat) : Rat) * step = (2 : Rat) ^ (e + 1) := by
    rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]; congr 1; unfold Format.mantissaBits; omega
  have hstart : (((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * step) *
      (((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) * step) ≤ x := by
    rwa [hlow_eq]
  have hend : ¬ ((((2 ^ f.mantissaBits : Nat) : Rat) * step) *
      (((2 ^ f.mantissaBits : Nat) : Rat) * step) ≤ x) := by
    rw [hhigh_eq]; grind
  obtain ⟨k, hk_lo, hk_lt, hkle, hkgt⟩ :=
    nat_discrete_ivt (fun j => ((j : Rat) * step) * ((j : Rat) * step) ≤ x)
      (by have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit; omega) hstart hend
  let lo : Rat := (k : Rat) * step
  let hi : Rat := ((k + 1 : Nat) : Rat) * step
  have hlo_nonneg : 0 ≤ lo := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hstep_pos)
  have hhi_nonneg : 0 ≤ hi := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hstep_pos)
  have hlo_rep : NormalRep f lo :=
    normalRep_nat_mul_zpow f k (e - (f.mantissaBitsWithoutImplicit : Int))
      hk_lo hk_lt (by omega) (by omega)
  have hrv_ge : lo ≤ rv := (hbr lo hlo_rep).1 (Or.inr hkle)
  have hu_nonneg : 0 ≤ ulpUnit f := rat_zpow_nonneg _
  have hu_le_one : ulpUnit f ≤ 1 := by
    unfold ulpUnit
    simpa using rat_zpow_mono (show -(f.mantissaBitsWithoutImplicit : Int) ≤ 0 by omega)
  by_cases htop : k + 1 = 2 ^ f.mantissaBits ∧ e = emax f
  · rcases htop with ⟨hk_top, he_top⟩
    have hlo_max : lo = maxFinite f := by
      unfold lo maxFinite step; rw [he_top, show k = 2 ^ f.mantissaBits - 1 by omega]
    have hx_eq : x = lo * lo := by grind
    have hrv_le : rv ≤ lo := (hbr lo hlo_rep).2 ⟨hlo_nonneg, by grind⟩
    have hrv_eq : rv = lo := by grind
    have hx_nonneg : 0 ≤ x := by rw [hx_eq]; exact Rat.mul_nonneg hlo_nonneg hlo_nonneg
    refine ⟨hrv_nonneg, ?_, ?_⟩
    · have h1 : (1 - ulpUnit f) * (1 - ulpUnit f) ≤ 1 := by
        have h1a : 0 ≤ 1 - ulpUnit f := by grind
        have h1b : 1 - ulpUnit f ≤ 1 := by grind
        have := Rat.mul_le_mul_of_nonneg_left h1b h1a
        grind
      have := Rat.mul_le_mul_of_nonneg_right h1 hx_nonneg
      rw [hrv_eq, hx_eq]; grind
    · have h1 : 1 ≤ (1 + ulpUnit f) * (1 + ulpUnit f) := by
        have := Rat.mul_nonneg hu_nonneg hu_nonneg; grind
      have := Rat.mul_le_mul_of_nonneg_right h1 hx_nonneg
      rw [hrv_eq, hx_eq]; grind
  · have hhi_rep : NormalRep f hi := by
      by_cases hwrap : k + 1 = 2 ^ f.mantissaBits
      · have he_lt : e + 1 ≤ emax f := by omega
        have heq : hi = (2 : Rat) ^ (e + 1) := by unfold hi; rw [hwrap, hhigh_eq]
        rw [heq]; exact normalRep_zpow f (e + 1) (by omega) he_lt
      · exact normalRep_nat_mul_zpow f (k + 1) (e - (f.mantissaBitsWithoutImplicit : Int))
          (by omega) (by omega) (by omega) (by omega)
    have hrv_le : rv ≤ hi := (hbr hi hhi_rep).2 ⟨hhi_nonneg, by grind⟩
    -- Key step: `step ≤ ulpUnit f * lo`, so `hi ≤ (1 + ulpUnit f) * lo` and `(1 - ulpUnit f) * hi ≤ lo`
    have hstep_le : step ≤ ulpUnit f * lo := by
      have h1 : step = ulpUnit f * (2 : Rat) ^ e := by
        unfold ulpUnit step; rw [← Rat.zpow_add (by decide)]; congr 1; omega
      have h2 : (2 : Rat) ^ e ≤ lo := by
        rw [← hlow_eq]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk_lo) (Rat.le_of_lt hstep_pos)
      rw [h1]; exact Rat.mul_le_mul_of_nonneg_left h2 hu_nonneg
    have hhi_le : hi ≤ (1 + ulpUnit f) * lo := by
      have : hi = lo + step := by unfold hi lo; rw [Rat.natCast_add]; grind
      grind
    have hlo_ge : (1 - ulpUnit f) * hi ≤ lo := by
      have h1 : (1 - ulpUnit f) * hi ≤ (1 - ulpUnit f) * ((1 + ulpUnit f) * lo) :=
        Rat.mul_le_mul_of_nonneg_left hhi_le (by grind)
      have h2 : (1 - ulpUnit f) * ((1 + ulpUnit f) * lo) = (1 - ulpUnit f * ulpUnit f) * lo := by grind
      have h3 : 0 ≤ ulpUnit f * ulpUnit f * lo := Rat.mul_nonneg (Rat.mul_nonneg hu_nonneg hu_nonneg) hlo_nonneg
      grind
    have hsq_mono {u v : Rat} (hu : 0 ≤ u) (huv : u ≤ v) : u * u ≤ v * v :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left huv hu)
        (Rat.mul_le_mul_of_nonneg_right huv (Rat.le_trans hu huv))
    refine ⟨hrv_nonneg, ?_, ?_⟩
    · have h1 := hsq_mono (Rat.mul_nonneg (by grind) hhi_nonneg) hlo_ge
      have h2 := hsq_mono hlo_nonneg hrv_ge
      have h3 : (1 - ulpUnit f) * (1 - ulpUnit f) * x ≤
          (1 - ulpUnit f) * (1 - ulpUnit f) * (hi * hi) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.mul_nonneg (by grind) (by grind))
      grind
    · have h1 := hsq_mono hrv_nonneg hrv_le
      have h2 := hsq_mono hhi_nonneg hhi_le
      have h3 : (1 + ulpUnit f) * (1 + ulpUnit f) * (lo * lo) ≤
          (1 + ulpUnit f) * (1 + ulpUnit f) * x :=
        Rat.mul_le_mul_of_nonneg_left hkle (Rat.mul_nonneg (by grind) (by grind))
      grind

theorem sqrtRounds_rel_err {f : Format} {x : Rat} {r : Bits f}
    (hlo : minNormal f * minNormal f ≤ x) (hhi : x ≤ maxFinite f * maxFinite f)
    (hr : NondetFloat.SqrtRounds f x r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ 0 ≤ rv ∧
      (1 - ulpUnit f) * (1 - ulpUnit f) * x ≤ rv * rv ∧
      rv * rv ≤ (1 + ulpUnit f) * (1 + ulpUnit f) * x := by
  obtain ⟨rv, hrv, hbr⟩ := hr
  have hbrN : BracketsOn (NormalRep f)
      (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv :=
    fun y hy => hbr y (normalRep_to_representable hy)
  exact ⟨rv, by simp [Bits.toRat?, hrv], sqrt_brackets_normal_rel_err hlo hhi hbrN⟩

/-! ## Section 4: Kahan's Heron Algorithm & Unconditional Nonnegativity / No-NaN -/

/-- Kahan's exact parenthesized product `((a + (b + c)) * (c - (a - b))) * (c + (a - b)) * (a + (b - c))`
under `NondetFloat` (`DAZ = FTZ = 0`, all 6 rounding modes). -/
def kahanHeronProd {f : Format} (a b c : Bits f) : WP (Bits f) := fun Q =>
  NondetFloat.add b c fun bc =>
  NondetFloat.add a bc fun t1 =>
  NondetFloat.sub a b fun d =>
  NondetFloat.sub c d fun t2 =>
  NondetFloat.add c d fun t3 =>
  NondetFloat.sub b c fun bm =>
  NondetFloat.add a bm fun t4 =>
  NondetFloat.mul t1 t2 fun p12 =>
  NondetFloat.mul p12 t3 fun p123 =>
  NondetFloat.mul p123 t4 Q

/-- Kahan's numerically stable Heron triangle area formula under `NondetFloat`
(`DAZ = FTZ = 0`, all 6 rounding modes). -/
def kahanHeron {f : Format} (a b c : Bits f) : WP (Bits f) := fun Q =>
  kahanHeronProd a b c fun prod =>
  NondetFloat.sqrt prod fun sq =>
  NondetFloat.ofRat (1 / 4) fun q25 =>
  NondetFloat.mul sq q25 Q

/-- Kahan's numerically stable Heron triangle area formula under `NondetNormalFloat`
(all 6 rounding modes **and** arbitrary DAZ/FTZ subnormal flushing). -/
def kahanHeronNormal {f : Format} (a b c : Bits f) : WP (Bits f) := fun Q =>
  NondetNormalFloat.add b c fun bc =>
  NondetNormalFloat.add a bc fun t1 =>
  NondetNormalFloat.sub a b fun d =>
  NondetNormalFloat.sub c d fun t2 =>
  NondetNormalFloat.add c d fun t3 =>
  NondetNormalFloat.sub b c fun bm =>
  NondetNormalFloat.add a bm fun t4 =>
  NondetNormalFloat.mul t1 t2 fun p12 =>
  NondetNormalFloat.mul p12 t3 fun p123 =>
  NondetNormalFloat.mul p123 t4 fun prod =>
  NondetNormalFloat.sqrt prod fun sq =>
  NondetNormalFloat.ofRat (1 / 4) fun q25 =>
  NondetNormalFloat.mul sq q25 Q

private theorem emin_le_zero (f : Format) : emin f ≤ 0 := by
  unfold emin Format.exponentBias
  have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
  omega

private theorem two_pow_emax_le_maxFinite (f : Format) : (2 : Rat) ^ emax f ≤ maxFinite f := by
  have hrep : Representable f ((2 : Rat) ^ emax f) :=
    normalRep_to_representable (normalRep_zpow f (emax f) (by
      have := emin_le_zero f
      have := Nat.one_lt_two_pow (n := f.exponentBits - 1) (by have := f.he; omega)
      unfold emax Format.exponentBias; omega) (Int.le_refl _))
  simpa [Rat.abs_of_nonneg (rat_zpow_nonneg _)] using representable_abs_le_maxFinite hrep

private theorem maxFinite_lt_two_pow_emax_succ (f : Format) :
    maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  unfold maxFinite
  have : 1 ≤ 2 ^ f.mantissaBits := Nat.one_le_two_pow
  have h1 := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (show 2 ^ f.mantissaBits - 1 < 2 ^ f.mantissaBits by omega))
    (rat_zpow_pos (emax f - (f.mantissaBitsWithoutImplicit : Int)))
  have h2 : ((2 ^ f.mantissaBits : Nat) : Rat) *
      (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) = (2 : Rat) ^ (emax f + 1) := by
    rw [rat_pow_eq_zpow, ← Rat.zpow_add (by decide)]; congr 1; unfold Format.mantissaBits; omega
  rwa [h2] at h1

private theorem mul_mem_Icc_nf {f : Format} {a b : Bits f} {x y lo hi : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ x * y) (h2 : x * y ≤ hi)
    (k : ∀ r : Bits f, (∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi) → Q r) :
    NondetFloat.mul a b Q :=
  WPTactic.Full.mul_of_val (bits_toRat?_eq_some_iff.mp ha) (bits_toRat?_eq_some_iff.mp hb) fun r hr =>
    k r (rounds_mem_Icc hlo hhi h1 h2 hr)

private theorem add_mem_Icc_nf {f : Format} {a b : Bits f} {x y lo hi : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ x + y) (h2 : x + y ≤ hi)
    (k : ∀ r : Bits f, (∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi) → Q r) :
    NondetFloat.add a b Q :=
  WPTactic.Full.add_of_val (bits_toRat?_eq_some_iff.mp ha) (bits_toRat?_eq_some_iff.mp hb) fun r hr =>
    k r (rounds_mem_Icc hlo hhi h1 h2 hr)

private theorem sub_mem_Icc_nf {f : Format} {a b : Bits f} {x y lo hi : Rat} {Q : Bits f → Prop}
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : Representable f lo) (hhi : Representable f hi)
    (h1 : lo ≤ x - y) (h2 : x - y ≤ hi)
    (k : ∀ r : Bits f, (∃ rv : Rat, r.toRat? = some rv ∧ lo ≤ rv ∧ rv ≤ hi) → Q r) :
    NondetFloat.sub a b Q :=
  WPTactic.Full.add_of_val (bits_toRat?_eq_some_iff.mp ha)
    (bits_val_neg_fin (bits_toRat?_eq_some_iff.mp hb)) fun r hr =>
      k r (rounds_mem_Icc hlo hhi h1 h2 (by simpa [show x + -y = x - y by grind] using hr))

/-- **No Negative Radicand / No NaN (`kahanHeronProd`)**:
For ANY finite sorted triangle sides `a ≥ b ≥ c > 0` with `c ≥ a - b` (including subnormals,
degenerate triangles `a = b + c`, and extreme needles `a = b ≫ c`) in any format with `4 ≤ emax f`
and non-overflow bound `256 * a^4 ≤ maxFinite f`, the radicand `prod` is ALWAYS finite and
nonnegative (`0 ≤ prod`, NEVER negative, NEVER NaN, NEVER `±∞`). -/
theorem kahanHeronProd_nonneg {f : Format} (hemax : 4 ≤ emax f)
    {fa fb fc : Bits f} {a b c : Rat}
    (ha : fa.toRat? = some a) (hb : fb.toRat? = some b) (hc : fc.toRat? = some c)
    (hc_pos : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (hmax : 256 * (a * a * a * a) ≤ maxFinite f) :
    kahanHeronProd fa fb fc (fun prod => ∃ pv : Rat, prod.toRat? = some pv ∧ 0 ≤ pv) := by
  have hexE : ∃ e : Int, 0 ≤ e ∧ 4 * e + 4 ≤ emax f ∧ a ≤ (2 : Rat) ^ e := by
    by_cases ha1 : a ≤ 1
    · exact ⟨0, Int.le_refl _, by omega, by simpa using ha1⟩
    · have ha_lo : minNormal f ≤ a := by have := rat_zpow_mono (emin_le_zero f); unfold minNormal; grind
      have ha_hi : a ≤ maxFinite f := by
        simpa [Rat.abs_of_nonneg (by grind : 0 ≤ a)] using representable_abs_le_maxFinite ⟨fa, ha⟩
      obtain ⟨e0, _, _, h2e0_le, hlt⟩ := exists_binade ha_lo ha_hi
      have he0_nonneg : 0 ≤ e0 := Classical.byContradiction fun hlt0 => by
        have := rat_zpow_mono (show e0 + 1 ≤ 0 by omega); rw [Rat.zpow_zero] at this; grind
      have hpow_eq : (2 : Rat) ^ (4 * (e0 + 1) + 4) =
          256 * ((2 : Rat) ^ e0 * (2 : Rat) ^ e0 * (2 : Rat) ^ e0 * (2 : Rat) ^ e0) := by
        rw [show (256 : Rat) = (2 : Rat) ^ (8 : Int) by decide, ← Rat.zpow_add (by decide),
          ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide)]
        congr 1; omega
      have hmul2 : (2 : Rat) ^ e0 * (2 : Rat) ^ e0 ≤ a * a :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2e0_le (rat_zpow_nonneg e0))
          (Rat.mul_le_mul_of_nonneg_right h2e0_le (by grind))
      have hmul4 : (2 : Rat) ^ e0 * (2 : Rat) ^ e0 * (2 : Rat) ^ e0 * (2 : Rat) ^ e0 ≤ a * a * a * a := by
        have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hmul2 (Rat.mul_nonneg (rat_zpow_nonneg e0) (rat_zpow_nonneg e0)))
          (Rat.mul_le_mul_of_nonneg_right hmul2 (Rat.mul_nonneg (by grind) (by grind)))
        grind
      have hbound := Rat.mul_le_mul_of_nonneg_left hmul4 (by decide : (0 : Rat) ≤ 256)
      have hlt_max := maxFinite_lt_two_pow_emax_succ f
      have he_hi : 4 * (e0 + 1) + 4 ≤ emax f := Classical.byContradiction fun hgt => by
        have := rat_zpow_mono (show emax f + 1 ≤ 4 * (e0 + 1) + 4 by omega); grind
      exact ⟨e0 + 1, by omega, he_hi, Rat.le_of_lt hlt⟩
  obtain ⟨e, he0, he_hi, ha_le_E⟩ := hexE
  let E : Rat := (2 : Rat) ^ e
  have hE0 : 0 ≤ E := rat_zpow_nonneg e
  have hrep_zpow (k : Int) (hk0 : 0 ≤ k) (hk1 : k ≤ emax f) : Representable f ((2 : Rat) ^ k) :=
    normalRep_to_representable (normalRep_zpow f k (Int.le_trans (emin_le_zero f) hk0) hk1)
  have hrep_2E : Representable f (2 * E) := by
    rw [show 2 * E = (2 : Rat) ^ (e + 1) from (rat_zpow_succ e).symm]; exact hrep_zpow _ (by omega) (by omega)
  have hrep_4E : Representable f (4 * E) := by
    rw [show 4 * E = (2 : Rat) ^ (e + 2) by rw [show e + 2 = (e + 1) + 1 by omega, rat_zpow_succ, rat_zpow_succ]; grind]
    exact hrep_zpow _ (by omega) (by omega)
  have hrep_4E2 : Representable f (4 * E * E) := by
    rw [show 4 * E * E = (2 : Rat) ^ (2 * e + 2) by
      rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, Rat.mul_assoc, ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide)]
      congr 1; omega]
    exact hrep_zpow _ (by omega) (by omega)
  have hrep_8E3 : Representable f (8 * E * E * E) := by
    rw [show 8 * E * E * E = (2 : Rat) ^ (3 * e + 3) by
      rw [show (8 : Rat) = (2 : Rat) ^ (3 : Int) by decide, Rat.mul_assoc, Rat.mul_assoc,
        ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide)]
      congr 1; omega]
    exact hrep_zpow _ (by omega) (by omega)
  have hrep_16E4 : Representable f (16 * E * E * E * E) := by
    rw [show 16 * E * E * E * E = (2 : Rat) ^ (4 * e + 4) by
      rw [show (16 : Rat) = (2 : Rat) ^ (4 : Int) by decide, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc,
        ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide)]
      congr 1; omega]
    exact hrep_zpow _ (by omega) (by omega)
  have h0 := representable_zero f
  have hrepE : Representable f E := hrep_zpow e he0 (by omega)
  unfold kahanHeronProd
  wp_step using add_mem_Icc_nf hb hc h0 hrep_2E (by grind) (by grind)
  rintro bc ⟨bcv, hbc, hbc0, hbc_hi⟩
  wp_step using add_mem_Icc_nf ha hbc h0 hrep_4E (by grind) (by grind)
  rintro t1 ⟨t1v, ht1, ht10, ht1_hi⟩
  wp_step using WPTactic.Full.sub_mono _ (sub_sterbenz_exact ha hb (by grind) (by grind) (by grind))
  intro d hd
  wp_step using sub_mem_Icc_nf hc hd h0 hrepE (by grind) (by grind)
  rintro t2 ⟨t2v, ht2, ht20, ht2_hi⟩
  wp_step using add_mem_Icc_nf hc hd h0 hrep_2E (by grind) (by grind)
  rintro t3 ⟨t3v, ht3, ht30, ht3_hi⟩
  wp_step using sub_mem_Icc_nf hb hc h0 hrepE (by grind) (by grind)
  rintro bm ⟨bmv, hbm, hbm0, hbm_hi⟩
  wp_step using add_mem_Icc_nf ha hbm h0 hrep_2E (by grind) (by grind)
  rintro t4 ⟨t4v, ht4, ht40, ht4_hi⟩
  wp_step using mul_mem_Icc_nf ht1 ht2 h0 hrep_4E2 (Rat.mul_nonneg ht10 ht20)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht2_hi ht10) (Rat.mul_le_mul_of_nonneg_right ht1_hi hE0))
  rintro p12 ⟨p12v, hp12, hp120, hp12_hi⟩
  wp_step using mul_mem_Icc_nf hp12 ht3 h0 hrep_8E3 (Rat.mul_nonneg hp120 ht30)
    (by have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht3_hi hp120)
          (Rat.mul_le_mul_of_nonneg_right hp12_hi (by grind : 0 ≤ 2 * E)); grind)
  rintro p123 ⟨p123v, hp123, hp1230, hp123_hi⟩
  wp_step using mul_mem_Icc_nf hp123 ht4 h0 hrep_16E4 (Rat.mul_nonneg hp1230 ht40)
    (by have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht4_hi hp1230)
          (Rat.mul_le_mul_of_nonneg_right hp123_hi (by grind : 0 ≤ 2 * E)); grind)
  rintro prod ⟨pv, hprod, hp0, _⟩
  exact ⟨pv, hprod, hp0⟩

private theorem bits_sign_false_of_toRat?_pos {f : Format} {a : Bits f} {x : Rat}
    (ha : a.toRat? = some x) (hx : 0 < x) : a.sign = false := by
  have hv := bits_toRat?_eq_some_iff.mp ha
  cases hs : a.sign
  · rfl
  · exfalso; rw [hs] at hv; unfold Bits.val at hv; split at hv
    · split at hv <;> cases hv
    · simp only [hs, Val.fin.injEq, true_and] at hv
      have : (0 : Rat) ≤ (if (a.exp == 0#_) = true then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
           else ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
             (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)) := by
        split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (rat_zpow_nonneg _)
      grind

/-- **No NaN / Always Finite Nonnegative Area (`kahanHeron`)**:
Under the same minimal non-overflow hypothesis (ZERO lower bound on `c`, valid even on subnormals,
degenerate triangles `a = b + c`, and extreme needles `a = b ≫ c`), `kahanHeron` ALWAYS produces a
finite nonnegative floating-point area (never NaN, never negative, never `±∞`). -/
theorem kahanHeron_nonneg {f : Format} (hemax : 4 ≤ emax f)
    {fa fb fc : Bits f} {a b c : Rat}
    (ha : fa.toRat? = some a) (hb : fb.toRat? = some b) (hc : fc.toRat? = some c)
    (hc_pos : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (hmax : 256 * (a * a * a * a) ≤ maxFinite f) :
    kahanHeron fa fb fc (fun area => ∃ av : Rat, area.toRat? = some av ∧ 0 ≤ av) := by
  have hprod := kahanHeronProd_nonneg hemax ha hb hc hc_pos hcb hba htri hmax
  have h1 : Representable f 1 := normalRep_to_representable
    (normalRep_zpow f 0 (emin_le_zero f) (by omega))
  have h0 := representable_zero f
  have hM := representable_maxFinite f
  have hmul_quarter : ∀ {sq : Bits f} {sqv : Rat}, sq.toRat? = some sqv → 0 ≤ sqv →
      NondetFloat.ofRat (1 / 4) fun q25 =>
      NondetFloat.mul sq q25 fun area => ∃ av : Rat, area.toRat? = some av ∧ 0 ≤ av := by
    intro sq sqv hsq_eq hsq0
    have hsq_hi : sqv ≤ maxFinite f := by
      simpa [Rat.abs_of_nonneg hsq0] using representable_abs_le_maxFinite ⟨sq, hsq_eq⟩
    wp_step
    obtain ⟨qv, hq25_eq, hq0, hq1⟩ := rounds_mem_Icc h0 h1 (by grind) (by grind) hq25
    wp_step using mul_mem_Icc_nf hsq_eq hq25_eq h0 hM (Rat.mul_nonneg hsq0 hq0)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hq1 hsq0) (by grind))
    rintro area ⟨av, hav, hav0, _⟩
    exact ⟨av, hav, hav0⟩
  have hstep : ∀ prod : Bits f, (∃ pv : Rat, prod.toRat? = some pv ∧ 0 ≤ pv) →
      NondetFloat.sqrt prod fun sq =>
      NondetFloat.ofRat (1 / 4) fun q25 =>
      NondetFloat.mul sq q25 fun area => ∃ av : Rat, area.toRat? = some av ∧ 0 ≤ av := by
    rintro prod ⟨pv, hprod_eq, hpv0⟩
    have hv := bits_toRat?_eq_some_iff.mp hprod_eq
    by_cases hp0 : pv = 0
    · unfold NondetFloat.sqrt NondetFloat.realize
      rw [hv]; simp only [Val.sqrt, hp0, ↓reduceIte]
      exact fun sq hsq => hmul_quarter (rounds_exact h0 hsq) Rat.le_refl
    · rw [bits_sign_false_of_toRat?_pos hprod_eq (by grind)] at hv
      wp_step
      · exact hp0
      obtain ⟨sqv, hsq_val, hsq_br⟩ := hsq
      exact hmul_quarter (by simp [Bits.toRat?, hsq_val]) ((hsq_br 0 h0).1 (Or.inl Rat.le_refl))
  unfold kahanHeron kahanHeronProd; revert hprod
  repeat (first
    | refine WPTactic.Full.add_mono (fun _ => ?_)
    | refine WPTactic.Full.sub_mono (fun _ => ?_)
    | refine WPTactic.Full.mul_mono (fun _ => ?_))
  exact hstep _

/-! ## Section 5: Sharp Relative Accuracy (`6 · 2^(-m)`) Across All 6 Modes (`NondetFloat` & `NondetNormalFloat`) -/

private theorem rat_pow_add (x : Rat) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem rat_one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with | zero => rfl | succ _ ih => rw [Rat.pow_succ, ih, Rat.one_mul]

private theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with | zero => simp; grind | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hx

private theorem rat_pow_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hxy (rat_pow_nonneg hx n))
      (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_trans hx hxy))

private theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcd ha) (Rat.mul_le_mul_of_nonneg_right hab hd)

/-- Bernoulli lower bound: for `0 ≤ u ≤ 1`, `1 - n * u ≤ (1 - u) ^ n`. -/
private theorem bernoulli_sub {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : Nat) :
    1 - (n : Rat) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ, Rat.natCast_add]
    have := Rat.mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ 1 - u)
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.mul_nonneg hu0 hu0)
    grind

/-- Sharp lower error bound: for `0 ≤ u ≤ 1 / 64`, `(1 - 6 * u)^2 ≤ (1 - u)^11`. -/
private theorem pow11_lower {u : Rat} (hu0 : 0 ≤ u) (hu64 : u ≤ 1 / 64) :
    (1 - 6 * u) * (1 - 6 * u) ≤ (1 - u) ^ 11 := by
  have hb := bernoulli_sub hu0 (by grind) 11
  have : ((11 : Nat) : Rat) = 11 := by decide
  have := Rat.mul_le_mul_of_nonneg_left hu64 hu0
  grind

private theorem pow8_and_3_upper {u : Rat} (hu0 : 0 ≤ u) (hu64 : u ≤ 1 / 64) :
    (1 + u) ^ 8 ≤ 1 + (69 / 8) * u ∧ (1 + u) ^ 3 ≤ 1 + (49 / 16) * u := by
  have hu2 : u * u ≤ (1 / 64) * u := by have := Rat.mul_le_mul_of_nonneg_left hu64 hu0; grind
  have hp2 : (1 + u) ^ 2 ≤ 1 + (129 / 64) * u := by rw [Rat.pow_succ, Rat.pow_one]; grind
  have hp3 : (1 + u) ^ 3 ≤ 1 + (49 / 16) * u := by
    rw [Rat.pow_succ]; have := Rat.mul_le_mul_of_nonneg_right hp2 (by grind : 0 ≤ 1 + u); grind
  have hp4 : (1 + u) ^ 4 ≤ 1 + (33 / 8) * u := by
    rw [show (4 : Nat) = 2 + 2 from rfl, rat_pow_add]
    have := rat_mul_le_mul (rat_pow_nonneg (by grind) 2) (by grind) hp2 hp2; grind
  have hp8 : (1 + u) ^ 8 ≤ 1 + (69 / 8) * u := by
    rw [show (8 : Nat) = 4 + 4 from rfl, rat_pow_add]
    have := rat_mul_le_mul (rat_pow_nonneg (by grind) 4) (by grind) hp4 hp4; grind
  exact ⟨hp8, hp3⟩

/-- Sharp upper error bound: for `0 ≤ u ≤ 1 / 64`, `(1 + u)^11 ≤ (1 + 6 * u)^2`. -/
private theorem pow11_upper {u : Rat} (hu0 : 0 ≤ u) (hu64 : u ≤ 1 / 64) :
    (1 + u) ^ 11 ≤ (1 + 6 * u) * (1 + 6 * u) := by
  have ⟨hp8, hp3⟩ := pow8_and_3_upper hu0 hu64
  rw [show (11 : Nat) = 8 + 3 from rfl, rat_pow_add]
  have := rat_mul_le_mul (rat_pow_nonneg (by grind) 8) (by grind) hp8 hp3
  have := Rat.mul_nonneg hu0 hu0
  have := Rat.mul_le_mul_of_nonneg_left hu64 hu0
  grind

/-- Helper: `(1 + u)^k ≤ 4 / 3` for `0 ≤ u ≤ 1 / 64` and `k ≤ 8`. -/
private theorem pow_le_four_thirds {u : Rat} (hu0 : 0 ≤ u) (hu64 : u ≤ 1 / 64) {k : Nat} (hk : k ≤ 8) :
    (1 + u) ^ k ≤ 4 / 3 := by
  have ⟨hp8, _⟩ := pow8_and_3_upper hu0 hu64
  have h1 : (1 + u) ^ k ≤ (1 + u) ^ 8 := by
    rw [show (8 : Nat) = k + (8 - k) by omega, rat_pow_add]
    have hrem : 1 ≤ (1 + u) ^ (8 - k) := by
      simpa [rat_one_pow] using rat_pow_mono (by decide : (0 : Rat) ≤ 1) (by grind : 1 ≤ 1 + u) (8 - k)
    simpa using Rat.mul_le_mul_of_nonneg_left hrem (rat_pow_nonneg (by grind) k)
  grind

private theorem final_area_bounds {u sqv pv Asq : Rat}
    (hu0 : 0 ≤ u) (hu64 : u ≤ 1 / 64) (hAsq : 0 ≤ Asq)
    (hpv_lo : (1 - u) ^ 9 * (16 * Asq) ≤ pv) (hpv_hi : pv ≤ (1 + u) ^ 9 * (16 * Asq))
    (hsq_lo : (1 - u) * (1 - u) * pv ≤ sqv * sqv)
    (hsq_hi : sqv * sqv ≤ (1 + u) * (1 + u) * pv) :
    (1 - 6 * u) ^ 2 * Asq ≤ (sqv * (1 / 4)) * (sqv * (1 / 4)) ∧
    (sqv * (1 / 4)) * (sqv * (1 / 4)) ≤ (1 + 6 * u) ^ 2 * Asq := by
  have hpow2 (x : Rat) : x * x * x ^ 9 = x ^ 11 := by
    rw [show x * x = x ^ 2 by rw [Rat.pow_succ, Rat.pow_one], ← rat_pow_add]
  have h16A : 0 ≤ 16 * Asq := Rat.mul_nonneg (by decide) hAsq
  have h1mu : 0 ≤ 1 - u := by grind
  have h1pu : 0 ≤ 1 + u := by grind
  have harea_sq : (sqv * (1 / 4)) * (sqv * (1 / 4)) * 16 = sqv * sqv := by grind
  constructor
  · have h1 := Rat.mul_le_mul_of_nonneg_left hpv_lo (Rat.mul_nonneg h1mu h1mu)
    rw [← Rat.mul_assoc, hpow2] at h1
    have := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (pow11_lower hu0 hu64) h16A) (Rat.le_trans h1 hsq_lo)
    rw [Rat.pow_succ, Rat.pow_one]; grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left hpv_hi (Rat.mul_nonneg h1pu h1pu)
    rw [← Rat.mul_assoc, hpow2] at h1
    have := Rat.le_trans (Rat.le_trans hsq_hi h1) (Rat.mul_le_mul_of_nonneg_right (pow11_upper hu0 hu64) h16A)
    rw [Rat.pow_succ, Rat.pow_one]; grind

private theorem kahan_lower_bounds {minN c u : Rat}
    (hmin_pos : 0 < minN) (hc_pos : 0 < c) (hu0 : 0 ≤ u) (hu64 : u ≤ 1 / 64)
    (h8min_u : 8 * minN ≤ u) (hmin_c : 8 * minN ≤ c ^ 4 * u) :
    minN ≤ (c / 2) * u ∧ 2 * minN ≤ c ∧ minN ≤ c * c * u ∧ minN ≤ (1 / 4) * (c * c * c) * u := by
  have hc0 : 0 ≤ c := Rat.le_of_lt hc_pos
  have hc4_eq : c ^ 4 = c * c * c * c := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
  have hpow_le (k : Nat) (hk : 1 ≤ k) (hk4 : k ≤ 4) : 8 * minN ≤ c ^ k * u := by
    by_cases hc1 : 1 ≤ c
    · have : 1 ≤ c ^ k := by simpa [rat_one_pow] using rat_pow_mono (by decide) hc1 k
      have := Rat.mul_le_mul_of_nonneg_right this hu0; grind
    · have hc_le1 : c ≤ 1 := by grind
      have hrem : c ^ (4 - k) ≤ 1 := by simpa [rat_one_pow] using rat_pow_mono hc0 hc_le1 (4 - k)
      have : c ^ 4 ≤ c ^ k := by
        rw [show (4 : Nat) = k + (4 - k) by omega, rat_pow_add]
        simpa using Rat.mul_le_mul_of_nonneg_left hrem (rat_pow_nonneg hc0 k)
      have := Rat.mul_le_mul_of_nonneg_right this hu0; grind
  have h1 : 8 * minN ≤ c * u := by simpa [Rat.pow_one] using hpow_le 1 (by omega) (by omega)
  have h2 : 8 * minN ≤ c * c * u := by simpa [Rat.pow_succ, Rat.pow_one] using hpow_le 2 (by omega) (by omega)
  have h3 : 8 * minN ≤ c * c * c * u := by simpa [Rat.pow_succ, Rat.pow_one] using hpow_le 3 (by omega) (by omega)
  have := Rat.mul_le_mul_of_nonneg_left hu64 (by grind : 0 ≤ c / 2)
  grind

private theorem kahan_upper_bounds {maxF a : Rat}
    (ha0 : 0 ≤ a) (h16 : 16 ≤ maxF) (hmax_a : 16 * a ^ 4 ≤ maxF) :
    16 * a ≤ maxF ∧ 16 * (a * a) ≤ maxF ∧ 16 * (a * a * a) ≤ maxF := by
  have hbound (k : Nat) (hk : k ≤ 4) : 16 * a ^ k ≤ maxF := by
    by_cases ha1 : a ≤ 1
    · have : a ^ k ≤ 1 := by simpa [rat_one_pow] using rat_pow_mono ha0 ha1 k
      grind
    · have hrem : 1 ≤ a ^ (4 - k) := by
        simpa [rat_one_pow] using rat_pow_mono (by decide) (by grind : 1 ≤ a) (4 - k)
      have : a ^ k ≤ a ^ 4 := by
        rw [show (4 : Nat) = k + (4 - k) by omega, rat_pow_add]
        simpa using Rat.mul_le_mul_of_nonneg_left hrem (rat_pow_nonneg ha0 k)
      grind
  exact ⟨by simpa [Rat.pow_one] using hbound 1 (by omega),
    by simpa [Rat.pow_succ, Rat.pow_one] using hbound 2 (by omega),
    by simpa [Rat.pow_succ, Rat.pow_one] using hbound 3 (by omega)⟩

private theorem mul_rel_bounds {x y X Y cx cy dx dy : Rat}
    (hcx : 0 ≤ cx) (hcy : 0 ≤ cy) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx1 : cx * X ≤ x) (hx2 : x ≤ dx * X) (hy1 : cy * Y ≤ y) (hy2 : y ≤ dy * Y) :
    (cx * cy) * (X * Y) ≤ x * y ∧ x * y ≤ (dx * dy) * (X * Y) := by
  have h1 := rat_mul_le_mul (Rat.mul_nonneg hcx hX) (Rat.le_trans (Rat.mul_nonneg hcy hY) hy1) hx1 hy1
  have h2 := rat_mul_le_mul (Rat.le_trans (Rat.mul_nonneg hcx hX) hx1)
    (Rat.le_trans (Rat.le_trans (Rat.mul_nonneg hcy hY) hy1) hy2) hx2 hy2
  grind

/-- Abstract normal-range CPS interface shared by `NondetFloat` and `NondetNormalFloat`. -/
private structure NormalKahanModel (f : Format) where
  dec : Bits f → Option Rat
  add : Bits f → Bits f → WP (Bits f)
  sub : Bits f → Bits f → WP (Bits f)
  mul : Bits f → Bits f → WP (Bits f)
  sqrt : Bits f → WP (Bits f)
  ofRat : Rat → WP (Bits f)
  dec_rep : ∀ {a : Bits f} {x : Rat}, dec a = some x → Representable f x
  add_normal : ∀ {a b : Bits f} {x y : Rat} {Q : Bits f → Prop},
    dec a = some x → dec b = some y →
    minNormal f ≤ x + y → x + y ≤ maxFinite f →
    (∀ r : Bits f, (∃ rv : Rat, dec r = some rv ∧
      BracketsOn (NormalRep f) (· ≤ x + y) (x + y ≤ ·) rv) → Q r) →
    add a b Q
  sub_exact : ∀ {a b : Bits f} {x y : Rat} {Q : Bits f → Prop},
    dec a = some x → dec b = some y →
    NormalRep f (x - y) →
    (∀ r : Bits f, dec r = some (x - y) → Q r) →
    sub a b Q
  sub_normal : ∀ {a b : Bits f} {x y : Rat} {Q : Bits f → Prop},
    dec a = some x → dec b = some y →
    minNormal f ≤ x - y → x - y ≤ maxFinite f →
    (∀ r : Bits f, (∃ rv : Rat, dec r = some rv ∧
      BracketsOn (NormalRep f) (· ≤ x - y) (x - y ≤ ·) rv) → Q r) →
    sub a b Q
  mul_exact : ∀ {a b : Bits f} {x y : Rat} {Q : Bits f → Prop},
    dec a = some x → dec b = some y →
    NormalRep f (x * y) →
    (∀ r : Bits f, dec r = some (x * y) → Q r) →
    mul a b Q
  mul_normal : ∀ {a b : Bits f} {x y : Rat} {Q : Bits f → Prop},
    dec a = some x → dec b = some y →
    minNormal f ≤ x * y → x * y ≤ maxFinite f →
    (∀ r : Bits f, (∃ rv : Rat, dec r = some rv ∧
      BracketsOn (NormalRep f) (· ≤ x * y) (x * y ≤ ·) rv) → Q r) →
    mul a b Q
  sqrt_zero : ∀ {a : Bits f} {Q : Bits f → Prop},
    dec a = some 0 →
    (∀ r : Bits f, dec r = some 0 → Q r) →
    sqrt a Q
  sqrt_normal : ∀ {a : Bits f} {x : Rat} {Q : Bits f → Prop},
    dec a = some x →
    minNormal f * minNormal f ≤ x → x ≤ maxFinite f * maxFinite f →
    (∀ r : Bits f, (∃ rv : Rat, dec r = some rv ∧
      BracketsOn (NormalRep f)
        (fun y => y ≤ 0 ∨ y * y ≤ x) (fun y => 0 ≤ y ∧ x ≤ y * y) rv) → Q r) →
    sqrt a Q
  ofRat_exact : ∀ {q : Rat} {Q : Bits f → Prop},
    NormalRep f q →
    (∀ r : Bits f, dec r = some q → Q r) →
    ofRat q Q

private theorem NormalKahanModel.sub_nonneg_rel {f : Format} (M : NormalKahanModel f)
    {fx fy : Bits f} {x y : Rat} {Q : Bits f → Prop}
    (hx : M.dec fx = some x) (hy : M.dec fy = some y)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (h2min : 2 * minNormal f ≤ x) (hxmax : x ≤ maxFinite f)
    (hmin_xu : minNormal f ≤ (x / 2) * ulpUnit f)
    (hu0 : 0 ≤ ulpUnit f) (hu64 : ulpUnit f ≤ 1 / 64)
    (k : ∀ r : Bits f, (∃ rv : Rat, M.dec r = some rv ∧
      0 ≤ rv ∧ rv ≤ x ∧
      (1 - ulpUnit f) * (x - y) ≤ rv ∧ rv ≤ (1 + ulpUnit f) * (x - y) ∧
      (x - y = 0 → rv = 0) ∧ (0 < x - y → (x / 2) * ulpUnit f ≤ rv)) → Q r) :
    M.sub fx fy Q := by
  have hmin_pos : 0 < minNormal f := rat_zpow_pos _
  by_cases hxy : x = y
  · wp_step using M.sub_exact hx hy (by rw [hxy, show y - y = 0 by grind]; exact normalRep_zero f)
    intro r hr
    exact k r ⟨0, by rwa [hxy, show y - y = 0 by grind] at hr,
      Rat.le_refl, by grind, by grind, by grind, fun _ => rfl, fun h => by grind⟩
  · have hgap := representable_gap_normal (M.dec_rep hx) (M.dec_rep hy) h2min (by grind)
    by_cases hst : x / 2 ≤ y
    · have hrep := sterbenz_representable (M.dec_rep hx) (M.dec_rep hy) (by grind) hst (by grind)
      wp_step using M.sub_exact hx hy (normalRep_of_representable_ge_minNormal hrep (Rat.le_trans hmin_xu hgap))
      intro r hr
      have := Rat.mul_nonneg hu0 (by grind : 0 ≤ x - y)
      exact k r ⟨x - y, hr, by grind, by grind, by grind, by grind, fun h => by grind, fun _ => hgap⟩
    · have hlo : minNormal f ≤ x - y := by grind
      have hhi : x - y ≤ maxFinite f := by grind
      wp_step using M.sub_normal hx hy hlo hhi
      rintro r ⟨rv, hr, hbr⟩
      have ⟨hlo', hhi'⟩ := brackets_normal_rel_err hlo hhi hbr
      have hr0 : 0 ≤ rv := (hbr 0 (normalRep_zero f)).1 (by grind)
      have hrx : rv ≤ x := (hbr x (normalRep_of_representable_ge_minNormal (M.dec_rep hx) (by grind))).2 (by grind)
      have hrgap : (x / 2) * ulpUnit f ≤ rv := by
        have := Rat.mul_le_mul_of_nonneg_left (show x / 2 ≤ x - y by grind) (by grind : 0 ≤ 1 - ulpUnit f)
        have := Rat.mul_le_mul_of_nonneg_left (show ulpUnit f ≤ 1 - ulpUnit f by grind) (by grind : 0 ≤ x / 2)
        grind
      exact k r ⟨rv, hr, hr0, hrx, hlo', hhi', fun h => by grind, fun _ => hrgap⟩

private theorem NormalKahanModel.mul_rel {f : Format} (M : NormalKahanModel f)
    {fx fy : Bits f} {x y X Y : Rat} {a b : Nat} {Q : Bits f → Prop}
    (hx : M.dec fx = some x) (hy : M.dec fy = some y)
    (hu0 : 0 ≤ ulpUnit f) (hu64 : ulpUnit f ≤ 1 / 64) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx1 : (1 - ulpUnit f) ^ a * X ≤ x) (hx2 : x ≤ (1 + ulpUnit f) ^ a * X)
    (hy1 : (1 - ulpUnit f) ^ b * Y ≤ y) (hy2 : y ≤ (1 + ulpUnit f) ^ b * Y)
    (hlo : minNormal f ≤ x * y) (hhi : x * y ≤ maxFinite f)
    (k : ∀ r : Bits f, (∃ rv : Rat, M.dec r = some rv ∧
      (1 - ulpUnit f) ^ (a + b + 1) * (X * Y) ≤ rv ∧
      rv ≤ (1 + ulpUnit f) ^ (a + b + 1) * (X * Y) ∧
      (1 - ulpUnit f) * (x * y) ≤ rv ∧ minNormal f ≤ rv ∧ rv ≤ maxFinite f) → Q r) :
    M.mul fx fy Q := by
  have ⟨he_lo, he_hi⟩ := mul_rel_bounds
    (rat_pow_nonneg (by grind) a) (rat_pow_nonneg (by grind) b) hX hY hx1 hx2 hy1 hy2
  wp_step using M.mul_normal hx hy hlo hhi
  rintro r ⟨rv, hr, hbr⟩
  have ⟨hr_lo, hr_hi⟩ := brackets_normal_rel_err hlo hhi hbr
  have hcomb (c : Rat) : c * (c ^ a * c ^ b) = c ^ (a + b + 1) := by
    rw [← rat_pow_add, Rat.pow_succ, Rat.mul_comm]
  have h1 : (1 - ulpUnit f) ^ (a + b + 1) * (X * Y) ≤ (1 - ulpUnit f) * (x * y) := by
    rw [← hcomb, Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left he_lo (by grind)
  have h2 : (1 + ulpUnit f) * (x * y) ≤ (1 + ulpUnit f) ^ (a + b + 1) * (X * Y) := by
    rw [← hcomb, Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left he_hi (by grind)
  exact k r ⟨rv, hr, Rat.le_trans h1 hr_lo, Rat.le_trans hr_hi h2, hr_lo,
    (hbr (minNormal f) (normalRep_minNormal f)).1 hlo,
    (hbr (maxFinite f) (normalRep_maxFinite f)).2 hhi⟩

private def kahanHeronOf {f : Format} (M : NormalKahanModel f) (a b c : Bits f) : WP (Bits f) :=
  fun Q =>
    M.add b c fun bc =>
    M.add a bc fun t1 =>
    M.sub a b fun d =>
    M.sub c d fun t2 =>
    M.add c d fun t3 =>
    M.sub b c fun bm =>
    M.add a bm fun t4 =>
    M.mul t1 t2 fun p12 =>
    M.mul p12 t3 fun p123 =>
    M.mul p123 t4 fun prod =>
    M.sqrt prod fun sq =>
    M.ofRat (1 / 4) fun q25 =>
    M.mul sq q25 Q

/-- Stage 2 of `kahanHeronOf_accurate` (non-degenerate case `A2 > 0`): multiplies the four
pre-bounded factors `t1, t2, t3, t4`, takes `sqrt`, and shifts by exact `* (1 / 4)`. -/
private theorem kahanHeronOf_nondeg_stage {f : Format} (M : NormalKahanModel f)
    {a b c t1v t2v t3v t4v : Rat} {t1 t2 t3 t4 : Bits f}
    (ht1 : M.dec t1 = some t1v) (ht2 : M.dec t2 = some t2v)
    (ht3 : M.dec t3 = some t3v) (ht4 : M.dec t4 = some t4v)
    (hc_pos : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu0 : 0 ≤ ulpUnit f) (hu64 : ulpUnit f ≤ 1 / 64)
    (hmin_pos : 0 < minNormal f) (hmin_le_16 : 16 * minNormal f ≤ 1)
    (h1_le_max : 1 ≤ maxFinite f)
    (hmin_c : 8 * minNormal f ≤ c ^ 4 * ulpUnit f)
    (hmax_a : 16 * a ^ 4 ≤ maxFinite f)
    (hmin_le_c2u : minNormal f ≤ c * c * ulpUnit f)
    (hmin_le_c3u4 : minNormal f ≤ (1 / 4) * (c * c * c) * ulpUnit f)
    (h16a2_le : 16 * (a * a) ≤ maxFinite f)
    (h16a3_le : 16 * (a * a * a) ≤ maxFinite f)
    (hrep_quarter : NormalRep f (1 / 4))
    (hrep_4min : NormalRep f (4 * minNormal f))
    (hA2_pos : 0 < c - (a - b))
    (ht1_lo : (1 - ulpUnit f) ^ 2 * (a + b + c) ≤ t1v)
    (ht1_hi : t1v ≤ (1 + ulpUnit f) ^ 2 * (a + b + c))
    (ht2_lo : (1 - ulpUnit f) * (c - (a - b)) ≤ t2v)
    (ht2_hi : t2v ≤ (1 + ulpUnit f) * (c - (a - b)))
    (ht2_min : (c / 2) * ulpUnit f ≤ t2v)
    (ht3_lo : (1 - ulpUnit f) * (c + (a - b)) ≤ t3v)
    (ht3_hi : t3v ≤ (1 + ulpUnit f) * (c + (a - b)))
    (ht4_lo : (1 - ulpUnit f) ^ 2 * (a + (b - c)) ≤ t4v)
    (ht4_hi : t4v ≤ (1 + ulpUnit f) ^ 2 * (a + (b - c)))
    (ht4_gea : a ≤ t4v) :
    M.mul t1 t2 fun p12 =>
    M.mul p12 t3 fun p123 =>
    M.mul p123 t4 fun prod =>
    M.sqrt prod fun sq =>
    M.ofRat (1 / 4) fun q25 =>
    M.mul sq q25 fun area =>
      ∃ av : Rat, M.dec area = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * ulpUnit f) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * ulpUnit f) ^ 2 * exactAreaSq a b c := by
  let u : Rat := ulpUnit f
  let A1 : Rat := a + b + c; let A2 : Rat := c - (a - b)
  let A3 : Rat := c + (a - b); let A4 : Rat := a + (b - c)
  have hc0 : 0 ≤ c := Rat.le_of_lt hc_pos
  have ha0 : 0 ≤ a := by grind
  have hc2_0 : 0 ≤ c * c := Rat.mul_nonneg hc0 hc0
  have hc3_0 : 0 ≤ c * c * c := Rat.mul_nonneg hc2_0 hc0
  have ha2_0 : 0 ≤ a * a := Rat.mul_nonneg ha0 ha0
  have ha3_0 : 0 ≤ a * a * a := Rat.mul_nonneg ha2_0 ha0
  have hc4_eq : c ^ 4 = c * c * c * c := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
  have ha4_eq : a ^ 4 = a * a * a * a := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_one]
  have hA1_0 : 0 ≤ A1 := by grind
  have hA2_0 : 0 ≤ A2 := Rat.le_of_lt hA2_pos
  have hA3_0 : 0 ≤ A3 := by grind
  have hA4_0 : 0 ≤ A4 := by grind
  have hA_prod : A1 * A2 * A3 * A4 = 16 * exactAreaSq a b c := by
    have := heron_prod_eq_sixteen_exactAreaSq a b c; dsimp only [A1, A2, A3, A4]; grind
  have h1mu : 0 ≤ 1 - u := by grind
  have h1pu : 0 ≤ 1 + u := by grind
  have ht1_min : 2 * c ≤ t1v := by
    have h1 : 2 / 3 ≤ (1 - u) ^ 2 := by rw [Rat.pow_succ, Rat.pow_one]; have := Rat.mul_nonneg hu0 hu0; grind
    have := rat_mul_le_mul (by grind : (0 : Rat) ≤ 2 / 3) hA1_0 h1 (show 3 * c ≤ A1 by grind); grind
  have ht2_0 : 0 ≤ t2v := Rat.le_trans (Rat.mul_nonneg (by grind : 0 ≤ c / 2) hu0) ht2_min
  have ht3_0 : 0 ≤ t3v := Rat.le_trans (Rat.mul_nonneg h1mu hA3_0) ht3_lo
  have ht4_0 : 0 ≤ t4v := Rat.le_trans ha0 ht4_gea
  have hA12 : A1 * A2 ≤ 3 * (a * a) := by
    have := rat_mul_le_mul hA1_0 ha0 (show A1 ≤ 3 * a by grind) (show A2 ≤ a by grind); grind
  have hA123 : A1 * A2 * A3 ≤ 6 * (a * a * a) := by
    have := rat_mul_le_mul (Rat.mul_nonneg hA1_0 hA2_0) (by grind : 0 ≤ 2 * a) hA12 (show A3 ≤ 2 * a by grind); grind
  have hA1234 : A1 * A2 * A3 * A4 ≤ 12 * a ^ 4 := by
    have := rat_mul_le_mul (Rat.mul_nonneg (Rat.mul_nonneg hA1_0 hA2_0) hA3_0)
      (by grind : 0 ≤ 2 * a) hA123 (show A4 ≤ 2 * a by grind)
    rw [ha4_eq]; grind
  have hmul_hi {x y X Y B : Rat} {m n : Nat} (hmn : m + n ≤ 8) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B)
      (hx1 : (1 - u) ^ m * X ≤ x) (hx2 : x ≤ (1 + u) ^ m * X)
      (hy1 : (1 - u) ^ n * Y ≤ y) (hy2 : y ≤ (1 + u) ^ n * Y)
      (hXY : X * Y ≤ B) (hBmax : (4 / 3) * B ≤ maxFinite f) : x * y ≤ maxFinite f := by
    have ⟨_, hxy⟩ := mul_rel_bounds (rat_pow_nonneg h1mu m) (rat_pow_nonneg h1mu n) hX hY hx1 hx2 hy1 hy2
    rw [← rat_pow_add] at hxy
    have := rat_mul_le_mul (rat_pow_nonneg h1pu (m + n)) hB (pow_le_four_thirds hu0 hu64 hmn) hXY
    grind
  -- Step 8: `p12 ← mul t1 t2`
  have ht1t2_c2u : c * c * u ≤ t1v * t2v := by
    have := rat_mul_le_mul (by grind : 0 ≤ 2 * c) ht2_0 ht1_min ht2_min; grind
  wp_step using M.mul_rel (a := 2) (b := 1) ht1 ht2 hu0 hu64 hA1_0 hA2_0
    ht1_lo ht1_hi (by simpa [Rat.pow_one] using ht2_lo) (by simpa [Rat.pow_one] using ht2_hi)
    (Rat.le_trans hmin_le_c2u ht1t2_c2u)
    (hmul_hi (m := 2) (n := 1) (by omega) hA1_0 hA2_0 (Rat.mul_nonneg (by decide) ha2_0)
      ht1_lo ht1_hi (by simpa [Rat.pow_one] using ht2_lo) (by simpa [Rat.pow_one] using ht2_hi) hA12 (by grind))
  rintro p12 ⟨p12v, hp12, hp12_lo, hp12_hi, hp12_lo', _, _⟩
  -- Step 9: `p123 ← mul p12 t3`
  have hp12_min : (1 / 2) * (c * c * u) ≤ p12v := by
    have := rat_mul_le_mul (by grind : (0 : Rat) ≤ 1 / 2) (Rat.le_trans (Rat.mul_nonneg hc2_0 hu0) ht1t2_c2u)
      (show (1 / 2 : Rat) ≤ 1 - u by grind) ht1t2_c2u; grind
  have ht3_min : (1 / 2) * c ≤ t3v := by
    have := rat_mul_le_mul (by grind : (0 : Rat) ≤ 1 / 2) hA3_0 (show (1 / 2 : Rat) ≤ 1 - u by grind) (show c ≤ A3 by grind)
    grind
  have hp12t3_c3u : (1 / 4) * (c * c * c) * u ≤ p12v * t3v := by
    have := rat_mul_le_mul (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (Rat.mul_nonneg hc2_0 hu0))
      ht3_0 hp12_min ht3_min; grind
  wp_step using M.mul_rel (a := 4) (b := 1) hp12 ht3 hu0 hu64 (Rat.mul_nonneg hA1_0 hA2_0) hA3_0
    hp12_lo hp12_hi (by simpa [Rat.pow_one] using ht3_lo) (by simpa [Rat.pow_one] using ht3_hi)
    (Rat.le_trans hmin_le_c3u4 hp12t3_c3u)
    (hmul_hi (m := 4) (n := 1) (by omega) (Rat.mul_nonneg hA1_0 hA2_0) hA3_0 (Rat.mul_nonneg (by decide) ha3_0)
      hp12_lo hp12_hi (by simpa [Rat.pow_one] using ht3_lo) (by simpa [Rat.pow_one] using ht3_hi) hA123 (by grind))
  rintro p123 ⟨p123v, hp123, hp123_lo, hp123_hi, hp123_lo', _, _⟩
  -- Step 10: `prod ← mul p123 t4`
  have hp123_min : (1 / 8) * (c * c * c) * u ≤ p123v := by
    have := rat_mul_le_mul (by grind : (0 : Rat) ≤ 1 / 2)
      (Rat.le_trans (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hc3_0) hu0) hp12t3_c3u)
      (show (1 / 2 : Rat) ≤ 1 - u by grind) hp12t3_c3u; grind
  have hp123t4_lo : minNormal f ≤ p123v * t4v := by
    have := rat_mul_le_mul (Rat.mul_nonneg (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 1 / 8) hc3_0) hu0)
      ht4_0 hp123_min (by grind : c ≤ t4v)
    rw [hc4_eq] at hmin_c; grind
  wp_step using M.mul_rel (a := 6) (b := 2) hp123 ht4 hu0 hu64 (Rat.mul_nonneg (Rat.mul_nonneg hA1_0 hA2_0) hA3_0) hA4_0
    hp123_lo hp123_hi ht4_lo ht4_hi hp123t4_lo
    (hmul_hi (m := 6) (n := 2) (by omega) (Rat.mul_nonneg (Rat.mul_nonneg hA1_0 hA2_0) hA3_0) hA4_0
      (Rat.mul_nonneg (by decide) (rat_pow_nonneg ha0 4)) hp123_lo hp123_hi ht4_lo ht4_hi hA1234 (by grind))
  rintro prod ⟨pv, hprod, hprod_lo, hprod_hi, _, hpv_ge_min, hpv_le_max⟩
  rw [hA_prod] at hprod_lo hprod_hi
  have h16min2_le_pv : 16 * (minNormal f * minNormal f) ≤ pv := by
    have := Rat.mul_le_mul_of_nonneg_right hmin_le_16 (Rat.le_of_lt hmin_pos); grind
  have hmin2_le_pv : minNormal f * minNormal f ≤ pv := by
    have := Rat.mul_nonneg (Rat.le_of_lt hmin_pos) (Rat.le_of_lt hmin_pos); grind
  have hpv_le_max2 : pv ≤ maxFinite f * maxFinite f := by
    have := Rat.mul_le_mul_of_nonneg_left h1_le_max (by grind : 0 ≤ maxFinite f); grind
  -- Step 11: `sq ← sqrt prod`
  wp_step using M.sqrt_normal hprod hmin2_le_pv hpv_le_max2
  rintro sq ⟨sqv, hsq, hsq_br⟩
  have ⟨hsq0, hsq_lo', hsq_hi'⟩ := sqrt_brackets_normal_rel_err hmin2_le_pv hpv_le_max2 hsq_br
  have hsq_ge_4min : 4 * minNormal f ≤ sqv :=
    (hsq_br (4 * minNormal f) hrep_4min).1 (Or.inr (by grind))
  -- Step 12: `q25 ← ofRat (1 / 4)`
  wp_step using M.ofRat_exact hrep_quarter
  intro q25 hq25
  -- Step 13: `area ← mul sq q25` (EXACT exponent shift by -2!)
  wp_step using M.mul_exact hsq hq25 (normalRep_mul_quarter (M.dec_rep hsq) hsq_ge_4min)
  intro area harea
  have hAsq_0 : 0 ≤ exactAreaSq a b c := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hA1_0 hA2_0) hA3_0) hA4_0; grind
  have ⟨hfinal_lo, hfinal_hi⟩ :=
    final_area_bounds hu0 hu64 hAsq_0 hprod_lo hprod_hi hsq_lo' hsq_hi'
  refine ⟨sqv * (1 / 4), harea, Rat.mul_nonneg hsq0 (by grind), ?_, hfinal_lo, hfinal_hi⟩
  grind

/-- Unified format-generic proof of Kahan's Heron accuracy theorem (`ε = 6 · 2^(-m)`), valid for
any model implementing `NormalKahanModel` (instantiated below for both `NondetFloat` and
`NondetNormalFloat`). -/
private theorem kahanHeronOf_accurate {f : Format} (M : NormalKahanModel f)
    (hm : 6 ≤ f.mantissaBitsWithoutImplicit)
    (hemin : emin f ≤ -(f.mantissaBitsWithoutImplicit : Int) - 3)
    (hemax : 5 ≤ emax f)
    {fa fb fc : Bits f} {a b c : Rat}
    (ha : M.dec fa = some a) (hb : M.dec fb = some b) (hc : M.dec fc = some c)
    (hc_pos : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (hmin_c : 8 * minNormal f ≤ c ^ 4 * ulpUnit f)
    (hmax_a : 16 * a ^ 4 ≤ maxFinite f) :
    kahanHeronOf M fa fb fc (fun area =>
      ∃ av : Rat, M.dec area = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * ulpUnit f) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * ulpUnit f) ^ 2 * exactAreaSq a b c) := by
  let u : Rat := ulpUnit f
  have hu0 : 0 ≤ u := rat_zpow_nonneg _
  have hu64 : u ≤ 1 / 64 := by
    have h1 : u ≤ (2 : Rat) ^ (-6 : Int) := rat_zpow_mono (by omega)
    have h2 : (2 : Rat) ^ (-6 : Int) * 64 = 1 := by
      rw [show (64 : Rat) = (2 : Rat) ^ (6 : Int) by decide, ← Rat.zpow_add (by decide)]; simp
    grind
  have h8min_le_u : 8 * minNormal f ≤ u := by
    have h1 : (2 : Rat) ^ (emin f + 3) ≤ u := rat_zpow_mono (by omega)
    have h2 : 8 * minNormal f = (2 : Rat) ^ (emin f + 3) := by
      rw [minNormal, show (8 : Rat) = (2 : Rat) ^ (3 : Int) by decide, ← Rat.zpow_add (by decide)]
      congr 1; omega
    rwa [h2]
  have hmin_pos : 0 < minNormal f := rat_zpow_pos _
  have h16_le_max : 16 ≤ maxFinite f := by
    have : (16 : Rat) = (2 : Rat) ^ (4 : Int) := by decide
    have := rat_zpow_mono (show (4 : Int) ≤ emax f by omega)
    have := two_pow_emax_le_maxFinite f; grind
  have ⟨hmin_le_cu2, h2min_le_c, hmin_le_c2u, hmin_le_c3u4⟩ :=
    kahan_lower_bounds hmin_pos hc_pos hu0 hu64 h8min_le_u hmin_c
  have ⟨h16a_le, h16a2_le, h16a3_le⟩ := kahan_upper_bounds (by grind) h16_le_max hmax_a
  have hrep_a : NormalRep f a := normalRep_of_representable_ge_minNormal (M.dec_rep ha) (by grind)
  have hrep_quarter : NormalRep f (1 / 4) := by
    have heq : (1 / 4 : Rat) = (2 : Rat) ^ (-2 : Int) := by
      have : (2 : Rat) ^ (-2 : Int) * 4 = 1 := by
        rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← Rat.zpow_add (by decide)]; simp
      grind
    rw [heq]; exact normalRep_zpow f (-2) (by omega) (by omega)
  have hrep_4min : NormalRep f (4 * minNormal f) := by
    have heq : 4 * minNormal f = (2 : Rat) ^ (emin f + 2) := by
      rw [minNormal, show (4 : Rat) = (2 : Rat) ^ (2 : Int) by decide, ← Rat.zpow_add (by decide)]
      congr 1; omega
    rw [heq]; exact normalRep_zpow f (emin f + 2) (by omega) (by omega)
  have hua : 0 ≤ u * a := Rat.mul_nonneg hu0 (by grind)
  unfold kahanHeronOf
  -- Step 1: `bc ← add b c`
  wp_step using M.add_normal hb hc (by grind) (by grind)
  rintro bc ⟨bcv, hbc, hbc_br⟩
  have ⟨hbc_lo, hbc_hi⟩ := brackets_normal_rel_err (by grind) (by grind) hbc_br
  have hbcv0 : 0 ≤ bcv := Rat.le_trans (Rat.mul_nonneg (by grind) (by grind)) hbc_lo
  have habc_max : a + bcv ≤ maxFinite f := by
    have := rat_mul_le_mul (by grind : 0 ≤ 1 + u) (by grind : 0 ≤ 3 * a)
      (show 1 + u ≤ 4 / 3 by grind) (show a + b + c ≤ 3 * a by grind)
    grind
  -- Step 2: `t1 ← add a bc`
  wp_step using M.add_normal ha hbc (by grind) habc_max
  rintro t1 ⟨t1v, ht1, ht1_br⟩
  have ⟨ht1_lo', ht1_hi'⟩ := brackets_normal_rel_err (by grind) habc_max ht1_br
  have ht1_lo : (1 - u) ^ 2 * (a + b + c) ≤ t1v := by
    rw [Rat.pow_succ, Rat.pow_one]
    have := Rat.mul_le_mul_of_nonneg_left (show (1 - u) * (a + b + c) ≤ a + bcv by grind) (by grind : 0 ≤ 1 - u)
    grind
  have ht1_hi : t1v ≤ (1 + u) ^ 2 * (a + b + c) := by
    rw [Rat.pow_succ, Rat.pow_one]
    have := Rat.mul_le_mul_of_nonneg_left (show a + bcv ≤ (1 + u) * (a + b + c) by grind) (by grind : 0 ≤ 1 + u)
    grind
  -- Step 3: `d ← sub a b` (EXACT by Sterbenz + normal gap!)
  have hd_norm : NormalRep f (a - b) := by
    by_cases hab : a = b
    · rw [hab, show b - b = 0 by grind]; exact normalRep_zero f
    · have hrep := sterbenz_representable (M.dec_rep ha) (M.dec_rep hb) (by grind) (by grind) (by grind)
      have hgap := representable_gap_normal (M.dec_rep ha) (M.dec_rep hb) (by grind) (by grind)
      have := Rat.mul_le_mul_of_nonneg_right (show c / 2 ≤ a / 2 by grind) hu0
      exact normalRep_of_representable_ge_minNormal hrep (by grind)
  wp_step using M.sub_exact ha hb hd_norm
  intro d hd
  -- Step 4: `t2 ← sub c d`
  wp_step using M.sub_nonneg_rel hc hd (by grind) (by grind) h2min_le_c (by grind) hmin_le_cu2 hu0 hu64
  rintro t2 ⟨t2v, ht2, _, _, ht2_lo, ht2_hi, ht2_zero, ht2_gap⟩
  -- Step 5: `t3 ← add c d`
  wp_step using M.add_normal hc hd (by grind) (by grind)
  rintro t3 ⟨t3v, ht3, ht3_br⟩
  have ⟨ht3_lo, ht3_hi⟩ := brackets_normal_rel_err (by grind) (by grind) ht3_br
  -- Step 6: `bm ← sub b c`
  wp_step using M.sub_nonneg_rel hb hc (by grind) hcb (by grind) (by grind)
    (Rat.le_trans hmin_le_cu2 (Rat.mul_le_mul_of_nonneg_right (by grind : c / 2 ≤ b / 2) hu0)) hu0 hu64
  rintro bm ⟨bmv, hbm, hbm0, hbm_leb, hbm_lo, hbm_hi, _, _⟩
  -- Step 7: `t4 ← add a bm`
  wp_step using M.add_normal ha hbm (by grind) (by grind)
  rintro t4 ⟨t4v, ht4, ht4_br⟩
  have ⟨ht4_lo', ht4_hi'⟩ := brackets_normal_rel_err (by grind) (by grind) ht4_br
  have ht4_lo : (1 - u) ^ 2 * (a + (b - c)) ≤ t4v := by
    rw [Rat.pow_succ, Rat.pow_one]
    have := Rat.mul_le_mul_of_nonneg_left (show (1 - u) * (a + (b - c)) ≤ a + bmv by grind) (by grind : 0 ≤ 1 - u)
    grind
  have ht4_hi : t4v ≤ (1 + u) ^ 2 * (a + (b - c)) := by
    rw [Rat.pow_succ, Rat.pow_one]
    have := Rat.mul_le_mul_of_nonneg_left (show a + bmv ≤ (1 + u) * (a + (b - c)) by grind) (by grind : 0 ≤ 1 + u)
    grind
  have ht4_gea : a ≤ t4v := (ht4_br a hrep_a).1 (by grind)
  -- Split on degenerate (`c - (a - b) = 0`) vs non-degenerate (`c - (a - b) > 0`)
  by_cases hA2_0 : c - (a - b) = 0
  · have ht2v0 : t2v = 0 := ht2_zero hA2_0
    have hz := normalRep_zero f
    wp_step using M.mul_exact ht1 ht2 (by rw [ht2v0, Rat.mul_zero]; exact hz)
    intro p12 hp12; rw [ht2v0, Rat.mul_zero] at hp12
    wp_step using M.mul_exact hp12 ht3 (by rw [Rat.zero_mul]; exact hz)
    intro p123 hp123; rw [Rat.zero_mul] at hp123
    wp_step using M.mul_exact hp123 ht4 (by rw [Rat.zero_mul]; exact hz)
    intro prod hprod; rw [Rat.zero_mul] at hprod
    wp_step using M.sqrt_zero hprod
    intro sq hsq
    wp_step using M.ofRat_exact hrep_quarter
    intro q25 hq25
    wp_step using M.mul_exact hsq hq25 (by rw [Rat.zero_mul]; exact hz)
    intro area harea; rw [Rat.zero_mul] at harea
    have hAsq0 : exactAreaSq a b c = 0 := by unfold exactAreaSq; rw [show b + c - a = 0 by grind]; grind
    refine ⟨0, harea, Rat.le_refl, by grind, by rw [hAsq0]; simp, by rw [hAsq0]; simp⟩
  · have hA2_pos : 0 < c - (a - b) := by grind
    exact kahanHeronOf_nondeg_stage M ht1 ht2 ht3 ht4 hc_pos hcb hba
      hu0 hu64 hmin_pos (by grind) (by grind) hmin_c hmax_a
      hmin_le_c2u hmin_le_c3u4 h16a2_le h16a3_le hrep_quarter hrep_4min
      hA2_pos ht1_lo ht1_hi ht2_lo ht2_hi (ht2_gap hA2_pos) ht3_lo ht3_hi
      ht4_lo ht4_hi ht4_gea

/-! ### Instantiating `NormalKahanModel` for `NondetFloat` (`DAZ = FTZ = 0`) -/

private theorem nf_rounds_normal {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q) (hhi : q ≤ maxFinite f) (hr : NondetFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toRat? = some rv ∧ BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) rv :=
  let ⟨rv, hrv, hbr⟩ := rounds_cases_bounded (neg_maxFinite_le_of_minNormal_le hlo) hhi hr
  ⟨rv, hrv, fun y hy => hbr y (normalRep_to_representable hy)⟩

private def nfModel (f : Format) : NormalKahanModel f where
  dec a := a.toRat?
  add := NondetFloat.add
  sub := NondetFloat.sub
  mul := NondetFloat.mul
  sqrt := NondetFloat.sqrt
  ofRat := NondetFloat.ofRat
  dec_rep ha := ⟨_, ha⟩
  add_normal ha hb hlo hhi k :=
    WPTactic.Full.add_of_val (bits_toRat?_eq_some_iff.mp ha) (bits_toRat?_eq_some_iff.mp hb)
      fun r hr => k r (nf_rounds_normal hlo hhi hr)
  sub_exact {a b x y _} ha hb hnorm k :=
    WPTactic.Full.add_of_val (bits_toRat?_eq_some_iff.mp ha)
      (bits_val_neg_fin (bits_toRat?_eq_some_iff.mp hb)) fun r hr =>
        k r (rounds_exact (normalRep_to_representable hnorm)
          (by simpa [show x + -y = x - y by grind] using hr))
  sub_normal {a b x y _} ha hb hlo hhi k :=
    WPTactic.Full.add_of_val (bits_toRat?_eq_some_iff.mp ha)
      (bits_val_neg_fin (bits_toRat?_eq_some_iff.mp hb)) fun r hr =>
        k r (nf_rounds_normal hlo hhi (by simpa [show x + -y = x - y by grind] using hr))
  mul_exact ha hb hnorm k :=
    WPTactic.Full.mul_of_val (bits_toRat?_eq_some_iff.mp ha) (bits_toRat?_eq_some_iff.mp hb)
      fun r hr => k r (rounds_exact (normalRep_to_representable hnorm) hr)
  mul_normal ha hb hlo hhi k :=
    WPTactic.Full.mul_of_val (bits_toRat?_eq_some_iff.mp ha) (bits_toRat?_eq_some_iff.mp hb)
      fun r hr => k r (nf_rounds_normal hlo hhi hr)
  sqrt_zero ha k := by
    unfold NondetFloat.sqrt NondetFloat.realize
    rw [bits_toRat?_eq_some_iff.mp ha]; simp only [Val.sqrt, ↓reduceIte]
    exact fun r hr => k r (rounds_exact (representable_zero f) hr)
  sqrt_normal {a x _} ha hlo hhi k := by
    have hx_pos : 0 < x := by
      have := Rat.mul_pos (rat_zpow_pos (emin f)) (rat_zpow_pos (emin f))
      unfold minNormal at hlo; grind
    have ha' : a.val = .fin false x :=
      bits_sign_false_of_toRat?_pos ha hx_pos ▸ bits_toRat?_eq_some_iff.mp ha
    wp_step
    · grind
    obtain ⟨rv, hrv, hbr⟩ := hr
    exact k r ⟨rv, by simp [Bits.toRat?, hrv], fun y hy => hbr y (normalRep_to_representable hy)⟩
  ofRat_exact hnorm k :=
    WPTactic.Full.ofRat_step fun r hr => k r (rounds_exact (normalRep_to_representable hnorm) hr)

/-- **Kahan's Heron Formula Accuracy Theorem (`NondetFloat`, all 6 rounding modes, `DAZ = FTZ = 0`)**:
For any IEEE 754 format with `m ≥ 6`, `emin ≤ -m - 3`, `emax ≥ 5` (covering `F16`, `BF16`, `F32`,
`F64`, `F128`), and any sorted positive triangle sides `a ≥ b ≥ c > 0` with `c ≥ a - b` satisfying
`8 * minNormal f ≤ c^4 * 2^(-m)` and `16 * a^4 ≤ maxFinite f`, Kahan's algorithm computes a finite
nonnegative area `av` satisfying:
- `av = 0 ↔ a = b + c` (exact zero iff degenerate, zero false underflow), and
- `(1 - 6 · 2^(-m))^2 · A_sq ≤ av^2 ≤ (1 + 6 · 2^(-m))^2 · A_sq`,
even for extreme needle-like triangles with `a ≈ b ≫ c`! -/
theorem kahanHeron_accurate {f : Format}
    (hm : 6 ≤ f.mantissaBitsWithoutImplicit)
    (hemin : emin f ≤ -(f.mantissaBitsWithoutImplicit : Int) - 3)
    (hemax : 5 ≤ emax f)
    {fa fb fc : Bits f} {a b c : Rat}
    (ha : fa.toRat? = some a) (hb : fb.toRat? = some b) (hc : fc.toRat? = some c)
    (hc_pos : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (hmin_c : 8 * minNormal f ≤ c ^ 4 * ulpUnit f)
    (hmax_a : 16 * a ^ 4 ≤ maxFinite f) :
    kahanHeron fa fb fc (fun area =>
      ∃ av : Rat, area.toRat? = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * ulpUnit f) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * ulpUnit f) ^ 2 * exactAreaSq a b c) :=
  kahanHeronOf_accurate (nfModel f) hm hemin hemax ha hb hc hc_pos hcb hba htri hmin_c hmax_a

/-! ### Instantiating `NormalKahanModel` for `NondetNormalFloat` (All 6 Modes + All DAZ/FTZ States!) -/

private theorem nnf_rounds_normal {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (hlo : minNormal f ≤ q) (hhi : q ≤ maxFinite f)
    (hr : NondetNormalFloat.Rounds f q zs r) :
    ∃ rv : Rat, r.toNormalRat? = some rv ∧ BracketsOn (NormalRep f) (· ≤ q) (q ≤ ·) rv := by
  have := rat_zpow_pos (emin f)
  have : 0 ≤ maxFinite f := Rat.mul_nonneg Rat.natCast_nonneg (rat_zpow_nonneg _)
  unfold NondetNormalFloat.Rounds at hr
  cases hv : r.normVal? with
  | none => rw [hv] at hr; unfold minNormal at hlo hr; cases hs : r.sign <;> simp [hs] at hr <;> grind
  | some u =>
    rw [hv] at hr; cases u with
    | nan => exact hr.elim
    | inf _ => unfold minNormal at hlo; grind [hr.2]
    | fin _ rv => exact ⟨rv, by simp [Bits.toNormalRat?, hv], hr.2⟩

private theorem nnf_sign_false_of_pos {f : Format} {a : Bits f} {x : Rat}
    (ha : a.toNormalRat? = some x) (hx : 0 < x) : a.sign = false :=
  bits_sign_false_of_toRat?_pos
    (bits_toRat?_eq_some_iff.mpr (bits_val_eq_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff.mp ha))) hx

private def nnfModel (f : Format) : NormalKahanModel f where
  dec a := a.toNormalRat?
  add := NondetNormalFloat.add
  sub := NondetNormalFloat.sub
  mul := NondetNormalFloat.mul
  sqrt := NondetNormalFloat.sqrt
  ofRat := NondetNormalFloat.ofRat
  dec_rep ha := normalRep_to_representable ⟨_, ha⟩
  add_normal ha hb hlo hhi k :=
    WPTactic.Normal.add_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
      (bits_toNormalRat?_eq_some_iff.mp hb) fun r hr => k r (nnf_rounds_normal hlo hhi hr)
  sub_exact {a b x y _} ha hb hnorm k :=
    WPTactic.Normal.add_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
      (bits_toNormalRat?_eq_some_iff.mp (WPTactic.bits_neg_toNormalRat? hb)) fun r hr =>
        k r (WPTactic.rounds_exact hnorm (by simpa [show x + -y = x - y by grind] using hr))
  sub_normal {a b x y _} ha hb hlo hhi k :=
    WPTactic.Normal.add_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
      (bits_toNormalRat?_eq_some_iff.mp (WPTactic.bits_neg_toNormalRat? hb)) fun r hr =>
        k r (nnf_rounds_normal hlo hhi (by simpa [show x + -y = x - y by grind] using hr))
  mul_exact ha hb hnorm k :=
    WPTactic.Normal.mul_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
      (bits_toNormalRat?_eq_some_iff.mp hb) fun r hr => k r (WPTactic.rounds_exact hnorm hr)
  mul_normal ha hb hlo hhi k :=
    WPTactic.Normal.mul_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
      (bits_toNormalRat?_eq_some_iff.mp hb) fun r hr => k r (nnf_rounds_normal hlo hhi hr)
  sqrt_zero ha k :=
    WPTactic.Normal.round1_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
      (by simp only [Val.sqrt, ↓reduceIte]; exact fun r hr => k r (WPTactic.rounds_exact (normalRep_zero f) hr))
  sqrt_normal {a x _} ha hlo hhi k := by
    have hx_pos : 0 < x := by
      have := Rat.mul_pos (rat_zpow_pos (emin f)) (rat_zpow_pos (emin f))
      unfold minNormal at hlo; grind
    have ha' : a.normVal? = some (.fin false x) :=
      nnf_sign_false_of_pos ha hx_pos ▸ bits_toNormalRat?_eq_some_iff.mp ha
    wp_step
    · grind
    unfold NondetNormalFloat.SqrtRounds at hr
    match hv : r.normVal? with
    | some (.fin false rv) => exact k r ⟨rv, by simp [Bits.toNormalRat?, hv], by simpa [hv] using hr⟩
    | none => rw [hv] at hr; grind
    | some .nan | some (.inf _) | some (.fin true _) => simp [hv] at hr
  ofRat_exact hnorm k :=
    WPTactic.Normal.ofRat_step fun r hr => k r (WPTactic.rounds_exact hnorm hr)

/-- **Flush-Oblivious Kahan's Heron Formula Accuracy Theorem (`NondetNormalFloat`, all 6 rounding
modes AND all DAZ/FTZ flushing states)**:
Because every intermediate under the safe range hypothesis is strictly normal or exact zero,
Kahan's algorithm achieves the **exact same `6 · 2^(-m)` accuracy bound** even with arbitrary
subnormal flushing (`DAZ`/`FTZ`/`FZ` enabled or disabled)! -/
theorem kahanHeronNormal_accurate {f : Format}
    (hm : 6 ≤ f.mantissaBitsWithoutImplicit)
    (hemin : emin f ≤ -(f.mantissaBitsWithoutImplicit : Int) - 3)
    (hemax : 5 ≤ emax f)
    {fa fb fc : Bits f} {a b c : Rat}
    (ha : fa.toNormalRat? = some a) (hb : fb.toNormalRat? = some b) (hc : fc.toNormalRat? = some c)
    (hc_pos : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (hmin_c : 8 * minNormal f ≤ c ^ 4 * ulpUnit f)
    (hmax_a : 16 * a ^ 4 ≤ maxFinite f) :
    kahanHeronNormal fa fb fc (fun area =>
      ∃ av : Rat, area.toNormalRat? = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * ulpUnit f) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * ulpUnit f) ^ 2 * exactAreaSq a b c) :=
  kahanHeronOf_accurate (nnfModel f) hm hemin hemax ha hb hc hc_pos hcb hba htri hmin_c hmax_a

/-! ## Section 6: Concrete `F64` (`binary64`) and `F32` (`binary32`) Corollaries -/

private theorem format_range_bounds (f : Format) (ec ea : Int)
    (hlo : emin f + 3 ≤ 4 * ec - (f.mantissaBitsWithoutImplicit : Int))
    (hhi : 4 * ea + 4 ≤ emax f) {a c : Rat}
    (hc_lo : (2 : Rat) ^ ec ≤ c) (hc_le_a : c ≤ a) (ha_hi : a ≤ (2 : Rat) ^ ea) :
    0 < c ∧ 8 * minNormal f ≤ c ^ 4 * ulpUnit f ∧ 16 * a ^ 4 ≤ maxFinite f := by
  have hpow4 (e : Int) : ((2 : Rat) ^ e) ^ 4 = (2 : Rat) ^ (4 * e) := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_one,
      ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide), ← Rat.zpow_add (by decide)]
    congr 1; omega
  have hc_pos : 0 < c := by have := rat_zpow_pos ec; grind
  refine ⟨hc_pos, ?_, ?_⟩
  · have hmul := Rat.mul_le_mul_of_nonneg_right
      (rat_pow_mono (rat_zpow_nonneg ec) hc_lo 4) (rat_zpow_nonneg (-(f.mantissaBitsWithoutImplicit : Int)))
    have h1 : 8 * minNormal f = (2 : Rat) ^ (emin f + 3) := by
      rw [minNormal, show (8 : Rat) = (2 : Rat) ^ (3 : Int) by decide, ← Rat.zpow_add (by decide)]
      congr 1; omega
    have h2 : ((2 : Rat) ^ ec) ^ 4 * ulpUnit f = (2 : Rat) ^ (4 * ec - (f.mantissaBitsWithoutImplicit : Int)) := by
      rw [hpow4, ulpUnit, ← Rat.zpow_add (by decide), Int.sub_eq_add_neg]
    rw [h1]; exact Rat.le_trans (rat_zpow_mono hlo) (by rw [← h2]; exact hmul)
  · have hmul := Rat.mul_le_mul_of_nonneg_left
      (rat_pow_mono (by grind) ha_hi 4) (by decide : (0 : Rat) ≤ 16)
    have h1 : 16 * ((2 : Rat) ^ ea) ^ 4 = (2 : Rat) ^ (4 * ea + 4) := by
      rw [hpow4, show (16 : Rat) = (2 : Rat) ^ (4 : Int) by decide, ← Rat.zpow_add (by decide)]
      congr 1; omega
    exact Rat.le_trans (by rwa [h1] at hmul)
      (Rat.le_trans (rat_zpow_mono hhi) (two_pow_emax_le_maxFinite f))

/-- **IEEE 754 `F64` (`binary64`) Kahan Heron Corollary (`NondetFloat`, all 6 rounding modes)**:
For any `F64` sorted triangle `2^(-241) ≤ c ≤ b ≤ a ≤ 2^249` (`≈ 2.8e-73` to `9.0e+74`) with
`c ≥ a - b`, Kahan's Heron formula computes a nonnegative area accurate to `6 · 2^(-52)`
(`< 1.34 × 10^(-15)`) — even for extreme needle-like triangles! -/
theorem kahanHeron_F64_accurate
    {fa fb fc : F64} {a b c : Rat}
    (ha : fa.toRat? = some a) (hb : fb.toRat? = some b) (hc : fc.toRat? = some c)
    (hc_lo : (2 : Rat) ^ (-241 : Int) ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (ha_hi : a ≤ (2 : Rat) ^ (249 : Int)) :
    kahanHeron fa fb fc (fun area =>
      ∃ av : Rat, area.toRat? = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * (2 : Rat) ^ (-52 : Int)) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * (2 : Rat) ^ (-52 : Int)) ^ 2 * exactAreaSq a b c) :=
  let ⟨hc_pos, hmin_c, hmax_a⟩ :=
    format_range_bounds .binary64 (-241) 249 (by decide) (by decide) hc_lo (Rat.le_trans hcb hba) ha_hi
  kahanHeron_accurate (by decide) (by decide) (by decide) ha hb hc hc_pos hcb hba htri hmin_c hmax_a

/-- **IEEE 754 `F32` (`binary32`) Kahan Heron Corollary (`NondetFloat`, all 6 rounding modes)**:
For any `F32` sorted triangle `2^(-25) ≤ c ≤ b ≤ a ≤ 2^30` (`≈ 3.0e-8` to `1.07e+9`) with
`c ≥ a - b`, Kahan's Heron formula computes a nonnegative area accurate to `6 · 2^(-23)`
(`< 7.16 × 10^(-7)`) — even for extreme needle-like triangles! -/
theorem kahanHeron_F32_accurate
    {fa fb fc : F32} {a b c : Rat}
    (ha : fa.toRat? = some a) (hb : fb.toRat? = some b) (hc : fc.toRat? = some c)
    (hc_lo : (2 : Rat) ^ (-25 : Int) ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (ha_hi : a ≤ (2 : Rat) ^ (30 : Int)) :
    kahanHeron fa fb fc (fun area =>
      ∃ av : Rat, area.toRat? = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * (2 : Rat) ^ (-23 : Int)) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * (2 : Rat) ^ (-23 : Int)) ^ 2 * exactAreaSq a b c) :=
  let ⟨hc_pos, hmin_c, hmax_a⟩ :=
    format_range_bounds .binary32 (-25) 30 (by decide) (by decide) hc_lo (Rat.le_trans hcb hba) ha_hi
  kahanHeron_accurate (by decide) (by decide) (by decide) ha hb hc hc_pos hcb hba htri hmin_c hmax_a

/-- **Flush-Oblivious `F64` (`binary64`) Kahan Heron Corollary (`NondetNormalFloat`)**:
Same `6 · 2^(-52)` bound across all 6 rounding modes AND all DAZ/FTZ flushing states! -/
theorem kahanHeronNormal_F64_accurate
    {fa fb fc : F64} {a b c : Rat}
    (ha : fa.toNormalRat? = some a) (hb : fb.toNormalRat? = some b) (hc : fc.toNormalRat? = some c)
    (hc_lo : (2 : Rat) ^ (-241 : Int) ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (ha_hi : a ≤ (2 : Rat) ^ (249 : Int)) :
    kahanHeronNormal fa fb fc (fun area =>
      ∃ av : Rat, area.toNormalRat? = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * (2 : Rat) ^ (-52 : Int)) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * (2 : Rat) ^ (-52 : Int)) ^ 2 * exactAreaSq a b c) :=
  let ⟨hc_pos, hmin_c, hmax_a⟩ :=
    format_range_bounds .binary64 (-241) 249 (by decide) (by decide) hc_lo (Rat.le_trans hcb hba) ha_hi
  kahanHeronNormal_accurate (by decide) (by decide) (by decide) ha hb hc hc_pos hcb hba htri hmin_c hmax_a

/-- **Flush-Oblivious `F32` (`binary32`) Kahan Heron Corollary (`NondetNormalFloat`)**:
Same `6 · 2^(-23)` bound across all 6 rounding modes AND all DAZ/FTZ flushing states! -/
theorem kahanHeronNormal_F32_accurate
    {fa fb fc : F32} {a b c : Rat}
    (ha : fa.toNormalRat? = some a) (hb : fb.toNormalRat? = some b) (hc : fc.toNormalRat? = some c)
    (hc_lo : (2 : Rat) ^ (-25 : Int) ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (htri : a - b ≤ c)
    (ha_hi : a ≤ (2 : Rat) ^ (30 : Int)) :
    kahanHeronNormal fa fb fc (fun area =>
      ∃ av : Rat, area.toNormalRat? = some av ∧
        0 ≤ av ∧
        (av = 0 ↔ a = b + c) ∧
        (1 - 6 * (2 : Rat) ^ (-23 : Int)) ^ 2 * exactAreaSq a b c ≤ av * av ∧
        av * av ≤ (1 + 6 * (2 : Rat) ^ (-23 : Int)) ^ 2 * exactAreaSq a b c) :=
  let ⟨hc_pos, hmin_c, hmax_a⟩ :=
    format_range_bounds .binary32 (-25) 30 (by decide) (by decide) hc_lo (Rat.le_trans hcb hba) ha_hi
  kahanHeronNormal_accurate (by decide) (by decide) (by decide) ha hb hc hc_pos hcb hba htri hmin_c hmax_a

end KahanHeron
