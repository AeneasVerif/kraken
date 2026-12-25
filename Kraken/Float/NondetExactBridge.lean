/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactFloat.WP
public import Kraken.Float.ExactNormalFloat.WP
public import Kraken.Float.NondetExactFloat
public import Kraken.Float.NondetExactNormalFloat

/-!
# NondetExactBridge

Zero-dependency bridges connecting `ExactFloat`/`ExactNormalFloat` with bit-level `WP` models
`NondetExactFloat`/`NondetExactNormalFloat`, plus the strict lattice arrow
`NondetExactNormalFloat → NondetExactFloat`.
-/

@[expose] public section

namespace NondetExactBridge

open Float.Model UnpackedFloat
open NondetFloatCore (Bits Val Ideal WP havoc Representable NormalRep CmpPred)

/-! ## WP Lifts & Bit-Packing Constructors -/

/-- Lift a nontotal `ExactFloat.WP.WP` to `WP (Bits f)`. -/
def exactPartialToBitsWP {f : Format} (w : ExactFloat.WP.WP (ExactFloat f)) : WP (Bits f) :=
  fun Q => w (fun x => ∀ r : Bits f, r.toRat? = some x.val → Q r)

/-- Lift an `Option (ExactFloat f)` to a havoc `WP (Bits f)`. -/
def exactToBitsWP {f : Format} (o : Option (ExactFloat f)) : WP (Bits f) :=
  fun Q => match o with
    | some x => ∀ r : Bits f, r.toRat? = some x.val → Q r
    | none => ∀ r : Bits f, Q r

/-- Lift a nontotal `ExactNormalFloat.WP.WP` to `WP (Bits f)`. -/
def exactNormalPartialToBitsWP {f : Format} (w : ExactNormalFloat.WP.WP (ExactNormalFloat f)) :
    WP (Bits f) :=
  fun Q => w (fun x => ∀ r : Bits f, r.toNormalRat? = some x.val → Q r)

/-- Lift an `Option (ExactNormalFloat f)` to a havoc `WP (Bits f)`. -/
def exactNormalToBitsWP {f : Format} (o : Option (ExactNormalFloat f)) : WP (Bits f) :=
  fun Q => match o with
    | some x => ∀ r : Bits f, r.toNormalRat? = some x.val → Q r
    | none => ∀ r : Bits f, Q r

/-- Bounded truncating rational-to-`Option Int` conversion matching `toIntOpt`. -/
def exactToIntOpt (lo hi : Int) (q : Rat) : Option Int :=
  let t := ExactFloat.ratTrunc q
  if lo ≤ t ∧ t ≤ hi then some t else none

/-- Pack sign, exponent, and mantissa fields into `Bits f`. -/
def packBits (f : Format) (s : Bool) (e : BitVec f.exponentBits)
    (m : BitVec f.mantissaBitsWithoutImplicit) : Bits f :=
  ⟨packComponents f (if s then .negative else .positive) e m⟩

/-- Smallest positive subnormal bit pattern in format `f`. -/
def sub1 (f : Format) : Bits f :=
  packBits f false 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit 1)

/-- Signed smallest normal bit pattern in format `f`. -/
def minNormalBits (f : Format) (s : Bool) : Bits f :=
  packBits f s (BitVec.ofNat f.exponentBits 1) 0#_

/-- Largest positive subnormal magnitude `minNormal f - 2 ^ f.minExponent`. -/
def maxSubnormal (f : Format) : Rat :=
  NondetFloatCore.minNormal f - (2 : Rat) ^ f.minExponent

end NondetExactBridge

end

public section

namespace NondetExactBridge

open Float.Model (Format)
open NondetFloatCore (Bits Val Ideal WP havoc Representable NormalRep CmpPred
  emin emax minNormal maxFinite afterTinyBound ratTrunc IntRnd InRange qnan)

/-! ## Section 1: Format, Arithmetic & Bit-Decoder Primitives -/

section Arithmetic

theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)

theorem rat_zpow_strictMono {e1 e2 : Int} (h : e1 < e2) : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  have h1 : (1 : Rat) < (2 : Rat) ^ (k : Int) := by
    rw [Rat.zpow_natCast, ← Rat.natCast_ofNat (a := 2), ← Rat.natCast_pow]
    exact Rat.natCast_lt_natCast.mpr (Nat.one_lt_two_pow (by omega))
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  simpa using Rat.mul_lt_mul_of_pos_left h1 (rat_zpow_pos e1)

theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 :=
  if he : e1 = e2 then he ▸ Rat.le_refl else Rat.le_of_lt (rat_zpow_strictMono (by omega))

theorem rat_pow2_mul (k : Nat) (e : Int) :
    ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ ((k : Int) + e) := by
  rw [show ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k from Rat.natCast_pow 2 k,
      ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]

theorem neg_one_toNat (n : Nat) (hn : 0 < n) : (-1#n).toNat = 2 ^ n - 1 := by
  have := Nat.one_lt_two_pow (by omega : n ≠ 0)
  simp [BitVec.toNat_neg, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n)]

theorem signed_natAbs_mul (m : Int) (q : Rat) :
    (if decide (m < 0) then -((m.natAbs : Rat) * q) else (m.natAbs : Rat) * q) = (m : Rat) * q := by
  cases m with
  | ofNat n => simp [show ¬ ((n : Int) < 0) by omega, Rat.intCast_natCast]
  | negSucc n =>
    have hv : ((Int.negSucc n : Int) : Rat) = -((n + 1 : Nat) : Rat) := by
      rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_add]; rfl
    simp [hv, Rat.neg_mul]

theorem signed_nat_mul (s : Bool) (n : Nat) (q : Rat) :
    ((if s then -(n : Int) else (n : Int) : Int) : Rat) * q =
      if s then -((n : Rat) * q) else (n : Rat) * q := by
  cases s <;> simp [Rat.neg_mul, Rat.intCast_natCast]

end Arithmetic

section FormatBounds
variable (f : Format)

theorem minQExp_eq : ExactFloat.minQExp f = emin f - (f.mantissaBitsWithoutImplicit : Int) := by
  unfold ExactFloat.minQExp Format.minExponent emin Format.exponentBias Format.mantissaBits
  have : 1 ≤ 2 ^ (f.exponentBits - 1) := Nat.one_le_two_pow
  have : ((2 ^ (f.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (f.exponentBits - 1) := by simp
  omega

theorem minExponent_eq : f.minExponent = emin f - (f.mantissaBitsWithoutImplicit : Int) :=
  minQExp_eq f

theorem bias_pos : 1 ≤ f.exponentBias := by
  unfold Format.exponentBias
  have : 2 ≤ 2 ^ (f.exponentBits - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by have := f.he; omega : 1 ≤ f.exponentBits - 1)
  omega

theorem two_pow_expBits : 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  unfold Format.exponentBias
  have : 1 ≤ 2 ^ (f.exponentBits - 1) := Nat.one_le_two_pow
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := f.he; omega
  omega

theorem two_pow_mantBits : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
  simp [Format.mantissaBits, Nat.pow_add]

theorem minNormal_pos : (0 : Rat) < minNormal f := rat_zpow_pos _

theorem minNormal_le_one : minNormal f ≤ 1 := by
  have := bias_pos f
  simpa [minNormal, emin] using rat_zpow_mono (e1 := 1 - f.exponentBias) (e2 := 0) (by omega)

theorem one_lt_maxFinite : (1 : Rat) < maxFinite f := by
  have := bias_pos f; have := two_pow_mantBits f; have := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have h2 : ExactFloat.Representable f 2 :=
    ⟨(2 ^ f.mantissaBitsWithoutImplicit : Nat), 1 - f.mantissaBitsWithoutImplicit,
      by simp; omega, by rw [minQExp_eq]; unfold emin; omega, by unfold ExactFloat.maxQExp; omega,
      by rw [Rat.intCast_natCast, rat_pow2_mul,
          show (f.mantissaBitsWithoutImplicit : Int) + (1 - f.mantissaBitsWithoutImplicit) = 1 by omega]; decide⟩
  have : (2 : Rat).abs ≤ maxFinite f := ExactFloat.abs_le_maxFinite ⟨2, h2⟩
  have : (2 : Rat).abs = 2 := by decide
  grind

theorem maxSubnormal_lt_afterTinyBound : maxSubnormal f < afterTinyBound f := by
  unfold maxSubnormal afterTinyBound
  have := rat_zpow_strictMono (e1 := f.minExponent - 1) (e2 := f.minExponent) (by omega); grind

theorem afterTinyBound_lt_minNormal : afterTinyBound f < minNormal f := by
  unfold afterTinyBound; have := rat_zpow_pos (f.minExponent - 1); grind

theorem minSubnormal_le_maxSubnormal : (2 : Rat) ^ f.minExponent ≤ maxSubnormal f := by
  have := minExponent_eq f; have := f.hm
  have h1 : (2 : Rat) ^ (f.minExponent + 1) ≤ minNormal f := rat_zpow_mono (by omega)
  rw [Rat.zpow_add (by decide), Rat.zpow_one] at h1; unfold maxSubnormal; grind

theorem afterTinyBound_pos : (0 : Rat) < afterTinyBound f := by
  have := rat_zpow_pos f.minExponent; have := minSubnormal_le_maxSubnormal f
  have := maxSubnormal_lt_afterTinyBound f; grind

theorem minSubnormal_lt_afterTinyBound : (2 : Rat) ^ f.minExponent < afterTinyBound f := by
  have := minSubnormal_le_maxSubnormal f; have := maxSubnormal_lt_afterTinyBound f; grind

theorem minSubnormal_lt_minNormal : (2 : Rat) ^ f.minExponent < minNormal f := by
  have := minSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f; grind

theorem zero_exp_ne_neg_one : ((0#f.exponentBits) == -1#_) = false := by
  rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
  have := Nat.one_lt_two_pow (by have := f.he; omega : f.exponentBits ≠ 0); simp; omega

end FormatBounds

section Packing
open Float.Model UnpackedFloat

theorem packComponents_msb (f : Format) (sg : UnpackedFloat.Sign)
    (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) :
    (packComponents f sg e m).msb = (sg == .negative) := by
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  simp only [packComponents, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
    show ¬ (f.numBits - 1 < f.mantissaBitsWithoutImplicit) by omega,
    show ¬ (f.numBits - 1 - f.mantissaBitsWithoutImplicit < f.exponentBits) by omega,
    show f.numBits - 1 - f.mantissaBitsWithoutImplicit - f.exponentBits = 0 by omega, ↓reduceIte]
  cases sg <;> decide

theorem packBits_fields (f : Format) (s : Bool) (e : BitVec f.exponentBits)
    (m : BitVec f.mantissaBitsWithoutImplicit) :
    (packBits f s e m).sign = s ∧ (packBits f s e m).exp = e ∧ (packBits f s e m).mant = m :=
  ⟨by unfold packBits Bits.sign; rw [packComponents_msb]; cases s <;> rfl,
   unpackExponent_packComponents, unpackMantissa_packComponents⟩

theorem bits_ext_fields {f : Format} {a b : Bits f}
    (hs : a.sign = b.sign) (he : a.exp = b.exp) (hm : a.mant = b.mant) : a = b := by
  cases a; cases b; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  by_cases h1 : i < f.mantissaBitsWithoutImplicit
  · simpa [Bits.mant, unpackMantissa, BitVec.getLsbD_extractLsb', h1] using congrArg (·.getLsbD i) hm
  · by_cases h2 : i < f.mantissaBitsWithoutImplicit + f.exponentBits
    · simpa [Bits.exp, unpackExponent, BitVec.getLsbD_extractLsb',
        show i - f.mantissaBitsWithoutImplicit < f.exponentBits by omega,
        show f.mantissaBitsWithoutImplicit + (i - f.mantissaBitsWithoutImplicit) = i by omega] using
        congrArg (·.getLsbD (i - f.mantissaBitsWithoutImplicit)) he
    · rw [show i = f.numBits - 1 by omega]; simpa [Bits.sign, BitVec.msb_eq_getLsbD_last] using hs

theorem bits_inf_fields (f : Format) (s : Bool) :
    (Bits.inf f s).sign = s ∧ (Bits.inf f s).exp = -1#_ ∧ (Bits.inf f s).mant = 0#_ :=
  ⟨by unfold Bits.inf Bits.sign packedInfinity; rw [packComponents_msb]; cases s <;> rfl,
   unpackExponent_packComponents, unpackMantissa_packComponents⟩

end Packing

/-! ### `Bits` Decoder Properties -/

section BitsDecoder
variable {f : Format}

private def bitsMag (a : Bits f) : Rat :=
  if a.exp == 0#_ then (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
  else ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
    (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)

private theorem bitsMag_nonneg (a : Bits f) : 0 ≤ bitsMag a := by
  unfold bitsMag; split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))

private theorem bits_toRat?_iff_mag {a : Bits f} {q : Rat} :
    a.toRat? = some q ↔ (a.exp == -1#_) = false ∧ q = if a.sign then -bitsMag a else bitsMag a := by
  unfold Bits.toRat? Bits.val bitsMag
  cases h : (a.exp == -1#_)
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and, Option.some.injEq]; exact eq_comm
  · simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
    by_cases hm : (a.mant == 0#_) = true <;> simp [hm]

private theorem bitsMag_sub_lt {a : Bits f} (h : (a.exp == 0#_) = true) : bitsMag a < minNormal f := by
  simp only [bitsMag, h, ↓reduceIte]
  have hlt := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr a.mant.isLt) (rat_zpow_pos f.minExponent)
  rwa [rat_pow2_mul, show (f.mantissaBitsWithoutImplicit : Int) + f.minExponent = emin f by
    rw [minExponent_eq]; omega] at hlt

private theorem bitsMag_norm_bounds {a : Bits f} (h : (a.exp == 0#_) = false) :
    (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias) ≤ bitsMag a ∧
    bitsMag a < (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias + 1) := by
  let p := f.mantissaBitsWithoutImplicit; let e : Int := (a.exp.toNat : Int) - f.exponentBias
  simp only [bitsMag, h, Bool.false_eq_true, ↓reduceIte]
  have hpos := rat_zpow_pos (e - p)
  have hlo := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_add_right (2 ^ p) a.mant.toNat)) (Rat.le_of_lt hpos)
  have hhi := Rat.mul_lt_mul_of_pos_right
    (Rat.natCast_lt_natCast.mpr (show 2 ^ p + a.mant.toNat < 2 ^ (p + 1) by
      rw [Nat.pow_succ, Nat.mul_two]; have := a.mant.isLt; dsimp [p] at *; omega)) hpos
  rw [rat_pow2_mul, show (p : Int) + (e - p) = e by omega] at hlo
  rw [rat_pow2_mul, show ((p + 1 : Nat) : Int) + (e - p) = e + 1 by omega] at hhi
  exact ⟨hlo, hhi⟩

private theorem bitsMag_norm_ge_minNormal {a : Bits f} (h : (a.exp == 0#_) = false) :
    minNormal f ≤ bitsMag a := by
  have he : 1 ≤ a.exp.toNat := Nat.pos_of_ne_zero fun h0 => by simp [BitVec.toNat_eq, h0] at h
  have := (bitsMag_norm_bounds h).1
  have : minNormal f ≤ (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias) :=
    rat_zpow_mono (by unfold emin; omega)
  grind

end BitsDecoder

theorem packBits_ofNat_toRat? (f : Format) (s : Bool) {e m : Nat}
    (he : e < 2 ^ f.exponentBits - 1) (hm : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    (packBits f s (BitVec.ofNat f.exponentBits e) (BitVec.ofNat f.mantissaBitsWithoutImplicit m)).toRat? =
    some (let mag : Rat := if e = 0 then (m : Rat) * (2 : Rat) ^ f.minExponent
      else ((2 ^ f.mantissaBitsWithoutImplicit + m : Nat) : Rat) *
        (2 : Rat) ^ ((e : Int) - (f.exponentBias : Int) - (f.mantissaBitsWithoutImplicit : Int))
      if s then -mag else mag) := by
  have ⟨hs, hbe, hbm⟩ :=
    packBits_fields f s (BitVec.ofNat f.exponentBits e) (BitVec.ofNat f.mantissaBitsWithoutImplicit m)
  have hlt : e < 2 ^ f.exponentBits := by omega
  have hne : (BitVec.ofNat f.exponentBits e == -1#_) = false := by
    simp [BitVec.toNat_eq, Nat.mod_eq_of_lt hlt, neg_one_toNat f.exponentBits (by have := f.he; omega)]; omega
  have hz : (BitVec.ofNat f.exponentBits e == 0#_) = decide (e = 0) := by
    by_cases h0 : e = 0 <;> simp [h0, BitVec.toNat_eq, Nat.mod_eq_of_lt hlt]
  rw [bits_toRat?_iff_mag]; refine ⟨by rw [hbe]; exact hne, ?_⟩
  simp only [bitsMag, hs, hbe, hbm, hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm]
  by_cases h0 : e = 0 <;> simp [h0]

section ZeroInf
variable (f : Format) (s : Bool)

theorem bits_zero_fields :
    (Bits.zero f s).sign = s ∧ (Bits.zero f s).exp = 0#_ ∧ (Bits.zero f s).mant = 0#_ := by
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hz (start len : Nat) (h : start + len < f.numBits) :
      (Bits.zero f s).raw.extractLsb' start len = 0#_ := by
    ext i hi; cases s <;> simp [Bits.zero, Bits.signMask, BitVec.getLsbD_intMin]; omega
  refine ⟨?_, hz _ _ (by omega), hz _ _ (by omega)⟩
  cases s <;> simp [Bits.zero, Bits.signMask, Bits.sign, BitVec.msb_intMin, show 0 < f.numBits by omega]

theorem bits_val_zero : (Bits.zero f s).val = .fin s 0 := by simp [Bits.val, bits_zero_fields, zero_exp_ne_neg_one]
theorem bits_toRat?_zero : (Bits.zero f s).toRat? = some 0 := by simp [Bits.toRat?, bits_val_zero]
theorem bits_normVal?_zero : (Bits.zero f s).normVal? = some (.fin s 0) := by
  simp [Bits.normVal?, bits_zero_fields, zero_exp_ne_neg_one]
theorem bits_toNormalRat?_zero : (Bits.zero f s).toNormalRat? = some 0 := by
  simp [Bits.toNormalRat?, bits_normVal?_zero]
theorem bits_isSubnormal_zero : (Bits.zero f s).isSubnormal = false := by simp [Bits.isSubnormal, bits_zero_fields]
theorem bits_val_inf : (Bits.inf f s).val = .inf s := by simp [Bits.val, bits_inf_fields]
theorem bits_toRat?_inf : (Bits.inf f s).toRat? = none := by simp [Bits.toRat?, bits_val_inf]
theorem bits_normVal?_inf : (Bits.inf f s).normVal? = some (.inf s) := by simp [Bits.normVal?, bits_inf_fields]
theorem bits_toNormalRat?_inf : (Bits.inf f s).toNormalRat? = none := by simp [Bits.toNormalRat?, bits_normVal?_inf]
theorem bits_isSubnormal_inf : (Bits.inf f s).isSubnormal = false := by simp [Bits.isSubnormal, bits_inf_fields]

end ZeroInf

theorem exists_qnan (f : Format) : ∃ r : Bits f, r.isQNaN = true := by
  let m := BitVec.intMin f.mantissaBitsWithoutImplicit
  refine ⟨packBits f false (-1#_) m, ?_⟩
  have ⟨_, he, hm⟩ := packBits_fields f false (-1#_) m
  have hmsb : m.msb = true := by simp [m, BitVec.msb_intMin, f.hm]
  have hne : m ≠ 0#_ := fun h0 => by have := congrArg BitVec.msb h0; simp [hmsb] at this
  simp [Bits.isQNaN, Bits.isNaN, he, hm, hmsb, hne]

section BitsProps
variable {f : Format}

theorem bits_val_sign_eq {a : Bits f} {s : Bool} {q : Rat} (h : a.val = .fin s q) : a.sign = s := by
  unfold Bits.val at h; split at h <;> (try split at h) <;> simp_all

theorem bits_normVal?_eq_none_iff_isSubnormal (a : Bits f) :
    a.normVal? = none ↔ a.isSubnormal = true := by
  unfold Bits.normVal? Bits.isSubnormal
  have hne := zero_exp_ne_neg_one f
  cases h1 : (a.exp == -1#_) <;> cases h0 : (a.exp == 0#_) <;> cases hm : (a.mant == 0#_) <;>
    simp_all [bne]

theorem bits_normVal?_of_not_subnormal {a : Bits f} (h : a.isSubnormal = false) :
    a.normVal? = some a.val := by
  unfold Bits.isSubnormal at h; unfold Bits.normVal? Bits.val
  cases h1 : (a.exp == -1#_) <;> cases h0 : (a.exp == 0#_) <;> cases hm : (a.mant == 0#_) <;>
    simp_all [bne]

theorem bits_val_of_normVal?_eq_some {a : Bits f} {v : Val} (h : a.normVal? = some v) : a.val = v := by
  cases hs : a.isSubnormal
  · rw [bits_normVal?_of_not_subnormal hs] at h; exact Option.some.inj h
  · rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr hs] at h; cases h

theorem bits_normVal?_sign_eq {a : Bits f} {s : Bool} {q : Rat}
    (h : a.normVal? = some (.fin s q)) : a.sign = s :=
  bits_val_sign_eq (bits_val_of_normVal?_eq_some h)

theorem bits_isNaN_iff_val_eq_nan (a : Bits f) : a.isNaN = true ↔ a.val = .nan := by
  unfold Bits.isNaN Bits.val; split <;> (try split) <;> grind

section BitsRat
variable {a : Bits f} {q : Rat}

theorem bits_toRat?_eq_some_iff : a.toRat? = some q ↔ a.val = .fin a.sign q := by
  unfold Bits.toRat?; cases hv : a.val with
  | fin s x => rw [bits_val_sign_eq hv]; simp [eq_comm]
  | _ => simp

theorem bits_toNormalRat?_eq_some_iff_normVal? :
    a.toNormalRat? = some q ↔ a.normVal? = some (.fin a.sign q) := by
  unfold Bits.toNormalRat?; cases hv : a.normVal? with
  | none => simp
  | some v => cases v with
    | fin s x => rw [bits_normVal?_sign_eq hv]; simp [eq_comm]
    | _ => simp

theorem bits_isNaN_false_of_toRat? (h : a.toRat? = some q) : a.isNaN = false := by
  have := bits_toRat?_eq_some_iff.mp h
  rw [Bool.eq_false_iff, ne_eq, bits_isNaN_iff_val_eq_nan]; simp [this]

theorem bits_toNormalRat?_eq_some_imp_toRat? (h : a.toNormalRat? = some q) : a.toRat? = some q :=
  bits_toRat?_eq_some_iff.mpr (bits_val_of_normVal?_eq_some (bits_toNormalRat?_eq_some_iff_normVal?.mp h))

theorem bits_isSubnormal_false_of_toNormalRat? (h : a.toNormalRat? = some q) :
    a.isSubnormal = false := by
  cases hs : a.isSubnormal
  · rfl
  · have := bits_toNormalRat?_eq_some_iff_normVal?.mp h
    rw [(bits_normVal?_eq_none_iff_isSubnormal a).mpr hs] at this; cases this

theorem bits_isNaN_false_of_toNormalRat? (h : a.toNormalRat? = some q) : a.isNaN = false :=
  bits_isNaN_false_of_toRat? (bits_toNormalRat?_eq_some_imp_toRat? h)

theorem bits_toRat?_sign_bound (h : a.toRat? = some q) : if a.sign then q ≤ 0 else 0 ≤ q := by
  obtain ⟨_, rfl⟩ := bits_toRat?_iff_mag.mp h; have := bitsMag_nonneg a; cases a.sign <;> grind

theorem bits_sign_of_toRat?_pos (h : a.toRat? = some q) (hq : 0 < q) : a.sign = false := by
  have := bits_toRat?_sign_bound h; cases hs : a.sign <;> simp [hs] at this <;> grind

theorem bits_sign_of_toRat?_neg (h : a.toRat? = some q) (hq : q < 0) : a.sign = true := by
  have := bits_toRat?_sign_bound h; cases hs : a.sign <;> simp [hs] at this <;> grind

end BitsRat

theorem bits_subnormal_val_bounds {a : Bits f} (h : a.isSubnormal = true) :
    ∃ q : Rat, a.val = .fin a.sign q ∧ 0 < q.abs ∧ q.abs ≤ maxSubnormal f ∧
      (if a.sign then -minNormal f < q ∧ q < 0 else 0 < q ∧ q < minNormal f) := by
  obtain ⟨he0, hmne⟩ := Bool.and_eq_true_iff.mp h
  have he_ne : (a.exp == -1#_) = false := by rw [beq_iff_eq.mp he0]; exact zero_exp_ne_neg_one f
  have hm_pos : 0 < a.mant.toNat := Nat.pos_of_ne_zero fun h0 => by simp [BitVec.toNat_eq, h0] at hmne
  let m : Rat := (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
  have hm_ge : (0 : Rat) < m := Rat.mul_pos (Rat.natCast_lt_natCast.mpr hm_pos) (rat_zpow_pos _)
  have hm_le : m ≤ maxSubnormal f := by
    have hmul := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (show a.mant.toNat + 1 ≤ 2 ^ f.mantissaBitsWithoutImplicit from a.mant.isLt))
      (Rat.le_of_lt (rat_zpow_pos f.minExponent))
    rw [Rat.natCast_add, rat_pow2_mul, show (f.mantissaBitsWithoutImplicit : Int) + f.minExponent = emin f by
      rw [minExponent_eq]; omega] at hmul
    unfold maxSubnormal minNormal; grind
  have hm_lt : m < minNormal f := by
    have := maxSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f; grind
  refine ⟨if a.sign then -m else m, by simp [Bits.val, he_ne, he0, m], ?_, ?_, ?_⟩ <;>
    cases a.sign <;> simp [Rat.abs_of_nonneg (Rat.le_of_lt hm_ge), hm_ge, hm_le, hm_lt] <;> grind

section BitsNormal
variable {a : Bits f} {q : Rat}

theorem bits_normal_zero_or_ge_minNormal (h : a.toNormalRat? = some q) :
    q = 0 ∨ minNormal f ≤ q.abs := by
  have hns := bits_isSubnormal_false_of_toNormalRat? h
  obtain ⟨_, rfl⟩ := bits_toRat?_iff_mag.mp (bits_toNormalRat?_eq_some_imp_toRat? h)
  have hnn := bitsMag_nonneg a
  have habs : (if a.sign then -bitsMag a else bitsMag a).abs = bitsMag a := by
    cases a.sign <;> simp [Rat.abs_of_nonneg hnn]
  cases he0 : (a.exp == 0#_)
  · right; rw [habs]; exact bitsMag_norm_ge_minNormal he0
  · left; unfold Bits.isSubnormal at hns; simp [he0, bne] at hns; simp [bitsMag, he0, hns]

theorem bits_toNormalRat?_eq_some_iff_not_subnormal :
    a.toNormalRat? = some q ↔ a.isSubnormal = false ∧ a.toRat? = some q :=
  ⟨fun h => ⟨bits_isSubnormal_false_of_toNormalRat? h, bits_toNormalRat?_eq_some_imp_toRat? h⟩,
   fun ⟨hns, htr⟩ => bits_toNormalRat?_eq_some_iff_normVal?.mpr
     (by rw [bits_normVal?_of_not_subnormal hns, bits_toRat?_eq_some_iff.mp htr])⟩

theorem bits_toNormalRat?_eq_some_iff_bounds :
    a.toNormalRat? = some q ↔ a.toRat? = some q ∧ (q = 0 ∨ minNormal f ≤ q.abs) := by
  refine ⟨fun h => ⟨bits_toNormalRat?_eq_some_imp_toRat? h, bits_normal_zero_or_ge_minNormal h⟩,
    fun ⟨htr, hnorm⟩ => bits_toNormalRat?_eq_some_iff_not_subnormal.mpr ⟨?_, htr⟩⟩
  cases hs : a.isSubnormal
  · rfl
  · obtain ⟨q', hv', hpos, hle, _⟩ := bits_subnormal_val_bounds hs
    have := bits_toRat?_eq_some_iff.mp htr; rw [hv', Val.fin.injEq] at this
    have := maxSubnormal_lt_afterTinyBound f; have := afterTinyBound_lt_minNormal f
    rcases hnorm with rfl | hge <;> simp_all <;> grind

end BitsNormal

private theorem rat_mul_right_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel c hc] using congrArg (· * c⁻¹) h

theorem bits_toRat?_inj_of_ne_zero {r1 r2 : Bits f} {q : Rat}
    (hq : q ≠ 0) (h1 : r1.toRat? = some q) (h2 : r2.toRat? = some q) : r1 = r2 := by
  have hsign : r1.sign = r2.sign := by
    by_cases hneg : q < 0
    · rw [bits_sign_of_toRat?_neg h1 hneg, bits_sign_of_toRat?_neg h2 hneg]
    · rw [bits_sign_of_toRat?_pos h1 (by grind), bits_sign_of_toRat?_pos h2 (by grind)]
  obtain ⟨_, hq1⟩ := bits_toRat?_iff_mag.mp h1; obtain ⟨_, hq2⟩ := bits_toRat?_iff_mag.mp h2
  have hmag : bitsMag r1 = bitsMag r2 := by rw [hsign] at hq1; cases r2.sign <;> grind
  have hsub : ∀ {x y : Bits f}, (x.exp == 0#_) = true → (y.exp == 0#_) = false →
      bitsMag x = bitsMag y → False := fun hx hy _ => by
    have := bitsMag_sub_lt hx; have := bitsMag_norm_ge_minNormal hy; grind
  cases he1 : (r1.exp == 0#_) <;> cases he2 : (r2.exp == 0#_)
  · have hlt : ∀ {x y : Bits f}, (x.exp == 0#_) = false → (y.exp == 0#_) = false →
        bitsMag x = bitsMag y → x.exp.toNat < y.exp.toNat → False := fun {x y} hx hy _ hlt => by
      have ⟨_, hhi⟩ := bitsMag_norm_bounds hx; have ⟨hlo, _⟩ := bitsMag_norm_bounds hy
      have := rat_zpow_mono (e1 := (x.exp.toNat : Int) - f.exponentBias + 1)
        (e2 := (y.exp.toNat : Int) - f.exponentBias) (by omega); grind
    have hen : r1.exp.toNat = r2.exp.toNat :=
      Nat.le_antisymm (Nat.not_lt.mp (hlt he2 he1 hmag.symm)) (Nat.not_lt.mp (hlt he1 he2 hmag))
    simp only [bitsMag, he1, he2, Bool.false_eq_true, ↓reduceIte, hen] at hmag
    have hc := rat_mul_right_cancel (Rat.ne_of_gt (rat_zpow_pos _)) hmag
    exact bits_ext_fields hsign (BitVec.eq_of_toNat_eq hen)
      (BitVec.eq_of_toNat_eq (by have := Rat.natCast_inj.mp hc; omega))
  · exact (hsub he2 he1 hmag.symm).elim
  · exact (hsub he1 he2 hmag).elim
  · simp only [bitsMag, he1, he2, ↓reduceIte] at hmag
    have hc := rat_mul_right_cancel (Rat.ne_of_gt (rat_zpow_pos _)) hmag
    exact bits_ext_fields hsign ((beq_iff_eq.mp he1).trans (beq_iff_eq.mp he2).symm)
      (BitVec.eq_of_toNat_eq (Rat.natCast_inj.mp hc))

theorem bits_toNormalRat?_inj_of_ne_zero {r1 r2 : Bits f} {q : Rat}
    (hq : q ≠ 0) (h1 : r1.toNormalRat? = some q) (h2 : r2.toNormalRat? = some q) : r1 = r2 :=
  bits_toRat?_inj_of_ne_zero hq (bits_toNormalRat?_eq_some_imp_toRat? h1)
    (bits_toNormalRat?_eq_some_imp_toRat? h2)

/-! ### `Bits.flush`, `Bits.neg`, `Bits.abs`, `sub1`, `minNormalBits` -/

theorem bits_flush_false (a : Bits f) : a.flush false = a := by simp [Bits.flush]
theorem bits_flush_of_not_subnormal {a : Bits f} (h : a.isSubnormal = false) (d : Bool) :
    a.flush d = a := by simp [Bits.flush, h]
theorem bits_isSubnormal_flush_true (a : Bits f) : (a.flush true).isSubnormal = false := by
  unfold Bits.flush; cases hs : a.isSubnormal <;> simp [hs, bits_isSubnormal_zero]
theorem bits_val_flush_true (a : Bits f) :
    (a.flush true).val = a.normVal?.getD (.fin a.sign 0) := by
  unfold Bits.flush; cases hs : a.isSubnormal
  · simp [bits_normVal?_of_not_subnormal hs]
  · simp [(bits_normVal?_eq_none_iff_isSubnormal a).mpr hs, bits_val_zero]

private theorem extractLsb'_xor_intMin {w start len : Nat} (x : BitVec w) (h : start + len < w) :
    (x ^^^ BitVec.intMin w).extractLsb' start len = x.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_intMin, hi, show start + i + 1 ≠ w by omega]

private theorem extractLsb'_and_not_intMin {w start len : Nat} (x : BitVec w) (h : start + len < w) :
    (x &&& ~~~BitVec.intMin w).extractLsb' start len = x.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_intMin]
  simp [hi, show start + i < w by omega, show start + i + 1 ≠ w by omega]

theorem bits_neg_fields (a : Bits f) :
    a.neg.sign = !a.sign ∧ a.neg.exp = a.exp ∧ a.neg.mant = a.mant := by
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  exact ⟨by simp [Bits.neg, Bits.sign, Bits.signMask, BitVec.msb_xor, BitVec.msb_intMin,
              show 0 < f.numBits by omega],
    extractLsb'_xor_intMin a.raw (by omega), extractLsb'_xor_intMin a.raw (by omega)⟩

theorem bits_neg_isSubnormal (a : Bits f) : a.neg.isSubnormal = a.isSubnormal := by
  simp [Bits.isSubnormal, bits_neg_fields]

theorem bits_neg_toRat? {a : Bits f} {q : Rat} (h : a.toRat? = some q) : a.neg.toRat? = some (-q) := by
  obtain ⟨hs, he, hm⟩ := bits_neg_fields a; obtain ⟨hne, rfl⟩ := bits_toRat?_iff_mag.mp h
  rw [bits_toRat?_iff_mag]; refine ⟨by rw [he]; exact hne, ?_⟩
  simp only [bitsMag, hs, he, hm]; cases a.sign <;> simp

theorem bits_neg_toNormalRat? {a : Bits f} {q : Rat} (h : a.toNormalRat? = some q) :
    a.neg.toNormalRat? = some (-q) := by
  simp_all [bits_toNormalRat?_eq_some_iff_not_subnormal, bits_neg_isSubnormal, bits_neg_toRat?]

theorem bits_abs_fields (a : Bits f) :
    a.abs.sign = false ∧ a.abs.exp = a.exp ∧ a.abs.mant = a.mant := by
  have : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  exact ⟨by simp [Bits.abs, Bits.sign, Bits.signMask, BitVec.msb_and, BitVec.msb_not,
              BitVec.msb_intMin, show 0 < f.numBits by omega],
    extractLsb'_and_not_intMin a.raw (by omega), extractLsb'_and_not_intMin a.raw (by omega)⟩

theorem bits_abs_isSubnormal (a : Bits f) : a.abs.isSubnormal = a.isSubnormal := by
  simp [Bits.isSubnormal, bits_abs_fields]

theorem bits_abs_toRat? {a : Bits f} {q : Rat} (h : a.toRat? = some q) : a.abs.toRat? = some q.abs := by
  obtain ⟨hs, he, hm⟩ := bits_abs_fields a; obtain ⟨hne, rfl⟩ := bits_toRat?_iff_mag.mp h
  have hnn := bitsMag_nonneg a; rw [bits_toRat?_iff_mag]; refine ⟨by rw [he]; exact hne, ?_⟩
  simp only [hs, Bool.false_eq_true, ↓reduceIte, show bitsMag a.abs = bitsMag a by simp [bitsMag, he, hm]]
  cases a.sign <;> simp [Rat.abs_of_nonneg hnn]

theorem bits_abs_toNormalRat? {a : Bits f} {q : Rat} (h : a.toNormalRat? = some q) :
    a.abs.toNormalRat? = some q.abs := by
  simp_all [bits_toNormalRat?_eq_some_iff_not_subnormal, bits_abs_isSubnormal, bits_abs_toRat?]

end BitsProps

section Witnesses
variable (f : Format)

theorem sub1_toRat? : (sub1 f).toRat? = some ((2 : Rat) ^ f.minExponent) := by
  have h1 := Nat.one_lt_two_pow (by have := f.hm; omega : f.mantissaBitsWithoutImplicit ≠ 0)
  have h2 : 0 < 2 ^ f.exponentBits - 1 := by have := two_pow_expBits f; have := bias_pos f; omega
  simpa [sub1] using packBits_ofNat_toRat? f false (e := 0) (m := 1) h2 h1

theorem sub1_isSubnormal : (sub1 f).isSubnormal = true := by
  have h1 := Nat.one_lt_two_pow (by have := f.hm; omega : f.mantissaBitsWithoutImplicit ≠ 0)
  have ⟨_, he, hm⟩ := packBits_fields f false 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit 1)
  have hne : BitVec.ofNat f.mantissaBitsWithoutImplicit 1 ≠ 0#_ := fun h0 => by
    have := congrArg BitVec.toNat h0; simp [Nat.mod_eq_of_lt h1] at this
  simp [sub1, Bits.isSubnormal, he, hm, hne]

theorem sub1_toNormalRat? : (sub1 f).toNormalRat? = none := by
  simp [Bits.toNormalRat?, (bits_normVal?_eq_none_iff_isSubnormal (sub1 f)).mpr (sub1_isSubnormal f)]

theorem minNormalBits_toRat? (s : Bool) :
    (minNormalBits f s).toRat? = some (if s then -minNormal f else minNormal f) := by
  have h1 : 1 < 2 ^ f.exponentBits - 1 := by have := two_pow_expBits f; have := bias_pos f; omega
  have heq : (2 : Rat) ^ f.mantissaBitsWithoutImplicit *
      (2 : Rat) ^ (1 - (f.exponentBias : Int) - f.mantissaBitsWithoutImplicit) = minNormal f := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]; unfold minNormal emin; congr 1; omega
  simpa [minNormalBits, heq] using packBits_ofNat_toRat? f s (e := 1) (m := 0) h1 (Nat.two_pow_pos _)

theorem minNormalBits_toNormalRat? (s : Bool) :
    (minNormalBits f s).toNormalRat? = some (if s then -minNormal f else minNormal f) := by
  rw [bits_toNormalRat?_eq_some_iff_bounds]
  refine ⟨minNormalBits_toRat? f s, Or.inr ?_⟩
  cases s <;> simp [Rat.abs_of_nonneg (Rat.le_of_lt (minNormal_pos f)), Rat.abs_neg]

end Witnesses

theorem havoc_mono {α : Type} [Nonempty α] {w1 w2 : WP α} {Q : α → Prop}
    (h : w1 Q → w2 Q) : havoc w1 Q → havoc w2 Q := Or.imp_left h

theorem havoc_pure_iff {α : Type} [Nonempty α] (x : α) (Q : α → Prop) :
    havoc (fun P => P x) Q ↔ Q x := ⟨fun h => h.elim id (· x), Or.inl⟩

/-! ## Section 2: Representability Equivalences (`↔`) -/

/-- Full-finite representability equivalence (`ExactFloat.Representable ↔ Representable`). -/
theorem exact_representable_iff (f : Format) (q : Rat) :
    ExactFloat.Representable f q ↔ Representable f q := by
  let p := f.mantissaBitsWithoutImplicit
  have h2e := two_pow_expBits f; have h2p := two_pow_mantBits f
  have hmin := minQExp_eq f; unfold emin at hmin
  constructor
  · rintro ⟨m, e, hhi, he1, he2, rfl⟩
    unfold ExactFloat.maxQExp at he2
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨Bits.zero f false, by simpa using bits_toRat?_zero f false⟩
    · have hpos : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
      let shift := min (p - m.natAbs.log2) (e - ExactFloat.minQExp f).toNat
      let m' : Int := m * ((2 ^ shift : Nat) : Int); let e' : Int := e - shift
      rw [show (m : Rat) * (2 : Rat) ^ e = (m' : Rat) * (2 : Rat) ^ e' by
        dsimp only [m', e']; rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.mul_assoc, rat_pow2_mul,
          show (shift : Int) + (e - shift) = e by omega]]
      have hm'_abs : m'.natAbs = m.natAbs * 2 ^ shift := by simp [m', Int.natAbs_mul]
      have hm'_ub : m'.natAbs < 2 ^ (m.natAbs.log2 + 1 + shift) := by
        rw [hm'_abs, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt hpos).mp (Nat.lt_succ_self _)) (Nat.two_pow_pos _)
      have hlog : m.natAbs.log2 ≤ p := Decidable.byContradiction fun hgt => by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p + 1 ≤ m.natAbs.log2)
        have := Nat.log2_self_le hpos; unfold Format.mantissaBits at hhi; rw [Nat.add_comm] at hhi
        dsimp [p] at *; omega
      by_cases hc : p - m.natAbs.log2 ≤ (e - ExactFloat.minQExp f).toNat
      · have hsh : shift = p - m.natAbs.log2 := Nat.min_eq_left hc
        have hm'_lo : 2 ^ p ≤ m'.natAbs := by
          rw [hm'_abs, hsh, show 2 ^ p = 2 ^ m.natAbs.log2 * 2 ^ (p - m.natAbs.log2) by
            rw [← Nat.pow_add]; congr 1; omega]
          exact Nat.mul_le_mul_right _ (Nat.log2_self_le hpos)
        have hm'_hi : m'.natAbs < 2 ^ f.mantissaBits := by
          rwa [show m.natAbs.log2 + 1 + shift = f.mantissaBits by unfold Format.mantissaBits; omega] at hm'_ub
        let expNat := (e' + p + f.exponentBias).toNat
        refine ⟨_, (packBits_ofNat_toRat? f (decide (m' < 0)) (e := expNat) (m := m'.natAbs - 2 ^ p)
          (by dsimp [expNat, e', p] at *; omega) (by dsimp [p] at *; omega)).trans ?_⟩
        simp only [show expNat ≠ 0 by dsimp [expNat, e', shift, p] at *; omega, ↓reduceIte,
          show 2 ^ f.mantissaBitsWithoutImplicit + (m'.natAbs - 2 ^ p) = m'.natAbs by dsimp [p] at *; omega,
          show (expNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = e' by
            dsimp [expNat, e', shift, p] at *; omega,
          signed_natAbs_mul]
      · have hsh : shift = (e - ExactFloat.minQExp f).toNat := Nat.min_eq_right (by omega)
        have hm'_lt : m'.natAbs < 2 ^ p :=
          Nat.lt_of_lt_of_le hm'_ub (Nat.pow_le_pow_right (by decide) (by omega))
        refine ⟨_, (packBits_ofNat_toRat? f (decide (m' < 0)) (e := 0) (m := m'.natAbs)
          (by have := bias_pos f; omega) hm'_lt).trans ?_⟩
        simp only [↓reduceIte, show f.minExponent = e' by dsimp [e']; unfold ExactFloat.minQExp at *; omega,
          signed_natAbs_mul]
  · rintro ⟨a, ha⟩
    obtain ⟨he_ne, rfl⟩ := bits_toRat?_iff_mag.mp ha
    let sig := if a.exp == 0#_ then a.mant.toNat else 2 ^ p + a.mant.toNat
    let e : Int := if a.exp == 0#_ then ExactFloat.minQExp f else (a.exp.toNat : Int) - f.exponentBias - p
    have hexp_le : a.exp.toNat ≤ 2 * f.exponentBias := by
      have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := fun h =>
        (beq_eq_false_iff_ne.mp he_ne)
          (BitVec.eq_of_toNat_eq (h.trans (neg_one_toNat _ (by have := f.he; omega)).symm))
      have := a.exp.isLt; omega
    refine ⟨if a.sign then -(sig : Int) else sig, e, ?_, ?_, ?_, ?_⟩
    · have : (if a.sign then -(sig : Int) else sig).natAbs = sig := by cases a.sign <;> simp
      rw [this]; dsimp [sig, p]; have := a.mant.isLt; split <;> omega
    · dsimp [e]; split
      · exact Int.le_refl _
      · rename_i h0
        have : 1 ≤ a.exp.toNat := Nat.pos_of_ne_zero fun hz => h0 (by simp [BitVec.toNat_eq, hz])
        omega
    · dsimp [e]; unfold ExactFloat.maxQExp; have := bias_pos f; split <;> omega
    · rw [signed_nat_mul]; dsimp only [bitsMag, sig, e, p]; cases a.exp == 0#_ <;> simp [ExactFloat.minQExp]

/-- Normal-or-zero representability characterization. -/
theorem normalRep_iff (f : Format) (q : Rat) :
    NormalRep f q ↔ Representable f q ∧ (q = 0 ∨ minNormal f ≤ q.abs) :=
  ⟨fun ⟨a, ha⟩ => let ⟨htr, hn⟩ := bits_toNormalRat?_eq_some_iff_bounds.mp ha; ⟨⟨a, htr⟩, hn⟩,
   fun ⟨⟨a, htr⟩, hn⟩ => ⟨a, bits_toNormalRat?_eq_some_iff_bounds.mpr ⟨htr, hn⟩⟩⟩

/-- Normal-or-zero representability equivalence (`ExactNormalFloat.Representable ↔ NormalRep`). -/
theorem exactNormal_representable_iff (f : Format) (q : Rat) :
    ExactNormalFloat.Representable f q ↔ NormalRep f q := by
  rw [ExactNormalFloat.Representable, exact_representable_iff, normalRep_iff]; rfl

theorem normalRep_imp_representable {f : Format} {q : Rat} (h : NormalRep f q) : Representable f q :=
  (normalRep_iff f q).mp h |>.1

theorem representable_abs_le_maxFinite {f : Format} {q : Rat} (h : Representable f q) :
    q.abs ≤ maxFinite f := ExactFloat.abs_le_maxFinite ⟨q, (exact_representable_iff f q).mpr h⟩

section RepWitnesses
variable (f : Format)

theorem normalRep_zero : NormalRep f 0 := ⟨Bits.zero f false, bits_toNormalRat?_zero f false⟩
theorem representable_zero : Representable f 0 := normalRep_imp_representable (normalRep_zero f)

section SignedWitnesses
variable (s : Bool)

theorem normalRep_minNormal : NormalRep f (if s then -minNormal f else minNormal f) :=
  ⟨minNormalBits f s, minNormalBits_toNormalRat? f s⟩
theorem representable_minNormal : Representable f (if s then -minNormal f else minNormal f) :=
  normalRep_imp_representable (normalRep_minNormal f s)

theorem normalRep_maxFinite : NormalRep f (if s then -maxFinite f else maxFinite f) := by
  refine (exactNormal_representable_iff f _).mp ⟨?_, Or.inr ?_⟩
  · refine ⟨if s then -((2 ^ f.mantissaBits - 1 : Nat) : Int) else (2 ^ f.mantissaBits - 1 : Nat),
      ExactFloat.maxQExp f,
      by have := Nat.two_pow_pos f.mantissaBits; cases s <;> simp <;> omega,
      by rw [minQExp_eq]; unfold ExactFloat.maxQExp emin; have := bias_pos f; omega,
      Int.le_refl _, by rw [signed_nat_mul]; rfl⟩
  · have := minNormal_le_one f; have := one_lt_maxFinite f
    change minNormal f ≤ (if s then -maxFinite f else maxFinite f).abs
    cases s <;> grind [Rat.abs]

theorem representable_maxFinite : Representable f (if s then -maxFinite f else maxFinite f) :=
  normalRep_imp_representable (normalRep_maxFinite f s)

end SignedWitnesses
end RepWitnesses

/-- On any `NormalRep f q` value, `toNormalRat? = some q` and `toRat? = some q` coincide. -/
theorem toNormalRat?_iff_toRat?_of_normalRep {f : Format} {q : Rat} (h : NormalRep f q) (r : Bits f) :
    r.toNormalRat? = some q ↔ r.toRat? = some q := by
  rw [bits_toNormalRat?_eq_some_iff_bounds]
  exact ⟨And.left, fun hr => ⟨hr, (normalRep_iff f q).mp h |>.2⟩⟩

/-! ## Sections 3 & 4: Bi-Directional Exact ↔ Nondet Bridges (ALL 18 Ops, Partial & Havoc) -/

private theorem exact_havoc_iff {f : Format} {w : WP (Bits f)} {o : Option (ExactFloat f)}
    {Q : Bits f → Prop} (h : w Q ↔ exactPartialToBitsWP (ExactFloat.WP.ofOption o) Q) :
    havoc w Q ↔ exactToBitsWP o Q := by
  cases o <;> simp_all [havoc, exactToBitsWP, exactPartialToBitsWP, ExactFloat.WP.ofOption]

private theorem exactNormal_havoc_iff {f : Format} {w : WP (Bits f)} {o : Option (ExactNormalFloat f)}
    {Q : Bits f → Prop} (h : w Q ↔ exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption o) Q) :
    havoc w Q ↔ exactNormalToBitsWP o Q := by
  cases o <;> simp_all [havoc, exactNormalToBitsWP, exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption]

private theorem havoc_of_iff_pure {α : Type} [Nonempty α] {w : WP α} {x : α} {Q : α → Prop}
    (h : w Q ↔ Q x) : havoc w Q ↔ Q x := by
  unfold havoc; rw [h]; exact ⟨fun p => p.elim id (· x), Or.inl⟩

private theorem havoc_ofOption_iff {α : Type} [Nonempty α] {w : WP α} {o : Option α} {Q : α → Prop}
    (h : w Q ↔ ExactFloat.WP.ofOption o Q) : havoc w Q ↔ ExactFloat.WP.ofOptionHavoc o Q := by
  cases o <;> simp_all [havoc, ExactFloat.WP.ofOption, ExactFloat.WP.ofOptionHavoc]

private theorem havoc_ofOptionNormal_iff {α : Type} [Nonempty α] {w : WP α} {o : Option α}
    {Q : α → Prop} (h : w Q ↔ ExactNormalFloat.WP.ofOption o Q) :
    havoc w Q ↔ ExactNormalFloat.WP.ofOptionHavoc o Q := by
  cases o <;> simp_all [havoc, ExactNormalFloat.WP.ofOption, ExactNormalFloat.WP.ofOptionHavoc]

private theorem pure_iff_pred {f : Format} {X : Type} {val : X → Rat} {dec : Bits f → Option Rat}
    (ext : ∀ {x y : X}, val x = val y → x = y) {r : Bits f} {y : X}
    (hr : dec r = some (val y)) (P : X → Prop) :
    (∃ x : X, dec r = some (val x) ∧ P x) ↔ P y :=
  ⟨fun ⟨_, hx, hP⟩ => ext (Option.some.inj (hr.symm.trans hx)).symm ▸ hP, fun hP => ⟨y, hr, hP⟩⟩

private theorem pure_iff_of_ext {f : Format} {dec : Bits f → Option Rat} {r : Bits f} {q : Rat}
    (hr : dec r = some q) {Q : Bits f → Prop}
    (hext : ∀ r1 r2 : Bits f, dec r1 = dec r2 → (Q r1 ↔ Q r2)) :
    Q r ↔ ∀ r' : Bits f, dec r' = some q → Q r' :=
  ⟨fun hQ r' hr' => (hext r r' (hr.trans hr'.symm)).mp hQ, fun hQ => hQ r hr⟩

private theorem pure_iff_of_ne_zero {f : Format} {dec : Bits f → Option Rat}
    (inj : ∀ {r1 r2 : Bits f} {q : Rat}, q ≠ 0 → dec r1 = some q → dec r2 = some q → r1 = r2)
    {r : Bits f} {q : Rat} (hr : dec r = some q) (hne : q ≠ 0) {Q : Bits f → Prop} :
    Q r ↔ ∀ r' : Bits f, dec r' = some q → Q r' :=
  ⟨fun hQ _ hr' => inj hne hr' hr ▸ hQ, fun hQ => hQ r hr⟩

private theorem lift2_total_iff {f : Format} {dec : Bits f → Option Rat} {rep : Rat → Prop}
    {ba bb : Bits f} {qa qb q : Rat} {op : Rat → Rat → Rat}
    (ha : dec ba = some qa) (hb : dec bb = some qb) (hop : op qa qb = q) (hrep : rep q)
    (Q : Bits f → Prop) :
    (∃ xa xb, dec ba = some xa ∧ dec bb = some xb ∧ rep (op xa xb) ∧
      ∀ r, dec r = some (op xa xb) → Q r) ↔ ∀ r, dec r = some q → Q r := by
  simp only [ha, hb, Option.some.injEq, exists_and_left, exists_eq_left', hop]
  exact ⟨And.right, fun hQ => ⟨hrep, hQ⟩⟩

/-- Emit the 7-theorem bridge suite (`imp`, `iff_pred`, `iff_of_ext`, `iff_of_ne_zero` + `havoc`)
for a bit-exact sign op (`neg` or `abs`). -/
local macro "exact_sign_suite"
    tImp:ident tPred:ident hPred:ident tExt:ident hExt:ident tNz:ident hNz:ident
    f:ident a:ident ba:ident ha:ident X:ident dec:ident op:ident exVal:term "," bVal:term ","
    extL:ident injL:ident partL:ident havL:ident ofOpt:ident havB:ident
    hDec:term "," hNzP:term : command =>
  `(theorem $tImp (Q : Bits $f → Prop) : $partL ($ofOpt (some ($exVal))) Q → $op $ba Q :=
      fun hQ => hQ ($bVal) $hDec
    theorem $tPred (P : $X $f → Prop) :
        $op $ba (fun r => ∃ x : $X $f, $dec r = some x.val ∧ P x) ↔ P ($exVal) :=
      pure_iff_pred $extL $hDec P
    theorem $hPred (P : $X $f → Prop) :
        havoc ($op $ba) (fun r => ∃ x : $X $f, $dec r = some x.val ∧ P x) ↔ P ($exVal) :=
      (havoc_pure_iff _ _).trans ($tPred $a $ba $ha P)
    theorem $tExt (Q : Bits $f → Prop)
        (hext : ∀ r1 r2 : Bits $f, $dec r1 = $dec r2 → (Q r1 ↔ Q r2)) :
        $op $ba Q ↔ $partL ($ofOpt (some ($exVal))) Q := pure_iff_of_ext $hDec hext
    theorem $hExt (Q : Bits $f → Prop)
        (hext : ∀ r1 r2 : Bits $f, $dec r1 = $dec r2 → (Q r1 ↔ Q r2)) :
        havoc ($op $ba) Q ↔ $havL (some ($exVal)) Q := $havB ($tExt $a $ba $ha Q hext)
    theorem $tNz (hne : ($a).val ≠ 0) (Q : Bits $f → Prop) :
        $op $ba Q ↔ $partL ($ofOpt (some ($exVal))) Q := pure_iff_of_ne_zero $injL $hDec $hNzP
    theorem $hNz (hne : ($a).val ≠ 0) (Q : Bits $f → Prop) :
        havoc ($op $ba) Q ↔ $havL (some ($exVal)) Q := $havB ($tNz $a $ba $ha hne Q))

/-- Emit paired base and `havoc` bit-op exact-bridge theorems. -/
local macro "exact_bits_pair" base:ident hav:ident partL:ident havL:ident ofOpt:ident havB:ident
    "(" lhs:term ")" "(" rhs:term ")" "[" args:ident* "]" Q:ident ":=" prf:term : command =>
  `(theorem $base : $lhs $Q ↔ $partL ($ofOpt ($rhs)) $Q := $prf
    theorem $hav : havoc ($lhs) $Q ↔ $havL ($rhs) $Q := $havB ($base $args* $Q))

/-- Emit the complete 52-theorem bi-directional exact ↔ nondet bridge suite for a model pair. -/
local macro "exact_model_bridge"
    X:ident dec:ident partL:ident havL:ident havB:ident havOB:ident
    repIff:ident inj:ident negD:ident absD:ident
    nPin:ident nLift2:ident nOfRat:ident nOfInt:ident nAdd:ident nSub:ident nMul:ident nNmul:ident
    nDiv:ident nFma:ident nSqrt:ident nCvt:ident nNeg:ident nAbs:ident nMin:ident nMax:ident
    nCmp:ident nPred:ident nToI:ident nToIT:ident nToIO:ident
    xOfRat:ident xOfInt:ident xNone:ident xSome:ident xVAbs:ident xExt:ident
    xOpt:ident xHav:ident xSqrtI:ident xToII:ident xToITI:ident xToIW:ident
    "{"
    tOfRat:ident hOfRat:ident tOfInt:ident hOfInt:ident
    tAdd:ident hAdd:ident tSub:ident hSub:ident tMul:ident hMul:ident tNmul:ident hNmul:ident
    tDiv:ident hDiv:ident tMin:ident hMin:ident tMax:ident hMax:ident
    tCmp:ident hCmp:ident tPred:ident hPred:ident
    tFma:ident hFma:ident tCvt:ident hCvt:ident tSqrt:ident hSqrt:ident
    negImp:ident negPred:ident hNegPred:ident negExt:ident hNegExt:ident negNz:ident hNegNz:ident
    absImp:ident absPred:ident hAbsPred:ident absExt:ident hAbsExt:ident absNz:ident hAbsNz:ident
    tToI:ident hToI:ident tToIT:ident hToIT:ident tToIO:ident hToIO:ident
    "}" : command =>
  `(section
    private theorem pin_bridge {f : Format} (q : Rat) (Q : Bits f → Prop) :
        $nPin f q Q ↔ $partL ($xOpt ($xOfRat f q)) Q := by
      unfold $nPin $partL $xOpt
      cases h : $xOfRat f q with
      | none => exact ⟨fun ⟨hr, _⟩ => ($xNone).mp h (($repIff f q).mpr hr), False.elim⟩
      | some x =>
        have hxq := ($xSome).mp h; dsimp only; rw [hxq]
        exact ⟨fun ⟨_, hQ⟩ => hQ, fun hQ => ⟨($repIff f q).mp (hxq ▸ x.exact), hQ⟩⟩

    section
    variable {f : Format} (q : Rat) (n : Int) (Q : Bits f → Prop)
    exact_bits_pair $tOfRat $hOfRat $partL $havL $xOpt $havB
      ($nOfRat (f := f) q) ($xOfRat f q) [q] Q := pin_bridge q Q
    exact_bits_pair $tOfInt $hOfInt $partL $havL $xOpt $havB
      ($nOfInt (f := f) n) ($xOfInt f n) [n] Q := $tOfRat n Q
    end

    section
    variable {f : Format} (p : CmpPred) (a b : $X f) (ba bb : Bits f)
    variable (ha : $dec ba = some a.val) (hb : $dec bb = some b.val)
    include ha hb

    section
    variable (Q : Bits f → Prop)
    exact_bits_pair $tAdd $hAdd $partL $havL $xOpt $havB ($nAdd ba bb) (a.add b) [a b ba bb ha hb] Q := by
      unfold $nAdd $nLift2; simp [ha, hb]; exact pin_bridge _ Q
    exact_bits_pair $tSub $hSub $partL $havL $xOpt $havB ($nSub ba bb) (a.sub b) [a b ba bb ha hb] Q := by
      have hsub : a.sub b = a.add b.neg := congrArg ($xOfRat f) (Rat.sub_eq_add_neg _ _)
      rw [hsub]; exact $tAdd a b.neg ba bb.neg ha ($negD hb) Q
    exact_bits_pair $tMul $hMul $partL $havL $xOpt $havB ($nMul ba bb) (a.mul b) [a b ba bb ha hb] Q := by
      unfold $nMul $nLift2; simp [ha, hb]; exact pin_bridge _ Q
    exact_bits_pair $tNmul $hNmul $partL $havL $xOpt $havB ($nNmul ba bb) (a.neg.mul b) [a b ba bb ha hb] Q :=
      $tMul a.neg b ba.neg bb ($negD ha) hb Q
    exact_bits_pair $tDiv $hDiv $partL $havL $xOpt $havB ($nDiv ba bb) (a.div b) [a b ba bb ha hb] Q := by
      unfold $nDiv; rw [ha, hb]
      change _ ↔ $partL ($xOpt (if b.val = 0 then none else $xOfRat f (a.val / b.val))) Q
      by_cases hb0 : b.val = 0
      · unfold $partL $xOpt; simp [hb0]
      · simp [hb0, pin_bridge]
    exact_bits_pair $tMin $hMin $partL $havL $xOpt $havB ($nMin ba bb) (some (a.min b)) [a b ba bb ha hb] Q :=
      lift2_total_iff ha hb (by change _ = (if a.val ≤ b.val then a else b).val; split <;> rfl)
        (($repIff f _).mp (a.min b).exact) Q
    exact_bits_pair $tMax $hMax $partL $havL $xOpt $havB ($nMax ba bb) (some (a.max b)) [a b ba bb ha hb] Q :=
      lift2_total_iff ha hb (by change _ = (if a.val ≤ b.val then b else a).val; split <;> rfl)
        (($repIff f _).mp (a.max b).exact) Q
    end

    theorem $tCmp (Q : Option Ordering → Prop) : $nCmp ba bb Q ↔ Q (some (a.compare b)) := by
      unfold $nCmp; simp [ha, hb]; rfl
    theorem $hCmp (Q : Option Ordering → Prop) : havoc ($nCmp ba bb) Q ↔ Q (some (a.compare b)) :=
      havoc_of_iff_pure ($tCmp a b ba bb ha hb Q)
    theorem $tPred (Q : Bool → Prop) : $nPred p ba bb Q ↔ Q (p.holds (some (a.compare b))) :=
      $tCmp a b ba bb ha hb _
    theorem $hPred (Q : Bool → Prop) : havoc ($nPred p ba bb) Q ↔ Q (p.holds (some (a.compare b))) :=
      havoc_of_iff_pure ($tPred p a b ba bb ha hb Q)
    end

    section
    variable {f : Format} (a b c : $X f) (ba bb bc : Bits f)
    variable (ha : $dec ba = some a.val) (hb : $dec bb = some b.val) (hc : $dec bc = some c.val)
    variable (Q : Bits f → Prop)
    include ha hb hc
    exact_bits_pair $tFma $hFma $partL $havL $xOpt $havB
      ($nFma ba bb bc) (a.fma b c) [a b c ba bb bc ha hb hc] Q := by
      unfold $nFma; simp [ha, hb, hc]; exact pin_bridge _ Q
    end

    section
    variable {src dst : Format} (a : $X src) (ba : Bits src) (ha : $dec ba = some a.val) (Q : Bits dst → Prop)
    include ha
    exact_bits_pair $tCvt $hCvt $partL $havL $xOpt $havB ($nCvt ba) (a.convert dst) [a ba ha] Q := by
      unfold $nCvt; simp [ha]; exact pin_bridge _ Q
    end

    section
    variable {f : Format} (a : $X f) (ba : Bits f) (ha : $dec ba = some a.val)
    include ha

    section
    variable (Q : Bits f → Prop)
    exact_bits_pair $tSqrt $hSqrt $partL $havL $xOpt $havB ($nSqrt ba) (a.sqrt) [a ba ha] Q := by
      unfold $nSqrt $partL; rw [ha, ← $xSqrtI]; unfold $nPin
      simp only [Option.some.injEq, exists_and_left, exists_eq_left']
      exact ⟨fun ⟨r, hr0, hsq, hrep, hQ⟩ => ⟨⟨r, ($repIff f r).mpr hrep⟩, hr0, hsq, hQ⟩,
        fun ⟨r, hr0, hsq, hQ⟩ => ⟨r.val, hr0, hsq, ($repIff f r.val).mp r.exact, hQ⟩⟩
    end

    exact_sign_suite $negImp $negPred $hNegPred $negExt $hNegExt $negNz $hNegNz
      f a ba ha $X $dec $nNeg a.neg, ba.neg, $xExt $inj $partL $havL $xOpt $havB
      ($negD ha), (by grind)
    exact_sign_suite $absImp $absPred $hAbsPred $absExt $hAbsExt $absNz $hAbsNz
      f a ba ha $X $dec $nAbs a.abs, ba.abs, $xExt $inj $partL $havL $xOpt $havB
      (by rw [$xVAbs:term]; exact $absD ha), (by rw [$xVAbs:term]; grind [Rat.abs])
    end

    section
    variable {f : Format} (signed : Bool) (w : Nat) (lo hi : Int)
    variable (a : $X f) (ba : Bits f) (ha : $dec ba = some a.val)
    include ha

    theorem $tToI (Q : BitVec w → Prop) : $nToI signed w ba Q ↔ $xOpt (a.toInt? signed w) Q := by
      rw [← $xToII]; unfold $nToI $xToIW; simp [ha, eq_comm]; rfl
    theorem $hToI (Q : BitVec w → Prop) : havoc ($nToI signed w ba) Q ↔ $xHav (a.toInt? signed w) Q :=
      $havOB ($tToI signed w a ba ha Q)
    theorem $tToIT (Q : BitVec w → Prop) : $nToIT signed w ba Q ↔ $xOpt (a.toIntTrunc? signed w) Q := by
      rw [← $xToITI]; unfold $nToIT; simp [ha]; rfl
    theorem $hToIT (Q : BitVec w → Prop) : havoc ($nToIT signed w ba) Q ↔ $xHav (a.toIntTrunc? signed w) Q :=
      $havOB ($tToIT signed w a ba ha Q)
    theorem $tToIO (Q : Option Int → Prop) : $nToIO lo hi ba Q ↔ Q (exactToIntOpt lo hi a.val) := by
      unfold $nToIO exactToIntOpt; simp [ha]; rfl
    theorem $hToIO (Q : Option Int → Prop) : havoc ($nToIO lo hi ba) Q ↔ Q (exactToIntOpt lo hi a.val) :=
      havoc_of_iff_pure ($tToIO lo hi a ba ha Q)
    end
   end)

section ExactBridge
open NondetExactFloat hiding min max compare
open ExactFloat (ofRat? ofInt? ofRat?_eq_none_iff ofRat?_eq_some_iff val_abs ext)
open ExactFloat.WP (ofOption ofOptionHavoc sqrt_iff_ofOption toInt_iff_ofOption toIntTrunc_iff_ofOption)

exact_model_bridge
  ExactFloat Bits.toRat? exactPartialToBitsWP exactToBitsWP exact_havoc_iff havoc_ofOption_iff
  exact_representable_iff bits_toRat?_inj_of_ne_zero bits_neg_toRat? bits_abs_toRat?
  pin lift2 ofRat ofInt add sub mul nmul div fma sqrt convert neg abs
  NondetExactFloat.min NondetExactFloat.max NondetExactFloat.compare cmpPred toInt toIntTrunc toIntOpt
  ofRat? ofInt? ofRat?_eq_none_iff ofRat?_eq_some_iff val_abs ext
  ofOption ofOptionHavoc sqrt_iff_ofOption toInt_iff_ofOption toIntTrunc_iff_ofOption ExactFloat.WP.toInt
  { exact_ofRat_iff havoc_exact_ofRat_iff exact_ofInt_iff havoc_exact_ofInt_iff
    exact_add_iff havoc_exact_add_iff exact_sub_iff havoc_exact_sub_iff
    exact_mul_iff havoc_exact_mul_iff exact_nmul_iff havoc_exact_nmul_iff
    exact_div_iff havoc_exact_div_iff exact_min_iff havoc_exact_min_iff exact_max_iff havoc_exact_max_iff
    exact_compare_iff havoc_exact_compare_iff exact_cmpPred_iff havoc_exact_cmpPred_iff
    exact_fma_iff havoc_exact_fma_iff exact_convert_iff havoc_exact_convert_iff
    exact_sqrt_iff havoc_exact_sqrt_iff
    exact_neg_imp exact_neg_iff_pred havoc_exact_neg_iff_pred
    exact_neg_iff_of_ext havoc_exact_neg_iff_of_ext exact_neg_iff_of_ne_zero havoc_exact_neg_iff_of_ne_zero
    exact_abs_imp exact_abs_iff_pred havoc_exact_abs_iff_pred
    exact_abs_iff_of_ext havoc_exact_abs_iff_of_ext exact_abs_iff_of_ne_zero havoc_exact_abs_iff_of_ne_zero
    exact_toInt_iff havoc_exact_toInt_iff exact_toIntTrunc_iff havoc_exact_toIntTrunc_iff
    exact_toIntOpt_iff havoc_exact_toIntOpt_iff }

end ExactBridge

section ExactNormalBridge
open NondetExactNormalFloat hiding min max compare
open ExactNormalFloat (ofRat? ofInt? ofRat?_eq_none_iff ofRat?_eq_some_iff val_abs ext)
open ExactNormalFloat.WP (ofOption ofOptionHavoc sqrt_iff_ofOption toInt_iff_ofOption toIntTrunc_iff_ofOption)

exact_model_bridge
  ExactNormalFloat Bits.toNormalRat? exactNormalPartialToBitsWP exactNormalToBitsWP
  exactNormal_havoc_iff havoc_ofOptionNormal_iff
  exactNormal_representable_iff bits_toNormalRat?_inj_of_ne_zero bits_neg_toNormalRat? bits_abs_toNormalRat?
  pin lift2 ofRat ofInt add sub mul nmul div fma sqrt convert neg abs
  NondetExactNormalFloat.min NondetExactNormalFloat.max NondetExactNormalFloat.compare
  cmpPred toInt toIntTrunc toIntOpt
  ofRat? ofInt? ofRat?_eq_none_iff ofRat?_eq_some_iff val_abs ext
  ofOption ofOptionHavoc sqrt_iff_ofOption toInt_iff_ofOption toIntTrunc_iff_ofOption ExactNormalFloat.WP.toInt
  { exactNormal_ofRat_iff havoc_exactNormal_ofRat_iff exactNormal_ofInt_iff havoc_exactNormal_ofInt_iff
    exactNormal_add_iff havoc_exactNormal_add_iff exactNormal_sub_iff havoc_exactNormal_sub_iff
    exactNormal_mul_iff havoc_exactNormal_mul_iff exactNormal_nmul_iff havoc_exactNormal_nmul_iff
    exactNormal_div_iff havoc_exactNormal_div_iff exactNormal_min_iff havoc_exactNormal_min_iff
    exactNormal_max_iff havoc_exactNormal_max_iff exactNormal_compare_iff havoc_exactNormal_compare_iff
    exactNormal_cmpPred_iff havoc_exactNormal_cmpPred_iff exactNormal_fma_iff havoc_exactNormal_fma_iff
    exactNormal_convert_iff havoc_exactNormal_convert_iff exactNormal_sqrt_iff havoc_exactNormal_sqrt_iff
    exactNormal_neg_imp exactNormal_neg_iff_pred havoc_exactNormal_neg_iff_pred
    exactNormal_neg_iff_of_ext havoc_exactNormal_neg_iff_of_ext
    exactNormal_neg_iff_of_ne_zero havoc_exactNormal_neg_iff_of_ne_zero
    exactNormal_abs_imp exactNormal_abs_iff_pred havoc_exactNormal_abs_iff_pred
    exactNormal_abs_iff_of_ext havoc_exactNormal_abs_iff_of_ext
    exactNormal_abs_iff_of_ne_zero havoc_exactNormal_abs_iff_of_ne_zero
    exactNormal_toInt_iff havoc_exactNormal_toInt_iff exactNormal_toIntTrunc_iff havoc_exactNormal_toIntTrunc_iff
    exactNormal_toIntOpt_iff havoc_exactNormal_toIntOpt_iff }

end ExactNormalBridge

/-! ## Section 5: Exact-Normal → Exact-Finite Lattice Arrow (`NondetExactNormalFloat → NondetExactFloat`) -/

theorem exactNormal_pin_imp_exact_pin {f : Format} (q : Rat) (Q : Bits f → Prop) :
    NondetExactNormalFloat.pin f q Q → NondetExactFloat.pin f q Q := fun ⟨hnorm, hQ⟩ =>
  ⟨normalRep_imp_representable hnorm,
    fun r hr => hQ r ((toNormalRat?_iff_toRat?_of_normalRep hnorm r).mpr hr)⟩

/-- Emit paired base and `havoc` lattice-arrow implications. -/
local macro "arrow_pair" base:ident hav:ident "(" lhs:term ")" "(" rhs:term ")"
    "[" args:ident* "]" Q:ident ":=" prf:term : command =>
  `(theorem $base : $lhs $Q → $rhs $Q := $prf
    theorem $hav : havoc ($lhs) $Q → havoc ($rhs) $Q := havoc_mono ($base $args* $Q))

section LatticeArrow
open NondetExactNormalFloat hiding min max compare
private abbrev toRat := @bits_toNormalRat?_eq_some_imp_toRat?
private abbrev pinArrow := @exactNormal_pin_imp_exact_pin
variable {f : Format}

private theorem lift2_arrow (op : Rat → Rat → Rat) (a b : Bits f) (Q : Bits f → Prop) :
    lift2 op a b Q → NondetExactFloat.lift2 op a b Q :=
  fun ⟨qa, qb, ha, hb, hp⟩ => ⟨qa, qb, toRat ha, toRat hb, pinArrow _ Q hp⟩

section
variable (q : Rat) (n : Int) (Q : Bits f → Prop)
arrow_pair exactNormal_imp_exact_ofRat havoc_exactNormal_imp_exact_ofRat
  (ofRat (f := f) q) (NondetExactFloat.ofRat (f := f) q) [q] Q := pinArrow q Q
arrow_pair exactNormal_imp_exact_ofInt havoc_exactNormal_imp_exact_ofInt
  (ofInt (f := f) n) (NondetExactFloat.ofInt (f := f) n) [n] Q := exactNormal_imp_exact_ofRat n Q
end

section
variable (p : CmpPred) (a b : Bits f)

section
variable (Q : Bits f → Prop)
arrow_pair exactNormal_imp_exact_add havoc_exactNormal_imp_exact_add
  (add a b) (NondetExactFloat.add a b) [a b] Q := lift2_arrow _ a b Q
arrow_pair exactNormal_imp_exact_sub havoc_exactNormal_imp_exact_sub
  (sub a b) (NondetExactFloat.sub a b) [a b] Q := exactNormal_imp_exact_add a b.neg Q
arrow_pair exactNormal_imp_exact_mul havoc_exactNormal_imp_exact_mul
  (mul a b) (NondetExactFloat.mul a b) [a b] Q := lift2_arrow _ a b Q
arrow_pair exactNormal_imp_exact_nmul havoc_exactNormal_imp_exact_nmul
  (nmul a b) (NondetExactFloat.nmul a b) [a b] Q := exactNormal_imp_exact_mul a.neg b Q
arrow_pair exactNormal_imp_exact_div havoc_exactNormal_imp_exact_div
  (div a b) (NondetExactFloat.div a b) [a b] Q :=
  fun ⟨qa, qb, ha, hb, hne, hp⟩ => ⟨qa, qb, toRat ha, toRat hb, hne, pinArrow _ Q hp⟩
arrow_pair exactNormal_imp_exact_min havoc_exactNormal_imp_exact_min
  (NondetExactNormalFloat.min a b) (NondetExactFloat.min a b) [a b] Q := lift2_arrow _ a b Q
arrow_pair exactNormal_imp_exact_max havoc_exactNormal_imp_exact_max
  (NondetExactNormalFloat.max a b) (NondetExactFloat.max a b) [a b] Q := lift2_arrow _ a b Q
end

section
variable (Q : Option Ordering → Prop)
arrow_pair exactNormal_imp_exact_compare havoc_exactNormal_imp_exact_compare
  (NondetExactNormalFloat.compare a b) (NondetExactFloat.compare a b) [a b] Q :=
  fun ⟨qa, qb, ha, hb, hQ⟩ => ⟨qa, qb, toRat ha, toRat hb, hQ⟩
end

section
variable (Q : Bool → Prop)
arrow_pair exactNormal_imp_exact_cmpPred havoc_exactNormal_imp_exact_cmpPred
  (cmpPred p a b) (NondetExactFloat.cmpPred p a b) [p a b] Q := exactNormal_imp_exact_compare a b _
end
end

section
variable (x y z : Bits f) (Q : Bits f → Prop)
arrow_pair exactNormal_imp_exact_fma havoc_exactNormal_imp_exact_fma
  (fma x y z) (NondetExactFloat.fma x y z) [x y z] Q :=
  fun ⟨qx, qy, qz, hx, hy, hz, hp⟩ => ⟨qx, qy, qz, toRat hx, toRat hy, toRat hz, pinArrow _ Q hp⟩
arrow_pair exactNormal_imp_exact_copysign havoc_exactNormal_imp_exact_copysign
  (copysign x y) (NondetExactFloat.copysign x y) [x y] Q := id
end

section
variable (signed : Bool) (w : Nat) (lo hi : Int) (a : Bits f)

section
variable (Q : Bits f → Prop)
arrow_pair exactNormal_imp_exact_sqrt havoc_exactNormal_imp_exact_sqrt
  (sqrt a) (NondetExactFloat.sqrt a) [a] Q :=
  fun ⟨qa, r, ha, hr0, hsq, hp⟩ => ⟨qa, r, toRat ha, hr0, hsq, pinArrow _ Q hp⟩
arrow_pair exactNormal_imp_exact_neg havoc_exactNormal_imp_exact_neg
  (neg a) (NondetExactFloat.neg a) [a] Q := id
arrow_pair exactNormal_imp_exact_abs havoc_exactNormal_imp_exact_abs
  (abs a) (NondetExactFloat.abs a) [a] Q := id
end

section
variable (Q : BitVec w → Prop)
arrow_pair exactNormal_imp_exact_toInt havoc_exactNormal_imp_exact_toInt
  (toInt signed w a) (NondetExactFloat.toInt signed w a) [signed w a] Q :=
  fun ⟨t, ha, hin, hQ⟩ => ⟨t, toRat ha, hin, hQ⟩
arrow_pair exactNormal_imp_exact_toIntTrunc havoc_exactNormal_imp_exact_toIntTrunc
  (toIntTrunc signed w a) (NondetExactFloat.toIntTrunc signed w a) [signed w a] Q :=
  fun ⟨qa, ha, hin, hQ⟩ => ⟨qa, toRat ha, hin, hQ⟩
end

section
variable (Q : Option Int → Prop)
arrow_pair exactNormal_imp_exact_toIntOpt havoc_exactNormal_imp_exact_toIntOpt
  (toIntOpt lo hi a) (NondetExactFloat.toIntOpt lo hi a) [lo hi a] Q :=
  fun ⟨qa, ha, hQ⟩ => ⟨qa, toRat ha, hQ⟩
end
end

section
variable {src dst : Format} (a : Bits src) (Q : Bits dst → Prop)
arrow_pair exactNormal_imp_exact_convert havoc_exactNormal_imp_exact_convert
  (convert a) (NondetExactFloat.convert a) [a] Q :=
  fun ⟨qa, ha, hp⟩ => ⟨qa, toRat ha, pinArrow _ Q hp⟩
end

end LatticeArrow

/-! ### Strict Separation Counterexample (`NondetExactFloat ⊄ NondetExactNormalFloat`) -/

private theorem exact_add_sub1_zero (f : Format) {Q : Bits f → Prop}
    (hQ : ∀ r : Bits f, r.toRat? = some ((2 : Rat) ^ f.minExponent) → Q r) :
    NondetExactFloat.add (sub1 f) (Bits.zero f false) Q :=
  ⟨(2 : Rat) ^ f.minExponent, 0, sub1_toRat? f, bits_toRat?_zero f false,
    ⟨⟨sub1 f, by simpa [Rat.add_zero] using sub1_toRat? f⟩,
     fun r hr => hQ r (by simpa [Rat.add_zero] using hr)⟩⟩

/-- Strict separation: `NondetExactFloat.add` does not refine `NondetExactNormalFloat.add`. -/
theorem not_exact_imp_exactNormal_add (f : Format) :
    ¬ (∀ (a b : Bits f) (Q : Bits f → Prop),
      NondetExactFloat.add a b Q → NondetExactNormalFloat.add a b Q) := fun h => by
  obtain ⟨_, _, hna, _, _⟩ :=
    h (sub1 f) (Bits.zero f false) (fun _ => True) (exact_add_sub1_zero f fun _ _ => trivial)
  rw [sub1_toNormalRat?] at hna; cases hna

/-- Strict separation (`havoc`): `havoc (NondetExactFloat.add)` does not refine
`havoc (NondetExactNormalFloat.add)`. -/
theorem not_havoc_exact_imp_exactNormal_add (f : Format) :
    ¬ (∀ (a b : Bits f) (Q : Bits f → Prop),
      havoc (NondetExactFloat.add a b) Q → havoc (NondetExactNormalFloat.add a b) Q) := fun h => by
  let Q : Bits f → Prop := fun r => r.toRat? = some ((2 : Rat) ^ f.minExponent)
  rcases h (sub1 f) (Bits.zero f false) Q (Or.inl (exact_add_sub1_zero f fun _ hr => hr)) with
    ⟨_, _, hna, _, _⟩ | hall
  · rw [sub1_toNormalRat?] at hna; cases hna
  · have hinf := hall (Bits.inf f false); simp [Q, bits_toRat?_inf] at hinf

end NondetExactBridge

end
