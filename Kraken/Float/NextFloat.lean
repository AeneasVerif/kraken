/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.ExactFloat.WP
public import Kraken.Float.ExactNormalFloat.WP
public import Kraken.Float.NondetFloatCore
public import Kraken.Float.NondetExactFloat
public import Kraken.Float.NondetExactNormalFloat
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetFlushFloat
public import Kraken.Float.NondetMaybeFlushFloat
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetExactBridge
public import Kraken.Float.FloatModelLattice

/-!
# NextFloat: `nextUp` and `nextDown` Across All 8 Float Models

Specification and metatheory of IEEE 754-2019 §5.3.1 `nextUp`/`nextDown` and their normal-grid
(`DAZ = FTZ = 1` / FTZ-safe outward-rounding) counterparts across `ExactFloat`, `ExactNormalFloat`,
`NondetExactFloat`, `NondetExactNormalFloat`, `NondetFloat`, `NondetFlushFloat`,
`NondetMaybeFlushFloat`, and `NondetNormalFloat`.
-/

@[expose] public section

/-! ## Section 0: Definitions Across All 8 Models -/

namespace NondetFloatCore.Bits

open Float.Model UnpackedFloat
variable {f : Format}

/-- Smallest positive subnormal bit pattern (`raw = 1`, `val = 2 ^ f.minExponent`). -/
def minSubnormal (f : Format) : Bits f := ⟨1#f.numBits⟩

/-- Signed smallest normal bit pattern (`exp = 1`, `mant = 0`). -/
def minNormal (f : Format) (s : Bool) : Bits f :=
  ⟨packComponents f (if s then .negative else .positive) 1#_ 0#_⟩

/-- Signed largest finite bit pattern (`(Bits.inf f s).raw - 1`). -/
def maxFinite (f : Format) (s : Bool) : Bits f :=
  ⟨(Bits.inf f s).raw - 1#f.numBits⟩

/-- IEEE 754-2019 §5.3.1 `nextUp` on non-NaN bit patterns (`DAZ = FTZ = 0`). -/
def nextUpIEEE (a : Bits f) : Bits f :=
  if a == Bits.inf f false then a
  else if a.exp == 0#_ && a.mant == 0#_ then minSubnormal f
  else if a.sign then ⟨a.raw - 1#f.numBits⟩
  else ⟨a.raw + 1#f.numBits⟩

/-- IEEE 754-2019 §5.3.1 `nextDown` on non-NaN bit patterns (`-nextUp(-a)`). -/
def nextDownIEEE (a : Bits f) : Bits f :=
  (nextUpIEEE a.neg).neg

/-- Normal-grid successor (`DAZ = FTZ = 1`, never outputs subnormals). -/
def nextUpNormal (a : Bits f) : Bits f :=
  if a == Bits.inf f false then a
  else if a.exp == 0#_ then minNormal f false
  else if a == minNormal f true then Bits.zero f true
  else if a.sign then ⟨a.raw - 1#f.numBits⟩
  else ⟨a.raw + 1#f.numBits⟩

/-- Normal-grid predecessor (`-nextUpNormal(-a)`). -/
def nextDownNormal (a : Bits f) : Bits f :=
  (nextUpNormal a.neg).neg

/-- Shift `v` left by `sh` if `0 ≤ sh`, or right by `-sh` if `sh < 0`. -/
def shiftNat (v : Nat) (sh : Int) : Nat :=
  if 0 ≤ sh then v <<< sh.toNat else v >>> (-sh).toNat

/-- Computable exact bit encoder for representable rationals (`0 ↦ +0`). -/
def encodeRat (f : Format) (q : Rat) : Bits f :=
  if q == 0 then Bits.zero f false
  else
    let s := decide (q < 0)
    let v := q.num.natAbs
    let k := q.den.log2
    let e2 : Int := (v.log2 : Int) - (k : Int)
    if e2 < NondetFloatCore.emin f then
      let m := shiftNat v (-(k : Int) - f.minExponent)
      ⟨packComponents f (if s then .negative else .positive) 0#_
        (BitVec.ofNat f.mantissaBitsWithoutImplicit m)⟩
    else
      let e := (e2 + (f.exponentBias : Int)).toNat
      let m := shiftNat v ((f.mantissaBitsWithoutImplicit : Int) - e2 - (k : Int)) -
        2 ^ f.mantissaBitsWithoutImplicit
      ⟨packComponents f (if s then .negative else .positive)
        (BitVec.ofNat f.exponentBits e)
        (BitVec.ofNat f.mantissaBitsWithoutImplicit m)⟩

end NondetFloatCore.Bits

namespace ExactFloat

open Float.Model NondetFloatCore
variable {f : Format}

/-- Computable `nextUp` on `ExactFloat` (`none` iff `a.val = maxFinite f`). -/
def nextUp (a : ExactFloat f) : Option (ExactFloat f) :=
  match (Bits.nextUpIEEE (Bits.encodeRat f a.val)).toRat? with
  | some r => ExactFloat.ofRat? f r
  | none => none

/-- Computable `nextDown` on `ExactFloat`. -/
def nextDown (a : ExactFloat f) : Option (ExactFloat f) :=
  (ExactFloat.nextUp a.neg).map ExactFloat.neg

end ExactFloat

namespace ExactFloat.WP

open Float.Model
variable {f : Format}

/-- Direct nontotal WP for `ExactFloat.nextUp`. -/
def nextUp (a : ExactFloat f) : WP (ExactFloat f) :=
  fun Q => ∃ r : ExactFloat f, a.val < r.val ∧
    (∀ y, ExactFloat.Representable f y → a.val < y → r.val ≤ y) ∧ Q r

/-- Direct nontotal WP for `ExactFloat.nextDown`. -/
def nextDown (a : ExactFloat f) : WP (ExactFloat f) :=
  fun Q => nextUp a.neg (fun r => Q r.neg)

/-- Direct havoc WP for `ExactFloat.nextUp`. -/
def nextUpHavoc (a : ExactFloat f) : WP (ExactFloat f) :=
  fun Q =>
    (∀ r : ExactFloat f, a.val < r.val →
      (∀ y, ExactFloat.Representable f y → a.val < y → r.val ≤ y) → Q r) ∧
    (a.val = ExactFloat.maxFinite f → ∀ r, Q r)

/-- Direct havoc WP for `ExactFloat.nextDown`. -/
def nextDownHavoc (a : ExactFloat f) : WP (ExactFloat f) :=
  fun Q => nextUpHavoc a.neg (fun r => Q r.neg)

end ExactFloat.WP

namespace ExactNormalFloat

open Float.Model NondetFloatCore
variable {f : Format}

/-- Computable `nextUp` on `ExactNormalFloat` (`none` iff `a.val = maxFinite f`). -/
def nextUp (a : ExactNormalFloat f) : Option (ExactNormalFloat f) :=
  match (Bits.nextUpNormal (Bits.encodeRat f a.val)).toNormalRat? with
  | some r => ExactNormalFloat.ofRat? f r
  | none => none

/-- Computable `nextDown` on `ExactNormalFloat`. -/
def nextDown (a : ExactNormalFloat f) : Option (ExactNormalFloat f) :=
  (ExactNormalFloat.nextUp a.neg).map ExactNormalFloat.neg

end ExactNormalFloat

namespace ExactNormalFloat.WP

open Float.Model
variable {f : Format}

/-- Direct nontotal WP for `ExactNormalFloat.nextUp`. -/
def nextUp (a : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q => ∃ r : ExactNormalFloat f, a.val < r.val ∧
    (∀ y, ExactNormalFloat.Representable f y → a.val < y → r.val ≤ y) ∧ Q r

/-- Direct nontotal WP for `ExactNormalFloat.nextDown`. -/
def nextDown (a : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q => nextUp a.neg (fun r => Q r.neg)

/-- Direct havoc WP for `ExactNormalFloat.nextUp`. -/
def nextUpHavoc (a : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q =>
    (∀ r : ExactNormalFloat f, a.val < r.val →
      (∀ y, ExactNormalFloat.Representable f y → a.val < y → r.val ≤ y) → Q r) ∧
    (a.val = ExactNormalFloat.maxFinite f → ∀ r, Q r)

/-- Direct havoc WP for `ExactNormalFloat.nextDown`. -/
def nextDownHavoc (a : ExactNormalFloat f) : WP (ExactNormalFloat f) :=
  fun Q => nextUpHavoc a.neg (fun r => Q r.neg)

end ExactNormalFloat.WP

section
open NondetFloatCore
variable {f : Format}

namespace NondetExactFloat

/-- Direct bit-level exact finite `nextUp` (`DAZ = FTZ = 0`). -/
def nextUp (a : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa r, a.toRat? = some qa ∧ qa < maxFinite f ∧
    qa < r ∧ (∀ y, Representable f y → qa < y → r ≤ y) ∧ pin f r Q

/-- Direct bit-level exact finite `nextDown`. -/
def nextDown (a : Bits f) : WP (Bits f) :=
  fun Q => nextUp a.neg (fun r => Q r.neg)

end NondetExactFloat

namespace NondetExactNormalFloat

/-- Direct bit-level exact normal-or-zero `nextUp`. -/
def nextUp (a : Bits f) : WP (Bits f) :=
  fun Q => ∃ qa r, a.toNormalRat? = some qa ∧ qa < maxFinite f ∧
    qa < r ∧ (∀ y, NormalRep f y → qa < y → r ≤ y) ∧ pin f r Q

/-- Direct bit-level exact normal-or-zero `nextDown`. -/
def nextDown (a : Bits f) : WP (Bits f) :=
  fun Q => nextUp a.neg (fun r => Q r.neg)

end NondetExactNormalFloat

namespace NondetFloat

/-- IEEE 754-2019 §5.3.1 `nextUp` (`DAZ = FTZ = 0`). -/
def nextUp (a : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN then qnan Q else Q (Bits.nextUpIEEE a)

/-- IEEE 754-2019 §5.3.1 `nextDown` (`DAZ = FTZ = 0`). -/
def nextDown (a : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN then qnan Q else Q (Bits.nextDownIEEE a)

end NondetFloat

namespace NondetFlushFloat

/-- Normal-grid `nextUp` (`DAZ = FTZ = 1`). -/
def nextUp (a : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN then qnan Q else Q (Bits.nextUpNormal a)

/-- Normal-grid `nextDown` (`DAZ = FTZ = 1`). -/
def nextDown (a : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN then qnan Q else Q (Bits.nextDownNormal a)

end NondetFlushFloat

namespace NondetMaybeFlushFloat

/-- Full-grid flush-oblivious `nextUp`. -/
def nextUp (a : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN then qnan Q else Q (Bits.nextUpIEEE a) ∧ Q (Bits.nextUpNormal a)

/-- Full-grid flush-oblivious `nextDown`. -/
def nextDown (a : Bits f) : WP (Bits f) :=
  fun Q => if a.isNaN then qnan Q else Q (Bits.nextDownIEEE a) ∧ Q (Bits.nextDownNormal a)

end NondetMaybeFlushFloat

namespace NondetNormalFloat

/-- Normal-grid flush-oblivious `nextUp` (zero subnormal mantissa arithmetic). -/
def nextUp (a : Bits f) : WP (Bits f) :=
  fun Q =>
    if a.isNaN then qnan Q
    else if a == Bits.minNormal f true then
      ∀ r : Bits f, r.sign = true → r.exp = 0#_ → Q r
    else if a.isSubnormal && a.sign then
      (∀ r : Bits f, r.sign = true → r.exp = 0#_ → Q r) ∧ Q (Bits.minNormal f false)
    else if a.exp == 0#_ then
      (∀ r : Bits f, r.isSubnormal = true → r.sign = false → Q r) ∧ Q (Bits.minNormal f false)
    else
      Q (Bits.nextUpNormal a)

/-- Normal-grid flush-oblivious `nextDown`. -/
def nextDown (a : Bits f) : WP (Bits f) :=
  fun Q => nextUp a.neg (fun r => Q r.neg)

end NondetNormalFloat

end

end

/-! ## Section 1: Bit-Level Magnitude Encoding & Strict Monotonicity -/

public section

namespace NextFloat

open Float.Model UnpackedFloat
open NondetFloatCore (Bits Val WP havoc Representable NormalRep SignOk emin emax minNormal maxFinite qnan)
open NondetExactBridge

variable {f : Format}

/-- Unsigned magnitude index `exp * 2^p + mant` of a `Bits f` value. -/
def magNat (a : Bits f) : Nat :=
  a.exp.toNat * 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat

/-- Magnitude index of `±∞`: `(2^e - 1) * 2^p`. -/
def infMag (f : Format) : Nat :=
  (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit

/-- Magnitude rational value corresponding to unsigned magnitude index `k < infMag f`. -/
def magVal (f : Format) (k : Nat) : Rat :=
  let p := f.mantissaBitsWithoutImplicit
  let e := k / 2 ^ p
  let m := k % 2 ^ p
  if e = 0 then (m : Rat) * (2 : Rat) ^ f.minExponent
  else ((2 ^ p + m : Nat) : Rat) *
    (2 : Rat) ^ ((e : Int) - (f.exponentBias : Int) - (p : Int))

local notation "p2 " f:max => 2 ^ Format.mantissaBitsWithoutImplicit f
local notation "halfPow " f:max => 2 ^ (Format.exponentBits f + Format.mantissaBitsWithoutImplicit f)

private theorem p2_pos (f : Format) : 0 < p2 f := Nat.two_pow_pos _

private theorem exp4 (f : Format) : 4 ≤ 2 ^ f.exponentBits := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) f.he

private theorem exp1 (f : Format) : 1 < 2 ^ f.exponentBits := by have := exp4 f; omega

private theorem mant1 (f : Format) : 1 < p2 f := Nat.one_lt_two_pow (by have := f.hm; omega)

private theorem nb1 (f : Format) : 1 < 2 ^ f.numBits :=
  Nat.one_lt_two_pow (by show f.numBits ≠ 0; have := f.he; unfold Format.numBits; omega)

private theorem bv_ofNat_toNat {w : Nat} (v : BitVec w) : BitVec.ofNat w v.toNat = v :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem magNat_dm (a : Bits f) :
    magNat a / p2 f = a.exp.toNat ∧ magNat a % p2 f = a.mant.toNat := by
  have hp := p2_pos f; unfold magNat
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt a.mant.isLt, Nat.add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.mant.isLt]⟩

theorem numBits_eq (f : Format) :
    f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl

theorem two_pow_numBits (f : Format) :
    2 ^ f.numBits = 2 * 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
  rw [numBits_eq, Nat.add_assoc, Nat.pow_add, Nat.pow_one]

theorem infMag_pos (f : Format) : 2 ^ f.mantissaBitsWithoutImplicit < infMag f := by
  have := exp4 f; have := p2_pos f
  have := Nat.mul_le_mul_right (p2 f) (show 3 ≤ 2 ^ f.exponentBits - 1 by omega)
  unfold infMag; omega

theorem infMag_lt_half (f : Format) :
    infMag f < 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
  unfold infMag; rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos f.exponentBits; omega) (p2_pos f)

section
variable (a : Bits f)

theorem magNat_lt_half :
    magNat a < 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) := by
  unfold magNat; rw [Nat.pow_add]
  have := Nat.mul_le_mul_right (p2 f) (show a.exp.toNat + 1 ≤ 2 ^ f.exponentBits from a.exp.isLt)
  rw [Nat.add_mul, Nat.one_mul] at this; have := a.mant.isLt; omega

theorem raw_toNat_eq :
    a.raw.toNat =
      (if a.sign then 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit) else 0) + magNat a := by
  have hnb := numBits_eq f
  have hmant : a.mant.toNat = a.raw.toNat % p2 f := by simp [Bits.mant, unpackMantissa]
  have hexp : a.exp.toNat = (a.raw.toNat / p2 f) % 2 ^ f.exponentBits := by
    simp [Bits.exp, unpackExponent, Nat.shiftRight_eq_div_pow]
  have hsign : a.sign = decide (halfPow f ≤ a.raw.toNat) := by
    simp [Bits.sign, BitVec.msb_eq_decide, show f.numBits - 1 = f.exponentBits + f.mantissaBitsWithoutImplicit by omega]
  have hdiv1 := Nat.div_add_mod a.raw.toNat (p2 f)
  have hdiv2 := Nat.div_add_mod (a.raw.toNat / p2 f) (2 ^ f.exponentBits)
  have hlt2 : a.raw.toNat < 2 * halfPow f := two_pow_numBits f ▸ a.raw.isLt
  have hpow : halfPow f = 2 ^ f.exponentBits * p2 f := Nat.pow_add 2 _ _
  have htop : (a.raw.toNat / p2 f) / 2 ^ f.exponentBits = if a.sign then 1 else 0 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← hpow, hsign]
    have hpos := Nat.two_pow_pos (f.exponentBits + f.mantissaBitsWithoutImplicit)
    by_cases hge : halfPow f ≤ a.raw.toNat
    · have : 1 ≤ a.raw.toNat / halfPow f := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have : a.raw.toNat / halfPow f < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      simp [hge]; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]; exact Nat.div_eq_of_lt (by omega)
  unfold magNat; rw [hmant, hexp]
  have : a.raw.toNat = ((a.raw.toNat / p2 f) / 2 ^ f.exponentBits) * halfPow f +
      ((a.raw.toNat / p2 f) % 2 ^ f.exponentBits) * p2 f + a.raw.toNat % p2 f := by grind
  rw [htop] at this; cases hs : a.sign <;> simp [hs] at this ⊢ <;> omega

theorem bits_neg_neg : a.neg.neg = a := by
  have ⟨hs, he, hm⟩ := bits_neg_fields a; have ⟨hs2, he2, hm2⟩ := bits_neg_fields a.neg
  exact bits_ext_fields (by simp [hs2, hs]) (by simp [he2, he]) (by simp [hm2, hm])

theorem bits_neg_isNaN : a.neg.isNaN = a.isNaN := by
  have ⟨_, he, hm⟩ := bits_neg_fields a; simp [Bits.isNaN, he, hm]

theorem bits_neg_isQNaN : a.neg.isQNaN = a.isQNaN := by
  have ⟨_, he, hm⟩ := bits_neg_fields a; simp [Bits.isQNaN, Bits.isNaN, he, hm]

theorem bits_neg_magNat : magNat a.neg = magNat a := by
  have ⟨_, he, hm⟩ := bits_neg_fields a; simp [magNat, he, hm]

end

theorem bits_ext_sign_magNat {a b : Bits f}
    (hs : a.sign = b.sign) (hm : magNat a = magNat b) : a = b := by
  cases a; cases b; congr 1
  exact BitVec.eq_of_toNat_eq (by rw [raw_toNat_eq, raw_toNat_eq, hs, hm])

section
variable (f : Format) (s : Bool)

theorem bits_minNormal_eq_minNormalBits : Bits.minNormal f s = minNormalBits f s := rfl

theorem bits_minNormal_fields :
    (Bits.minNormal f s).sign = s ∧ (Bits.minNormal f s).exp = 1#_ ∧ (Bits.minNormal f s).mant = 0#_ :=
  packBits_fields f s 1#_ 0#_

theorem bits_minNormal_magNat : magNat (Bits.minNormal f s) = 2 ^ f.mantissaBitsWithoutImplicit := by
  have ⟨_, he, hm⟩ := bits_minNormal_fields f s; simp [magNat, he, hm, Nat.mod_eq_of_lt (exp1 f)]

end

theorem bits_minNormal_false_raw (f : Format) :
    (Bits.minNormal f false).raw =
      (1#f.exponentBits ++ 0#f.mantissaBitsWithoutImplicit).zeroExtend f.numBits := by
  apply BitVec.eq_of_toNat_eq
  have h1 := raw_toNat_eq (Bits.minNormal f false)
  rw [(bits_minNormal_fields f false).1, bits_minNormal_magNat] at h1
  simp [h1, BitVec.toNat_setWidth, BitVec.toNat_append, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (exp1 f), Nat.mod_eq_of_lt (Nat.one_lt_two_pow (n := 1 + f.exponentBits) (by omega))]

theorem bits_minSubnormal_fields (f : Format) :
    (Bits.minSubnormal f).sign = false ∧
    (Bits.minSubnormal f).exp = 0#_ ∧
    (Bits.minSubnormal f).mant = 1#_ := by
  have h2 := raw_toNat_eq (Bits.minSubnormal f)
  have hraw : (Bits.minSubnormal f).raw.toNat = 1 := by simp [Bits.minSubnormal, Nat.mod_eq_of_lt (nb1 f)]
  have hhalf : 2 ≤ halfPow f := Nat.le_self_pow (by have := f.he; omega) 2
  rw [hraw] at h2
  have hs : (Bits.minSubnormal f).sign = false := by cases h : (Bits.minSubnormal f).sign <;> simp [h] at h2 ⊢ <;> omega
  rw [hs] at h2; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h2
  have ⟨hd, hm⟩ := magNat_dm (Bits.minSubnormal f); have hm1 := mant1 f
  rw [← h2, Nat.div_eq_of_lt hm1] at hd; rw [← h2, Nat.mod_eq_of_lt hm1] at hm
  exact ⟨hs, BitVec.eq_of_toNat_eq (by simp [← hd]), BitVec.eq_of_toNat_eq (by simp [← hm, Nat.mod_eq_of_lt hm1])⟩

theorem bits_minSubnormal_eq_sub1 (f : Format) : Bits.minSubnormal f = sub1 f := by
  have ⟨hs1, he1, hm1⟩ := bits_minSubnormal_fields f
  have ⟨hs2, he2, hm2⟩ := packBits_fields f false 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit 1)
  exact bits_ext_fields (hs1.trans hs2.symm) (he1.trans he2.symm) (hm1.trans hm2.symm)

theorem bits_minSubnormal_magNat (f : Format) : magNat (Bits.minSubnormal f) = 1 := by
  have ⟨_, he, hm⟩ := bits_minSubnormal_fields f; simp [magNat, he, hm, Nat.mod_eq_of_lt (mant1 f)]

theorem bits_zero_magNat (f : Format) (s : Bool) : magNat (Bits.zero f s) = 0 := by
  have ⟨_, he, hm⟩ := bits_zero_fields f s; simp [magNat, he, hm]

theorem bits_inf_magNat (f : Format) (s : Bool) : magNat (Bits.inf f s) = infMag f := by
  have ⟨_, he, hm⟩ := bits_inf_fields f s
  simp [magNat, infMag, he, hm, neg_one_toNat f.exponentBits (by have := f.he; omega)]

private theorem raw_step {a b : Bits f} (hb : b.raw.toNat = a.raw.toNat + 1 ∨ b.raw.toNat + 1 = a.raw.toNat)
    (h1 : b.raw.toNat = a.raw.toNat + 1 → magNat a + 1 < halfPow f)
    (h2 : b.raw.toNat + 1 = a.raw.toNat → 0 < magNat a) :
    b.sign = a.sign ∧ (b.raw.toNat = a.raw.toNat + 1 → magNat b = magNat a + 1) ∧
    (b.raw.toNat + 1 = a.raw.toNat → magNat b = magNat a - 1) := by
  have ha := raw_toNat_eq a; have hbr := raw_toNat_eq b; have := magNat_lt_half a; have := magNat_lt_half b
  cases hs1 : a.sign <;> cases hs2 : b.sign <;> simp [hs1, hs2] at ha hbr ⊢ <;> omega

theorem bits_raw_add_one_eq {a : Bits f}
    (hlt : magNat a + 1 < 2 ^ (f.exponentBits + f.mantissaBitsWithoutImplicit)) :
    (Bits.mk (a.raw + 1#f.numBits)).sign = a.sign ∧
    magNat (Bits.mk (a.raw + 1#f.numBits)) = magNat a + 1 := by
  have hraw := raw_toNat_eq a; have := two_pow_numBits f
  have hsum : a.raw.toNat + 1 < 2 ^ f.numBits := by cases hs : a.sign <;> simp [hs] at hraw <;> omega
  have heq : (Bits.mk (a.raw + 1#f.numBits)).raw.toNat = a.raw.toNat + 1 := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (nb1 f), Nat.mod_eq_of_lt hsum]
  have ⟨hs, hadd, _⟩ := raw_step (Or.inl heq) (fun _ => hlt) (by omega); exact ⟨hs, hadd heq⟩

theorem bits_raw_sub_one_eq {a : Bits f} (hpos : 0 < magNat a) :
    (Bits.mk (a.raw - 1#f.numBits)).sign = a.sign ∧
    magNat (Bits.mk (a.raw - 1#f.numBits)) = magNat a - 1 := by
  have hraw := raw_toNat_eq a; have := two_pow_numBits f; have := Nat.two_pow_pos (f.exponentBits + f.mantissaBitsWithoutImplicit)
  have hge1 : 1 ≤ a.raw.toNat := by cases hs : a.sign <;> simp [hs] at hraw <;> omega
  have hlt := a.raw.isLt
  have heq : (Bits.mk (a.raw - 1#f.numBits)).raw.toNat + 1 = a.raw.toNat := by
    have : (a.raw - 1#f.numBits).toNat = a.raw.toNat - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nb1 f)]
      rw [show 2 ^ f.numBits - 1 + a.raw.toNat = 2 ^ f.numBits + (a.raw.toNat - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    change (a.raw - 1#f.numBits).toNat + 1 = _; omega
  have ⟨hs, _, hsub⟩ := raw_step (Or.inr heq) (by omega) (fun _ => hpos); exact ⟨hs, hsub heq⟩

theorem bits_maxFinite_sign_magNat (f : Format) (s : Bool) :
    (Bits.maxFinite f s).sign = s ∧ magNat (Bits.maxFinite f s) = infMag f - 1 := by
  have ⟨hs, hm⟩ := bits_raw_sub_one_eq (a := Bits.inf f s) (by rw [bits_inf_magNat]; have := infMag_pos f; have := p2_pos f; omega)
  exact ⟨hs.trans (bits_inf_fields f s).1, by unfold Bits.maxFinite; rw [hm, bits_inf_magNat]⟩

private theorem neg_const {c : Bool → Bits f} (hs : ∀ s, (c s).sign = s)
    (hm : ∀ s, magNat (c (!s)) = magNat (c s)) (s : Bool) : (c s).neg = c (!s) :=
  bits_ext_sign_magNat (by rw [(bits_neg_fields _).1, hs, hs]) (by rw [bits_neg_magNat, hm])

section
variable (f : Format) (s : Bool)

theorem bits_neg_inf : (Bits.inf f s).neg = Bits.inf f (!s) :=
  neg_const (fun s => (bits_inf_fields f s).1) (fun _ => by simp [bits_inf_magNat]) s

theorem bits_neg_zero : (Bits.zero f s).neg = Bits.zero f (!s) :=
  neg_const (fun s => (bits_zero_fields f s).1) (fun _ => by simp [bits_zero_magNat]) s

theorem bits_neg_minNormal : (Bits.minNormal f s).neg = Bits.minNormal f (!s) :=
  neg_const (fun s => (bits_minNormal_fields f s).1) (fun _ => by simp [bits_minNormal_magNat]) s

theorem bits_neg_maxFinite : (Bits.maxFinite f s).neg = Bits.maxFinite f (!s) :=
  neg_const (fun s => (bits_maxFinite_sign_magNat f s).1) (fun _ => by simp [bits_maxFinite_sign_magNat]) s

end

section
variable (a : Bits f)

theorem bits_magNat_lt_infMag_iff : magNat a < infMag f ↔ (a.exp == -1#_) = false := by
  have hneg1 := neg_one_toNat f.exponentBits (by have := f.he; omega)
  have hm := a.mant.isLt; have he := a.exp.isLt
  unfold magNat infMag; rw [beq_eq_false_iff_ne]
  refine ⟨fun hlt heq => by rw [heq, hneg1] at hlt; omega, fun hne => ?_⟩
  have : a.exp.toNat + 1 ≤ 2 ^ f.exponentBits - 1 := by
    have : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := fun h => hne (BitVec.eq_of_toNat_eq (h.trans hneg1.symm)); omega
  have := Nat.mul_le_mul_right (p2 f) this; rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem bits_magNat_eq_infMag_iff : magNat a = infMag f ↔ a = Bits.inf f a.sign :=
  ⟨fun hm => bits_ext_sign_magNat (bits_inf_fields f a.sign).1.symm (hm.trans (bits_inf_magNat f a.sign).symm),
   fun h => by rw [h, bits_inf_magNat]⟩

theorem bits_magNat_eq_zero_iff : magNat a = 0 ↔ a.exp = 0#_ ∧ a.mant = 0#_ := by
  have ⟨hd, hm⟩ := magNat_dm a
  exact ⟨fun h0 => by rw [h0] at hd hm; exact ⟨BitVec.eq_of_toNat_eq (by simp [← hd]), BitVec.eq_of_toNat_eq (by simp [← hm])⟩,
    fun ⟨he, hm⟩ => by simp [magNat, he, hm]⟩

theorem bits_exp_eq_zero_iff_magNat : a.exp = 0#_ ↔ magNat a < 2 ^ f.mantissaBitsWithoutImplicit := by
  have ⟨hd, _⟩ := magNat_dm a
  exact ⟨fun h => by simp [magNat, h, a.mant.isLt], fun hlt => BitVec.eq_of_toNat_eq (by rw [← hd, Nat.div_eq_of_lt hlt]; rfl)⟩

theorem bits_isSubnormal_iff_magNat :
    a.isSubnormal = true ↔ 0 < magNat a ∧ magNat a < 2 ^ f.mantissaBitsWithoutImplicit := by
  rw [Bits.isSubnormal, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, bits_exp_eq_zero_iff_magNat]
  have h0 := bits_magNat_eq_zero_iff a
  exact ⟨fun ⟨hlt, hne⟩ => ⟨Nat.pos_of_ne_zero fun hz => hne (h0.mp hz).2, hlt⟩,
    fun ⟨hpos, hlt⟩ => ⟨hlt, fun hm => by have := h0.mpr ⟨(bits_exp_eq_zero_iff_magNat a).mpr hlt, hm⟩; omega⟩⟩

end

private theorem bits_neg_isSubnormal (a : Bits f) : a.neg.isSubnormal = a.isSubnormal := by
  rw [Bool.eq_iff_iff, bits_isSubnormal_iff_magNat, bits_isSubnormal_iff_magNat, bits_neg_magNat]

theorem bits_toRat?_of_magNat_lt {a : Bits f} (h : magNat a < infMag f) :
    a.toRat? = some (if a.sign then -magVal f (magNat a) else magVal f (magNat a)) := by
  have hene := (bits_magNat_lt_infMag_iff a).mp h; have ⟨hdiv, hmod⟩ := magNat_dm a
  have hzero : (a.exp == 0#_) = decide (a.exp.toNat = 0) := by
    by_cases h0 : a.exp.toNat = 0
    · have : a.exp = 0#_ := BitVec.eq_of_toNat_eq (by simp [h0]); simp [this]
    · have : a.exp ≠ 0#_ := fun heq => h0 (by simp [heq]); simp [h0, beq_eq_false_iff_ne.mpr this]
  unfold Bits.toRat? Bits.val magVal
  simp only [hene, Bool.false_eq_true, ↓reduceIte, hdiv, hmod, hzero]
  by_cases h0 : a.exp.toNat = 0 <;> simp [h0]

theorem bits_toRat?_isSome_iff_magNat_lt (a : Bits f) :
    (∃ q, a.toRat? = some q) ↔ magNat a < infMag f := by
  refine ⟨fun ⟨q, hq⟩ => ?_, fun h => ⟨_, bits_toRat?_of_magNat_lt h⟩⟩
  have hv := bits_toRat?_eq_some_iff.mp hq; rw [bits_magNat_lt_infMag_iff]
  cases h : (a.exp == -1#_)
  · rfl
  · unfold Bits.val at hv; simp [h] at hv; split at hv <;> cases hv

private theorem toRat?_val {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    q = if a.sign then -magVal f (magNat a) else magVal f (magNat a) := by
  have heq := bits_toRat?_of_magNat_lt ((bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, h⟩)
  rw [h] at heq; exact Option.some.inj heq

theorem magVal_zero (f : Format) : magVal f 0 = 0 := by simp [magVal]

theorem magVal_one (f : Format) : magVal f 1 = (2 : Rat) ^ f.minExponent := by
  have h1 := mant1 f; simp [magVal, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]

theorem magVal_minNormal (f : Format) :
    magVal f (2 ^ f.mantissaBitsWithoutImplicit) = minNormal f := by
  simp only [magVal, Nat.div_self (p2_pos f), Nat.mod_self, Nat.one_ne_zero, ↓reduceIte, Nat.add_zero]
  rw [rat_pow2_mul]; unfold minNormal emin; congr 1; omega

theorem magVal_maxFinite (f : Format) : magVal f (infMag f - 1) = maxFinite f := by
  have hp := p2_pos f; have := exp4 f; have := two_pow_expBits f; have := two_pow_mantBits f
  have hsub : infMag f - 1 = p2 f * (2 ^ f.exponentBits - 2) + (p2 f - 1) := by
    unfold infMag; rw [show 2 ^ f.exponentBits - 1 = (2 ^ f.exponentBits - 2) + 1 by omega,
      Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  have hdiv : (infMag f - 1) / p2 f = 2 ^ f.exponentBits - 2 := by
    rw [hsub, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p2 f - 1 < _), Nat.add_zero]
  have hmod : (infMag f - 1) % p2 f = p2 f - 1 := by rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold magVal maxFinite emax; dsimp only; rw [hdiv, hmod]
  simp only [show 2 ^ f.exponentBits - 2 ≠ 0 by omega, ↓reduceIte]; congr 1 <;> (congr 1; omega)

theorem magVal_nonneg (f : Format) (k : Nat) : 0 ≤ magVal f k := by
  unfold magVal; dsimp only; split <;> exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))

theorem magVal_pos {k : Nat} (hk : 0 < k) : 0 < magVal f k := by
  unfold magVal; dsimp only; split
  · rename_i he0; have := Nat.div_add_mod k (p2 f); rw [he0, Nat.mul_zero, Nat.zero_add] at this
    exact Rat.mul_pos (Rat.natCast_lt_natCast.mpr (show 0 < k % p2 f by omega)) (rat_zpow_pos _)
  · exact Rat.mul_pos (Rat.natCast_lt_natCast.mpr (show 0 < p2 f + k % p2 f by have := p2_pos f; omega)) (rat_zpow_pos _)

private theorem rat_nat_mul_lt {a b : Nat} {e : Int} (h : a < b) :
    (a : Rat) * (2 : Rat) ^ e < (b : Rat) * (2 : Rat) ^ e :=
  Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr h) (rat_zpow_pos _)

private theorem rat_nat_mul_le {a b : Nat} {e : Int} (h : a ≤ b) :
    (a : Rat) * (2 : Rat) ^ e ≤ (b : Rat) * (2 : Rat) ^ e :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt (rat_zpow_pos _))

/-- Incrementing the unsigned magnitude index strictly increases `magVal`. -/
theorem magVal_lt_succ (f : Format) (k : Nat) : magVal f k < magVal f (k + 1) := by
  let B := p2 f; have hB : 0 < B := p2_pos f
  let e := k / B; let m := k % B
  have hk : k = B * e + m := (Nat.div_add_mod k B).symm; have hm : m < B := Nat.mod_lt k hB
  unfold magVal; dsimp only
  by_cases hwrap : m + 1 < B
  · have hke : k + 1 = B * e + (m + 1) := by omega
    rw [show (k + 1) / p2 f = k / p2 f by rw [hke, Nat.mul_add_div hB, Nat.div_eq_of_lt hwrap, Nat.add_zero],
        show (k + 1) % p2 f = k % p2 f + 1 by rw [hke, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]]
    split <;> exact rat_nat_mul_lt (by omega)
  · have hke : k + 1 = B * (e + 1) + 0 := by grind
    rw [show (k + 1) / p2 f = e + 1 by rw [hke, Nat.mul_add_div hB, Nat.div_eq_of_lt hB, Nat.add_zero],
        show (k + 1) % p2 f = 0 by rw [hke, Nat.mul_add_mod, Nat.mod_eq_of_lt hB]]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
    by_cases he0 : e = 0
    · simp only [show k / p2 f = 0 from he0, ↓reduceIte, he0, Nat.zero_add]
      rw [show ((1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit = f.minExponent by rw [minExponent_eq]; unfold emin; omega]
      exact rat_nat_mul_lt hm
    · simp only [show k / p2 f ≠ 0 from he0, ↓reduceIte]
      have hrhs : ((B : Nat) : Rat) * (2 : Rat) ^ (((e + 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
          ((2 * B : Nat) : Rat) * (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) := by
        rw [show ((e + 1 : Nat) : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit =
            1 + ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) by omega,
          Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_one, ← Rat.mul_assoc, Rat.natCast_mul]; grind
      change ((B + m : Nat) : Rat) * _ < _; rw [hrhs]; exact rat_nat_mul_lt (by omega)

section
variable {k1 k2 : Nat}

theorem magVal_strictMono (h : k1 < k2) : magVal f k1 < magVal f k2 := by
  induction k2 with
  | zero => omega
  | succ n ih =>
    by_cases heq : k1 = n
    · subst heq; exact magVal_lt_succ f k1
    · have := ih (by omega); have := magVal_lt_succ f n; grind

theorem magVal_lt_iff : magVal f k1 < magVal f k2 ↔ k1 < k2 :=
  ⟨fun hlt => by rcases Nat.lt_trichotomy k1 k2 with h | rfl | h; exact h; grind; have := magVal_strictMono (f := f) h; grind,
   magVal_strictMono⟩

theorem magVal_le_iff : magVal f k1 ≤ magVal f k2 ↔ k1 ≤ k2 :=
  ⟨fun hle => by rcases Nat.lt_or_ge k2 k1 with h | h; have := magVal_strictMono (f := f) h; grind; exact h,
   fun hle => (Nat.eq_or_lt_of_le hle).elim (fun h => h ▸ Rat.le_refl) fun h => Rat.le_of_lt (magVal_strictMono h)⟩

theorem magVal_inj (h : magVal f k1 = magVal f k2) : k1 = k2 := by
  have := magVal_le_iff.mp (h ▸ Rat.le_refl : magVal f k1 ≤ magVal f k2)
  have := magVal_le_iff.mp (h.symm ▸ Rat.le_refl : magVal f k2 ≤ magVal f k1); omega

end

theorem bits_maxFinite_toRat? (f : Format) (s : Bool) :
    (Bits.maxFinite f s).toRat? = some (if s then -maxFinite f else maxFinite f) := by
  have ⟨hs, hm⟩ := bits_maxFinite_sign_magNat f s
  rw [bits_toRat?_of_magNat_lt (by rw [hm]; have := infMag_pos f; have := p2_pos f; omega), hs, hm, magVal_maxFinite]

theorem bits_maxFinite_toNormalRat? (f : Format) (s : Bool) :
    (Bits.maxFinite f s).toNormalRat? = some (if s then -maxFinite f else maxFinite f) := by
  rw [bits_toNormalRat?_eq_some_iff_bounds]
  exact ⟨bits_maxFinite_toRat? f s, Or.inr (by have := minNormal_le_one f; have := one_lt_maxFinite f; cases s <;> grind [Rat.abs])⟩

theorem bits_minSubnormal_toRat? (f : Format) :
    (Bits.minSubnormal f).toRat? = some ((2 : Rat) ^ f.minExponent) := by
  rw [bits_minSubnormal_eq_sub1]; exact sub1_toRat? f

theorem bits_minNormal_toRat? (f : Format) (s : Bool) :
    (Bits.minNormal f s).toRat? = some (if s then -minNormal f else minNormal f) :=
  minNormalBits_toRat? f s

theorem bits_minNormal_toNormalRat? (f : Format) (s : Bool) :
    (Bits.minNormal f s).toNormalRat? = some (if s then -minNormal f else minNormal f) :=
  minNormalBits_toNormalRat? f s

section
variable {a : Bits f}

theorem bits_toRat?_eq_zero_iff :
    a.toRat? = some 0 ↔ a = Bits.zero f false ∨ a = Bits.zero f true := by
  refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> exact bits_toRat?_zero f _⟩
  have hval := toRat?_val h
  have hk0 : magNat a = 0 := magVal_inj ((by cases hs : a.sign <;> simp [hs] at hval <;> grind : magVal f (magNat a) = 0).trans (magVal_zero f).symm)
  cases hs : a.sign
  · exact Or.inl (bits_ext_sign_magNat (by rw [hs, (bits_zero_fields f false).1]) (by rw [hk0, bits_zero_magNat]))
  · exact Or.inr (bits_ext_sign_magNat (by rw [hs, (bits_zero_fields f true).1]) (by rw [hk0, bits_zero_magNat]))

theorem bits_toNormalRat?_eq_zero_iff :
    a.toNormalRat? = some 0 ↔ a = Bits.zero f false ∨ a = Bits.zero f true :=
  (toNormalRat?_iff_toRat?_of_normalRep (normalRep_zero f) a).trans bits_toRat?_eq_zero_iff

theorem bits_toRat?_eq_maxFinite_iff :
    a.toRat? = some (maxFinite f) ↔ a = Bits.maxFinite f false :=
  ⟨fun h => bits_toRat?_inj_of_ne_zero (by have := one_lt_maxFinite f; grind) h (by simpa using bits_maxFinite_toRat? f false),
   fun h => by subst h; simpa using bits_maxFinite_toRat? f false⟩

theorem bits_toRat?_eq_neg_maxFinite_iff :
    a.toRat? = some (-maxFinite f) ↔ a = Bits.maxFinite f true :=
  ⟨fun h => bits_toRat?_inj_of_ne_zero (by have := one_lt_maxFinite f; grind) h (by simpa using bits_maxFinite_toRat? f true),
   fun h => by subst h; simpa using bits_maxFinite_toRat? f true⟩

end

theorem bits_isNaN_iff_magNat (a : Bits f) :
    a.isNaN = true ↔ infMag f < magNat a := by
  rw [Bits.isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have hneg1 := neg_one_toNat f.exponentBits (by have := f.he; omega)
  have hlt_inf := bits_magNat_lt_infMag_iff a
  refine ⟨fun ⟨hexp, hmant⟩ => ?_, fun hgt => ?_⟩
  · have : 0 < a.mant.toNat := Nat.pos_of_ne_zero fun h => hmant (BitVec.eq_of_toNat_eq (by simp [h]))
    unfold magNat infMag; rw [hexp, hneg1]; omega
  · have heq : a.exp = -1#_ := by
      cases h : (a.exp == -1#_)
      · have := hlt_inf.mpr h; omega
      · exact beq_iff_eq.mp h
    refine ⟨heq, fun h0 => ?_⟩
    have : magNat a = infMag f := by unfold magNat infMag; rw [heq, hneg1, h0]; simp
    omega

theorem bits_toNormalRat?_eq_some_iff {a : Bits f} {q : Rat} :
    a.toNormalRat? = some q ↔ a.toRat? = some q ∧ a.isSubnormal = false :=
  bits_toNormalRat?_eq_some_iff_not_subnormal.trans and_comm

theorem bits_toRat?_bounds {a : Bits f} {q : Rat} (ha : a.toRat? = some q) :
    -maxFinite f ≤ q ∧ q ≤ maxFinite f := by
  have hlt := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, ha⟩
  have hq := toRat?_val ha
  have : magVal f (magNat a) ≤ maxFinite f := magVal_maxFinite f ▸ magVal_le_iff.mpr (by omega)
  have := magVal_nonneg f (magNat a); cases hs : a.sign <;> simp [hs] at hq <;> grind

private theorem opt_neg_map {g : Bits f → Option Rat}
    (h : ∀ {b q}, g b = some q → g b.neg = some (-q)) (a : Bits f) :
    g a.neg = (g a).map (- ·) := by
  cases ha : g a with
  | none => cases hb : g a.neg with | none => rfl | some _ => have := h hb; rw [bits_neg_neg, ha] at this; cases this
  | some _ => exact h ha

section
variable (a : Bits f)

theorem bits_toRat?_neg : a.neg.toRat? = a.toRat?.map (- ·) :=
  opt_neg_map (g := Bits.toRat?) bits_neg_toRat? a

theorem bits_toNormalRat?_neg : a.neg.toNormalRat? = a.toNormalRat?.map (- ·) :=
  opt_neg_map (g := Bits.toNormalRat?) bits_neg_toNormalRat? a

theorem bits_not_isNaN_iff_magNat : a.isNaN = false ↔ magNat a ≤ infMag f := by
  have := bits_isNaN_iff_magNat a; cases h : a.isNaN <;> simp_all <;> omega

theorem bits_toNormalRat?_isSome_iff_magNat :
    (∃ q, a.toNormalRat? = some q) ↔
      magNat a = 0 ∨ (2 ^ f.mantissaBitsWithoutImplicit ≤ magNat a ∧ magNat a < infMag f) := by
  simp only [bits_toNormalRat?_eq_some_iff, exists_and_right, bits_toRat?_isSome_iff_magNat_lt]
  have hsub := bits_isSubnormal_iff_magNat a; have := infMag_pos f; have := p2_pos f
  cases h : a.isSubnormal <;> simp_all <;> omega

end

/-! ## Section 2: Bit-Level `nextUp` / `nextDown` Metatheory (IEEE & Normal-Grid) -/

private structure BitGrid (f : Format) where
  val : Bits f → Option Rat
  nu : Bits f → Bits f
  hneg : ∀ x, val x.neg = (val x).map (- ·)
  htoRat : ∀ {x q}, val x = some q → x.toRat? = some q
  hmax : nu (Bits.maxFinite f false) = Bits.inf f false
  hinf_none : ∀ s, val (Bits.inf f s) = none
  hspec : ∀ {x q}, val x = some q → q < maxFinite f →
    ∃ r, val (nu x) = some r ∧ q < r ∧ ∀ y, (∃ b, val b = some y) → q < y → r ≤ y

private theorem bg_neg {G : BitGrid f} {x : Bits f} {q : Rat} (h : G.val x = some q) :
    G.val x.neg = some (-q) := by rw [G.hneg, h]; rfl

private theorem bg_neg_inv {G : BitGrid f} {x : Bits f} {q : Rat} (h : G.val x.neg = some q) :
    G.val x = some (-q) := by have := bg_neg h; rwa [bits_neg_neg] at this

private theorem bg_lt_max (G : BitGrid f) {a : Bits f} {qa r : Rat}
    (ha : G.val a = some qa) (hr : G.val (G.nu a) = some r) : qa < maxFinite f := by
  have har := G.htoRat ha; have := (bits_toRat?_bounds har).2
  have : qa ≠ maxFinite f := fun hq => by
    have hmf : a = Bits.maxFinite f false := bits_toRat?_eq_maxFinite_iff.mp (hq ▸ har)
    rw [hmf, G.hmax, G.hinf_none] at hr; cases hr
  grind

private theorem bg_dnSpec (G : BitGrid f) {a : Bits f} {qa : Rat}
    (ha : G.val a = some qa) (hgt : -maxFinite f < qa) :
    ∃ r, G.val (G.nu a.neg).neg = some r ∧ r < qa ∧ ∀ y, (∃ b, G.val b = some y) → y < qa → y ≤ r := by
  have ⟨r', hr', hlt', hmin'⟩ := G.hspec (bg_neg ha) (by grind)
  exact ⟨-r', bg_neg hr', by grind, fun y ⟨b, hb⟩ hy => by have := hmin' (-y) ⟨b.neg, bg_neg hb⟩ (by grind); grind⟩

private theorem bg_upNoBet (G : BitGrid f) {a : Bits f} {qa r y : Rat}
    (ha : G.val a = some qa) (hr : G.val (G.nu a) = some r) (hy : ∃ b, G.val b = some y) (h1 : qa < y) (h2 : y < r) : False := by
  have ⟨r', hr', _, hmin⟩ := G.hspec ha (bg_lt_max G ha hr)
  rw [hr] at hr'; cases hr'; have := hmin y hy h1; grind

private theorem bg_dnNoBet (G : BitGrid f) {a : Bits f} {qa r y : Rat}
    (ha : G.val a = some qa) (hr : G.val (G.nu a.neg).neg = some r) (hy : ∃ b, G.val b = some y) (h1 : r < y) (h2 : y < qa) : False :=
  let ⟨b, hb⟩ := hy
  bg_upNoBet G (bg_neg ha) (bg_neg_inv hr) ⟨b.neg, bg_neg hb⟩ (by grind) (by grind)

private theorem bg_upSMono (G : BitGrid f) {a b : Bits f} {qa qb ra rb : Rat}
    (ha : G.val a = some qa) (hb : G.val b = some qb) (hra : G.val (G.nu a) = some ra) (hrb : G.val (G.nu b) = some rb)
    (hlt : qa < qb) : ra < rb := by
  have hqb := bg_lt_max G hb hrb
  have ⟨ra', hra', _, hmin⟩ := G.hspec ha (by grind); have ⟨rb', hrb', hgt, _⟩ := G.hspec hb hqb
  rw [hra] at hra'; cases hra'; rw [hrb] at hrb'; cases hrb'; have := hmin qb ⟨b, hb⟩ hlt; grind

private theorem bg_upMono (G : BitGrid f) {a b : Bits f} {qa qb ra rb : Rat}
    (ha : G.val a = some qa) (hb : G.val b = some qb) (hra : G.val (G.nu a) = some ra) (hrb : G.val (G.nu b) = some rb)
    (hle : qa ≤ qb) : ra ≤ rb := by
  by_cases heq : qa = qb
  · subst heq; have hlt := bg_lt_max G ha hra
    have ⟨ra', hra', hgt_a, hmin_a⟩ := G.hspec ha hlt; have ⟨rb', hrb', hgt_b, hmin_b⟩ := G.hspec hb hlt
    rw [hra] at hra'; cases hra'; rw [hrb] at hrb'; cases hrb'
    have := hmin_a rb ⟨_, hrb⟩ hgt_b; have := hmin_b ra ⟨_, hra⟩ hgt_a; grind
  · exact Rat.le_of_lt (bg_upSMono G ha hb hra hrb (by grind))

private theorem bg_dnSMono (G : BitGrid f) {a b : Bits f} {qa qb ra rb : Rat}
    (ha : G.val a = some qa) (hb : G.val b = some qb) (hra : G.val (G.nu a.neg).neg = some ra) (hrb : G.val (G.nu b.neg).neg = some rb)
    (hlt : qa < qb) : ra < rb := by
  have := bg_upSMono G (bg_neg hb) (bg_neg ha) (bg_neg_inv hrb) (bg_neg_inv hra) (by grind); grind

private theorem bg_dnMono (G : BitGrid f) {a b : Bits f} {qa qb ra rb : Rat}
    (ha : G.val a = some qa) (hb : G.val b = some qb) (hra : G.val (G.nu a.neg).neg = some ra) (hrb : G.val (G.nu b.neg).neg = some rb)
    (hle : qa ≤ qb) : ra ≤ rb := by
  have := bg_upMono G (bg_neg hb) (bg_neg ha) (bg_neg_inv hrb) (bg_neg_inv hra) (by grind); grind

private theorem bits_neg_ne {a b : Bits f} (h : a ≠ b.neg) : a.neg ≠ b :=
  fun heq => h (by rw [← heq, bits_neg_neg])

private theorem inv_dual {nu : Bits f → Bits f} {a : Bits f}
    (h : (nu (nu a.neg).neg).neg = a.neg) : nu (nu a.neg).neg = a := by
  simpa [bits_neg_neg] using congrArg Bits.neg h

private theorem eq_zero_of_mag0 {a : Bits f} (hm0 : magNat a = 0) : a = Bits.zero f a.sign :=
  bits_ext_sign_magNat (bits_zero_fields f a.sign).1.symm (hm0.trans (bits_zero_magNat f a.sign).symm)

private theorem eq_pos_zero_of_mag0 {a : Bits f} (hm0 : magNat a = 0) (hnz : a ≠ Bits.zero f true) :
    a = Bits.zero f false := by
  have h := eq_zero_of_mag0 hm0
  cases hs : a.sign <;> rw [hs] at h
  · exact h
  · exact absurd h hnz

private theorem gt_p2_of_neg_ne_mn {a : Bits f} (hge : p2 f ≤ magNat a)
    (hs : a.sign = true) (hnm : a ≠ Bits.minNormal f true) : p2 f < magNat a :=
  Nat.lt_of_le_of_ne hge fun heq => hnm (bits_ext_sign_magNat
    (hs.trans (bits_minNormal_fields f true).1.symm) (heq.symm.trans (bits_minNormal_magNat f true).symm))

private theorem val_of_toRat?_pos {b : Bits f} {y : Rat} (hb : b.toRat? = some y) (hy : 0 < y) :
    y = magVal f (magNat b) := by
  have h := toRat?_val hb
  cases hs : b.sign <;> simp [hs] at h
  · exact h
  · have := magVal_nonneg f (magNat b); grind

section
variable (a : Bits f)

theorem bits_nextDownIEEE_eq : a.nextDownIEEE = a.neg.nextUpIEEE.neg := rfl
theorem bits_nextUpIEEE_neg : a.neg.nextUpIEEE = a.nextDownIEEE.neg := by simp [Bits.nextDownIEEE, bits_neg_neg]
theorem bits_nextDownIEEE_neg : a.neg.nextDownIEEE = a.nextUpIEEE.neg := by simp [Bits.nextDownIEEE, bits_neg_neg]
theorem bits_nextDownNormal_eq : a.nextDownNormal = a.neg.nextUpNormal.neg := rfl
theorem bits_nextUpNormal_neg : a.neg.nextUpNormal = a.nextDownNormal.neg := by simp [Bits.nextDownNormal, bits_neg_neg]
theorem bits_nextDownNormal_neg : a.neg.nextDownNormal = a.nextUpNormal.neg := by simp [Bits.nextDownNormal, bits_neg_neg]

end

theorem nextUpIEEE_posInf (f : Format) : Bits.nextUpIEEE (Bits.inf f false) = Bits.inf f false := by
  simp [Bits.nextUpIEEE]

theorem nextUpIEEE_negInf (f : Format) : Bits.nextUpIEEE (Bits.inf f true) = Bits.maxFinite f true := by
  have ⟨hs, _, _⟩ := bits_inf_fields f true
  have hne : Bits.inf f true ≠ Bits.inf f false := fun h => by
    have := congrArg Bits.sign h; rw [hs, (bits_inf_fields f false).1] at this; cases this
  have he0 : (Bits.inf f true).exp ≠ 0#_ := fun h => by
    have := (bits_exp_eq_zero_iff_magNat _).mp h; rw [bits_inf_magNat] at this; have := infMag_pos f; omega
  simp [Bits.nextUpIEEE, Bits.maxFinite, beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr he0, hs]

theorem nextUpIEEE_zero (f : Format) (s : Bool) : Bits.nextUpIEEE (Bits.zero f s) = Bits.minSubnormal f := by
  have ⟨_, he, hm⟩ := bits_zero_fields f s
  have hne : Bits.zero f s ≠ Bits.inf f false := fun h => by
    have := congrArg magNat h; rw [bits_zero_magNat, bits_inf_magNat] at this; have := infMag_pos f; have := p2_pos f; omega
  simp [Bits.nextUpIEEE, beq_eq_false_iff_ne.mpr hne, he, hm]

theorem nextUpIEEE_of_pos_mag {a : Bits f} (hpos : 0 < magNat a) (hne : a ≠ Bits.inf f false) :
    a.nextUpIEEE = if a.sign then ⟨a.raw - 1#f.numBits⟩ else ⟨a.raw + 1#f.numBits⟩ := by
  have hnot0 : (a.exp == 0#_ && a.mant == 0#_) = false := by
    cases h : (a.exp == 0#_ && a.mant == 0#_)
    · rfl
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; have := (bits_magNat_eq_zero_iff a).mpr h; omega
  simp [Bits.nextUpIEEE, beq_eq_false_iff_ne.mpr hne, hnot0]

theorem nextUpIEEE_neg_sign_magNat {a : Bits f} (hs : a.sign = true) (hpos : 0 < magNat a) :
    a.nextUpIEEE.sign = true ∧ magNat a.nextUpIEEE = magNat a - 1 := by
  rw [nextUpIEEE_of_pos_mag hpos (fun h => by rw [h, (bits_inf_fields f false).1] at hs; cases hs)]
  simp only [hs, ↓reduceIte]; have ⟨hs', hm'⟩ := bits_raw_sub_one_eq hpos; exact ⟨hs'.trans hs, hm'⟩

theorem nextUpIEEE_pos_sign_magNat {a : Bits f} (hs : a.sign = false) (hpos : 0 < magNat a) (hlt : magNat a < infMag f) :
    a.nextUpIEEE.sign = false ∧ magNat a.nextUpIEEE = magNat a + 1 := by
  rw [nextUpIEEE_of_pos_mag hpos (fun h => by rw [h, bits_inf_magNat] at hlt; omega)]
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  have ⟨hs', hm'⟩ := bits_raw_add_one_eq (a := a) (by have := infMag_lt_half f; omega)
  exact ⟨hs'.trans hs, hm'⟩

theorem nextUpIEEE_maxFinite (f : Format) : (Bits.maxFinite f false).nextUpIEEE = Bits.inf f false := by
  have ⟨hs, hm⟩ := bits_maxFinite_sign_magNat f false; have := infMag_pos f; have := p2_pos f
  have ⟨hs', hm'⟩ := nextUpIEEE_pos_sign_magNat hs (by omega) (by omega)
  exact bits_ext_sign_magNat (hs'.trans (bits_inf_fields f false).1.symm) (by rw [hm', hm, bits_inf_magNat]; omega)

theorem nextUpIEEE_negMinSubnormal (f : Format) : (Bits.minSubnormal f).neg.nextUpIEEE = Bits.zero f true := by
  have hs : (Bits.minSubnormal f).neg.sign = true := by rw [(bits_neg_fields _).1, (bits_minSubnormal_fields f).1]; rfl
  have hm : magNat (Bits.minSubnormal f).neg = 1 := by rw [bits_neg_magNat, bits_minSubnormal_magNat]
  have ⟨hs', hm'⟩ := nextUpIEEE_neg_sign_magNat hs (by omega)
  exact bits_ext_sign_magNat (hs'.trans (bits_zero_fields f true).1.symm) (by rw [hm', hm, bits_zero_magNat])

theorem nextDownIEEE_negInf (f : Format) : (Bits.inf f true).nextDownIEEE = Bits.inf f true := by
  simp [Bits.nextDownIEEE, bits_neg_inf, nextUpIEEE_posInf]

theorem nextDownIEEE_posInf (f : Format) : (Bits.inf f false).nextDownIEEE = Bits.maxFinite f false := by
  simp [Bits.nextDownIEEE, bits_neg_inf, nextUpIEEE_negInf, bits_neg_maxFinite]

theorem nextDownIEEE_zero (f : Format) (s : Bool) : (Bits.zero f s).nextDownIEEE = (Bits.minSubnormal f).neg := by
  simp [Bits.nextDownIEEE, bits_neg_zero, nextUpIEEE_zero]

theorem nextDownIEEE_minSubnormal (f : Format) : (Bits.minSubnormal f).nextDownIEEE = Bits.zero f false := by
  simp [Bits.nextDownIEEE, nextUpIEEE_negMinSubnormal, bits_neg_zero]

theorem nextDownIEEE_negMaxFinite (f : Format) : (Bits.maxFinite f true).nextDownIEEE = Bits.inf f true := by
  simp [Bits.nextDownIEEE, bits_neg_maxFinite, nextUpIEEE_maxFinite, bits_neg_inf]

private theorem magNat_lt_inf_of_pos_ne_inf {a : Bits f} (hle : magNat a ≤ infMag f)
    (hs : a.sign = false) (hinf : a ≠ Bits.inf f false) : magNat a < infMag f :=
  Nat.lt_of_le_of_ne hle fun heq => hinf (hs ▸ (bits_magNat_eq_infMag_iff a).mp heq)

section
variable {a : Bits f}

theorem nextUpIEEE_not_isNaN (hna : a.isNaN = false) : a.nextUpIEEE.isNaN = false := by
  rw [bits_not_isNaN_iff_magNat] at hna ⊢
  by_cases hinf : a = Bits.inf f false
  · rw [hinf, nextUpIEEE_posInf, bits_inf_magNat]; exact Nat.le_refl _
  · cases hm0 : magNat a with
    | zero => rw [eq_zero_of_mag0 hm0, nextUpIEEE_zero, bits_minSubnormal_magNat]; have := infMag_pos f; have := p2_pos f; omega
    | succ _ =>
      cases hs : a.sign
      · have hlt := magNat_lt_inf_of_pos_ne_inf hna hs hinf; have ⟨_, hm'⟩ := nextUpIEEE_pos_sign_magNat hs (by omega) hlt; omega
      · have ⟨_, hm'⟩ := nextUpIEEE_neg_sign_magNat hs (by omega); omega

theorem nextDownIEEE_not_isNaN (hna : a.isNaN = false) : a.nextDownIEEE.isNaN = false := by
  rw [bits_nextDownIEEE_eq, bits_neg_isNaN]; exact nextUpIEEE_not_isNaN (by rw [bits_neg_isNaN]; exact hna)

/-- Bit-exact inverse for all non-NaN `a ≠ +∞, -0`. -/
theorem nextDownIEEE_nextUpIEEE (hna : a.isNaN = false) (hinf : a ≠ Bits.inf f false) (hnz : a ≠ Bits.zero f true) :
    a.nextUpIEEE.nextDownIEEE = a := by
  have hle := (bits_not_isNaN_iff_magNat a).mp hna
  cases hm0 : magNat a with
  | zero => rw [eq_pos_zero_of_mag0 hm0 hnz, nextUpIEEE_zero, nextDownIEEE_minSubnormal]
  | succ k =>
    cases hs : a.sign
    · have ⟨hs1, hm1⟩ := nextUpIEEE_pos_sign_magNat hs (by omega) (magNat_lt_inf_of_pos_ne_inf hle hs hinf)
      have ⟨hs2, hm2⟩ := nextUpIEEE_neg_sign_magNat (a := a.nextUpIEEE.neg)
        (by rw [(bits_neg_fields _).1, hs1]; rfl) (by rw [bits_neg_magNat, hm1]; omega)
      rw [bits_nextDownIEEE_eq]
      exact bits_ext_sign_magNat (by rw [(bits_neg_fields _).1, hs2, hs]; rfl) (by rw [bits_neg_magNat, hm2, bits_neg_magNat, hm1]; omega)
    · have ⟨hs1, hm1⟩ := nextUpIEEE_neg_sign_magNat hs (by omega)
      cases hk : k with
      | zero =>
        have ha : a = (Bits.minSubnormal f).neg := bits_ext_sign_magNat
          (by rw [hs, (bits_neg_fields _).1, (bits_minSubnormal_fields f).1]; rfl)
          (by rw [hm0, hk, bits_neg_magNat, bits_minSubnormal_magNat])
        rw [ha, nextUpIEEE_negMinSubnormal, nextDownIEEE_zero]
      | succ _ =>
        have ⟨hs2, hm2⟩ := nextUpIEEE_pos_sign_magNat (a := a.nextUpIEEE.neg)
          (by rw [(bits_neg_fields _).1, hs1]; rfl) (by rw [bits_neg_magNat, hm1]; omega) (by rw [bits_neg_magNat, hm1]; omega)
        rw [bits_nextDownIEEE_eq]
        exact bits_ext_sign_magNat (by rw [(bits_neg_fields _).1, hs2, hs]; rfl) (by rw [bits_neg_magNat, hm2, bits_neg_magNat, hm1]; omega)

/-- Bit-exact inverse for all non-NaN `a ≠ -∞, +0`. -/
theorem nextUpIEEE_nextDownIEEE (hna : a.isNaN = false) (hinf : a ≠ Bits.inf f true) (hpz : a ≠ Bits.zero f false) :
    a.nextDownIEEE.nextUpIEEE = a :=
  inv_dual (nextDownIEEE_nextUpIEEE (by rw [bits_neg_isNaN]; exact hna)
    (bits_neg_ne (by simpa [bits_neg_inf] using hinf)) (bits_neg_ne (by simpa [bits_neg_zero] using hpz)))

/-- Rational-value inverse for all non-NaN `a ≠ +∞` (including `-0`). -/
theorem nextDownIEEE_nextUpIEEE_toRat? (hna : a.isNaN = false) (hinf : a ≠ Bits.inf f false) :
    a.nextUpIEEE.nextDownIEEE.toRat? = a.toRat? := by
  by_cases hnz : a = Bits.zero f true
  · rw [hnz, nextUpIEEE_zero, nextDownIEEE_minSubnormal, bits_toRat?_zero, bits_toRat?_zero]
  · rw [nextDownIEEE_nextUpIEEE hna hinf hnz]

/-- Rational-value inverse for all non-NaN `a ≠ -∞` (including `+0`). -/
theorem nextUpIEEE_nextDownIEEE_toRat? (hna : a.isNaN = false) (hinf : a ≠ Bits.inf f true) :
    a.nextDownIEEE.nextUpIEEE.toRat? = a.toRat? := by
  by_cases hpz : a = Bits.zero f false
  · rw [hpz, nextDownIEEE_zero, nextUpIEEE_negMinSubnormal, bits_toRat?_zero, bits_toRat?_zero]
  · rw [nextUpIEEE_nextDownIEEE hna hinf hpz]

end

/-- Order-theoretic characterization of IEEE `nextUpIEEE`. -/
theorem nextUpIEEE_spec {a : Bits f} {qa : Rat} (ha : a.toRat? = some qa) (hlt : qa < maxFinite f) :
    ∃ r, a.nextUpIEEE.toRat? = some r ∧ qa < r ∧ ∀ y, Representable f y → qa < y → r ≤ y := by
  have hlt_inf := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨qa, ha⟩
  have hqa := toRat?_val ha
  cases hm0 : magNat a with
  | zero =>
    have hqa0 : qa = 0 := by rw [hqa, hm0, magVal_zero]; cases a.sign <;> simp
    refine ⟨(2 : Rat) ^ f.minExponent, by rw [eq_zero_of_mag0 hm0, nextUpIEEE_zero, bits_minSubnormal_toRat?],
      by rw [hqa0]; exact rat_zpow_pos _, fun y ⟨b, hb⟩ hy => ?_⟩
    have hy_eq := val_of_toRat?_pos hb (hqa0 ▸ hy)
    have hmb : 1 ≤ magNat b := by cases h : magNat b with | zero => rw [h, magVal_zero] at hy_eq; grind | succ _ => omega
    rw [← magVal_one f, hy_eq]; exact magVal_le_iff.mpr hmb
  | succ _ =>
    cases hs : a.sign
    · simp [hs] at hqa
      have hlt_max : magNat a < infMag f - 1 := magVal_lt_iff.mp (by rw [← hqa, magVal_maxFinite]; exact hlt)
      have ⟨hs', hm'⟩ := nextUpIEEE_pos_sign_magNat hs (by omega) hlt_inf
      refine ⟨magVal f (magNat a + 1), by rw [bits_toRat?_of_magNat_lt (by omega), hs', hm']; rfl,
        by rw [hqa]; exact magVal_lt_succ f _, fun y ⟨b, hb⟩ hy => ?_⟩
      have := magVal_pos (f := f) (k := magNat a) (by omega)
      have hy_eq := val_of_toRat?_pos hb (by grind)
      have : magNat a < magNat b := magVal_lt_iff.mp (by rw [← hqa, ← hy_eq]; exact hy)
      rw [hy_eq]; exact magVal_le_iff.mpr (by omega)
    · simp [hs] at hqa
      have ⟨hs', hm'⟩ := nextUpIEEE_neg_sign_magNat hs (by omega)
      have hstep : -magVal f (magNat a) < -magVal f (magNat a - 1) := by
        have := magVal_lt_succ f (magNat a - 1); rw [show magNat a - 1 + 1 = magNat a by omega] at this; grind
      refine ⟨-magVal f (magNat a - 1), by rw [bits_toRat?_of_magNat_lt (by omega), hs', hm']; rfl,
        by rw [hqa]; exact hstep, fun y ⟨b, hb⟩ hy => ?_⟩
      have hy_eq := toRat?_val hb
      cases hsb : b.sign <;> simp [hsb] at hy_eq
      · have := magVal_nonneg f (magNat b); have := magVal_nonneg f (magNat a - 1); grind
      · have : magNat b < magNat a := magVal_lt_iff.mp (show magVal f (magNat b) < magVal f (magNat a) by grind)
        have : magVal f (magNat b) ≤ magVal f (magNat a - 1) := magVal_le_iff.mpr (by omega); grind

private def ieeeGrid (f : Format) : BitGrid f where
  val := Bits.toRat?
  nu := Bits.nextUpIEEE
  hneg := bits_toRat?_neg
  htoRat := id
  hmax := nextUpIEEE_maxFinite f
  hinf_none := bits_toRat?_inf f
  hspec := nextUpIEEE_spec

theorem nextUpIEEE_no_between {a : Bits f} {qa r y : Rat}
    (ha : a.toRat? = some qa) (hr : a.nextUpIEEE.toRat? = some r) (hy : Representable f y) (h1 : qa < y) (h2 : y < r) : False :=
  bg_upNoBet (ieeeGrid f) ha hr hy h1 h2

/-- Order-theoretic characterization of IEEE `nextDownIEEE`. -/
theorem nextDownIEEE_spec {a : Bits f} {qa : Rat} (ha : a.toRat? = some qa) (hgt : -maxFinite f < qa) :
    ∃ r, a.nextDownIEEE.toRat? = some r ∧ r < qa ∧ ∀ y, Representable f y → y < qa → y ≤ r :=
  bg_dnSpec (ieeeGrid f) ha hgt

theorem nextDownIEEE_no_between {a : Bits f} {qa r y : Rat}
    (ha : a.toRat? = some qa) (hr : a.nextDownIEEE.toRat? = some r) (hy : Representable f y) (h1 : r < y) (h2 : y < qa) : False :=
  bg_dnNoBet (ieeeGrid f) ha hr hy h1 h2

section
variable {a b : Bits f} {qa qb ra rb : Rat}

theorem nextUpIEEE_strictMono (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (hra : a.nextUpIEEE.toRat? = some ra) (hrb : b.nextUpIEEE.toRat? = some rb) (hlt : qa < qb) : ra < rb :=
  bg_upSMono (ieeeGrid f) ha hb hra hrb hlt

theorem nextUpIEEE_mono (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (hra : a.nextUpIEEE.toRat? = some ra) (hrb : b.nextUpIEEE.toRat? = some rb) (hle : qa ≤ qb) : ra ≤ rb :=
  bg_upMono (ieeeGrid f) ha hb hra hrb hle

theorem nextDownIEEE_strictMono (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (hra : a.nextDownIEEE.toRat? = some ra) (hrb : b.nextDownIEEE.toRat? = some rb) (hlt : qa < qb) : ra < rb :=
  bg_dnSMono (ieeeGrid f) ha hb hra hrb hlt

theorem nextDownIEEE_mono (ha : a.toRat? = some qa) (hb : b.toRat? = some qb)
    (hra : a.nextDownIEEE.toRat? = some ra) (hrb : b.nextDownIEEE.toRat? = some rb) (hle : qa ≤ qb) : ra ≤ rb :=
  bg_dnMono (ieeeGrid f) ha hb hra hrb hle

end

/-! ### Normal-Grid `nextUpNormal` & `nextDownNormal` -/

theorem nextUpNormal_posInf (f : Format) : (Bits.inf f false).nextUpNormal = Bits.inf f false := by
  simp [Bits.nextUpNormal]

theorem nextUpNormal_of_exp_zero {a : Bits f} (he : a.exp = 0#_) : a.nextUpNormal = Bits.minNormal f false := by
  have hne : a ≠ Bits.inf f false := fun h => by
    have := (bits_exp_eq_zero_iff_magNat a).mp he; rw [h, bits_inf_magNat] at this; have := infMag_pos f; omega
  simp [Bits.nextUpNormal, beq_eq_false_iff_ne.mpr hne, he]

theorem nextUpNormal_zero (f : Format) (s : Bool) : (Bits.zero f s).nextUpNormal = Bits.minNormal f false :=
  nextUpNormal_of_exp_zero (bits_zero_fields f s).2.1

theorem nextUpNormal_subnormal {a : Bits f} (hsub : a.isSubnormal = true) : a.nextUpNormal = Bits.minNormal f false :=
  nextUpNormal_of_exp_zero ((bits_exp_eq_zero_iff_magNat a).mpr ((bits_isSubnormal_iff_magNat a).mp hsub).2)

theorem nextUpNormal_negMinNormal (f : Format) : (Bits.minNormal f true).nextUpNormal = Bits.zero f true := by
  have hne_inf : Bits.minNormal f true ≠ Bits.inf f false := fun h => by
    have := congrArg Bits.sign h; rw [(bits_minNormal_fields f true).1, (bits_inf_fields f false).1] at this; cases this
  have he_ne0 : (Bits.minNormal f true).exp ≠ 0#_ := fun h => by
    have := (bits_exp_eq_zero_iff_magNat _).mp h; rw [bits_minNormal_magNat] at this; omega
  simp [Bits.nextUpNormal, beq_eq_false_iff_ne.mpr hne_inf, beq_eq_false_iff_ne.mpr he_ne0]

theorem nextUpNormal_eq_nextUpIEEE {a : Bits f} (he : a.exp ≠ 0#_) (hnm : a ≠ Bits.minNormal f true) :
    a.nextUpNormal = a.nextUpIEEE := by
  simp [Bits.nextUpNormal, Bits.nextUpIEEE, beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hnm]

theorem nextUpNormal_negInf (f : Format) : (Bits.inf f true).nextUpNormal = Bits.maxFinite f true := by
  have := infMag_pos f
  rw [nextUpNormal_eq_nextUpIEEE
    (fun h => by have := (bits_exp_eq_zero_iff_magNat _).mp h; rw [bits_inf_magNat] at this; omega)
    (fun h => by have := congrArg magNat h; rw [bits_inf_magNat, bits_minNormal_magNat] at this; omega), nextUpIEEE_negInf]

theorem nextUpNormal_maxFinite (f : Format) : (Bits.maxFinite f false).nextUpNormal = Bits.inf f false := by
  have ⟨hs, hm⟩ := bits_maxFinite_sign_magNat f false
  have he : (Bits.maxFinite f false).exp ≠ 0#_ := fun h => by
    have := (bits_exp_eq_zero_iff_magNat _).mp h; have := exp4 f; have := p2_pos f
    have := Nat.mul_le_mul_right (p2 f) (show 3 ≤ 2 ^ f.exponentBits - 1 by omega); unfold infMag at hm; omega
  have hnm : Bits.maxFinite f false ≠ Bits.minNormal f true := fun h => by
    have := congrArg Bits.sign h; rw [hs, (bits_minNormal_fields f true).1] at this; cases this
  rw [nextUpNormal_eq_nextUpIEEE he hnm, nextUpIEEE_maxFinite]

theorem nextDownNormal_negInf (f : Format) : (Bits.inf f true).nextDownNormal = Bits.inf f true := by
  simp [Bits.nextDownNormal, bits_neg_inf, nextUpNormal_posInf]

theorem nextDownNormal_posInf (f : Format) : (Bits.inf f false).nextDownNormal = Bits.maxFinite f false := by
  simp [Bits.nextDownNormal, bits_neg_inf, nextUpNormal_negInf, bits_neg_maxFinite]

theorem nextDownNormal_of_exp_zero {a : Bits f} (he : a.exp = 0#_) : a.nextDownNormal = Bits.minNormal f true := by
  rw [bits_nextDownNormal_eq, nextUpNormal_of_exp_zero (by rw [(bits_neg_fields a).2.1, he]), bits_neg_minNormal]; rfl

theorem nextDownNormal_zero (f : Format) (s : Bool) : (Bits.zero f s).nextDownNormal = Bits.minNormal f true :=
  nextDownNormal_of_exp_zero (bits_zero_fields f s).2.1

theorem nextDownNormal_subnormal {a : Bits f} (hsub : a.isSubnormal = true) : a.nextDownNormal = Bits.minNormal f true :=
  nextDownNormal_of_exp_zero ((bits_exp_eq_zero_iff_magNat a).mpr ((bits_isSubnormal_iff_magNat a).mp hsub).2)

theorem nextDownNormal_minNormal (f : Format) : (Bits.minNormal f false).nextDownNormal = Bits.zero f false := by
  simp [Bits.nextDownNormal, bits_neg_minNormal, nextUpNormal_negMinNormal, bits_neg_zero]

theorem nextDownNormal_negMaxFinite (f : Format) : (Bits.maxFinite f true).nextDownNormal = Bits.inf f true := by
  simp [Bits.nextDownNormal, bits_neg_maxFinite, nextUpNormal_maxFinite, bits_neg_inf]

theorem nextDownNormal_eq_nextDownIEEE {a : Bits f} (he : a.exp ≠ 0#_) (hnm : a ≠ Bits.minNormal f false) :
    a.nextDownNormal = a.nextDownIEEE := by
  rw [bits_nextDownNormal_eq, bits_nextDownIEEE_eq, nextUpNormal_eq_nextUpIEEE
    (by rw [(bits_neg_fields a).2.1]; exact he) (bits_neg_ne (by simpa [bits_neg_minNormal] using hnm))]

theorem nextUpNormal_not_isNaN {a : Bits f} (hna : a.isNaN = false) : a.nextUpNormal.isNaN = false := by
  by_cases he : a.exp = 0#_
  · rw [nextUpNormal_of_exp_zero he, bits_not_isNaN_iff_magNat, bits_minNormal_magNat]; have := infMag_pos f; omega
  · by_cases hnm : a = Bits.minNormal f true
    · rw [hnm, nextUpNormal_negMinNormal, bits_not_isNaN_iff_magNat, bits_zero_magNat]; omega
    · rw [nextUpNormal_eq_nextUpIEEE he hnm]; exact nextUpIEEE_not_isNaN hna

theorem nextDownNormal_not_isNaN {a : Bits f} (hna : a.isNaN = false) : a.nextDownNormal.isNaN = false := by
  rw [bits_nextDownNormal_eq, bits_neg_isNaN]; exact nextUpNormal_not_isNaN (by rw [bits_neg_isNaN]; exact hna)

private theorem not_isSubnormal_of_magNat {a : Bits f}
    (h : magNat a = 0 ∨ p2 f ≤ magNat a) : a.isSubnormal = false := by
  cases hs : a.isSubnormal
  · rfl
  · have := (bits_isSubnormal_iff_magNat a).mp hs; omega

/-- Normal-grid `nextUpNormal` never outputs a subnormal. -/
theorem nextUpNormal_not_isSubnormal (a : Bits f) : a.nextUpNormal.isSubnormal = false := by
  by_cases hinf : a = Bits.inf f false
  · rw [hinf, nextUpNormal_posInf]
    exact not_isSubnormal_of_magNat (Or.inr (by rw [bits_inf_magNat]; have := infMag_pos f; omega))
  · by_cases he : a.exp = 0#_
    · rw [nextUpNormal_of_exp_zero he]; exact not_isSubnormal_of_magNat (Or.inr (by rw [bits_minNormal_magNat]; omega))
    · by_cases hnm : a = Bits.minNormal f true
      · rw [hnm, nextUpNormal_negMinNormal]; exact not_isSubnormal_of_magNat (Or.inl (bits_zero_magNat f true))
      · rw [nextUpNormal_eq_nextUpIEEE he hnm]
        have hge : p2 f ≤ magNat a := Nat.le_of_not_lt fun hlt => he ((bits_exp_eq_zero_iff_magNat a).mpr hlt)
        have hpos : 0 < magNat a := by have := p2_pos f; omega
        cases hsa : a.sign
        · by_cases hna : a.isNaN = true
          · rw [nextUpIEEE_of_pos_mag hpos hinf]; simp only [hsa, Bool.false_eq_true, ↓reduceIte]
            have hraw := raw_toNat_eq a; have := (bits_isNaN_iff_magNat a).mp hna
            have := magNat_lt_half a; have := two_pow_numBits f; have := infMag_pos f; simp [hsa] at hraw
            have hnext := raw_toNat_eq (Bits.mk (a.raw + 1#f.numBits))
            change (a.raw + 1#f.numBits).toNat = _ at hnext
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nb1 f),
              Nat.mod_eq_of_lt (by omega : a.raw.toNat + 1 < 2 ^ f.numBits), hraw] at hnext
            exact not_isSubnormal_of_magNat (by cases hsn : (Bits.mk (a.raw + 1#f.numBits)).sign <;> simp [hsn] at hnext <;> omega)
          · have hle := (bits_not_isNaN_iff_magNat a).mp (by cases h : a.isNaN <;> simp_all)
            have ⟨_, hm'⟩ := nextUpIEEE_pos_sign_magNat hsa hpos (magNat_lt_inf_of_pos_ne_inf hle hsa hinf)
            exact not_isSubnormal_of_magNat (Or.inr (by omega))
        · have := gt_p2_of_neg_ne_mn hge hsa hnm
          have ⟨_, hm'⟩ := nextUpIEEE_neg_sign_magNat hsa hpos; exact not_isSubnormal_of_magNat (Or.inr (by omega))

/-- Normal-grid `nextDownNormal` never outputs a subnormal. -/
theorem nextDownNormal_not_isSubnormal (a : Bits f) : a.nextDownNormal.isSubnormal = false := by
  rw [bits_nextDownNormal_eq, bits_neg_isSubnormal, nextUpNormal_not_isSubnormal]

section
variable {a : Bits f}

/-- Bit-exact normal-grid inverse for all non-NaN, non-subnormal `a ≠ +∞, -0`. -/
theorem nextDownNormal_nextUpNormal (hna : a.isNaN = false) (hns : a.isSubnormal = false)
    (hinf : a ≠ Bits.inf f false) (hnz : a ≠ Bits.zero f true) : a.nextUpNormal.nextDownNormal = a := by
  by_cases he : a.exp = 0#_
  · have hm0 : magNat a = 0 := by
      have hlt := (bits_exp_eq_zero_iff_magNat a).mp he
      cases hm : magNat a with | zero => rfl | succ _ => rw [(bits_isSubnormal_iff_magNat a).mpr ⟨by omega, hlt⟩] at hns; cases hns
    rw [eq_pos_zero_of_mag0 hm0 hnz, nextUpNormal_zero, nextDownNormal_minNormal]
  · by_cases hnm : a = Bits.minNormal f true
    · rw [hnm, nextUpNormal_negMinNormal, nextDownNormal_zero]
    · rw [nextUpNormal_eq_nextUpIEEE he hnm]
      have hge : p2 f ≤ magNat a := Nat.le_of_not_lt fun hlt => he ((bits_exp_eq_zero_iff_magNat a).mpr hlt)
      have hle := (bits_not_isNaN_iff_magNat a).mp hna; have hpos : 0 < magNat a := by have := p2_pos f; omega
      have hstep : p2 f ≤ magNat a.nextUpIEEE ∧ a.nextUpIEEE ≠ Bits.minNormal f false := by
        cases hsa : a.sign
        · have ⟨_, hm'⟩ := nextUpIEEE_pos_sign_magNat hsa hpos (magNat_lt_inf_of_pos_ne_inf hle hsa hinf)
          exact ⟨by omega, fun heq => by have := congrArg magNat heq; rw [bits_minNormal_magNat] at this; omega⟩
        · have := gt_p2_of_neg_ne_mn hge hsa hnm; have ⟨hs', hm'⟩ := nextUpIEEE_neg_sign_magNat hsa hpos
          exact ⟨by omega, fun heq => by have := congrArg Bits.sign heq; rw [hs', (bits_minNormal_fields f false).1] at this; cases this⟩
      rw [nextDownNormal_eq_nextDownIEEE (fun h0 => by have := (bits_exp_eq_zero_iff_magNat _).mp h0; omega) hstep.2]
      exact nextDownIEEE_nextUpIEEE hna hinf hnz

/-- Bit-exact normal-grid inverse for all non-NaN, non-subnormal `a ≠ -∞, +0`. -/
theorem nextUpNormal_nextDownNormal (hna : a.isNaN = false) (hns : a.isSubnormal = false)
    (hinf : a ≠ Bits.inf f true) (hpz : a ≠ Bits.zero f false) : a.nextDownNormal.nextUpNormal = a :=
  inv_dual (nextDownNormal_nextUpNormal (by rw [bits_neg_isNaN]; exact hna) (by rw [bits_neg_isSubnormal]; exact hns)
    (bits_neg_ne (by simpa [bits_neg_inf] using hinf)) (bits_neg_ne (by simpa [bits_neg_zero] using hpz)))

theorem nextDownNormal_nextUpNormal_toNormalRat? (hna : a.isNaN = false) (hns : a.isSubnormal = false)
    (hinf : a ≠ Bits.inf f false) : a.nextUpNormal.nextDownNormal.toNormalRat? = a.toNormalRat? := by
  by_cases hnz : a = Bits.zero f true
  · rw [hnz, nextUpNormal_zero, nextDownNormal_minNormal, bits_toNormalRat?_zero, bits_toNormalRat?_zero]
  · rw [nextDownNormal_nextUpNormal hna hns hinf hnz]

theorem nextUpNormal_nextDownNormal_toNormalRat? (hna : a.isNaN = false) (hns : a.isSubnormal = false)
    (hinf : a ≠ Bits.inf f true) : a.nextDownNormal.nextUpNormal.toNormalRat? = a.toNormalRat? := by
  by_cases hpz : a = Bits.zero f false
  · rw [hpz, nextDownNormal_zero, nextUpNormal_negMinNormal, bits_toNormalRat?_zero, bits_toNormalRat?_zero]
  · rw [nextUpNormal_nextDownNormal hna hns hinf hpz]

end

private theorem normalRep_trichotomy {y : Rat} (h : NormalRep f y) :
    y = 0 ∨ minNormal f ≤ y ∨ y ≤ -minNormal f := by
  rcases h with ⟨b, hb⟩
  have hy := toRat?_val (bits_toNormalRat?_eq_some_iff.mp hb).1
  rcases (bits_toNormalRat?_isSome_iff_magNat b).mp ⟨y, hb⟩ with hm0 | ⟨hge, _⟩
  · left; rw [hm0, magVal_zero] at hy; cases b.sign <;> simp_all
  · have : minNormal f ≤ magVal f (magNat b) := magVal_minNormal f ▸ magVal_le_iff.mpr hge
    cases hsb : b.sign <;> simp [hsb] at hy
    · exact Or.inr (Or.inl (by grind))
    · exact Or.inr (Or.inr (by grind))

/-- Order-theoretic characterization of normal-grid `nextUpNormal`. -/
theorem nextUpNormal_spec {a : Bits f} {qa : Rat} (ha : a.toNormalRat? = some qa) (hlt : qa < maxFinite f) :
    ∃ r, a.nextUpNormal.toNormalRat? = some r ∧ qa < r ∧ ∀ y, NormalRep f y → qa < y → r ≤ y := by
  have ⟨har, _⟩ := bits_toNormalRat?_eq_some_iff.mp ha
  rcases (bits_toNormalRat?_isSome_iff_magNat a).mp ⟨qa, ha⟩ with hm0 | ⟨hge, _⟩
  · have hqa0 : qa = 0 := by have := toRat?_val har; rw [hm0, magVal_zero] at this; cases a.sign <;> simp_all
    refine ⟨minNormal f, by rw [nextUpNormal_of_exp_zero ((bits_magNat_eq_zero_iff a).mp hm0).1, bits_minNormal_toNormalRat?]; rfl,
      by rw [hqa0]; exact minNormal_pos f, fun y hy h => ?_⟩
    have := minNormal_pos f; rcases normalRep_trichotomy hy with _ | _ | _ <;> grind
  · by_cases hnm : a = Bits.minNormal f true
    · subst hnm
      have hqa : qa = -minNormal f := Option.some.inj (ha.symm.trans (bits_minNormal_toNormalRat? f true))
      refine ⟨0, by rw [nextUpNormal_negMinNormal, bits_toNormalRat?_zero],
        by rw [hqa]; have := minNormal_pos f; grind, fun y hy h => ?_⟩
      have := minNormal_pos f; rcases normalRep_trichotomy hy with _ | _ | _ <;> grind
    · have he : a.exp ≠ 0#_ := fun h0 => by have := (bits_exp_eq_zero_iff_magNat a).mp h0; omega
      rw [nextUpNormal_eq_nextUpIEEE he hnm]
      have ⟨r, hr, hgt, hmin⟩ := nextUpIEEE_spec har hlt
      exact ⟨r, bits_toNormalRat?_eq_some_iff.mpr ⟨hr, nextUpNormal_eq_nextUpIEEE he hnm ▸ nextUpNormal_not_isSubnormal a⟩,
        hgt, fun y hy => hmin y (normalRep_imp_representable hy)⟩

private def normalGrid (f : Format) : BitGrid f where
  val := Bits.toNormalRat?
  nu := Bits.nextUpNormal
  hneg := bits_toNormalRat?_neg
  htoRat := fun h => (bits_toNormalRat?_eq_some_iff.mp h).1
  hmax := nextUpNormal_maxFinite f
  hinf_none := bits_toNormalRat?_inf f
  hspec := nextUpNormal_spec

theorem nextUpNormal_no_between {a : Bits f} {qa r y : Rat}
    (ha : a.toNormalRat? = some qa) (hr : a.nextUpNormal.toNormalRat? = some r) (hy : NormalRep f y) (h1 : qa < y) (h2 : y < r) : False :=
  bg_upNoBet (normalGrid f) ha hr hy h1 h2

/-- Order-theoretic characterization of normal-grid `nextDownNormal`. -/
theorem nextDownNormal_spec {a : Bits f} {qa : Rat} (ha : a.toNormalRat? = some qa) (hgt : -maxFinite f < qa) :
    ∃ r, a.nextDownNormal.toNormalRat? = some r ∧ r < qa ∧ ∀ y, NormalRep f y → y < qa → y ≤ r :=
  bg_dnSpec (normalGrid f) ha hgt

theorem nextDownNormal_no_between {a : Bits f} {qa r y : Rat}
    (ha : a.toNormalRat? = some qa) (hr : a.nextDownNormal.toNormalRat? = some r) (hy : NormalRep f y) (h1 : r < y) (h2 : y < qa) : False :=
  bg_dnNoBet (normalGrid f) ha hr hy h1 h2

section
variable {a b : Bits f} {qa qb ra rb : Rat}

theorem nextUpNormal_strictMono (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hra : a.nextUpNormal.toNormalRat? = some ra) (hrb : b.nextUpNormal.toNormalRat? = some rb) (hlt : qa < qb) : ra < rb :=
  bg_upSMono (normalGrid f) ha hb hra hrb hlt

theorem nextUpNormal_mono (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hra : a.nextUpNormal.toNormalRat? = some ra) (hrb : b.nextUpNormal.toNormalRat? = some rb) (hle : qa ≤ qb) : ra ≤ rb :=
  bg_upMono (normalGrid f) ha hb hra hrb hle

theorem nextDownNormal_strictMono (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hra : a.nextDownNormal.toNormalRat? = some ra) (hrb : b.nextDownNormal.toNormalRat? = some rb) (hlt : qa < qb) : ra < rb :=
  bg_dnSMono (normalGrid f) ha hb hra hrb hlt

theorem nextDownNormal_mono (ha : a.toNormalRat? = some qa) (hb : b.toNormalRat? = some qb)
    (hra : a.nextDownNormal.toNormalRat? = some ra) (hrb : b.nextDownNormal.toNormalRat? = some rb) (hle : qa ≤ qb) : ra ≤ rb :=
  bg_dnMono (normalGrid f) ha hb hra hrb hle

end

/-! ## Section 3: Exact Bit Encoding (`Bits.encodeRat`) & `ExactFloat` / `ExactNormalFloat` -/

private theorem dvd_two_pow_eq_two_pow : ∀ {n d : Nat}, d ∣ 2 ^ n → d = 2 ^ d.log2 := by
  intro n; induction n with
  | zero => intro d hd; rw [Nat.dvd_one.mp hd]; decide
  | succ n ih =>
    intro d hd
    by_cases h2 : d % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero h2 with ⟨d', rfl⟩
      have hd' : d' ∣ 2 ^ n := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by rwa [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2] at hd)
      have : 0 < d' := Nat.pos_of_ne_zero fun h => by subst h; simp at hd'
      rw [Nat.log2_two_mul (by omega), Nat.pow_succ, Nat.mul_comm, ← ih hd']
    · have hcop : Nat.Coprime d 2 := by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; simp [show d % 2 = 1 by omega]
      exact ih (hcop.dvd_of_dvd_mul_left (by rwa [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2] at hd))

private theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  rw [← Rat.mkRat_eq_div, Rat.mkRat_self]

private theorem rat_abs_eq_div (q : Rat) :
    q.abs = ((q.num.natAbs : Nat) : Rat) / ((q.den : Nat) : Rat) := by
  have hq := rat_eq_num_div_den q
  have hd_pos : (0 : Rat) < (q.den : Rat) := Rat.natCast_lt_natCast.mpr q.den_pos
  have hmul : q * ((q.den : Nat) : Rat) = (q.num : Rat) := by
    conv => lhs; arg 1; rw [hq]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hd_pos)
  unfold Rat.abs; by_cases hnn : 0 ≤ q
  · simp only [hnn, ↓reduceIte]
    have hnum : 0 ≤ q.num := Rat.intCast_le_intCast.mp (by simpa [hmul] using Rat.mul_nonneg hnn (Rat.le_of_lt hd_pos))
    rw [show ((q.num.natAbs : Nat) : Rat) = (q.num : Rat) by rw [← Rat.intCast_natCast, Int.ofNat_natAbs_of_nonneg hnum]]; exact hq
  · simp only [hnn, ↓reduceIte]
    have hnum : q.num < 0 := Rat.intCast_lt_intCast.mp (by simpa [hmul] using Rat.mul_lt_mul_of_pos_right (show q < 0 by grind) hd_pos)
    rw [show ((q.num.natAbs : Nat) : Rat) = -(q.num : Rat) by rw [← Rat.intCast_natCast, Int.ofNat_natAbs_of_nonpos (by omega), Rat.intCast_neg],
      Rat.div_def, Rat.neg_mul, ← Rat.div_def]
    exact congrArg (- ·) hq

private theorem rat_two_zpow_natCast (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

private theorem rat_two_pow_ne_zero (n : Nat) : ((2 ^ n : Nat) : Rat) ≠ 0 :=
  Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos n))

private theorem rat_zpow_two_strictMono {a b : Int} (h : a < b) : (2 : Rat) ^ a < (2 : Rat) ^ b := by
  rw [show b = a + (b - a) by omega, Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have h1 : (1 : Rat) < (2 : Rat) ^ (b - a) := by
    rw [show b - a = ((b - a).toNat : Int) by omega, ← rat_two_zpow_natCast]
    exact Rat.natCast_lt_natCast.mpr (Nat.one_lt_two_pow (n := (b - a).toNat) (by omega))
  simpa using Rat.mul_lt_mul_of_pos_left h1 (rat_zpow_pos a)

private theorem rat_zpow_two_lt_iff {a b : Int} : (2 : Rat) ^ a < (2 : Rat) ^ b ↔ a < b :=
  ⟨fun h => if hlt : a < b then hlt else if heq : a = b then by subst heq; grind
    else by have := rat_zpow_two_strictMono (a := b) (b := a) (by omega); grind,
   rat_zpow_two_strictMono⟩

private theorem rat_mul_two_pow_cancel {a b n : Nat}
    (h : (a : Rat) = (b : Rat) * ((2 ^ n : Nat) : Rat)⁻¹) : a * 2 ^ n = b := by
  have h2 := congrArg (· * ((2 ^ n : Nat) : Rat)) h
  rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_two_pow_ne_zero n), Rat.mul_one] at h2
  exact Rat.natCast_inj.mp (by simpa [Rat.natCast_mul] using h2)

private theorem rat_eq_nat_mul_zpow_decode {q : Rat} {M : Nat} {E : Int}
    (habs : q.abs = (M : Rat) * (2 : Rat) ^ E) :
    q.den = 2 ^ q.den.log2 ∧ Bits.shiftNat q.num.natAbs (-(q.den.log2 : Int) - E) = M := by
  let v := q.num.natAbs
  have hd_ne : ((q.den : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr q.den_pos)
  have hnum_eq : (v : Rat) = ((M : Rat) * (2 : Rat) ^ E) * ((q.den : Nat) : Rat) := by
    have := congrArg (· * ((q.den : Nat) : Rat)) (rat_abs_eq_div q ▸ habs)
    rwa [Rat.div_mul_cancel hd_ne] at this
  have hden_pow : q.den = 2 ^ q.den.log2 := by
    by_cases hE : 0 ≤ E
    · rw [show E = (E.toNat : Int) by omega, ← rat_two_zpow_natCast] at hnum_eq
      have hnat : v = (M * 2 ^ E.toNat) * q.den := Rat.natCast_inj.mp (by simpa [Rat.natCast_mul] using hnum_eq)
      have hdvd : q.den ∣ v := ⟨M * 2 ^ E.toNat, by rw [hnat, Nat.mul_comm]⟩
      have hd1 : q.den = 1 := by have := Nat.gcd_eq_right hdvd; rw [q.reduced] at this; exact this.symm
      rw [hd1]; decide
    · have hz : (2 : Rat) ^ E = ((2 ^ (-E).toNat : Nat) : Rat)⁻¹ := by
        conv => lhs; rw [show E = -(((-E).toNat : Int)) by omega]
        rw [Rat.zpow_neg, ← rat_two_zpow_natCast]
      have hnat : v * 2 ^ (-E).toNat = M * q.den := rat_mul_two_pow_cancel (by
        rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm ((q.den : Nat) : Rat), ← Rat.mul_assoc, ← hz]; exact hnum_eq)
      exact dvd_two_pow_eq_two_pow (q.reduced.symm.dvd_of_dvd_mul_left ⟨M, by rw [hnat, Nat.mul_comm]⟩)
  refine ⟨hden_pow, ?_⟩
  let k := q.den.log2; let sh : Int := -(k : Int) - E
  have hdiv2 : (v : Rat) = (M : Rat) * (2 : Rat) ^ (E + (k : Int)) := by
    rw [hnum_eq, hden_pow, Rat.mul_assoc, Rat.zpow_add (by decide : (2 : Rat) ≠ 0), ← rat_two_zpow_natCast]
  unfold Bits.shiftNat
  by_cases hsh : 0 ≤ sh
  · simp only [show 0 ≤ -(q.den.log2 : Int) - E from hsh, ↓reduceIte, Nat.shiftLeft_eq]
    rw [show E + (k : Int) = -(sh.toNat : Int) by omega, Rat.zpow_neg, ← rat_two_zpow_natCast] at hdiv2
    exact rat_mul_two_pow_cancel hdiv2
  · simp only [show ¬(0 ≤ -(q.den.log2 : Int) - E) from hsh, ↓reduceIte, Nat.shiftRight_eq_div_pow]
    rw [show E + (k : Int) = ((-sh).toNat : Int) by omega, ← rat_two_zpow_natCast] at hdiv2
    have hnat : v = M * 2 ^ (-sh).toNat := Rat.natCast_inj.mp (by simpa [Rat.natCast_mul] using hdiv2)
    show v / 2 ^ (-sh).toNat = M; rw [hnat, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem bits_encodeRat_zero (f : Format) : Bits.encodeRat f 0 = Bits.zero f false := by
  simp [Bits.encodeRat]

/-- Exact bit-encoder uniqueness for any nonzero finite `a : Bits f`. -/
theorem bits_encodeRat_eq_of_toRat? {a : Bits f} {q : Rat}
    (ha : a.toRat? = some q) (hq : q ≠ 0) :
    Bits.encodeRat f q = a := by
  have hq_eq := toRat?_val ha
  have hm_pos : 0 < magNat a := Nat.pos_of_ne_zero fun hm => by rw [hm, magVal_zero] at hq_eq; cases a.sign <;> simp_all
  have hmv_pos := magVal_pos (f := f) hm_pos
  have hsign : decide (q < 0) = a.sign := by cases hs : a.sign <;> simp [hs] at hq_eq ⊢ <;> grind
  have habs_mv : q.abs = magVal f (magNat a) := by
    cases hs : a.sign <;> simp [hs] at hq_eq <;> rw [hq_eq] <;> unfold Rat.abs <;> grind
  have ⟨hdiv, hmod⟩ := magNat_dm a
  have hv_pos : 0 < q.num.natAbs := Nat.pos_of_ne_zero fun h => hq (by rw [rat_eq_num_div_den q, Int.natAbs_eq_zero.mp h, Rat.div_def]; simp)
  have hq_ne0_b : (q == 0) = false := beq_eq_false_iff_ne.mpr hq
  let l := q.num.natAbs.log2; let k := q.den.log2; let e2 : Int := (l : Int) - k
  have hbounds (hden : q.den = 2 ^ k) : (2 : Rat) ^ e2 ≤ q.abs ∧ q.abs < (2 : Rat) ^ (e2 + 1) := by
    have hq_abs : q.abs = (q.num.natAbs : Rat) * (2 : Rat) ^ (-(k : Int)) := by
      rw [rat_abs_eq_div, Rat.div_def, Rat.zpow_neg, ← rat_two_zpow_natCast]; congr 2; exact congrArg Nat.cast hden
    have hmul (n : Nat) : (2 : Rat) ^ ((n : Int) - k) = ((2 ^ n : Nat) : Rat) * (2 : Rat) ^ (-(k : Int)) := by rw [rat_pow2_mul]; rfl
    exact ⟨by rw [hq_abs, hmul l]; exact rat_nat_mul_le (Nat.log2_self_le (by omega)),
      by rw [hq_abs, show e2 + 1 = ((l + 1 : Nat) : Int) - k by omega, hmul (l + 1)]
         exact rat_nat_mul_lt ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))⟩
  by_cases he0 : a.exp = 0#_
  · have habs_eq : q.abs = (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent := by
      rw [habs_mv]; unfold magVal; dsimp only; rw [hdiv, hmod, he0]; simp
    have ⟨hden, hshift⟩ := rat_eq_nat_mul_zpow_decode habs_eq; have ⟨he2_lo, _⟩ := hbounds hden
    have hlt_mn : q.abs < (2 : Rat) ^ emin f := by
      rw [habs_eq, show (2 : Rat) ^ emin f = ((p2 f : Nat) : Rat) * (2 : Rat) ^ f.minExponent by rw [rat_pow2_mul]; congr 1; rw [minExponent_eq]; omega]
      exact rat_nat_mul_lt a.mant.isLt
    have he2_lt : (q.num.natAbs.log2 : Int) - q.den.log2 < emin f := rat_zpow_two_lt_iff.mp (by grind)
    unfold Bits.encodeRat; simp only [hq_ne0_b, Bool.false_eq_true, ↓reduceIte, hsign, he2_lt, hshift]
    have hpack := packBits_fields f a.sign 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit a.mant.toNat)
    exact bits_ext_fields hpack.1 (hpack.2.1.trans he0.symm) (hpack.2.2.trans (bv_ofNat_toNat _))
  · have he_ne0 : a.exp.toNat ≠ 0 := fun h => he0 (BitVec.eq_of_toNat_eq (by simp [h]))
    let p := f.mantissaBitsWithoutImplicit; let eb : Int := (a.exp.toNat : Int) - f.exponentBias
    have habs_eq : q.abs = ((p2 f + a.mant.toNat : Nat) : Rat) * (2 : Rat) ^ (eb - p) := by
      rw [habs_mv]; unfold magVal; dsimp only; rw [hdiv, hmod]; simp [he_ne0]; rfl
    have ⟨hden, hshift⟩ := rat_eq_nat_mul_zpow_decode habs_eq; have ⟨he2_lo, he2_hi⟩ := hbounds hden
    have hq_lo : (2 : Rat) ^ eb ≤ q.abs := by
      rw [habs_eq, show (2 : Rat) ^ eb = ((p2 f : Nat) : Rat) * (2 : Rat) ^ (eb - p) by rw [rat_pow2_mul]; congr 1; omega]
      exact rat_nat_mul_le (by omega)
    have hq_hi : q.abs < (2 : Rat) ^ (eb + 1) := by
      rw [habs_eq, show (2 : Rat) ^ (eb + 1) = ((2 ^ (p + 1) : Nat) : Rat) * (2 : Rat) ^ (eb - p) by rw [rat_pow2_mul]; congr 1; omega]
      exact rat_nat_mul_lt (by have := a.mant.isLt; rw [Nat.pow_succ]; dsimp [p]; omega)
    have he2_eq : e2 = eb := by
      have : e2 < eb + 1 := rat_zpow_two_lt_iff.mp (by grind)
      have : eb < e2 + 1 := rat_zpow_two_lt_iff.mp (by grind); omega
    have hnot_lt : ¬((q.num.natAbs.log2 : Int) - q.den.log2 < emin f) := by change ¬(e2 < emin f); rw [he2_eq]; unfold emin eb; omega
    have he_tonat : ((q.num.natAbs.log2 : Int) - q.den.log2 + f.exponentBias).toNat = a.exp.toNat := by change (e2 + f.exponentBias).toNat = _; rw [he2_eq]; omega
    have hsh_eq : (f.mantissaBitsWithoutImplicit : Int) - ((q.num.natAbs.log2 : Int) - q.den.log2) - q.den.log2 =
        -(q.den.log2 : Int) - (eb - p) := by change (p : Int) - e2 - k = _; rw [he2_eq]; omega
    unfold Bits.encodeRat
    simp only [hq_ne0_b, Bool.false_eq_true, ↓reduceIte, hsign, hnot_lt, he_tonat, hsh_eq, hshift, Nat.add_sub_cancel_left]
    have hpack := packBits_fields f a.sign (BitVec.ofNat f.exponentBits a.exp.toNat) (BitVec.ofNat f.mantissaBitsWithoutImplicit a.mant.toNat)
    exact bits_ext_fields hpack.1 (hpack.2.1.trans (bv_ofNat_toNat _)) (hpack.2.2.trans (bv_ofNat_toNat _))

theorem bits_encodeRat_toRat? {q : Rat} (h : Representable f q) :
    (Bits.encodeRat f q).toRat? = some q := by
  by_cases h0 : q = 0
  · subst h0; rw [bits_encodeRat_zero, bits_toRat?_zero]
  · rcases h with ⟨a, ha⟩; rw [bits_encodeRat_eq_of_toRat? ha h0, ha]

theorem bits_encodeRat_toNormalRat? {q : Rat} (h : NormalRep f q) :
    (Bits.encodeRat f q).toNormalRat? = some q :=
  (toNormalRat?_iff_toRat?_of_normalRep h _).mpr (bits_encodeRat_toRat? (normalRep_imp_representable h))

private structure ExactGrid (f : Format) where
  B : BitGrid f
  T : Type
  val : T → Rat
  neg : T → T
  Rep : Rat → Prop
  exact : ∀ a : T, Rep (val a)
  ext : ∀ {a b : T}, val a = val b → a = b
  val_neg : ∀ a : T, val (neg a) = -val a
  neg_neg : ∀ a : T, neg (neg a) = a
  rep_iff : ∀ y, Rep y ↔ ∃ b : Bits f, B.val b = some y
  nextUp : T → Option T
  nextUp_none : ∀ a : T, nextUp a = none ↔ val a = maxFinite f
  nextUp_some : ∀ a r : T, nextUp a = some r ↔ val a < val r ∧ ∀ y, Rep y → val a < y → val r ≤ y

private theorem eg_rep_neg (G : ExactGrid f) {y : Rat} (hy : G.Rep y) : G.Rep (-y) :=
  let ⟨b, hb⟩ := (G.rep_iff y).mp hy; (G.rep_iff (-y)).mpr ⟨b.neg, bg_neg hb⟩

private theorem eg_upNone_bits (B : BitGrid f) {T : Type} {val : T → Rat} {Rep : Rat → Prop}
    {ofRat? : Rat → Option T} (hexact : ∀ a : T, Rep (val a)) (hrep_iff : ∀ y, Rep y ↔ ∃ b : Bits f, B.val b = some y)
    (henc : ∀ {q}, (∃ b : Bits f, B.val b = some q) → B.val (Bits.encodeRat f q) = some q)
    (hof_none : ∀ {r}, ofRat? r = none ↔ ¬Rep r) (a : T) :
    (match B.val (B.nu (Bits.encodeRat f (val a))) with | some r => ofRat? r | none => none) = none ↔
      val a = maxFinite f := by
  have henc_a := henc ((hrep_iff _).mp (hexact a)); have henc_r := B.htoRat henc_a
  refine ⟨fun hnone => ?_, fun hmax => ?_⟩
  · cases h : B.val (B.nu (Bits.encodeRat f (val a))) with
    | none =>
      by_cases hlt : val a < maxFinite f
      · have ⟨_, hr, _, _⟩ := B.hspec henc_a hlt; rw [h] at hr; cases hr
      · have := (bits_toRat?_bounds henc_r).2; grind
    | some r => rw [h] at hnone; exact absurd ((hrep_iff r).mpr ⟨_, h⟩) (hof_none.mp hnone)
  · have hmf : Bits.encodeRat f (val a) = Bits.maxFinite f false := bits_toRat?_eq_maxFinite_iff.mp (hmax ▸ henc_r)
    rw [hmf, B.hmax, B.hinf_none]

private theorem eg_upSome_bits (B : BitGrid f) {T : Type} {val : T → Rat} {Rep : Rat → Prop}
    {ofRat? : Rat → Option T} (hexact : ∀ a : T, Rep (val a)) (hrep_iff : ∀ y, Rep y ↔ ∃ b : Bits f, B.val b = some y)
    (henc : ∀ {q}, (∃ b : Bits f, B.val b = some q) → B.val (Bits.encodeRat f q) = some q)
    (hnone_iff : ∀ a : T, (match B.val (B.nu (Bits.encodeRat f (val a))) with | some r => ofRat? r | none => none) = none ↔ val a = maxFinite f)
    (hof_some : ∀ {rv r}, ofRat? rv = some r ↔ val r = rv) (a r : T) :
    (match B.val (B.nu (Bits.encodeRat f (val a))) with | some x => ofRat? x | none => none) = some r ↔
      val a < val r ∧ ∀ y, Rep y → val a < y → val r ≤ y := by
  have henc_a := henc ((hrep_iff _).mp (hexact a)); have henc_r := B.htoRat henc_a
  constructor
  · intro hsome
    have hne : val a ≠ maxFinite f := fun h => by have := (hnone_iff a).mpr h; rw [hsome] at this; cases this
    have ⟨rv, hrv, hgt, hmin⟩ := B.hspec henc_a (by have := (bits_toRat?_bounds henc_r).2; grind)
    rw [hrv] at hsome; have hrval := hof_some.mp hsome
    exact ⟨hrval ▸ hgt, fun y hy hya => hrval ▸ hmin y ((hrep_iff y).mp hy) hya⟩
  · rintro ⟨hlt_r, hmin⟩
    have ⟨b, hb⟩ := (hrep_iff _).mp (hexact r)
    have ⟨rv, hrv, hgt, hmin'⟩ := B.hspec henc_a (by have := (bits_toRat?_bounds (B.htoRat hb)).2; grind)
    have := hmin rv ((hrep_iff rv).mpr ⟨_, hrv⟩) hgt; have := hmin' (val r) ((hrep_iff _).mp (hexact r)) hlt_r
    rw [hrv, show rv = val r by grind]; exact hof_some.mpr rfl

private theorem eg_dnNone (G : ExactGrid f) (a : G.T) :
    (G.nextUp (G.neg a)).map G.neg = none ↔ G.val a = -maxFinite f := by
  cases h : G.nextUp (G.neg a) with
  | none => have := (G.nextUp_none _).mp h; rw [G.val_neg] at this; simp only [Option.map_none, true_iff]; grind
  | some _ =>
    simp only [Option.map_some, reduceCtorEq, false_iff]
    intro hneg; have := (G.nextUp_none (G.neg a)).mpr (by rw [G.val_neg, hneg]; grind); rw [h] at this; cases this

private theorem eg_dnSome (G : ExactGrid f) (a r : G.T) :
    (G.nextUp (G.neg a)).map G.neg = some r ↔ G.val r < G.val a ∧ ∀ y, G.Rep y → y < G.val a → y ≤ G.val r := by
  constructor
  · intro h; cases hu : G.nextUp (G.neg a) with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      have ⟨hlt, hmin⟩ := (G.nextUp_some _ _).mp hu; rw [G.val_neg] at hlt hmin ⊢
      exact ⟨by grind, fun y hy hya => by have := hmin (-y) (eg_rep_neg G hy) (by grind); grind⟩
  · rintro ⟨hlt, hmax⟩
    have hu : G.nextUp (G.neg a) = some (G.neg r) := (G.nextUp_some _ _).mpr
      ⟨by rw [G.val_neg, G.val_neg]; grind, fun y hy hya => by rw [G.val_neg] at hya ⊢; have := hmax (-y) (eg_rep_neg G hy) (by grind); grind⟩
    rw [hu]; simp [G.neg_neg]

private theorem eg_dnUp (G : ExactGrid f) {a r : G.T} (h : G.nextUp a = some r) :
    (G.nextUp (G.neg r)).map G.neg = some a := by
  have ⟨hlt, hmin⟩ := (G.nextUp_some a r).mp h
  exact (eg_dnSome G r a).mpr ⟨hlt, fun y hy hyr => if hle : y ≤ G.val a then hle else by have := hmin y hy (by grind); grind⟩

private theorem eg_upDn (G : ExactGrid f) {a r : G.T} (h : (G.nextUp (G.neg a)).map G.neg = some r) :
    G.nextUp r = some a := by
  have ⟨hlt, hmax⟩ := (eg_dnSome G a r).mp h
  exact (G.nextUp_some r a).mpr ⟨hlt, fun y hy hyr => if hle : G.val a ≤ y then hle else by have := hmax y hy (by grind); grind⟩

private theorem eg_upSMono (G : ExactGrid f) {a b ra rb : G.T}
    (ha : G.nextUp a = some ra) (hb : G.nextUp b = some rb) (hlt : G.val a < G.val b) : G.val ra < G.val rb := by
  have := ((G.nextUp_some a ra).mp ha).2 (G.val b) (G.exact b) hlt; have := ((G.nextUp_some b rb).mp hb).1; grind

private theorem eg_dnSMono (G : ExactGrid f) {a b ra rb : G.T}
    (ha : (G.nextUp (G.neg a)).map G.neg = some ra) (hb : (G.nextUp (G.neg b)).map G.neg = some rb)
    (hlt : G.val a < G.val b) : G.val ra < G.val rb := by
  have := ((eg_dnSome G a ra).mp ha).1; have := ((eg_dnSome G b rb).mp hb).2 (G.val a) (G.exact a) hlt; grind

private theorem eg_upNoBet (G : ExactGrid f) {a r : G.T} {y : Rat}
    (h : G.nextUp a = some r) (hy : G.Rep y) (h1 : G.val a < y) (h2 : y < G.val r) : False := by
  have := ((G.nextUp_some a r).mp h).2 y hy h1; grind

private theorem eg_dnNoBet (G : ExactGrid f) {a r : G.T} {y : Rat}
    (h : (G.nextUp (G.neg a)).map G.neg = some r) (hy : G.Rep y) (h1 : G.val r < y) (h2 : y < G.val a) : False := by
  have := ((eg_dnSome G a r).mp h).2 y hy h2; grind

private theorem eg_wpUp (G : ExactGrid f) (a : G.T) (Q : G.T → Prop) :
    (∃ r : G.T, G.val a < G.val r ∧ (∀ y, G.Rep y → G.val a < y → G.val r ≤ y) ∧ Q r) ↔
      (match G.nextUp a with | some r => Q r | none => False) := by
  cases h : G.nextUp a with
  | none => exact ⟨fun ⟨r, hlt, hmin, _⟩ => (by have := (G.nextUp_some a r).mpr ⟨hlt, hmin⟩; rw [h] at this; cases this), False.elim⟩
  | some r =>
    have ⟨hlt, hmin⟩ := (G.nextUp_some a r).mp h
    refine ⟨fun ⟨r', hlt', hmin', hQ⟩ => ?_, fun hQ => ⟨r, hlt, hmin, hQ⟩⟩
    have := hmin (G.val r') (G.exact r') hlt'; have := hmin' (G.val r) (G.exact r) hlt
    exact (G.ext (by grind) : r' = r) ▸ hQ

private theorem eg_wpUpH (G : ExactGrid f) (a : G.T) (Q : G.T → Prop) :
    ((∀ r : G.T, G.val a < G.val r → (∀ y, G.Rep y → G.val a < y → G.val r ≤ y) → Q r) ∧
      (G.val a = maxFinite f → ∀ r, Q r)) ↔
      (match G.nextUp a with | some r => Q r | none => ∀ r, Q r) := by
  cases h : G.nextUp a with
  | none => exact ⟨fun ⟨_, hall⟩ => hall ((G.nextUp_none a).mp h), fun hall => ⟨fun r _ _ => hall r, fun _ => hall⟩⟩
  | some r =>
    have ⟨hlt, hmin⟩ := (G.nextUp_some a r).mp h
    have hne : G.val a ≠ maxFinite f := fun hm => by have := (G.nextUp_none a).mpr hm; rw [h] at this; cases this
    refine ⟨fun ⟨h1, _⟩ => h1 r hlt hmin, fun hQ => ⟨fun r' hlt' hmin' => ?_, fun hm => absurd hm hne⟩⟩
    have := hmin (G.val r') (G.exact r') hlt'; have := hmin' (G.val r) (G.exact r) hlt
    exact (G.ext (by grind) : r' = r) ▸ hQ

private theorem eg_wpDnH_aux {T : Type} {neg : T → T} (hnn : ∀ x, neg (neg x) = x) (Q : T → Prop) :
    (∀ r, Q (neg r)) ↔ ∀ r, Q r :=
  ⟨fun h r => hnn r ▸ h (neg r), fun h r => h (neg r)⟩

/-! ### `ExactFloat` & `ExactFloat.WP` Complete Metatheory -/

theorem exactFloat_maxFinite_eq (f : Format) : ExactFloat.maxFinite f = maxFinite f := rfl

theorem exactFloat_nextUp_eq_none_iff (a : ExactFloat f) :
    a.nextUp = none ↔ a.val = ExactFloat.maxFinite f :=
  eg_upNone_bits (ieeeGrid f) (val := ExactFloat.val) (ofRat? := ExactFloat.ofRat? f)
    ExactFloat.exact (exact_representable_iff f) bits_encodeRat_toRat? ExactFloat.ofRat?_eq_none_iff a

theorem exactFloat_nextUp_eq_some_iff (a r : ExactFloat f) :
    a.nextUp = some r ↔ a.val < r.val ∧ ∀ y, ExactFloat.Representable f y → a.val < y → r.val ≤ y :=
  eg_upSome_bits (ieeeGrid f) (val := ExactFloat.val) (ofRat? := ExactFloat.ofRat? f)
    ExactFloat.exact (exact_representable_iff f) bits_encodeRat_toRat?
    exactFloat_nextUp_eq_none_iff ExactFloat.ofRat?_eq_some_iff a r

theorem exactFloat_nextDown_neg (a : ExactFloat f) : a.nextDown = a.neg.nextUp.map ExactFloat.neg := rfl

theorem exactFloat_neg_neg (a : ExactFloat f) : a.neg.neg = a := by cases a; simp [ExactFloat.neg]

private def ieeeEG (f : Format) : ExactGrid f where
  B := ieeeGrid f
  T := ExactFloat f
  val := ExactFloat.val
  neg := ExactFloat.neg
  Rep := ExactFloat.Representable f
  exact := ExactFloat.exact
  ext := fun {a b} h => by cases a; cases b; cases h; rfl
  val_neg := ExactFloat.val_neg
  neg_neg := exactFloat_neg_neg
  rep_iff := exact_representable_iff f
  nextUp := ExactFloat.nextUp
  nextUp_none := exactFloat_nextUp_eq_none_iff
  nextUp_some := exactFloat_nextUp_eq_some_iff

theorem exactFloat_nextDown_eq_none_iff (a : ExactFloat f) :
    a.nextDown = none ↔ a.val = -ExactFloat.maxFinite f := eg_dnNone (ieeeEG f) a

theorem exactFloat_nextDown_eq_some_iff (a r : ExactFloat f) :
    a.nextDown = some r ↔ r.val < a.val ∧ ∀ y, ExactFloat.Representable f y → y < a.val → y ≤ r.val := eg_dnSome (ieeeEG f) a r

section
variable {a r : ExactFloat f}
theorem exactFloat_nextDown_nextUp (h : a.nextUp = some r) : r.nextDown = some a := eg_dnUp (ieeeEG f) h
theorem exactFloat_nextUp_nextDown (h : a.nextDown = some r) : r.nextUp = some a := eg_upDn (ieeeEG f) h
theorem exactFloat_nextUp_no_between {y : Rat} (h : a.nextUp = some r) (hy : ExactFloat.Representable f y) (h1 : a.val < y) (h2 : y < r.val) : False := eg_upNoBet (ieeeEG f) h hy h1 h2
theorem exactFloat_nextDown_no_between {y : Rat} (h : a.nextDown = some r) (hy : ExactFloat.Representable f y) (h1 : r.val < y) (h2 : y < a.val) : False := eg_dnNoBet (ieeeEG f) h hy h1 h2
end

section
variable {a b ra rb : ExactFloat f}
theorem exactFloat_nextUp_strictMono (ha : a.nextUp = some ra) (hb : b.nextUp = some rb) (hlt : a.val < b.val) : ra.val < rb.val := eg_upSMono (ieeeEG f) ha hb hlt
theorem exactFloat_nextDown_strictMono (ha : a.nextDown = some ra) (hb : b.nextDown = some rb) (hlt : a.val < b.val) : ra.val < rb.val := eg_dnSMono (ieeeEG f) ha hb hlt
end

section
open ExactFloat.WP
variable (a : ExactFloat f) (Q : ExactFloat f → Prop)

theorem exactFloat_WP_nextUp_iff_option : nextUp a Q ↔ ofOption a.nextUp Q := by
  have h := eg_wpUp (ieeeEG f) a Q
  unfold nextUp ofOption; cases h' : a.nextUp <;> simpa [h', ieeeEG] using h

theorem exactFloat_WP_nextDown_iff_option : nextDown a Q ↔ ofOption a.nextDown Q := by
  unfold nextDown ExactFloat.nextDown
  rw [exactFloat_WP_nextUp_iff_option]; cases a.neg.nextUp <;> simp [ofOption]

theorem exactFloat_WP_nextUpHavoc_iff_option : nextUpHavoc a Q ↔ ofOptionHavoc a.nextUp Q := by
  have h := eg_wpUpH (ieeeEG f) a Q
  unfold nextUpHavoc ofOptionHavoc; cases h' : a.nextUp <;> simpa [h', ieeeEG, exactFloat_maxFinite_eq] using h

theorem exactFloat_WP_nextDownHavoc_iff_option : nextDownHavoc a Q ↔ ofOptionHavoc a.nextDown Q := by
  unfold nextDownHavoc ExactFloat.nextDown
  rw [exactFloat_WP_nextUpHavoc_iff_option]
  cases a.neg.nextUp <;> simp [ofOptionHavoc, eg_wpDnH_aux exactFloat_neg_neg]

end

/-! ### `ExactNormalFloat` & `ExactNormalFloat.WP` Complete Metatheory -/

theorem exactNormalFloat_maxFinite_eq (f : Format) : ExactNormalFloat.maxFinite f = maxFinite f := rfl

theorem exactNormalFloat_nextUp_eq_none_iff (a : ExactNormalFloat f) :
    a.nextUp = none ↔ a.val = ExactNormalFloat.maxFinite f :=
  eg_upNone_bits (normalGrid f) (val := ExactNormalFloat.val) (ofRat? := ExactNormalFloat.ofRat? f)
    ExactNormalFloat.exact (exactNormal_representable_iff f) bits_encodeRat_toNormalRat? ExactNormalFloat.ofRat?_eq_none_iff a

theorem exactNormalFloat_nextUp_eq_some_iff (a r : ExactNormalFloat f) :
    a.nextUp = some r ↔ a.val < r.val ∧ ∀ y, ExactNormalFloat.Representable f y → a.val < y → r.val ≤ y :=
  eg_upSome_bits (normalGrid f) (val := ExactNormalFloat.val) (ofRat? := ExactNormalFloat.ofRat? f)
    ExactNormalFloat.exact (exactNormal_representable_iff f) bits_encodeRat_toNormalRat?
    exactNormalFloat_nextUp_eq_none_iff ExactNormalFloat.ofRat?_eq_some_iff a r

theorem exactNormalFloat_nextDown_neg (a : ExactNormalFloat f) : a.nextDown = a.neg.nextUp.map ExactNormalFloat.neg := rfl

theorem exactNormalFloat_neg_neg (a : ExactNormalFloat f) : a.neg.neg = a := by cases a; simp [ExactNormalFloat.neg]

private def normalEG (f : Format) : ExactGrid f where
  B := normalGrid f
  T := ExactNormalFloat f
  val := ExactNormalFloat.val
  neg := ExactNormalFloat.neg
  Rep := ExactNormalFloat.Representable f
  exact := ExactNormalFloat.exact
  ext := fun {a b} h => by cases a; cases b; cases h; rfl
  val_neg := ExactNormalFloat.val_neg
  neg_neg := exactNormalFloat_neg_neg
  rep_iff := exactNormal_representable_iff f
  nextUp := ExactNormalFloat.nextUp
  nextUp_none := exactNormalFloat_nextUp_eq_none_iff
  nextUp_some := exactNormalFloat_nextUp_eq_some_iff

theorem exactNormalFloat_nextDown_eq_none_iff (a : ExactNormalFloat f) :
    a.nextDown = none ↔ a.val = -ExactNormalFloat.maxFinite f := eg_dnNone (normalEG f) a

theorem exactNormalFloat_nextDown_eq_some_iff (a r : ExactNormalFloat f) :
    a.nextDown = some r ↔ r.val < a.val ∧ ∀ y, ExactNormalFloat.Representable f y → y < a.val → y ≤ r.val := eg_dnSome (normalEG f) a r

section
variable {a r : ExactNormalFloat f}
theorem exactNormalFloat_nextDown_nextUp (h : a.nextUp = some r) : r.nextDown = some a := eg_dnUp (normalEG f) h
theorem exactNormalFloat_nextUp_nextDown (h : a.nextDown = some r) : r.nextUp = some a := eg_upDn (normalEG f) h
theorem exactNormalFloat_nextUp_no_between {y : Rat} (h : a.nextUp = some r) (hy : ExactNormalFloat.Representable f y) (h1 : a.val < y) (h2 : y < r.val) : False := eg_upNoBet (normalEG f) h hy h1 h2
theorem exactNormalFloat_nextDown_no_between {y : Rat} (h : a.nextDown = some r) (hy : ExactNormalFloat.Representable f y) (h1 : r.val < y) (h2 : y < a.val) : False := eg_dnNoBet (normalEG f) h hy h1 h2
end

section
variable {a b ra rb : ExactNormalFloat f}
theorem exactNormalFloat_nextUp_strictMono (ha : a.nextUp = some ra) (hb : b.nextUp = some rb) (hlt : a.val < b.val) : ra.val < rb.val := eg_upSMono (normalEG f) ha hb hlt
theorem exactNormalFloat_nextDown_strictMono (ha : a.nextDown = some ra) (hb : b.nextDown = some rb) (hlt : a.val < b.val) : ra.val < rb.val := eg_dnSMono (normalEG f) ha hb hlt
end

section
open ExactNormalFloat.WP
variable (a : ExactNormalFloat f) (Q : ExactNormalFloat f → Prop)

theorem exactNormalFloat_WP_nextUp_iff_option : nextUp a Q ↔ ofOption a.nextUp Q := by
  have h := eg_wpUp (normalEG f) a Q
  unfold nextUp ofOption; cases h' : a.nextUp <;> simpa [h', normalEG] using h

theorem exactNormalFloat_WP_nextDown_iff_option : nextDown a Q ↔ ofOption a.nextDown Q := by
  unfold nextDown ExactNormalFloat.nextDown
  rw [exactNormalFloat_WP_nextUp_iff_option]; cases a.neg.nextUp <;> simp [ofOption]

theorem exactNormalFloat_WP_nextUpHavoc_iff_option : nextUpHavoc a Q ↔ ofOptionHavoc a.nextUp Q := by
  have h := eg_wpUpH (normalEG f) a Q
  unfold nextUpHavoc ofOptionHavoc; cases h' : a.nextUp <;> simpa [h', normalEG, exactNormalFloat_maxFinite_eq] using h

theorem exactNormalFloat_WP_nextDownHavoc_iff_option : nextDownHavoc a Q ↔ ofOptionHavoc a.nextDown Q := by
  unfold nextDownHavoc ExactNormalFloat.nextDown
  rw [exactNormalFloat_WP_nextUpHavoc_iff_option]
  cases a.neg.nextUp <;> simp [ofOptionHavoc, eg_wpDnH_aux exactNormalFloat_neg_neg]

end

/-! ## Section 4: Metatheory Across All 6 `Nondet*` Models -/

private theorem pin_neg (G : BitGrid f) {r : Rat} {Q : Bits f → Prop} :
    ((∃ b, G.val b = some (-r)) ∧ ∀ b, G.val b = some (-r) → Q b.neg) ↔
      ((∃ b, G.val b = some r) ∧ ∀ b, G.val b = some r → Q b) :=
  ⟨fun ⟨⟨b, hb⟩, h⟩ => ⟨⟨b.neg, by simpa using bg_neg hb⟩, fun c hc => by have := h c.neg (bg_neg hc); rwa [bits_neg_neg] at this⟩,
   fun ⟨⟨b, hb⟩, h⟩ => ⟨⟨b.neg, bg_neg hb⟩, fun c hc => h c.neg (by simpa using bg_neg hc)⟩⟩

private theorem bg_exactUp (G : BitGrid f) (a : Bits f) (Q : Bits f → Prop) :
    (∃ qa r, G.val a = some qa ∧ qa < maxFinite f ∧ qa < r ∧
      (∀ y, (∃ b, G.val b = some y) → qa < y → r ≤ y) ∧ ((∃ b, G.val b = some r) ∧ ∀ b, G.val b = some r → Q b)) ↔
    (∃ qa r, G.val a = some qa ∧ qa < maxFinite f ∧ G.val (G.nu a) = some r ∧
      ((∃ b, G.val b = some r) ∧ ∀ b, G.val b = some r → Q b)) := by
  constructor
  · rintro ⟨qa, r, ha, hlt, hgt, hmin, hpin⟩
    have ⟨r', hr', hgt', hmin'⟩ := G.hspec ha hlt
    have := hmin r' ⟨_, hr'⟩ hgt'; have := hmin' r hpin.1 hgt
    exact ⟨qa, r, ha, hlt, (show r = r' by grind) ▸ hr', hpin⟩
  · rintro ⟨qa, r, ha, hlt, hr, hpin⟩
    have ⟨r', hr', hgt', hmin'⟩ := G.hspec ha hlt; rw [hr] at hr'; cases hr'
    exact ⟨qa, r, ha, hlt, hgt', hmin', hpin⟩

private theorem bg_exactDn (G : BitGrid f) (a : Bits f) (Q : Bits f → Prop) :
    (∃ qa r, G.val a.neg = some qa ∧ qa < maxFinite f ∧ G.val (G.nu a.neg) = some r ∧
      ((∃ b, G.val b = some r) ∧ ∀ b, G.val b = some r → Q b.neg)) ↔
    (∃ qa r, G.val a = some qa ∧ -maxFinite f < qa ∧ G.val (G.nu a.neg).neg = some r ∧
      ((∃ b, G.val b = some r) ∧ ∀ b, G.val b = some r → Q b)) :=
  ⟨fun ⟨qan, rn, han, hltn, hrn, hpin⟩ => ⟨-qan, -rn, bg_neg_inv han, by grind, bg_neg hrn, (pin_neg G).mp (by simpa using hpin)⟩,
   fun ⟨qa, r, ha, hgt, hr, hpin⟩ => ⟨-qa, -r, bg_neg ha, by grind, bg_neg_inv hr, (pin_neg G).mpr hpin⟩⟩

private theorem bg_rtUpDn (G : BitGrid f)
    (hback : ∀ {a qa}, G.val a = some qa → G.val (G.nu (G.nu a).neg).neg = G.val a)
    (a : Bits f) (Q : Bits f → Prop) :
    (∃ qa r, G.val a = some qa ∧ qa < maxFinite f ∧ G.val (G.nu a) = some r ∧
      ((∃ b, G.val b = some r) ∧ ∀ b, G.val b = some r →
        ∃ qb r2, G.val b = some qb ∧ -maxFinite f < qb ∧ G.val (G.nu b.neg).neg = some r2 ∧
          ((∃ c, G.val c = some r2) ∧ ∀ c, G.val c = some r2 → Q c))) ↔
    (∃ qa, G.val a = some qa ∧ qa < maxFinite f ∧ ((∃ c, G.val c = some qa) ∧ ∀ c, G.val c = some qa → Q c)) := by
  constructor
  · rintro ⟨qa, r, ha, hlt, hr, _, hpin⟩
    rcases hpin (G.nu a) hr with ⟨_, qa', _, _, hbk, hpin_b⟩
    have h1 := hback ha; rw [hbk, ha] at h1; exact ⟨qa, ha, hlt, (Option.some.inj h1) ▸ hpin_b⟩
  · rintro ⟨qa, ha, hlt, hpin⟩
    have ⟨r, hr, hgt, hmin⟩ := G.hspec ha hlt
    refine ⟨qa, r, ha, hlt, hr, ⟨_, hr⟩, fun b hb => ?_⟩
    have hgt_neg : -maxFinite f < r := by have := (bits_toRat?_bounds (G.htoRat ha)).1; grind
    have ⟨r2, hr2, hlt2, hmax2⟩ := bg_dnSpec G hb hgt_neg
    have := hmax2 qa ⟨a, ha⟩ hgt
    have : r2 ≤ qa := if hle : r2 ≤ qa then hle else by have := hmin r2 ⟨_, hr2⟩ (by grind); grind
    exact ⟨r, qa, hb, hgt_neg, (show r2 = qa by grind) ▸ hr2, hpin⟩

private theorem bg_rtDnUp (G : BitGrid f) (a : Bits f) (Q : Bits f → Prop) :
    (∃ qa, G.val a.neg = some qa ∧ qa < maxFinite f ∧
      ((∃ c, G.val c = some qa) ∧ ∀ c, G.val c = some qa → Q c.neg)) ↔
    (∃ qa, G.val a = some qa ∧ -maxFinite f < qa ∧ ((∃ c, G.val c = some qa) ∧ ∀ c, G.val c = some qa → Q c)) :=
  ⟨fun ⟨qan, han, hltn, hpin⟩ => ⟨-qan, bg_neg_inv han, by grind, (pin_neg G).mp (by simpa using hpin)⟩,
   fun ⟨qa, ha, hgt, hpin⟩ => ⟨-qa, bg_neg ha, by grind, (pin_neg G).mpr hpin⟩⟩

private theorem sym_inv {up dn : Bits f → WP (Bits f)} {a : Bits f} {Q : Bits f → Prop}
    (h : ∀ x P, dn x P ↔ up x.neg (fun r => P r.neg)) : up a Q ↔ dn a.neg (fun r => Q r.neg) := by
  rw [h]; simp [bits_neg_neg]

section
open NondetExactFloat
variable (a : Bits f) (Q : Bits f → Prop)

/-! ### `NondetExactFloat` -/

theorem nondetExact_nextUp_iff_bits :
    nextUp a Q ↔ ∃ qa r, a.toRat? = some qa ∧ qa < maxFinite f ∧ a.nextUpIEEE.toRat? = some r ∧ pin f r Q :=
  bg_exactUp (ieeeGrid f) a Q

theorem nondetExact_nextDown_iff_bits :
    nextDown a Q ↔ ∃ qa r, a.toRat? = some qa ∧ -maxFinite f < qa ∧ a.nextDownIEEE.toRat? = some r ∧ pin f r Q :=
  (nondetExact_nextUp_iff_bits a.neg _).trans (bg_exactDn (ieeeGrid f) a Q)

theorem nondetExact_nextDown_sign_sym : nextDown a Q ↔ nextUp a.neg (fun r => Q r.neg) := Iff.rfl

theorem nondetExact_nextUp_sign_sym : nextUp a Q ↔ nextDown a.neg (fun r => Q r.neg) :=
  sym_inv nondetExact_nextDown_sign_sym

theorem nondetExact_nextDown_nextUp_iff :
    nextUp a (fun r => nextDown r Q) ↔ ∃ qa, a.toRat? = some qa ∧ qa < maxFinite f ∧ pin f qa Q := by
  simp only [nondetExact_nextUp_iff_bits, nondetExact_nextDown_iff_bits]
  exact bg_rtUpDn (ieeeGrid f) (fun {a qa} ha =>
    nextDownIEEE_nextUpIEEE_toRat?
      ((bits_not_isNaN_iff_magNat a).mpr (by have := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨qa, ha⟩; omega))
      (fun h => by rw [h, (ieeeGrid f).hinf_none] at ha; cases ha)) a Q

theorem nondetExact_nextUp_nextDown_iff :
    nextDown a (fun r => nextUp r Q) ↔ ∃ qa, a.toRat? = some qa ∧ -maxFinite f < qa ∧ pin f qa Q := by
  have h1 : nextDown a (fun r => nextUp r Q) ↔ nextUp a.neg (fun r => nextDown r (fun u => Q u.neg)) := by
    simp [nextDown, bits_neg_neg]
  rw [h1, nondetExact_nextDown_nextUp_iff]; exact bg_rtDnUp (ieeeGrid f) a Q

end

section
open NondetExactNormalFloat
variable (a : Bits f) (Q : Bits f → Prop)

/-! ### `NondetExactNormalFloat` -/

theorem nondetExactNormal_nextUp_iff_bits :
    nextUp a Q ↔ ∃ qa r, a.toNormalRat? = some qa ∧ qa < maxFinite f ∧ a.nextUpNormal.toNormalRat? = some r ∧ pin f r Q :=
  bg_exactUp (normalGrid f) a Q

theorem nondetExactNormal_nextDown_iff_bits :
    nextDown a Q ↔ ∃ qa r, a.toNormalRat? = some qa ∧ -maxFinite f < qa ∧ a.nextDownNormal.toNormalRat? = some r ∧ pin f r Q :=
  (nondetExactNormal_nextUp_iff_bits a.neg _).trans (bg_exactDn (normalGrid f) a Q)

theorem nondetExactNormal_nextDown_sign_sym : nextDown a Q ↔ nextUp a.neg (fun r => Q r.neg) := Iff.rfl

theorem nondetExactNormal_nextUp_sign_sym : nextUp a Q ↔ nextDown a.neg (fun r => Q r.neg) :=
  sym_inv nondetExactNormal_nextDown_sign_sym

theorem nondetExactNormal_nextDown_nextUp_iff :
    nextUp a (fun r => nextDown r Q) ↔ ∃ qa, a.toNormalRat? = some qa ∧ qa < maxFinite f ∧ pin f qa Q := by
  simp only [nondetExactNormal_nextUp_iff_bits, nondetExactNormal_nextDown_iff_bits]
  exact bg_rtUpDn (normalGrid f) (fun {a qa} ha =>
    let ⟨har, hns⟩ := bits_toNormalRat?_eq_some_iff.mp ha
    nextDownNormal_nextUpNormal_toNormalRat?
      ((bits_not_isNaN_iff_magNat a).mpr (by have := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨qa, har⟩; omega))
      hns (fun h => by rw [h, bits_toRat?_inf] at har; cases har)) a Q

theorem nondetExactNormal_nextUp_nextDown_iff :
    nextDown a (fun r => nextUp r Q) ↔ ∃ qa, a.toNormalRat? = some qa ∧ -maxFinite f < qa ∧ pin f qa Q := by
  have h1 : nextDown a (fun r => nextUp r Q) ↔ nextUp a.neg (fun r => nextDown r (fun u => Q u.neg)) := by
    simp [nextDown, bits_neg_neg]
  rw [h1, nondetExactNormal_nextDown_nextUp_iff]; exact bg_rtDnUp (normalGrid f) a Q

end

/-! ### `NondetFloat`, `NondetFlushFloat`, `NondetMaybeFlushFloat`, `NondetNormalFloat` -/

private theorem exists_qnan (f : Format) : ∃ r : Bits f, r.isQNaN = true := by
  let m := BitVec.intMin f.mantissaBitsWithoutImplicit
  have ⟨_, he, hm⟩ := packBits_fields f false (-1#_) m
  have hm_msb : m.msb = true := by
    have := f.hm
    simp [m, BitVec.msb_eq_decide, BitVec.intMin,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : f.mantissaBitsWithoutImplicit - 1 < f.mantissaBitsWithoutImplicit))]
  have hm_ne : m ≠ 0#_ := fun h0 => by have := congrArg BitVec.msb h0; simp [hm_msb] at this
  exact ⟨packBits f false (-1#_) m, by
    change ((packBits f false (-1#_) m).exp == -1#_ && (packBits f false (-1#_) m).mant != 0#_) &&
      (packBits f false (-1#_) m).mant.msb = true
    simp [he, hm, hm_msb, bne_iff_ne.mpr hm_ne]⟩

private theorem qnan_total (f : Format) : (qnan : WP (Bits f)).Total :=
  let ⟨q, hq⟩ := exists_qnan f; ⟨fun _ _ => trivial, q, fun _ hQ => hQ q hq⟩

private theorem qnan_neg_iff (Q : Bits f → Prop) : qnan Q ↔ qnan (fun r => Q r.neg) :=
  ⟨fun h r hr => h r.neg (by rw [bits_neg_isQNaN]; exact hr),
   fun h r hr => by simpa [bits_neg_neg] using h r.neg (by rw [bits_neg_isQNaN]; exact hr)⟩

private theorem ite_qnan_total (a b : Bits f) :
    WP.Total (fun Q => if a.isNaN then qnan Q else Q b) := by
  cases a.isNaN
  · exact ⟨trivial, b, fun _ h => h⟩
  · exact qnan_total f

private theorem ite_qnan_sym (a : Bits f) {b : Bits f} (Q : Bits f → Prop) :
    (if a.isNaN then qnan Q else Q b.neg) ↔ (if a.neg.isNaN then qnan (fun r => Q r.neg) else Q b.neg) := by
  rw [bits_neg_isNaN]; cases a.isNaN
  · exact Iff.rfl
  · simp only [↓reduceIte]; exact qnan_neg_iff Q

private theorem wp_total_of_sym {up dn : Bits f → WP (Bits f)} {a : Bits f}
    (hsym : ∀ Q, dn a Q ↔ up a.neg (fun r => Q r.neg)) (htot : (up a.neg).Total) : (dn a).Total :=
  let ⟨hdef, r, hall⟩ := htot; ⟨(hsym _).mpr hdef, r.neg, fun Q hQ => hall (fun u => Q u.neg) ((hsym Q).mp hQ)⟩

private theorem ite_compose {a : Bits f} {g h : Bits f → Bits f} {P : Bits f → Prop}
    (hna : a.isNaN = false) (hgn : (g a).isNaN = false) (hp : P (h (g a))) :
    if a.isNaN then qnan (fun r => if r.isNaN then qnan P else P (h r))
    else if (g a).isNaN then qnan P else P (h (g a)) := by
  simp only [hna, hgn, Bool.false_eq_true, ↓reduceIte]; exact hp

section
open NondetFloat
variable (a : Bits f) (Q : Bits f → Prop)

theorem nondetFloat_nextUp_total : (nextUp a).Total := ite_qnan_total a _
theorem nondetFloat_nextDown_sign_sym : nextDown a Q ↔ nextUp a.neg (fun r => Q r.neg) := ite_qnan_sym a Q
theorem nondetFloat_nextDown_total : (nextDown a).Total := wp_total_of_sym (nondetFloat_nextDown_sign_sym a) (nondetFloat_nextUp_total a.neg)
theorem nondetFloat_nextUp_sign_sym : nextUp a Q ↔ nextDown a.neg (fun r => Q r.neg) := sym_inv nondetFloat_nextDown_sign_sym

end

theorem nondetFloat_nextDown_nextUp_toRat? {a : Bits f} (hna : a.isNaN = false) (hinf : a ≠ Bits.inf f false) :
    NondetFloat.nextUp a (fun r => NondetFloat.nextDown r (fun b => b.toRat? = a.toRat?)) :=
  ite_compose hna (nextUpIEEE_not_isNaN hna) (nextDownIEEE_nextUpIEEE_toRat? hna hinf)

theorem nondetFloat_nextUp_nextDown_toRat? {a : Bits f} (hna : a.isNaN = false) (hinf : a ≠ Bits.inf f true) :
    NondetFloat.nextDown a (fun r => NondetFloat.nextUp r (fun b => b.toRat? = a.toRat?)) :=
  ite_compose hna (nextDownIEEE_not_isNaN hna) (nextUpIEEE_nextDownIEEE_toRat? hna hinf)

section
open NondetFlushFloat
variable (a : Bits f) (Q : Bits f → Prop)

theorem nondetFlush_nextUp_total : (nextUp a).Total := ite_qnan_total a _
theorem nondetFlush_nextDown_sign_sym : nextDown a Q ↔ nextUp a.neg (fun r => Q r.neg) := ite_qnan_sym a Q
theorem nondetFlush_nextDown_total : (nextDown a).Total := wp_total_of_sym (nondetFlush_nextDown_sign_sym a) (nondetFlush_nextUp_total a.neg)

theorem nondetFlush_nextUp_no_subnormal : nextUp a (fun r => r.isSubnormal = false) := by
  unfold nextUp; cases a.isNaN
  · exact nextUpNormal_not_isSubnormal a
  · intro r hr; have hna : r.isNaN = true := by unfold Bits.isQNaN at hr; simp_all
    exact not_isSubnormal_of_magNat (Or.inr (by have := (bits_isNaN_iff_magNat r).mp hna; have := infMag_pos f; omega))

theorem nondetFlush_nextDown_no_subnormal : nextDown a (fun r => r.isSubnormal = false) :=
  (nondetFlush_nextDown_sign_sym a _).mpr (by simpa [bits_neg_isSubnormal] using nondetFlush_nextUp_no_subnormal a.neg)

theorem nondetFlush_nextUp_sign_sym : nextUp a Q ↔ nextDown a.neg (fun r => Q r.neg) :=
  sym_inv nondetFlush_nextDown_sign_sym

end

theorem nondetFlush_nextDown_nextUp_toNormalRat? {a : Bits f}
    (hna : a.isNaN = false) (hns : a.isSubnormal = false) (hinf : a ≠ Bits.inf f false) :
    NondetFlushFloat.nextUp a (fun r => NondetFlushFloat.nextDown r (fun b => b.toNormalRat? = a.toNormalRat?)) :=
  ite_compose hna (nextUpNormal_not_isNaN hna) (nextDownNormal_nextUpNormal_toNormalRat? hna hns hinf)

theorem nondetFlush_nextUp_nextDown_toNormalRat? {a : Bits f}
    (hna : a.isNaN = false) (hns : a.isSubnormal = false) (hinf : a ≠ Bits.inf f true) :
    NondetFlushFloat.nextDown a (fun r => NondetFlushFloat.nextUp r (fun b => b.toNormalRat? = a.toNormalRat?)) :=
  ite_compose hna (nextDownNormal_not_isNaN hna) (nextUpNormal_nextDownNormal_toNormalRat? hna hns hinf)

section
open NondetMaybeFlushFloat
variable (a : Bits f) (Q : Bits f → Prop)

theorem nondetMaybeFlush_nextUp_total : (nextUp a).Total := by
  unfold nextUp; cases a.isNaN
  · exact ⟨⟨trivial, trivial⟩, a.nextUpIEEE, fun _ hQ => hQ.1⟩
  · exact qnan_total f

theorem nondetMaybeFlush_nextDown_sign_sym : nextDown a Q ↔ nextUp a.neg (fun r => Q r.neg) := by
  unfold nextDown nextUp; rw [bits_neg_isNaN]
  cases a.isNaN
  · simp [Bits.nextDownIEEE, Bits.nextDownNormal]
  · simp only [↓reduceIte]; exact qnan_neg_iff Q

theorem nondetMaybeFlush_nextDown_total : (nextDown a).Total :=
  wp_total_of_sym (nondetMaybeFlush_nextDown_sign_sym a) (nondetMaybeFlush_nextUp_total a.neg)

theorem nondetMaybeFlush_nextUp_sign_sym : nextUp a Q ↔ nextDown a.neg (fun r => Q r.neg) :=
  sym_inv nondetMaybeFlush_nextDown_sign_sym

end

section
open NondetNormalFloat
variable (a : Bits f) (Q : Bits f → Prop)

theorem nondetNormal_nextUp_total : (nextUp a).Total := by
  unfold nextUp; cases a.isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · have ⟨hs, he, _⟩ := bits_zero_fields f true; exact ⟨fun _ _ _ => trivial, Bits.zero f true, fun _ hQ => hQ _ hs he⟩
    · split
      · exact ⟨⟨fun _ _ _ => trivial, trivial⟩, Bits.minNormal f false, fun _ hQ => hQ.2⟩
      · split
        · exact ⟨⟨fun _ _ _ => trivial, trivial⟩, Bits.minNormal f false, fun _ hQ => hQ.2⟩
        · exact ⟨trivial, a.nextUpNormal, fun _ hQ => hQ⟩
  · exact qnan_total f

theorem nondetNormal_nextDown_total : (nextDown a).Total := wp_total_of_sym (fun _ => Iff.rfl) (nondetNormal_nextUp_total a.neg)
theorem nondetNormal_nextDown_sign_sym : nextDown a Q ↔ nextUp a.neg (fun r => Q r.neg) := Iff.rfl
theorem nondetNormal_nextUp_sign_sym : nextUp a Q ↔ nextDown a.neg (fun r => Q r.neg) := sym_inv nondetNormal_nextDown_sign_sym

end

/-! ## Section 5: Outward-Rounding Soundness (Interval Arithmetic / NumOpt) -/

/-- Upper-bound predicate on `Val`: `q ≤ v` (`True` at `+∞`, `q ≤ rv` at finite `rv`, `False` at `-∞`/`NaN`). -/
def valGeRat (q : Rat) : Val → Prop
  | .fin _ rv => q ≤ rv
  | .inf false => True
  | _ => False

/-- Lower-bound predicate on `Val`: `v ≤ q` (`True` at `-∞`, `rv ≤ q` at finite `rv`, `False` at `+∞`/`NaN`). -/
def valLeRat (q : Rat) : Val → Prop
  | .fin _ rv => rv ≤ q
  | .inf true => True
  | _ => False

/-- Upper-bound predicate for `sqrt x`: `v` is `+∞` or finite `rv ≥ 0` with `x ≤ rv * rv`. -/
def valSqrtUpper (x : Rat) : Val → Prop
  | .fin _ rv => 0 ≤ rv ∧ x ≤ rv * rv
  | .inf false => True
  | _ => False

/-- Lower-bound predicate for `sqrt x`: `v` is `-∞` or finite `rv` with `rv ≤ 0 ∨ rv * rv ≤ x`. -/
def valSqrtLower (x : Rat) : Val → Prop
  | .fin _ rv => rv ≤ 0 ∨ rv * rv ≤ x
  | .inf true => True
  | _ => False

theorem bits_val_of_toRat? {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    a.val = .fin a.sign q := by
  have hne := (bits_magNat_lt_infMag_iff a).mp ((bits_toRat?_isSome_iff_magNat_lt a).mp ⟨q, h⟩)
  unfold Bits.toRat? at h
  cases hv : a.val with
  | nan | inf _ => rw [hv] at h; cases h
  | fin s rv =>
    rw [hv] at h; cases Option.some.inj h
    have hs : s = a.sign := by unfold Bits.val at hv; simp [hne] at hv; exact hv.1.symm
    rw [hs]

private theorem bits_eq_inf_of_val {r : Bits f} {s : Bool} (hv : r.val = .inf s) : r = Bits.inf f s := by
  have hna : r.isNaN = false := by
    cases h : r.isNaN
    · rfl
    · rw [(bits_isNaN_iff_val_eq_nan r).mp h] at hv; cases hv
  cases Nat.eq_or_lt_of_le ((bits_not_isNaN_iff_magNat r).mp hna) with
  | inl heq =>
    have h1 := (bits_magNat_eq_infMag_iff r).mp heq
    have h2 : r.val = .inf r.sign := (congrArg Bits.val h1).trans (bits_val_inf f r.sign)
    rw [hv] at h2; cases h2; exact h1
  | inr hlt =>
    have ⟨_, hrv⟩ := (bits_toRat?_isSome_iff_magNat_lt r).mpr hlt
    rw [bits_val_of_toRat? hrv] at hv; cases hv

private theorem nonneg_of_val_fin_false {r : Bits f} {rv : Rat} (hv : r.val = .fin false rv) : 0 ≤ rv := by
  have hr : r.toRat? = some rv := by unfold Bits.toRat?; rw [hv]
  have hs : r.sign = false := (Val.fin.inj ((bits_val_of_toRat? hr).symm.trans hv)).1
  have hq := toRat?_val hr; simp [hs] at hq; rw [hq]; exact magVal_nonneg f _

private theorem rounds_inf_nextUp {nu : Bits f → Bits f} {q : Rat} {zs : Option Bool} {r : Bits f} {s : Bool}
    (hpos : nu (Bits.inf f false) = Bits.inf f false) (hneg : nu (Bits.inf f true) = Bits.maxFinite f true)
    (hv : r.val = .inf s) (h : SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)) :
    valGeRat q (nu r).val := by
  rw [bits_eq_inf_of_val hv]
  cases s
  · rw [hpos, bits_val_inf]; trivial
  · have hq : q < -maxFinite f := h.2.elim id fun hgt => by
      have : (0 : Rat) < q := by have := one_lt_maxFinite f; grind
      have := h.1.2.1 this; cases this
    have hmf : (Bits.maxFinite f true).toRat? = some (-maxFinite f) := by simpa using bits_maxFinite_toRat? f true
    rw [hneg, bits_val_of_toRat? hmf]; exact Rat.le_of_lt hq

private theorem rounds_inf_nextDown {nd : Bits f → Bits f} {q : Rat} {zs : Option Bool} {r : Bits f} {s : Bool}
    (hpos : nd (Bits.inf f false) = Bits.maxFinite f false) (hneg : nd (Bits.inf f true) = Bits.inf f true)
    (hv : r.val = .inf s) (h : SignOk q zs s ∧ (q < -maxFinite f ∨ maxFinite f < q)) :
    valLeRat q (nd r).val := by
  rw [bits_eq_inf_of_val hv]
  cases s
  · have hq : maxFinite f < q := h.2.elim (fun hlt => by
      have : q < 0 := by have := one_lt_maxFinite f; grind
      have := h.1.1 this; cases this) id
    have hmf : (Bits.maxFinite f false).toRat? = some (maxFinite f) := by simpa using bits_maxFinite_toRat? f false
    rw [hpos, bits_val_of_toRat? hmf]; exact Rat.le_of_lt hq
  · rw [hneg, bits_val_inf]; trivial

private theorem rounds_fin_nextUp (G : BitGrid f) {q rv : Rat} {r : Bits f} (hr : G.val r = some rv)
    (hbr : ∀ g, (∃ c, G.val c = some g) → (g ≤ q → g ≤ rv) ∧ (q ≤ g → rv ≤ g)) :
    valGeRat q (G.nu r).val := by
  have hrr := G.htoRat hr
  by_cases hm : rv = maxFinite f
  · have hmf : r = Bits.maxFinite f false := bits_toRat?_eq_maxFinite_iff.mp (hm ▸ hrr)
    rw [hmf, G.hmax, bits_val_inf]; trivial
  · have ⟨ru, hru, hgt, _⟩ := G.hspec hr (by have := (bits_toRat?_bounds hrr).2; grind)
    rw [bits_val_of_toRat? (G.htoRat hru)]
    exact if hle : q ≤ ru then hle else by have := (hbr ru ⟨_, hru⟩).1 (by grind); grind

private theorem rounds_fin_nextDown (G : BitGrid f) {q rv : Rat} {r : Bits f} (hr : G.val r = some rv)
    (hbr : ∀ g, (∃ c, G.val c = some g) → (g ≤ q → g ≤ rv) ∧ (q ≤ g → rv ≤ g)) :
    valLeRat q (G.nu r.neg).neg.val := by
  have hrr := G.htoRat hr
  by_cases hm : rv = -maxFinite f
  · have hmf : r = Bits.maxFinite f true := bits_toRat?_eq_neg_maxFinite_iff.mp (hm ▸ hrr)
    rw [hmf, bits_neg_maxFinite]; simp [G.hmax, bits_neg_inf, bits_val_inf]; trivial
  · have ⟨rd, hrd, hlt, _⟩ := bg_dnSpec G hr (by have := (bits_toRat?_bounds hrr).1; grind)
    rw [bits_val_of_toRat? (G.htoRat hrd)]
    exact if hle : rd ≤ q then hle else by have := (hbr rd ⟨_, hrd⟩).2 (by grind); grind

private theorem sqrtRounds_fin_nextUp (G : BitGrid f) {x rv : Rat} {r : Bits f}
    (hr : G.val r = some rv) (hrv_nn : 0 ≤ rv)
    (hbr : ∀ g, (∃ c, G.val c = some g) → ((g ≤ 0 ∨ g * g ≤ x) → g ≤ rv) ∧ (0 ≤ g ∧ x ≤ g * g → rv ≤ g)) :
    valSqrtUpper x (G.nu r).val := by
  have hrr := G.htoRat hr
  by_cases hm : rv = maxFinite f
  · have hmf : r = Bits.maxFinite f false := bits_toRat?_eq_maxFinite_iff.mp (hm ▸ hrr)
    rw [hmf, G.hmax, bits_val_inf]; trivial
  · have ⟨ru, hru, hgt, _⟩ := G.hspec hr (by have := (bits_toRat?_bounds hrr).2; grind)
    rw [bits_val_of_toRat? (G.htoRat hru)]
    exact ⟨by grind, if hle : x ≤ ru * ru then hle else by have := (hbr ru ⟨_, hru⟩).1 (Or.inr (by grind)); grind⟩

private theorem sqrtRounds_fin_nextDown (G : BitGrid f) {x rv : Rat} {r : Bits f}
    (hr : G.val r = some rv) (hrv_nn : 0 ≤ rv)
    (hbr : ∀ g, (∃ c, G.val c = some g) → ((g ≤ 0 ∨ g * g ≤ x) → g ≤ rv) ∧ (0 ≤ g ∧ x ≤ g * g → rv ≤ g)) :
    valSqrtLower x (G.nu r.neg).neg.val := by
  have ⟨rd, hrd, hlt, _⟩ := bg_dnSpec G hr (by have := one_lt_maxFinite f; grind)
  rw [bits_val_of_toRat? (G.htoRat hrd)]
  exact if hle0 : rd ≤ 0 then Or.inl hle0 else Or.inr
    (if hsq : rd * rd ≤ x then hsq else by have := (hbr rd ⟨_, hrd⟩).2 ⟨by grind, by grind⟩; grind)

section
variable {q x : Rat} {zs : Option Bool} {r : Bits f}

/-- IEEE gradual outward-rounding upper bound (`NondetFloat` via `nextUpIEEE`). -/
theorem nondetFloat_rounds_nextUpIEEE (h : NondetFloat.Rounds f q zs r) :
    valGeRat q (Bits.nextUpIEEE r).val := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal at h
  cases hv : r.val with
  | nan => rw [hv] at h; exact False.elim h
  | inf s => rw [hv] at h; exact rounds_inf_nextUp (nextUpIEEE_posInf f) (nextUpIEEE_negInf f) hv h
  | fin s rv => rw [hv] at h; exact rounds_fin_nextUp (ieeeGrid f) (by change r.toRat? = _; unfold Bits.toRat?; rw [hv]) h.2

/-- IEEE gradual outward-rounding lower bound (`NondetFloat` via `nextDownIEEE`). -/
theorem nondetFloat_rounds_nextDownIEEE (h : NondetFloat.Rounds f q zs r) :
    valLeRat q (Bits.nextDownIEEE r).val := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal at h
  cases hv : r.val with
  | nan => rw [hv] at h; exact False.elim h
  | inf s => rw [hv] at h; exact rounds_inf_nextDown (nextDownIEEE_posInf f) (nextDownIEEE_negInf f) hv h
  | fin s rv => rw [hv] at h; exact rounds_fin_nextDown (ieeeGrid f) (by change r.toRat? = _; unfold Bits.toRat?; rw [hv]) h.2

theorem nondetFloat_sqrtRounds_nextUpIEEE (h : NondetFloat.SqrtRounds f x r) :
    valSqrtUpper x (Bits.nextUpIEEE r).val :=
  let ⟨_, hv, hbr⟩ := h
  sqrtRounds_fin_nextUp (ieeeGrid f) (by change r.toRat? = _; unfold Bits.toRat?; rw [hv]) (nonneg_of_val_fin_false hv) hbr

theorem nondetFloat_sqrtRounds_nextDownIEEE (h : NondetFloat.SqrtRounds f x r) :
    valSqrtLower x (Bits.nextDownIEEE r).val :=
  let ⟨_, hv, hbr⟩ := h
  sqrtRounds_fin_nextDown (ieeeGrid f) (by change r.toRat? = _; unfold Bits.toRat?; rw [hv]) (nonneg_of_val_fin_false hv) hbr

private theorem nondetFloat_rounds_not_isNaN (hr : NondetFloat.Rounds f q zs r) : r.isNaN = false := by
  cases h : r.isNaN
  · rfl
  · unfold NondetFloat.Rounds NondetFloat.RoundsVal at hr
    rw [(bits_isNaN_iff_val_eq_nan r).mp h] at hr; exact False.elim hr

end

private theorem minNormal_val (f : Format) (s : Bool) :
    (Bits.minNormal f s).val = .fin s (if s then -minNormal f else minNormal f) := by
  rw [bits_val_of_toRat? (bits_minNormal_toRat? f s), (bits_minNormal_fields f s).1]

private theorem realize_ite {R : Bits f → Prop} {g : Bits f → Bits f} {P : Bits f → Prop}
    (hna : ∀ {r}, R r → r.isNaN = false) (hp : ∀ {r}, R r → P (g r)) :
    ∀ r, R r → (if r.isNaN then qnan P else P (g r)) := fun _ hr => by
  simp only [hna hr, Bool.false_eq_true, ↓reduceIte]; exact hp hr

section
variable (q : Rat) (zs : Option Bool)

theorem nondetFloat_realize_nextUp :
    NondetFloat.realize f (.fin q zs) (fun r => NondetFloat.nextUp r (fun u => valGeRat q u.val)) :=
  realize_ite nondetFloat_rounds_not_isNaN nondetFloat_rounds_nextUpIEEE

theorem nondetFloat_realize_nextDown :
    NondetFloat.realize f (.fin q zs) (fun r => NondetFloat.nextDown r (fun d => valLeRat q d.val)) :=
  realize_ite nondetFloat_rounds_not_isNaN nondetFloat_rounds_nextDownIEEE

end

section
variable {q x : Rat} {zs : Option Bool} {r : Bits f}

/-- FTZ-safe outward-rounding upper bound (`NondetNormalFloat` via `nextUpNormal`). -/
theorem nondetNormal_rounds_nextUpNormal (h : NondetNormalFloat.Rounds f q zs r) :
    valGeRat q r.nextUpNormal.val := by
  unfold NondetNormalFloat.Rounds at h
  cases hnv : r.normVal? with
  | none =>
    rw [hnv] at h
    rw [nextUpNormal_subnormal ((bits_normVal?_eq_none_iff_isSubnormal r).mp hnv), minNormal_val]
    have := minNormal_pos f; cases hs : r.sign <;> simp [hs] at h <;> change q ≤ minNormal f <;> grind
  | some v =>
    rw [hnv] at h
    cases v with
    | nan => exact False.elim h
    | inf s => exact rounds_inf_nextUp (nextUpNormal_posInf f) (nextUpNormal_negInf f) (bits_val_of_normVal?_eq_some hnv) h
    | fin s rv => exact rounds_fin_nextUp (normalGrid f) (by change r.toNormalRat? = _; unfold Bits.toNormalRat?; rw [hnv]) h.2

/-- FTZ-safe outward-rounding lower bound (`NondetNormalFloat` via `nextDownNormal`). -/
theorem nondetNormal_rounds_nextDownNormal (h : NondetNormalFloat.Rounds f q zs r) :
    valLeRat q r.nextDownNormal.val := by
  unfold NondetNormalFloat.Rounds at h
  cases hnv : r.normVal? with
  | none =>
    rw [hnv] at h
    rw [nextDownNormal_subnormal ((bits_normVal?_eq_none_iff_isSubnormal r).mp hnv), minNormal_val]
    have := minNormal_pos f; cases hs : r.sign <;> simp [hs] at h <;> change -minNormal f ≤ q <;> grind
  | some v =>
    rw [hnv] at h
    cases v with
    | nan => exact False.elim h
    | inf s => exact rounds_inf_nextDown (nextDownNormal_posInf f) (nextDownNormal_negInf f) (bits_val_of_normVal?_eq_some hnv) h
    | fin s rv => exact rounds_fin_nextDown (normalGrid f) (by change r.toNormalRat? = _; unfold Bits.toNormalRat?; rw [hnv]) h.2

theorem nondetNormal_sqrtRounds_nextUpNormal (h : NondetNormalFloat.SqrtRounds f x r) :
    valSqrtUpper x r.nextUpNormal.val := by
  unfold NondetNormalFloat.SqrtRounds at h
  cases hnv : r.normVal? with
  | none =>
    rw [hnv] at h; rw [nextUpNormal_subnormal ((bits_normVal?_eq_none_iff_isSubnormal r).mp hnv), minNormal_val]
    exact ⟨Rat.le_of_lt (minNormal_pos f), Rat.le_of_lt h.2.2⟩
  | some v =>
    rw [hnv] at h
    cases v with
    | nan | inf _ => exact False.elim h
    | fin s rv =>
      cases s
      · exact sqrtRounds_fin_nextUp (normalGrid f) (by change r.toNormalRat? = _; unfold Bits.toNormalRat?; rw [hnv])
          (nonneg_of_val_fin_false (bits_val_of_normVal?_eq_some hnv)) h
      · exact False.elim h

theorem nondetNormal_sqrtRounds_nextDownNormal (h : NondetNormalFloat.SqrtRounds f x r) :
    valSqrtLower x r.nextDownNormal.val := by
  unfold NondetNormalFloat.SqrtRounds at h
  cases hnv : r.normVal? with
  | none =>
    rw [hnv] at h; rw [nextDownNormal_subnormal ((bits_normVal?_eq_none_iff_isSubnormal r).mp hnv), minNormal_val]
    have := minNormal_pos f; exact Or.inl (by grind)
  | some v =>
    rw [hnv] at h
    cases v with
    | nan | inf _ => exact False.elim h
    | fin s rv =>
      cases s
      · exact sqrtRounds_fin_nextDown (normalGrid f) (by change r.toNormalRat? = _; unfold Bits.toNormalRat?; rw [hnv])
          (nonneg_of_val_fin_false (bits_val_of_normVal?_eq_some hnv)) h
      · exact False.elim h

/-- FTZ-safe outward rounding for `NondetMaybeFlushFloat`. -/
theorem nondetMaybeFlush_rounds_nextUpNormal (h : NondetMaybeFlushFloat.Rounds f q zs r) : valGeRat q r.nextUpNormal.val :=
  nondetNormal_rounds_nextUpNormal (FloatModelLattice.maybeFlush_rounds_imp_normal h)

theorem nondetMaybeFlush_rounds_nextDownNormal (h : NondetMaybeFlushFloat.Rounds f q zs r) : valLeRat q r.nextDownNormal.val :=
  nondetNormal_rounds_nextDownNormal (FloatModelLattice.maybeFlush_rounds_imp_normal h)

theorem nondetMaybeFlush_sqrtRounds_nextUpNormal (h : NondetMaybeFlushFloat.SqrtRounds f x r) : valSqrtUpper x r.nextUpNormal.val :=
  nondetNormal_sqrtRounds_nextUpNormal (FloatModelLattice.maybeFlush_sqrtRounds_imp_normal h)

theorem nondetMaybeFlush_sqrtRounds_nextDownNormal (h : NondetMaybeFlushFloat.SqrtRounds f x r) : valSqrtLower x r.nextDownNormal.val :=
  nondetNormal_sqrtRounds_nextDownNormal (FloatModelLattice.maybeFlush_sqrtRounds_imp_normal h)

/-- FTZ-safe outward rounding for `NondetFlushFloat` (`DAZ = FTZ = 1`). -/
theorem nondetFlush_rounds_nextUpNormal (h : NondetFlushFloat.Rounds f q zs r) : valGeRat q r.nextUpNormal.val :=
  nondetMaybeFlush_rounds_nextUpNormal (FloatModelLattice.flush_rounds_imp_maybeFlush h)

theorem nondetFlush_rounds_nextDownNormal (h : NondetFlushFloat.Rounds f q zs r) : valLeRat q r.nextDownNormal.val :=
  nondetMaybeFlush_rounds_nextDownNormal (FloatModelLattice.flush_rounds_imp_maybeFlush h)

theorem nondetFlush_sqrtRounds_nextUpNormal (h : NondetFlushFloat.SqrtRounds f x r) : valSqrtUpper x r.nextUpNormal.val :=
  nondetMaybeFlush_sqrtRounds_nextUpNormal (FloatModelLattice.flush_sqrtRounds_imp_maybeFlush h)

theorem nondetFlush_sqrtRounds_nextDownNormal (h : NondetFlushFloat.SqrtRounds f x r) : valSqrtLower x r.nextDownNormal.val :=
  nondetMaybeFlush_sqrtRounds_nextDownNormal (FloatModelLattice.flush_sqrtRounds_imp_maybeFlush h)

private theorem nondetNormal_rounds_not_isNaN (hr : NondetNormalFloat.Rounds f q zs r) : r.isNaN = false := by
  cases h : r.isNaN
  · rfl
  · unfold NondetNormalFloat.Rounds at hr
    have hv := (bits_isNaN_iff_val_eq_nan r).mp h
    cases hnv : r.normVal? with
    | none =>
      have := (bits_isNaN_iff_magNat r).mp h
      have := ((bits_isSubnormal_iff_magNat r).mp ((bits_normVal?_eq_none_iff_isSubnormal r).mp hnv)).2
      have := infMag_pos f; omega
    | some v =>
      have hv2 := bits_val_of_normVal?_eq_some hnv
      rw [hv] at hv2; cases hv2; rw [hnv] at hr; exact False.elim hr

end

section
variable (q : Rat) (zs : Option Bool)

/-- WP-level FTZ-safe outward rounding for `NondetNormalFloat`, `NondetMaybeFlushFloat`, and `NondetFlushFloat`. -/
theorem nondetNormal_realize_nextUpNormal :
    NondetNormalFloat.realize f (.fin q zs) (fun r => NondetFlushFloat.nextUp r (fun u => valGeRat q u.val)) :=
  realize_ite nondetNormal_rounds_not_isNaN nondetNormal_rounds_nextUpNormal

theorem nondetNormal_realize_nextDownNormal :
    NondetNormalFloat.realize f (.fin q zs) (fun r => NondetFlushFloat.nextDown r (fun d => valLeRat q d.val)) :=
  realize_ite nondetNormal_rounds_not_isNaN nondetNormal_rounds_nextDownNormal

theorem nondetMaybeFlush_realize_nextUpNormal :
    NondetMaybeFlushFloat.realize f (.fin q zs)
      (fun r => NondetFlushFloat.nextUp r (fun u => valGeRat q u.val)) :=
  fun r hr => nondetNormal_realize_nextUpNormal q zs r (FloatModelLattice.maybeFlush_rounds_imp_normal hr)

theorem nondetMaybeFlush_realize_nextDownNormal :
    NondetMaybeFlushFloat.realize f (.fin q zs)
      (fun r => NondetFlushFloat.nextDown r (fun d => valLeRat q d.val)) :=
  fun r hr => nondetNormal_realize_nextDownNormal q zs r (FloatModelLattice.maybeFlush_rounds_imp_normal hr)

theorem nondetFlush_realize_nextUpNormal :
    NondetFlushFloat.realize f (.fin q zs)
      (fun r => NondetFlushFloat.nextUp r (fun u => valGeRat q u.val)) :=
  fun r hr => nondetMaybeFlush_realize_nextUpNormal q zs r (FloatModelLattice.flush_rounds_imp_maybeFlush hr)

theorem nondetFlush_realize_nextDownNormal :
    NondetFlushFloat.realize f (.fin q zs)
      (fun r => NondetFlushFloat.nextDown r (fun d => valLeRat q d.val)) :=
  fun r hr => nondetMaybeFlush_realize_nextDownNormal q zs r (FloatModelLattice.flush_rounds_imp_maybeFlush hr)

end

/-- Parametric counterexample showing `nextUpIEEE` is unsound under FTZ for every `f : Format`. -/
theorem nextUpIEEE_unsound_under_ftz (f : Format) :
    ∃ q : Rat, ∃ r : Bits f,
      NondetFlushFloat.Rounds f q (some false) r ∧
      NondetMaybeFlushFloat.Rounds f q (some false) r ∧
      NondetNormalFloat.Rounds f q (some false) r ∧
      ¬ valGeRat q (Bits.nextUpIEEE r).val := by
  let q : Rat := (3 : Rat) * (2 : Rat) ^ (f.minExponent - 1)
  have hpos_half := rat_zpow_pos (f.minExponent - 1)
  have h2min : (2 : Rat) ^ f.minExponent = (2 : Rat) * (2 : Rat) ^ (f.minExponent - 1) := by
    conv => lhs; rw [show f.minExponent = 1 + (f.minExponent - 1) by omega]
    rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_one]
  have hmin_ge : (2 : Rat) * (2 : Rat) ^ f.minExponent ≤ minNormal f := by
    unfold minNormal
    rw [show emin f = (f.mantissaBitsWithoutImplicit : Int) + f.minExponent by rw [minExponent_eq]; omega,
      Rat.zpow_add (by decide : (2 : Rat) ≠ 0), ← rat_two_zpow_natCast]
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.le_self_pow (by have := f.hm; omega) 2)) (Rat.le_of_lt (rat_zpow_pos _))
  have hflush : NondetFlushFloat.Rounds f q (some false) (Bits.zero f false) := by
    unfold NondetFlushFloat.Rounds; rw [bits_normVal?_zero]
    exact ⟨⟨fun h => by grind, fun _ => rfl, fun h => by grind⟩, Or.inr ⟨rfl, by unfold Rat.abs; grind⟩⟩
  have hmf := FloatModelLattice.flush_rounds_imp_maybeFlush hflush
  refine ⟨q, Bits.zero f false, hflush, hmf, FloatModelLattice.maybeFlush_rounds_imp_normal hmf, ?_⟩
  rw [nextUpIEEE_zero, bits_val_of_toRat? (bits_minSubnormal_toRat? f)]
  show ¬(q ≤ (2 : Rat) ^ f.minExponent); grind

/-! ## Section 6: All Bridges, Lattice Arrows, 6-Way Agreement & Non-Arrow Separations -/

/-! ### 6.1 Exact `Option` ↔ `NondetExact*` Bi-Directional Bridges -/

private theorem eg_bridgeUp (G : ExactGrid f)
    (a : G.T) (ba : Bits f) (ha : G.B.val ba = some (G.val a)) (Q : Bits f → Prop) :
    (∃ qa r, G.B.val ba = some qa ∧ qa < maxFinite f ∧ G.B.val (G.B.nu ba) = some r ∧
      ((∃ u, G.B.val u = some r) ∧ ∀ u, G.B.val u = some r → Q u)) ↔
      (match G.nextUp a with | none => False | some r => ∀ u, G.B.val u = some (G.val r) → Q u) := by
  cases h : G.nextUp a with
  | none =>
    have hmax := (G.nextUp_none a).mp h; simp only [iff_false]; rintro ⟨qa, _, hba, hlt, _, _⟩
    rw [ha] at hba; have := Option.some.inj hba; grind
  | some r =>
    have ⟨hlt, hmin⟩ := (G.nextUp_some a r).mp h; have ⟨b, hb⟩ := (G.rep_iff _).mp (G.exact r)
    have hlt_max : G.val a < maxFinite f := by have := (bits_toRat?_bounds (G.B.htoRat hb)).2; grind
    have ⟨rv, hrv, hgt, hmin'⟩ := G.B.hspec ha hlt_max
    have := hmin rv ((G.rep_iff rv).mpr ⟨_, hrv⟩) hgt; have := hmin' (G.val r) ((G.rep_iff _).mp (G.exact r)) hlt
    rw [show rv = G.val r by grind] at hrv
    exact ⟨fun ⟨_, _, _, _, hrv', _, hpin⟩ => by rw [hrv] at hrv'; cases hrv'; exact hpin,
      fun hQ => ⟨G.val a, G.val r, ha, hlt_max, hrv, ⟨_, hrv⟩, hQ⟩⟩

private theorem eg_bridgeDn (G : ExactGrid f) (a : G.T) (Q : Bits f → Prop) :
    (match G.nextUp (G.neg a) with | none => False | some r => ∀ u, G.B.val u = some (G.val r) → Q u.neg) ↔
      (match (G.nextUp (G.neg a)).map G.neg with | none => False | some r => ∀ u, G.B.val u = some (G.val r) → Q u) := by
  cases G.nextUp (G.neg a) with
  | none => exact Iff.rfl
  | some r =>
    simp only [Option.map_some, G.val_neg]
    exact ⟨fun h u hu => by have := h u.neg (by simpa using bg_neg hu); rwa [bits_neg_neg] at this,
      fun h u hu => h u.neg (bg_neg hu)⟩

private theorem havoc_exact_bridge {w : WP (Bits f)} {opt : Option (ExactFloat f)} {Q : Bits f → Prop}
    (h : w Q ↔ exactPartialToBitsWP (ExactFloat.WP.ofOption opt) Q) : havoc w Q ↔ exactToBitsWP opt Q := by
  cases opt <;> simp only [exactToBitsWP, exactPartialToBitsWP, ExactFloat.WP.ofOption] at h ⊢
  · simp [havoc, h]
  · exact ⟨fun p => p.elim h.mp fun hall u _ => hall u, fun hq => Or.inl (h.mpr hq)⟩

private theorem havoc_exactNormal_bridge {w : WP (Bits f)} {opt : Option (ExactNormalFloat f)} {Q : Bits f → Prop}
    (h : w Q ↔ exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption opt) Q) : havoc w Q ↔ exactNormalToBitsWP opt Q := by
  cases opt <;> simp only [exactNormalToBitsWP, exactNormalPartialToBitsWP, ExactNormalFloat.WP.ofOption] at h ⊢
  · simp [havoc, h]
  · exact ⟨fun p => p.elim h.mp fun hall u _ => hall u, fun hq => Or.inl (h.mpr hq)⟩

section
variable (a : ExactFloat f) (ba : Bits f) (ha : ba.toRat? = some a.val) (Q : Bits f → Prop)
include ha

theorem exact_nextUp_iff :
    NondetExactFloat.nextUp ba Q ↔ exactPartialToBitsWP (ExactFloat.WP.ofOption a.nextUp) Q := by
  have h := (nondetExact_nextUp_iff_bits ba Q).trans (eg_bridgeUp (ieeeEG f) a ba ha Q)
  unfold exactPartialToBitsWP ExactFloat.WP.ofOption
  cases h' : a.nextUp <;> simpa [h', ieeeEG, ieeeGrid] using h

theorem havoc_exact_nextUp_iff : havoc (NondetExactFloat.nextUp ba) Q ↔ exactToBitsWP a.nextUp Q :=
  havoc_exact_bridge (exact_nextUp_iff a ba ha Q)

theorem exact_nextDown_iff :
    NondetExactFloat.nextDown ba Q ↔ exactPartialToBitsWP (ExactFloat.WP.ofOption a.nextDown) Q := by
  have h1 := exact_nextUp_iff a.neg ba.neg (bits_neg_toRat? ha) (fun r => Q r.neg)
  have h2 := eg_bridgeDn (ieeeEG f) a Q
  unfold NondetExactFloat.nextDown ExactFloat.nextDown
  unfold exactPartialToBitsWP ExactFloat.WP.ofOption at h1 ⊢
  cases h' : a.neg.nextUp
  · simpa [h'] using h1
  · simp only [h', ieeeEG, ieeeGrid, Option.map_some] at h1 h2 ⊢; exact h1.trans h2

theorem havoc_exact_nextDown_iff : havoc (NondetExactFloat.nextDown ba) Q ↔ exactToBitsWP a.nextDown Q :=
  havoc_exact_bridge (exact_nextDown_iff a ba ha Q)

end

section
variable (a : ExactNormalFloat f) (ba : Bits f) (ha : ba.toNormalRat? = some a.val) (Q : Bits f → Prop)
include ha

theorem exactNormal_nextUp_iff :
    NondetExactNormalFloat.nextUp ba Q ↔ exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption a.nextUp) Q := by
  have h := (nondetExactNormal_nextUp_iff_bits ba Q).trans (eg_bridgeUp (normalEG f) a ba ha Q)
  unfold exactNormalPartialToBitsWP ExactNormalFloat.WP.ofOption
  cases h' : a.nextUp <;> simpa [h', normalEG, normalGrid] using h

theorem havoc_exactNormal_nextUp_iff : havoc (NondetExactNormalFloat.nextUp ba) Q ↔ exactNormalToBitsWP a.nextUp Q :=
  havoc_exactNormal_bridge (exactNormal_nextUp_iff a ba ha Q)

theorem exactNormal_nextDown_iff :
    NondetExactNormalFloat.nextDown ba Q ↔ exactNormalPartialToBitsWP (ExactNormalFloat.WP.ofOption a.nextDown) Q := by
  have h1 := exactNormal_nextUp_iff a.neg ba.neg (bits_neg_toNormalRat? ha) (fun r => Q r.neg)
  have h2 := eg_bridgeDn (normalEG f) a Q
  unfold NondetExactNormalFloat.nextDown ExactNormalFloat.nextDown
  unfold exactNormalPartialToBitsWP ExactNormalFloat.WP.ofOption at h1 ⊢
  cases h' : a.neg.nextUp
  · simpa [h'] using h1
  · simp only [h', normalEG, normalGrid, Option.map_some] at h1 h2 ⊢; exact h1.trans h2

theorem havoc_exactNormal_nextDown_iff : havoc (NondetExactNormalFloat.nextDown ba) Q ↔ exactNormalToBitsWP a.nextDown Q :=
  havoc_exactNormal_bridge (exactNormal_nextDown_iff a ba ha Q)

end

/-! ### 6.2 All Valid Lattice Arrows -/

private theorem havoc_imp_det {w : WP (Bits f)} {a b : Bits f} {Q : Bits f → Prop}
    (h1 : w Q → if a.isNaN then qnan Q else Q b) (h : havoc w Q) :
    if a.isNaN then qnan Q else Q b :=
  h.elim h1 fun hall => by
    split
    · exact fun r _ => hall r
    · exact hall b

private theorem ite_and_l {c : Bool} {P Q R : Prop} (h : if c then P else Q ∧ R) : if c then P else Q := by
  split at h <;> simp_all

private theorem ite_and_r {c : Bool} {P Q R : Prop} (h : if c then P else Q ∧ R) : if c then P else R := by
  split at h <;> simp_all

section
variable (a : Bits f) (Q : Bits f → Prop)

/-- `NondetExactFloat → NondetFloat` (`nextUp`). -/
theorem nondetExact_imp_nondetFloat_nextUp
    (h : NondetExactFloat.nextUp a Q) : NondetFloat.nextUp a Q := by
  rcases (nondetExact_nextUp_iff_bits a Q).mp h with ⟨qa, _, ha, _, hr, _, hpin⟩
  have hna : a.isNaN = false := (bits_not_isNaN_iff_magNat a).mpr (by have := (bits_toRat?_isSome_iff_magNat_lt a).mp ⟨qa, ha⟩; omega)
  simp only [NondetFloat.nextUp, hna, Bool.false_eq_true, ↓reduceIte]; exact hpin _ hr

theorem havoc_nondetExact_imp_nondetFloat_nextUp (h : havoc (NondetExactFloat.nextUp a) Q) : NondetFloat.nextUp a Q :=
  havoc_imp_det (nondetExact_imp_nondetFloat_nextUp a Q) h

/-- `NondetExactFloat → NondetFloat` (`nextDown`). -/
theorem nondetExact_imp_nondetFloat_nextDown (h : NondetExactFloat.nextDown a Q) : NondetFloat.nextDown a Q :=
  (nondetFloat_nextDown_sign_sym a Q).mpr (nondetExact_imp_nondetFloat_nextUp a.neg _ h)

theorem havoc_nondetExact_imp_nondetFloat_nextDown (h : havoc (NondetExactFloat.nextDown a) Q) : NondetFloat.nextDown a Q :=
  havoc_imp_det (nondetExact_imp_nondetFloat_nextDown a Q) h

/-- `NondetExactNormalFloat → NondetFlushFloat` (`nextUp`). -/
theorem nondetExactNormal_imp_nondetFlush_nextUp
    (h : NondetExactNormalFloat.nextUp a Q) : NondetFlushFloat.nextUp a Q := by
  rcases (nondetExactNormal_nextUp_iff_bits a Q).mp h with ⟨_, _, ha, _, hr, _, hpin⟩
  simp only [NondetFlushFloat.nextUp, bits_isNaN_false_of_toNormalRat? ha, Bool.false_eq_true, ↓reduceIte]; exact hpin _ hr

theorem havoc_nondetExactNormal_imp_nondetFlush_nextUp (h : havoc (NondetExactNormalFloat.nextUp a) Q) : NondetFlushFloat.nextUp a Q :=
  havoc_imp_det (nondetExactNormal_imp_nondetFlush_nextUp a Q) h

/-- `NondetExactNormalFloat → NondetFlushFloat` (`nextDown`). -/
theorem nondetExactNormal_imp_nondetFlush_nextDown (h : NondetExactNormalFloat.nextDown a Q) : NondetFlushFloat.nextDown a Q :=
  (nondetFlush_nextDown_sign_sym a Q).mpr (nondetExactNormal_imp_nondetFlush_nextUp a.neg _ h)

theorem havoc_nondetExactNormal_imp_nondetFlush_nextDown (h : havoc (NondetExactNormalFloat.nextDown a) Q) : NondetFlushFloat.nextDown a Q :=
  havoc_imp_det (nondetExactNormal_imp_nondetFlush_nextDown a Q) h

/-- `NondetMaybeFlushFloat → NondetFloat` / `NondetFlushFloat`. -/
theorem nondetMaybeFlush_imp_nondetFloat_nextUp (h : NondetMaybeFlushFloat.nextUp a Q) : NondetFloat.nextUp a Q := ite_and_l h
theorem nondetMaybeFlush_imp_nondetFloat_nextDown (h : NondetMaybeFlushFloat.nextDown a Q) : NondetFloat.nextDown a Q := ite_and_l h
theorem nondetMaybeFlush_imp_nondetFlush_nextUp (h : NondetMaybeFlushFloat.nextUp a Q) : NondetFlushFloat.nextUp a Q := ite_and_r h
theorem nondetMaybeFlush_imp_nondetFlush_nextDown (h : NondetMaybeFlushFloat.nextDown a Q) : NondetFlushFloat.nextDown a Q := ite_and_r h

/-- `NondetNormalFloat → NondetMaybeFlushFloat` (`nextUp`). -/
theorem nondetNormal_imp_nondetMaybeFlush_nextUp
    (h : NondetNormalFloat.nextUp a Q) : NondetMaybeFlushFloat.nextUp a Q := by
  unfold NondetNormalFloat.nextUp at h; unfold NondetMaybeFlushFloat.nextUp
  split at h <;> rename_i hna
  · simp [hna, h]
  · simp only [hna]; split at h
    · rename_i hmn; rw [beq_iff_eq.mp hmn]
      have ⟨hs', hm'⟩ := nextUpIEEE_neg_sign_magNat (bits_minNormal_fields f true).1 (by rw [bits_minNormal_magNat]; exact p2_pos f)
      rw [bits_minNormal_magNat] at hm'; have ⟨hs, he, _⟩ := bits_zero_fields f true
      exact ⟨h _ hs' ((bits_exp_eq_zero_iff_magNat _).mpr (by have := p2_pos f; omega)), by rw [nextUpNormal_negMinNormal]; exact h _ hs he⟩
    · rename_i hmn; split at h
      · rename_i hns; have ⟨hsub, hsa⟩ := Bool.and_eq_true_iff.mp hns
        have ⟨hpos, hlt⟩ := (bits_isSubnormal_iff_magNat a).mp hsub; have ⟨hs', hm'⟩ := nextUpIEEE_neg_sign_magNat hsa hpos
        rw [nextUpNormal_subnormal hsub]; exact ⟨h.1 _ hs' ((bits_exp_eq_zero_iff_magNat _).mpr (by omega)), h.2⟩
      · rename_i hns; split at h
        · rename_i he0; have he0' := beq_iff_eq.mp he0; have hlt := (bits_exp_eq_zero_iff_magNat a).mp he0'
          rw [nextUpNormal_of_exp_zero he0']; refine ⟨?_, h.2⟩
          cases hm0 : magNat a with
          | zero =>
            rw [eq_zero_of_mag0 hm0, nextUpIEEE_zero]
            exact h.1 _ ((bits_isSubnormal_iff_magNat _).mpr
              ⟨by rw [bits_minSubnormal_magNat]; omega, by rw [bits_minSubnormal_magNat]; exact mant1 f⟩) (bits_minSubnormal_fields f).1
          | succ _ =>
            have hsub : a.isSubnormal = true := (bits_isSubnormal_iff_magNat a).mpr ⟨by omega, hlt⟩
            have hsa : a.sign = false := by
              cases hs : a.sign
              · rfl
              · simp [hsub, hs] at hns
            have ⟨hs', hm'⟩ := nextUpIEEE_pos_sign_magNat hsa (by omega) (by have := infMag_pos f; omega)
            by_cases hwrap : magNat a + 1 = p2 f
            · rw [bits_ext_sign_magNat (hs'.trans (bits_minNormal_fields f false).1.symm) (by rw [hm', hwrap, bits_minNormal_magNat])]; exact h.2
            · exact h.1 _ ((bits_isSubnormal_iff_magNat _).mpr ⟨by omega, by omega⟩) hs'
        · rename_i he0; rw [nextUpNormal_eq_nextUpIEEE (fun h' => he0 (beq_iff_eq.mpr h')) (fun h' => hmn (beq_iff_eq.mpr h'))] at h ⊢; exact ⟨h, h⟩

/-- `NondetNormalFloat → NondetMaybeFlushFloat` (`nextDown`). -/
theorem nondetNormal_imp_nondetMaybeFlush_nextDown (h : NondetNormalFloat.nextDown a Q) : NondetMaybeFlushFloat.nextDown a Q :=
  (nondetMaybeFlush_nextDown_sign_sym a Q).mpr (nondetNormal_imp_nondetMaybeFlush_nextUp a.neg _ h)

theorem nondetNormal_imp_nondetFloat_nextUp (h : NondetNormalFloat.nextUp a Q) : NondetFloat.nextUp a Q :=
  ite_and_l (nondetNormal_imp_nondetMaybeFlush_nextUp a Q h)

theorem nondetNormal_imp_nondetFloat_nextDown (h : NondetNormalFloat.nextDown a Q) : NondetFloat.nextDown a Q :=
  ite_and_l (nondetNormal_imp_nondetMaybeFlush_nextDown a Q h)

theorem nondetNormal_imp_nondetFlush_nextUp (h : NondetNormalFloat.nextUp a Q) : NondetFlushFloat.nextUp a Q :=
  ite_and_r (nondetNormal_imp_nondetMaybeFlush_nextUp a Q h)

theorem nondetNormal_imp_nondetFlush_nextDown (h : NondetNormalFloat.nextDown a Q) : NondetFlushFloat.nextDown a Q :=
  ite_and_r (nondetNormal_imp_nondetMaybeFlush_nextDown a Q h)

end

/-! ### 6.3 Six-Way Agreement Away from the Subnormal Boundary -/

private theorem bg_singleton (G : BitGrid f) {a : Bits f} {qa ru : Rat} {Q : Bits f → Prop}
    (ha : G.val a = some qa) (hlt : qa < maxFinite f) (hru : G.val (G.nu a) = some ru)
    (hinj : ∀ {b}, G.val b = some ru → b = G.nu a) :
    (∃ qa' r', G.val a = some qa' ∧ qa' < maxFinite f ∧ G.val (G.nu a) = some r' ∧
      ((∃ b, G.val b = some r') ∧ ∀ b, G.val b = some r' → Q b)) ↔ Q (G.nu a) :=
  ⟨fun ⟨_, _, _, _, hr', _, hpin⟩ => by rw [hru] at hr'; cases hr'; exact hpin _ hru,
   fun hQ => ⟨qa, ru, ha, hlt, hru, ⟨_, hru⟩, fun _ hb => hinj hb ▸ hQ⟩⟩

/-- Away from the subnormal boundary, all 6 `Nondet*` models agree on `nextUp`. -/
theorem six_models_nextUp_agree {a : Bits f}
    (he0 : a.exp ≠ 0#_) (heinf : a.exp ≠ -1#_)
    (hmn : a ≠ Bits.minNormal f true) (hmf : a ≠ Bits.maxFinite f false) (Q : Bits f → Prop) :
    (NondetExactFloat.nextUp a Q ↔ Q a.nextUpIEEE) ∧
    (NondetExactNormalFloat.nextUp a Q ↔ Q a.nextUpIEEE) ∧
    (NondetFloat.nextUp a Q ↔ Q a.nextUpIEEE) ∧
    (NondetFlushFloat.nextUp a Q ↔ Q a.nextUpIEEE) ∧
    (NondetMaybeFlushFloat.nextUp a Q ↔ Q a.nextUpIEEE) ∧
    (NondetNormalFloat.nextUp a Q ↔ Q a.nextUpIEEE) := by
  have hlt_inf : magNat a < infMag f := (bits_magNat_lt_infMag_iff a).mpr (beq_eq_false_iff_ne.mpr heinf)
  have hge_mn : p2 f ≤ magNat a := Nat.le_of_not_lt fun h => he0 ((bits_exp_eq_zero_iff_magNat a).mpr h)
  have hna : a.isNaN = false := (bits_not_isNaN_iff_magNat a).mpr (by omega)
  have hns : a.isSubnormal = false := not_isSubnormal_of_magNat (Or.inr hge_mn)
  have hnorm_eq := nextUpNormal_eq_nextUpIEEE he0 hmn
  have ⟨qa, ha⟩ := (bits_toRat?_isSome_iff_magNat_lt a).mpr hlt_inf
  have han : a.toNormalRat? = some qa := bits_toNormalRat?_eq_some_iff.mpr ⟨ha, hns⟩
  have hqa_lt : qa < maxFinite f := by
    have := (bits_toRat?_bounds ha).2
    have : qa ≠ maxFinite f := fun h => hmf (bits_toRat?_eq_maxFinite_iff.mp (h ▸ ha)); grind
  have ⟨ru, hru, _, _⟩ := nextUpIEEE_spec ha hqa_lt
  have hrun : a.nextUpNormal.toNormalRat? = some ru := by
    rw [hnorm_eq]; exact bits_toNormalRat?_eq_some_iff.mpr ⟨hru, hnorm_eq ▸ nextUpNormal_not_isSubnormal a⟩
  have hru_ne0 : ru ≠ 0 := fun h0 => by
    have hmag0 : magNat a.nextUpIEEE = 0 := by rcases bits_toRat?_eq_zero_iff.mp (h0 ▸ hru) with h | h <;> rw [h, bits_zero_magNat]
    have hpos : 0 < magNat a := by have := p2_pos f; omega
    cases hsa : a.sign
    · have ⟨_, hm'⟩ := nextUpIEEE_pos_sign_magNat hsa hpos hlt_inf; omega
    · have := gt_p2_of_neg_ne_mn hge_mn hsa hmn; have ⟨_, hm'⟩ := nextUpIEEE_neg_sign_magNat hsa hpos; have := p2_pos f; omega
  exact ⟨(nondetExact_nextUp_iff_bits a Q).trans (bg_singleton (ieeeGrid f) ha hqa_lt hru (fun hb => bits_toRat?_inj_of_ne_zero hru_ne0 hb hru)),
    (nondetExactNormal_nextUp_iff_bits a Q).trans (hnorm_eq ▸ bg_singleton (normalGrid f) han hqa_lt hrun (fun hb => bits_toNormalRat?_inj_of_ne_zero hru_ne0 hb hrun)),
    by simp [NondetFloat.nextUp, hna], by simp [NondetFlushFloat.nextUp, hna, hnorm_eq],
    by simp [NondetMaybeFlushFloat.nextUp, hna, hnorm_eq],
    by simp [NondetNormalFloat.nextUp, hna, beq_eq_false_iff_ne.mpr hmn, hns, beq_eq_false_iff_ne.mpr he0, hnorm_eq]⟩

/-- Away from the subnormal boundary, all 6 `Nondet*` models agree on `nextDown`. -/
theorem six_models_nextDown_agree {a : Bits f}
    (he0 : a.exp ≠ 0#_) (heinf : a.exp ≠ -1#_)
    (hmn : a ≠ Bits.minNormal f false) (hmf : a ≠ Bits.maxFinite f true) (Q : Bits f → Prop) :
    (NondetExactFloat.nextDown a Q ↔ Q a.nextDownIEEE) ∧
    (NondetExactNormalFloat.nextDown a Q ↔ Q a.nextDownIEEE) ∧
    (NondetFloat.nextDown a Q ↔ Q a.nextDownIEEE) ∧
    (NondetFlushFloat.nextDown a Q ↔ Q a.nextDownIEEE) ∧
    (NondetMaybeFlushFloat.nextDown a Q ↔ Q a.nextDownIEEE) ∧
    (NondetNormalFloat.nextDown a Q ↔ Q a.nextDownIEEE) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := six_models_nextUp_agree (a := a.neg)
    (by rw [(bits_neg_fields a).2.1]; exact he0) (by rw [(bits_neg_fields a).2.1]; exact heinf)
    (bits_neg_ne (by simpa [bits_neg_minNormal] using hmn))
    (bits_neg_ne (by simpa [bits_neg_maxFinite] using hmf)) (fun r => Q r.neg)
  exact ⟨(nondetExact_nextDown_sign_sym a Q).trans h1, (nondetExactNormal_nextDown_sign_sym a Q).trans h2,
    (nondetFloat_nextDown_sign_sym a Q).trans h3, (nondetFlush_nextDown_sign_sym a Q).trans h4,
    (nondetMaybeFlush_nextDown_sign_sym a Q).trans h5, (nondetNormal_nextDown_sign_sym a Q).trans h6⟩

/-! ### 6.4 Parametric Non-Arrow & Strict-Separation Counterexamples (for EVERY `f : Format`) -/

private theorem minSubnormal_ne_minNormal (f : Format) :
    Bits.minSubnormal f ≠ Bits.minNormal f false := fun h => by
  have := congrArg magNat h; rw [bits_minSubnormal_magNat, bits_minNormal_magNat] at this; have := mant1 f; omega

private theorem zero_false_not_isNaN (f : Format) : (Bits.zero f false).isNaN = false :=
  (bits_not_isNaN_iff_magNat _).mpr (by rw [bits_zero_magNat]; omega)

/-- `ExactNormalFloat.WP.nextUp` / `NondetExactNormalFloat.nextUp` does not imply `NondetFloat.nextUp` (at `+0`). -/
theorem exactNormal_not_implies_nondetFloat_nextUp (f : Format) :
    ∃ (a : ExactNormalFloat f) (ba : Bits f) (Q : Bits f → Prop),
      ba.toNormalRat? = some a.val ∧
      ExactNormalFloat.WP.nextUp a (fun r => ∀ u : Bits f, u.toNormalRat? = some r.val → Q u) ∧
      NondetExactNormalFloat.nextUp ba Q ∧
      ¬ NondetFloat.nextUp ba Q := by
  let a : ExactNormalFloat f := ExactNormalFloat.zero; let ba : Bits f := Bits.zero f false
  let Q : Bits f → Prop := (· = Bits.minNormal f false)
  have hba : ba.toNormalRat? = some a.val := bits_toNormalRat?_zero f false
  have hmn : (Bits.nextUpNormal ba).toNormalRat? = some (minNormal f) := by rw [nextUpNormal_zero, bits_minNormal_toNormalRat?]; rfl
  have hnen : NondetExactNormalFloat.nextUp ba Q := (nondetExactNormal_nextUp_iff_bits ba Q).mpr
    ⟨0, minNormal f, hba, by have := one_lt_maxFinite f; grind, hmn, ⟨_, hmn⟩, fun u hu =>
      bits_toNormalRat?_inj_of_ne_zero (Rat.ne_of_gt (minNormal_pos f)) hu (by simpa using bits_minNormal_toNormalRat? f false)⟩
  exact ⟨a, ba, Q, hba, (exactNormalFloat_WP_nextUp_iff_option a _).mpr ((exactNormal_nextUp_iff a ba hba Q).mp hnen),
    hnen, by simp [ba, Q, NondetFloat.nextUp, zero_false_not_isNaN f, nextUpIEEE_zero]; exact minSubnormal_ne_minNormal f⟩

/-- `NondetExactNormalFloat.nextUp` does not imply `NondetExactFloat.nextUp` (at `+0`). -/
theorem exactNormal_not_implies_exact_nextUp (f : Format) :
    ∃ (a : Bits f) (Q : Bits f → Prop), NondetExactNormalFloat.nextUp a Q ∧ ¬ NondetExactFloat.nextUp a Q :=
  let ⟨_, ba, Q, _, _, hnen, hnotf⟩ := exactNormal_not_implies_nondetFloat_nextUp f
  ⟨ba, Q, hnen, fun hex => hnotf (nondetExact_imp_nondetFloat_nextUp ba Q hex)⟩

/-- `NondetExactNormalFloat.nextUp` does not imply `NondetNormalFloat.nextUp` (at `+0`). -/
theorem exactNormal_not_implies_nondetNormal_nextUp (f : Format) :
    ∃ (a : Bits f) (Q : Bits f → Prop), NondetExactNormalFloat.nextUp a Q ∧ ¬ NondetNormalFloat.nextUp a Q :=
  let ⟨_, ba, Q, _, _, hnen, hnotf⟩ := exactNormal_not_implies_nondetFloat_nextUp f
  ⟨ba, Q, hnen, fun hn => hnotf (nondetNormal_imp_nondetFloat_nextUp ba Q hn)⟩

/-- `NondetFloat.nextUp` and `NondetFlushFloat.nextUp` are incomparable (at `+0`). -/
theorem nondetFloat_incomparable_nondetFlush_nextUp (f : Format) :
    (∃ (a : Bits f) (Q : Bits f → Prop), NondetFloat.nextUp a Q ∧ ¬ NondetFlushFloat.nextUp a Q) ∧
    (∃ (a : Bits f) (Q : Bits f → Prop), NondetFlushFloat.nextUp a Q ∧ ¬ NondetFloat.nextUp a Q) :=
  ⟨⟨Bits.zero f false, (· = Bits.minSubnormal f),
      by simp [NondetFloat.nextUp, zero_false_not_isNaN f, nextUpIEEE_zero],
      by simp [NondetFlushFloat.nextUp, zero_false_not_isNaN f, nextUpNormal_zero]; exact (minSubnormal_ne_minNormal f).symm⟩,
   ⟨Bits.zero f false, (· = Bits.minNormal f false),
      by simp [NondetFlushFloat.nextUp, zero_false_not_isNaN f, nextUpNormal_zero],
      by simp [NondetFloat.nextUp, zero_false_not_isNaN f, nextUpIEEE_zero]; exact minSubnormal_ne_minNormal f⟩⟩

/-- Strictness of `NondetMaybeFlushFloat → NondetFloat` and `NondetMaybeFlushFloat → NondetFlushFloat`. -/
theorem nondetMaybeFlush_strictly_stronger_than_float_and_flush (f : Format) :
    (∃ (a : Bits f) (Q : Bits f → Prop), NondetFloat.nextUp a Q ∧ ¬ NondetMaybeFlushFloat.nextUp a Q) ∧
    (∃ (a : Bits f) (Q : Bits f → Prop), NondetFlushFloat.nextUp a Q ∧ ¬ NondetMaybeFlushFloat.nextUp a Q) :=
  let ⟨⟨a1, Q1, hf1, hnf1⟩, ⟨a2, Q2, hfl2, hnf2⟩⟩ := nondetFloat_incomparable_nondetFlush_nextUp f
  ⟨⟨a1, Q1, hf1, fun h => hnf1 (ite_and_r h)⟩, ⟨a2, Q2, hfl2, fun h => hnf2 (ite_and_l h)⟩⟩

/-- Strictness of `NondetNormalFloat → NondetMaybeFlushFloat` (witnessed at `minSubnormal f`). -/
theorem nondetMaybeFlush_not_implies_nondetNormal_nextUp (f : Format) :
    ∃ (a : Bits f) (Q : Bits f → Prop),
      NondetMaybeFlushFloat.nextUp a Q ∧ ¬ NondetNormalFloat.nextUp a Q := by
  let a := Bits.minSubnormal f
  have ⟨hsa, hea, _⟩ := bits_minSubnormal_fields f; have hma := bits_minSubnormal_magNat f
  have hlt_inf : magNat a < infMag f := by rw [hma]; have := infMag_pos f; have := p2_pos f; omega
  have hna : a.isNaN = false := (bits_not_isNaN_iff_magNat a).mpr (by omega)
  have hsub : a.isSubnormal = true := (bits_isSubnormal_iff_magNat a).mpr
    ⟨by change 0 < magNat a; rw [hma]; omega, by change magNat a < _; rw [hma]; exact mant1 f⟩
  have ⟨_, hm_ieee⟩ := nextUpIEEE_pos_sign_magNat hsa (by rw [hma]; omega) hlt_inf
  refine ⟨a, (· ≠ a),
    by simp only [NondetMaybeFlushFloat.nextUp, hna, Bool.false_eq_true, ↓reduceIte]
       exact ⟨fun h => Nat.succ_ne_self _ (hm_ieee ▸ congrArg magNat h),
         by rw [nextUpNormal_subnormal hsub]; exact (minSubnormal_ne_minNormal f).symm⟩,
    fun hn => ?_⟩
  have hmn_ne : (a == Bits.minNormal f true) = false := beq_eq_false_iff_ne.mpr fun h => by
    have := congrArg Bits.sign h; rw [hsa, (bits_minNormal_fields f true).1] at this; cases this
  have hns_f : (a.isSubnormal && a.sign) = false := by change (a.isSubnormal && a.sign) = false; rw [hsa]; simp
  have he0_t : (a.exp == 0#_) = true := beq_iff_eq.mpr hea
  unfold NondetNormalFloat.nextUp at hn
  rw [hna, hmn_ne, hns_f, he0_t] at hn; simp only [Bool.false_eq_true, ↓reduceIte] at hn
  exact hn.1 a hsub hsa rfl

end NextFloat

end
