/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.NondetFlushFloat
public import Kraken.Float.NondetFloat
public import Kraken.Float.NondetNormalFloat
public import Kraken.Float.NondetMaybeFlushFloat
public import Kraken.Float.WPTactic

@[expose] public section

/-!
# FlushExamples: Canonical Algorithms Strictly Requiring `DAZ = FTZ = 1` (`NondetFlushFloat`)

Two canonical real-world algorithms whose core correctness properties are **provable** under
`NondetFlushFloat` (`DAZ = FTZ = 1`, across all 6 rounding modes and both tininess rules) and
**provably false** under `NondetFloat`, `NondetNormalFloat`, and `NondetMaybeFlushFloat`:

1. **Real-Time Audio DSP IIR Exponential Decay Filter** (`y_{n+1} = a * y_n`, `0 ≤ |a| < 1`):
   - Denormal-free / constant-time output invariant (`iirStep_no_subnormal`, `iirDecay_no_subnormal`)
   - Sharp `afterTinyBound` inequality (`mul_minNormal_le_afterTinyBound`)
   - Single-step deterministic silencing of `±minNormal` (`iirStep_minNormal_flushes_zero`)
   - Finite-time exact silencing from ANY finite bit pattern in `2 * f.exponentBias + 1` steps
     (`iirDecay_terminates_zero`: `255` steps for `F32`, `2047` steps for `F64`)
   - Formal disproofs in `NondetFloat`, `NondetNormalFloat`, and `NondetMaybeFlushFloat`, including
     an infinite-horizon sticky-subnormal fixed point (`iirDecay_sticky_subnormal_nondetFloat`).

2. **Overflow-Free Guarded Reciprocal** (`safeRecip x := if x == 0 then 0 else 1 / x`):
   - Total overflow-freedom, NaN-freedom, and subnormal-freedom on EVERY finite bit pattern
     (`safeRecipFlush_no_overflow`)
   - Faithful, underflow-free, overflow-free accuracy on `[minNormal, 1 / minNormal]`
     (`safeRecipFlush_normal_accurate`)
   - Formal disproofs in `NondetFloat`, `NondetNormalFloat`, and `NondetMaybeFlushFloat` showing
     that `minSubnormalBits f` permits `+∞` for every format with `2 ≤ f.mantissaBitsWithoutImplicit`
     (including `F16`, `BF16`, `F32`, `F64`, `F128`).
-/

namespace FlushExamples

open Float.Model UnpackedFloat
open NondetFloatCore (Bits Val Ideal WP Representable NormalRep BracketsOn SignOk
  emin emax minNormal maxFinite afterTinyBound CmpPred F32 F64)

/-! ## Canonical Bit-Pattern Constructors -/

/-- Pack sign, exponent, and mantissa fields into `Bits f`. -/
def packBits (f : Format) (s : Bool) (e : BitVec f.exponentBits)
    (m : BitVec f.mantissaBitsWithoutImplicit) : Bits f :=
  ⟨packComponents f (if s then .negative else .positive) e m⟩

/-- Smallest positive subnormal bit pattern in format `f` (`val = 2 ^ f.minExponent`). -/
def minSubnormalBits (f : Format) : Bits f :=
  packBits f false 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit 1)

/-- Largest subnormal power-of-two bit pattern in format `f` (`val = 2 ^ (emin f - 1) = minNormal f / 2`). -/
def halfMinNormalBits (f : Format) : Bits f :=
  packBits f false 0#_
    (BitVec.ofNat f.mantissaBitsWithoutImplicit (2 ^ (f.mantissaBitsWithoutImplicit - 1)))

/-- Signed smallest normal bit pattern in format `f` (`val = ±minNormal f`). -/
def minNormalBits (f : Format) (s : Bool) : Bits f :=
  packBits f s (BitVec.ofNat f.exponentBits 1) 0#_

/-- Exact `+1` bit pattern in format `f`. -/
def oneBits (f : Format) : Bits f :=
  packBits f false (BitVec.ofNat f.exponentBits f.exponentBias) 0#_

/-- Exact `+1/2` bit pattern in format `f` (normal when `3 ≤ f.exponentBits`, subnormal when
`f.exponentBits = 2`). -/
def halfBits (f : Format) : Bits f :=
  if 3 ≤ f.exponentBits then
    packBits f false (BitVec.ofNat f.exponentBits (f.exponentBias - 1)) 0#_
  else
    halfMinNormalBits f

/-! ## Example 1 Definitions: Audio DSP IIR Exponential Decay Filter (Pure Native CPS) -/

/-- One step of the IIR exponential decay filter `y' = a * y` under `NondetFlushFloat`. -/
def iirStep {f : Format} (a y : Bits f) : WP (Bits f) := NondetFlushFloat.mul a y

/-- `n`-step IIR exponential decay filter under `NondetFlushFloat` (pure native CPS). -/
def iirDecay {f : Format} : Nat → Bits f → Bits f → WP (Bits f)
  | 0, _, y, Q => Q y
  | n + 1, a, y, Q => iirStep a y (fun r => iirDecay n a r Q)

/-- Counterpart one-step IIR filter under `NondetFloat` (`DAZ = FTZ = 0`). -/
def iirStepFloat {f : Format} (a y : Bits f) : WP (Bits f) := NondetFloat.mul a y

/-- Counterpart `n`-step IIR filter under `NondetFloat`. -/
def iirDecayFloat {f : Format} : Nat → Bits f → Bits f → WP (Bits f)
  | 0, _, y, Q => Q y
  | n + 1, a, y, Q => iirStepFloat a y (fun r => iirDecayFloat n a r Q)

/-- Counterpart one-step IIR filter under `NondetNormalFloat`. -/
def iirStepNormal {f : Format} (a y : Bits f) : WP (Bits f) := NondetNormalFloat.mul a y

/-- Counterpart `n`-step IIR filter under `NondetNormalFloat`. -/
def iirDecayNormal {f : Format} : Nat → Bits f → Bits f → WP (Bits f)
  | 0, _, y, Q => Q y
  | n + 1, a, y, Q => iirStepNormal a y (fun r => iirDecayNormal n a r Q)

/-- Counterpart one-step IIR filter under `NondetMaybeFlushFloat`. -/
def iirStepMaybeFlush {f : Format} (a y : Bits f) : WP (Bits f) := NondetMaybeFlushFloat.mul a y

/-- Counterpart `n`-step IIR filter under `NondetMaybeFlushFloat`. -/
def iirDecayMaybeFlush {f : Format} : Nat → Bits f → Bits f → WP (Bits f)
  | 0, _, y, Q => Q y
  | n + 1, a, y, Q => iirStepMaybeFlush a y (fun r => iirDecayMaybeFlush n a r Q)

/-! ## Example 2 Definitions: Guarded Reciprocal `x == 0 ? 0 : 1 / x` (Pure Native CPS) -/

/-- Guarded reciprocal `if x == 0 then 0 else 1 / x` under `NondetFlushFloat`. -/
def safeRecipFlush {f : Format} (x : Bits f) : WP (Bits f) :=
  fun Q =>
    NondetFlushFloat.cmpPred .eq x (Bits.zero f false) fun isZero =>
      if isZero then Q (Bits.zero f false)
      else NondetFlushFloat.ofRat 1 fun one => NondetFlushFloat.div one x Q

/-- Guarded reciprocal under `NondetFloat`. -/
def safeRecipFloat {f : Format} (x : Bits f) : WP (Bits f) :=
  fun Q =>
    NondetFloat.cmpPred .eq x (Bits.zero f false) fun isZero =>
      if isZero then Q (Bits.zero f false)
      else NondetFloat.ofRat 1 fun one => NondetFloat.div one x Q

/-- Guarded reciprocal under `NondetNormalFloat`. -/
def safeRecipNormal {f : Format} (x : Bits f) : WP (Bits f) :=
  fun Q =>
    NondetNormalFloat.cmpPred .eq x (Bits.zero f false) fun isZero =>
      if isZero then Q (Bits.zero f false)
      else NondetNormalFloat.ofRat 1 fun one => NondetNormalFloat.div one x Q

/-- Guarded reciprocal under `NondetMaybeFlushFloat`. -/
def safeRecipMaybeFlush {f : Format} (x : Bits f) : WP (Bits f) :=
  fun Q =>
    NondetMaybeFlushFloat.cmpPred .eq x (Bits.zero f false) fun isZero =>
      if isZero then Q (Bits.zero f false)
      else NondetMaybeFlushFloat.ofRat 1 fun one => NondetMaybeFlushFloat.div one x Q

/-! ## Section 1: Arithmetic, Format, & Bit-Decoder Helpers -/

private theorem rat_zpow_pos (e : Int) : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)

private theorem rat_zpow_mono {e1 e2 : Int} (h : e1 ≤ e2) : (2 : Rat) ^ e1 ≤ (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  simpa [Rat.zpow_natCast] using Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k))) (Rat.le_of_lt (rat_zpow_pos e1))

private theorem rat_zpow_strictMono {e1 e2 : Int} (h : e1 < e2) : (2 : Rat) ^ e1 < (2 : Rat) ^ e2 := by
  let k := (e2 - e1).toNat
  rw [show e2 = e1 + k by omega, Rat.zpow_add (by decide)]
  have h1 : (1 : Rat) < (2 : Rat) ^ (k : Int) := by
    rw [Rat.zpow_natCast, ← Rat.natCast_ofNat (a := 2), ← Rat.natCast_pow]
    exact Rat.natCast_lt_natCast.mpr (Nat.one_lt_two_pow (by omega))
  simpa using Rat.mul_lt_mul_of_pos_left h1 (rat_zpow_pos e1)

private theorem rat_pow2_mul (k : Nat) (e : Int) :
    ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ e = (2 : Rat) ^ ((k : Int) + e) := by
  rw [show ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k from Rat.natCast_pow 2 k,
    ← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by grind

private theorem rat_natCast_pow2_sub_one (k : Nat) :
    ((2 ^ k - 1 : Nat) : Rat) = ((2 ^ k : Nat) : Rat) - 1 := by
  have := Nat.one_le_two_pow (n := k)
  have h := congrArg (Nat.cast : Nat → Rat) (show (2 ^ k - 1) + 1 = 2 ^ k by omega)
  rw [Rat.natCast_add] at h; grind

private theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  have h (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a * b).abs = a * b := by
    have := Rat.mul_nonneg ha hb; grind [Rat.abs]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have := h x y hx hy; grind [Rat.abs]
  · have := h x (-y) hx (by grind); grind [Rat.abs]
  · have := h (-x) y (by grind) hy; grind [Rat.abs]
  · have := h (-x) (-y) (by grind) (by grind); grind [Rat.abs]

private theorem rat_abs_div {x y : Rat} (hy : y ≠ 0) : (x / y).abs = x.abs / y.abs := by
  have h1 : (x / y).abs * y.abs = x.abs := by rw [← rat_abs_mul, Rat.div_mul_cancel hy]
  rw [← h1, Rat.mul_div_cancel (by grind [Rat.abs])]

private theorem rat_one_div_zpow (e : Int) : (1 : Rat) / (2 : Rat) ^ e = (2 : Rat) ^ (-e) := by
  rw [Rat.div_def, Rat.one_mul, ← Rat.zpow_neg]

private theorem half_eq_zpow : (1 / 2 : Rat) = (2 : Rat) ^ (-1 : Int) := by
  rw [Rat.div_def, Rat.one_mul, Rat.zpow_neg, Rat.zpow_one]

private theorem half_pos : (0 : Rat) < 1 / 2 := half_eq_zpow ▸ rat_zpow_pos (-1)

private theorem rat_one_div_le_one_div {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / b ≤ 1 / a := by
  by_cases h : (1 : Rat) / b ≤ 1 / a
  · exact h
  · have := Rat.mul_lt_mul_of_pos_right (show (1 : Rat) / a < 1 / b by grind)
      (Rat.mul_pos ha (by grind : 0 < b))
    have : (1 / b) * (a * b) = a := by
      rw [Rat.mul_comm a b, ← Rat.mul_assoc, Rat.div_mul_cancel (by grind), Rat.one_mul]
    have : (1 / a) * (a * b) = b := by
      rw [← Rat.mul_assoc, Rat.div_mul_cancel (by grind), Rat.one_mul]
    grind

private theorem rat_mul_zpow_le {x y : Nat} {u v : Int} (hxy : x ≤ y) (huv : u ≤ v) :
    (x : Rat) * (2 : Rat) ^ u ≤ (y : Rat) * (2 : Rat) ^ v :=
  Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hxy) (Rat.le_of_lt (rat_zpow_pos _)))
    (Rat.mul_le_mul_of_nonneg_left (rat_zpow_mono huv) Rat.natCast_nonneg)

private theorem cmp_eq_holds_fin_ne_zero {s : Bool} {q : Rat} (hq : q ≠ 0) :
    CmpPred.eq.holds ((Val.fin s q).cmp (.fin false 0)) = false := by
  unfold Val.cmp CmpPred.holds CmpPred.eq; grind

private theorem signOk_pos {q : Rat} (h : 0 < q) : SignOk q (some false) false :=
  ⟨by grind, fun _ => rfl, by grind⟩

section Helpers
variable {f : Format} {a r : Bits f} {v : Val} {q : Rat} {zs : Option Bool}

private theorem bias_pos (f : Format) : 1 ≤ f.exponentBias := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ f.exponentBits - 1 by have := f.he; omega)
  unfold Format.exponentBias; omega

private theorem two_pow_expBits (f : Format) : 2 ^ f.exponentBits = 2 * (f.exponentBias + 1) := by
  have := f.he; have := Nat.one_le_two_pow (n := f.exponentBits - 1)
  have : 2 ^ f.exponentBits = 2 * 2 ^ (f.exponentBits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold Format.exponentBias; omega

private theorem minExponent_eq (f : Format) :
    f.minExponent = emin f - (f.mantissaBitsWithoutImplicit : Int) := by
  unfold Format.minExponent emin Format.exponentBias Format.mantissaBits
  have := Nat.one_le_two_pow (n := f.exponentBits - 1)
  have : ((2 ^ (f.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (f.exponentBits - 1) := by simp
  omega

private theorem minNormal_le_one (f : Format) : minNormal f ≤ 1 := by
  have := bias_pos f; simpa [minNormal, emin] using rat_zpow_mono (e1 := 1 - f.exponentBias) (e2 := 0) (by omega)

private theorem afterTinyBound_pos (f : Format) : (0 : Rat) < afterTinyBound f := by
  have := minExponent_eq f; have := f.hm
  have := rat_zpow_strictMono (e1 := f.minExponent - 1) (e2 := emin f) (by omega)
  unfold afterTinyBound minNormal; grind

private theorem minSubnormal_lt_minNormal (f : Format) : (2 : Rat) ^ f.minExponent < minNormal f := by
  have := minExponent_eq f; have := f.hm; exact rat_zpow_strictMono (by omega)

private theorem maxFinite_eq_sub (f : Format) :
    maxFinite f = (2 : Rat) ^ (emax f + 1) - (2 : Rat) ^ (emax f - (f.mantissaBitsWithoutImplicit : Int)) := by
  unfold maxFinite
  rw [rat_natCast_pow2_sub_one, rat_sub_mul, Rat.one_mul, rat_pow2_mul,
    show (f.mantissaBits : Int) + (emax f - f.mantissaBitsWithoutImplicit) = emax f + 1 by
      unfold Format.mantissaBits; omega]

private theorem two_pow_emax_lt_maxFinite (f : Format) : (2 : Rat) ^ emax f < maxFinite f := by
  rw [maxFinite_eq_sub]
  have : (2 : Rat) ^ (emax f + 1) = (2 : Rat) ^ emax f * 2 := by rw [Rat.zpow_add (by decide), Rat.zpow_one]
  have := rat_zpow_strictMono (e1 := emax f - f.mantissaBitsWithoutImplicit) (e2 := emax f) (by have := f.hm; omega)
  grind

private theorem maxFinite_lt_two_pow_emax_succ (f : Format) : maxFinite f < (2 : Rat) ^ (emax f + 1) := by
  rw [maxFinite_eq_sub]; have := rat_zpow_pos (emax f - f.mantissaBitsWithoutImplicit); grind

private theorem one_lt_maxFinite (f : Format) : (1 : Rat) < maxFinite f := by
  have := bias_pos f; have := two_pow_emax_lt_maxFinite f
  have : (1 : Rat) < (2 : Rat) ^ emax f := by
    simpa [emax] using rat_zpow_strictMono (e1 := 0) (e2 := f.exponentBias) (by omega)
  grind

private theorem inv_minNormal_eq (f : Format) : (1 : Rat) / minNormal f = (2 : Rat) ^ (emax f - 1) := by
  unfold minNormal emin emax; rw [rat_one_div_zpow]; congr 1; omega

private theorem inv_minNormal_lt_maxFinite (f : Format) : (1 : Rat) / minNormal f < maxFinite f := by
  rw [inv_minNormal_eq]
  have := rat_zpow_strictMono (e1 := emax f - 1) (e2 := emax f) (by omega)
  have := two_pow_emax_lt_maxFinite f; grind

/-! ### Bit-Packing & Decoder Lemmas -/

private theorem packComponents_msb (f : Format) (sg : UnpackedFloat.Sign)
    (e : BitVec f.exponentBits) (m : BitVec f.mantissaBitsWithoutImplicit) :
    (packComponents f sg e m).msb = (sg == .negative) := by
  cases sg <;> simp [packComponents, BitVec.msb_append, Sign.toBitVec]

private theorem packBits_fields (f : Format) (s : Bool) (e : BitVec f.exponentBits)
    (m : BitVec f.mantissaBitsWithoutImplicit) :
    (packBits f s e m).sign = s ∧ (packBits f s e m).exp = e ∧ (packBits f s e m).mant = m :=
  ⟨by unfold packBits Bits.sign; rw [packComponents_msb]; cases s <;> rfl,
   unpackExponent_packComponents, unpackMantissa_packComponents⟩

private theorem zero_exp_ne_neg_one (f : Format) : ((0#f.exponentBits) == -1#_) = false := by
  rw [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ne_eq, ← BitVec.toNat_inj]
  have := Nat.one_lt_two_pow (by have := f.he; omega : f.exponentBits ≠ 0); simp; omega

private theorem bits_normVal?_zero (f : Format) (s : Bool) :
    (Bits.zero f s).normVal? = some (.fin s 0) := by
  have hnb : f.numBits = 1 + f.exponentBits + f.mantissaBitsWithoutImplicit := rfl
  have hz (st len : Nat) (h : st + len < f.numBits) : (Bits.zero f s).raw.extractLsb' st len = 0#_ := by
    ext i hi; cases s <;> simp [Bits.zero, Bits.signMask, BitVec.getLsbD_intMin]; omega
  have hs : (Bits.zero f s).sign = s := by
    cases s <;> simp [Bits.zero, Bits.signMask, Bits.sign, BitVec.msb_intMin, show 0 < f.numBits by omega]
  have he : (Bits.zero f s).exp = 0#_ := hz _ _ (by omega)
  have hm : (Bits.zero f s).mant = 0#_ := hz _ _ (by omega)
  simp [Bits.normVal?, hs, he, hm, zero_exp_ne_neg_one f]

private theorem bits_normVal?_inf (f : Format) (s : Bool) :
    (Bits.inf f s).normVal? = some (.inf s) := by
  have hs : (Bits.inf f s).sign = s := by
    unfold Bits.inf Bits.sign packedInfinity; rw [packComponents_msb]; cases s <;> rfl
  have he : (Bits.inf f s).exp = -1#_ := unpackExponent_packComponents
  have hm : (Bits.inf f s).mant = 0#_ := unpackMantissa_packComponents
  simp [Bits.normVal?, hs, he, hm]

private theorem bits_val_of_normVal? (h : a.normVal? = some v) : a.val = v := by
  have : a.mant = 0#_ → (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent = 0 := fun hm => by simp [hm]
  grind [Bits.normVal?, Bits.val]

private theorem bits_isSubnormal_false_of_normVal?_eq_some (h : a.normVal? = some v) :
    a.isSubnormal = false := by
  have := zero_exp_ne_neg_one f; grind [Bits.normVal?, Bits.isSubnormal]

private theorem bits_isSubnormal_false_of_isQNaN (h : a.isQNaN = true) :
    a.isSubnormal = false := by
  have := zero_exp_ne_neg_one f; grind [Bits.isQNaN, Bits.isNaN, Bits.isSubnormal]

private theorem bits_normVal?_sign_eq {s : Bool} (h : a.normVal? = some (.fin s q)) :
    a.sign = s := by grind [Bits.normVal?]

private theorem bits_toNormalRat?_eq_some_iff :
    a.toNormalRat? = some q ↔ a.normVal? = some (.fin a.sign q) := by
  grind [Bits.toNormalRat?, Bits.normVal?]

private theorem bits_toNormalRat?_imp_toRat? (h : a.toNormalRat? = some q) : a.toRat? = some q := by
  simp [Bits.toRat?, bits_val_of_normVal? (bits_toNormalRat?_eq_some_iff.mp h)]

private theorem packBits_pow2_normVal? (f : Format) (s : Bool) {e : Nat}
    (he_pos : 1 ≤ e) (he_hi : e < 2 ^ f.exponentBits - 1) :
    (packBits f s (BitVec.ofNat f.exponentBits e) 0#_).normVal? =
    some (.fin s (if s then -((2 : Rat) ^ ((e : Int) - f.exponentBias))
      else (2 : Rat) ^ ((e : Int) - f.exponentBias))) := by
  have ⟨hs, hbe, hbm⟩ := packBits_fields f s (BitVec.ofNat f.exponentBits e) 0#_
  have he_lt : e < 2 ^ f.exponentBits := by omega
  have hne1 : (BitVec.ofNat f.exponentBits e == -1#_) = false := by
    simp [beq_eq_false_iff_ne, BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, Nat.mod_eq_of_lt he_lt]; omega
  have hne0 : (BitVec.ofNat f.exponentBits e == 0#_) = false := by
    simp [beq_eq_false_iff_ne, ← BitVec.toNat_inj, Nat.mod_eq_of_lt he_lt]; omega
  have hmag : ((2 ^ f.mantissaBitsWithoutImplicit + 0 : Nat) : Rat) *
      (2 : Rat) ^ ((e : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) =
      (2 : Rat) ^ ((e : Int) - f.exponentBias) := by
    rw [Nat.add_zero, rat_pow2_mul]; congr 1; omega
  simp only [Bits.normVal?, hs, hbe, hbm, hne1, hne0, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt he_lt, Nat.zero_mod, hmag]

private theorem packBits_subnormal_fields (f : Format) (s : Bool) {m : Nat}
    (hm_pos : 1 ≤ m) (hm_lt : m < 2 ^ f.mantissaBitsWithoutImplicit) :
    let b := packBits f s 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit m)
    b.val = .fin s (if s then -((m : Rat) * (2 : Rat) ^ f.minExponent) else (m : Rat) * (2 : Rat) ^ f.minExponent) ∧
    b.normVal? = none ∧ b.isSubnormal = true := by
  have ⟨hs, hbe, hbm⟩ := packBits_fields f s 0#_ (BitVec.ofNat f.mantissaBitsWithoutImplicit m)
  have hm_ne : (BitVec.ofNat f.mantissaBitsWithoutImplicit m == 0#_) = false := by
    simp [beq_eq_false_iff_ne, ← BitVec.toNat_inj, Nat.mod_eq_of_lt hm_lt]; omega
  exact ⟨by simp [Bits.val, hs, hbe, hbm, zero_exp_ne_neg_one f, Nat.mod_eq_of_lt hm_lt],
    by simp [Bits.normVal?, hbe, hbm, zero_exp_ne_neg_one f, hm_ne],
    by simp [Bits.isSubnormal, hbe, hbm, bne, hm_ne]⟩

private theorem normalRep_signed_pow2 (f : Format) (s : Bool) {e : Int}
    (hlo : emin f ≤ e) (hhi : e ≤ emax f) :
    NormalRep f (if s then -((2 : Rat) ^ e) else (2 : Rat) ^ e) := by
  have := two_pow_expBits f; unfold emin at hlo; unfold emax at hhi
  refine ⟨packBits f s (BitVec.ofNat f.exponentBits (e + f.exponentBias).toNat) 0#_, ?_⟩
  have hnv := packBits_pow2_normVal? f s (e := (e + f.exponentBias).toNat) (by omega) (by omega)
  rw [show (((e + f.exponentBias).toNat : Int) - f.exponentBias) = e by omega] at hnv
  simp [Bits.toNormalRat?, hnv]

private theorem oneBits_normVal? (f : Format) : (oneBits f).normVal? = some (.fin false 1) := by
  have := bias_pos f; have := two_pow_expBits f
  simpa [oneBits, Int.sub_self] using packBits_pow2_normVal? f false (e := f.exponentBias) (by omega) (by omega)

private theorem minNormalBits_normVal? (f : Format) (s : Bool) :
    (minNormalBits f s).normVal? = some (.fin s (if s then -minNormal f else minNormal f)) := by
  have := bias_pos f; have := two_pow_expBits f
  simpa [minNormalBits, minNormal, emin] using packBits_pow2_normVal? f s (e := 1) (by omega) (by omega)

private theorem minSubnormalBits_props (f : Format) :
    (minSubnormalBits f).val = .fin false ((2 : Rat) ^ f.minExponent) ∧
    (minSubnormalBits f).normVal? = none ∧ (minSubnormalBits f).isSubnormal = true ∧
    (minSubnormalBits f).sign = false := by
  have ⟨hv, hnv, hsub⟩ := packBits_subnormal_fields f false (by omega : 1 ≤ 1)
    (Nat.one_lt_two_pow (by have := f.hm; omega))
  exact ⟨by simpa [minSubnormalBits] using hv, hnv, hsub, (packBits_fields f false _ _).1⟩

private theorem halfMinNormalBits_props (f : Format) :
    (halfMinNormalBits f).val = .fin false ((1 / 2 : Rat) * minNormal f) ∧
    (halfMinNormalBits f).normVal? = none ∧ (halfMinNormalBits f).isSubnormal = true ∧
    (halfMinNormalBits f).sign = false := by
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by have := f.hm; omega : f.mantissaBitsWithoutImplicit - 1 < f.mantissaBitsWithoutImplicit)
  have ⟨hv, hnv, hsub⟩ := packBits_subnormal_fields f false Nat.one_le_two_pow hlt
  have hmag : ((2 ^ (f.mantissaBitsWithoutImplicit - 1) : Nat) : Rat) * (2 : Rat) ^ f.minExponent =
      (1 / 2 : Rat) * minNormal f := by
    rw [rat_pow2_mul, minExponent_eq, half_eq_zpow, minNormal, ← Rat.zpow_add (by decide)]
    congr 1; have := f.hm; omega
  exact ⟨by rw [hmag] at hv; simpa [halfMinNormalBits] using hv, hnv, hsub, (packBits_fields f false _ _).1⟩

private theorem halfBits_normVal?_of_he3 (he3 : 3 ≤ f.exponentBits) :
    (halfBits f).normVal? = some (.fin false (1 / 2)) := by
  have : 3 ≤ f.exponentBias := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ f.exponentBits - 1 by omega)
    unfold Format.exponentBias; omega
  have := two_pow_expBits f
  have h := packBits_pow2_normVal? f false (e := f.exponentBias - 1) (by omega) (by omega)
  rw [show (((f.exponentBias - 1 : Nat) : Int) - f.exponentBias) = -1 by omega, ← half_eq_zpow] at h
  simpa [halfBits, he3] using h

private theorem halfBits_val (f : Format) : (halfBits f).val = .fin false (1 / 2) := by
  by_cases he3 : 3 ≤ f.exponentBits
  · exact bits_val_of_normVal? (halfBits_normVal?_of_he3 he3)
  · have he2 : f.exponentBits = 2 := by have := f.he; omega
    have hmn : minNormal f = 1 := by unfold minNormal emin Format.exponentBias; rw [he2]; decide
    simpa [halfBits, he3, hmn] using (halfMinNormalBits_props f).1

private theorem halfBits_inVal (f : Format) :
    NondetNormalFloat.InVal (halfBits f) (.fin false (1 / 2)) := by
  by_cases he3 : 3 ≤ f.exponentBits
  · exact (WPTactic.Normal.inVal_iff_of_normVal? (halfBits_normVal?_of_he3 he3)).mpr rfl
  · have he2 : f.exponentBits = 2 := by have := f.he; omega
    have hmn : minNormal f = 1 := by unfold minNormal emin Format.exponentBias; rw [he2]; decide
    have ⟨_, hnv, _, hs⟩ := halfMinNormalBits_props f
    have hlt : (1 / 2 : Rat) < 1 := by
      rw [half_eq_zpow]; simpa using rat_zpow_strictMono (e1 := -1) (e2 := 0) (by omega)
    simp only [NondetNormalFloat.InVal, halfBits, he3, ↓reduceIte, hnv, hs, hmn]
    exact ⟨1 / 2, rfl, by simp [Rat.le_of_lt half_pos, hlt]⟩

private theorem bits_normal_abs_bounds (hne1 : (a.exp == -1#_) = false) (hne0 : (a.exp == 0#_) = false) :
    ∃ q : Rat, a.normVal? = some (.fin a.sign q) ∧ minNormal f ≤ q.abs ∧ q.abs ≤ maxFinite f := by
  have he1 : a.exp.toNat ≠ 2 ^ f.exponentBits - 1 := by
    have := beq_eq_false_iff_ne.mp hne1; simp [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj] at this; exact this
  have he0 : a.exp.toNat ≠ 0 := by
    have := beq_eq_false_iff_ne.mp hne0; simp [← BitVec.toNat_inj] at this; exact this
  have := a.exp.isLt; have := a.mant.isLt; have := two_pow_expBits f
  have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
    simpa [Format.mantissaBits] using Nat.pow_add 2 1 f.mantissaBitsWithoutImplicit
  let mag : Rat := ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
    (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
  have hnn : 0 ≤ mag := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))
  have habs : (if a.sign then -mag else mag).abs = mag := by cases a.sign <;> grind [Rat.abs]
  refine ⟨if a.sign then -mag else mag, by simp [Bits.normVal?, hne1, hne0, mag], ?_, ?_⟩
  · rw [habs, show minNormal f = ((2 ^ f.mantissaBitsWithoutImplicit : Nat) : Rat) *
        (2 : Rat) ^ ((1 : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit) by
      rw [rat_pow2_mul]; unfold minNormal emin; congr 1; omega]
    exact rat_mul_zpow_le (by omega) (by omega)
  · rw [habs]; unfold maxFinite emax; exact rat_mul_zpow_le (by omega) (by omega)

private theorem flushVal_of_finite (hfin : a.exp ≠ -1#_) :
    ∃ q : Rat, NondetFlushFloat.flushVal a = .fin a.sign q ∧ q.abs ≤ maxFinite f := by
  have hne1 : (a.exp == -1#_) = false := beq_eq_false_iff_ne.mpr hfin
  by_cases h0 : (a.exp == 0#_) = true
  · exact ⟨0, by unfold NondetFlushFloat.flushVal Bits.normVal?; by_cases hm : (a.mant == 0#_) = true <;> simp [hne1, h0, hm],
      by have := one_lt_maxFinite f; grind [Rat.abs]⟩
  · have hne0 : (a.exp == 0#_) = false := by cases h : (a.exp == 0#_) <;> simp_all
    obtain ⟨q, hnv, _, hle⟩ := bits_normal_abs_bounds hne1 hne0
    exact ⟨q, WPTactic.Flush.flushVal_of_normVal? hnv, hle⟩

private theorem representable_pos_ge_minSubnormal (hr : Representable f q) (hpos : 0 < q) :
    (2 : Rat) ^ f.minExponent ≤ q := by
  obtain ⟨a, ha⟩ := hr
  by_cases h1 : (a.exp == -1#_) = true
  · by_cases hm : (a.mant == 0#_) = true <;> simp [Bits.toRat?, Bits.val, h1, hm] at ha
  · have hne1 : (a.exp == -1#_) = false := by cases h : (a.exp == -1#_) <;> simp_all
    by_cases h0 : (a.exp == 0#_) = true
    · simp only [Bits.toRat?, Bits.val, hne1, h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ha
      have := Rat.mul_nonneg (a := (a.mant.toNat : Rat)) Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos f.minExponent))
      cases hs : a.sign
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ha; subst ha
        simpa using rat_mul_zpow_le (show 1 ≤ a.mant.toNat by cases hm0 : a.mant.toNat <;> simp_all) Int.le_rfl
      · simp only [hs, ↓reduceIte] at ha; grind
    · have hne0 : (a.exp == 0#_) = false := by cases h : (a.exp == 0#_) <;> simp_all
      obtain ⟨qn, hnv, hge, _⟩ := bits_normal_abs_bounds hne1 hne0
      have hqq : qn = q := by rw [Bits.toRat?, bits_val_of_normVal? hnv] at ha; exact Option.some.inj ha
      have := minSubnormal_lt_minNormal f; grind [Rat.abs]

private theorem flush_realize_no_subnormal (id : Ideal) :
    NondetFlushFloat.realize f id (fun r => r.isSubnormal = false) := by
  cases id with
  | nan => exact fun _ hr => bits_isSubnormal_false_of_isQNaN hr
  | inf s => exact bits_isSubnormal_false_of_normVal?_eq_some (bits_normVal?_inf f s)
  | fin _ _ | sqrt _ =>
    intro r hr; cases hnv : r.normVal? with
    | none => simp [NondetFlushFloat.Rounds, NondetFlushFloat.SqrtRounds, hnv] at hr
    | some _ => exact bits_isSubnormal_false_of_normVal?_eq_some hnv

private theorem flush_rounds_fin (hlt : q.abs < maxFinite f) (hr : NondetFlushFloat.Rounds f q zs r) :
    ∃ rv, r.normVal? = some (.fin r.sign rv) ∧ r.isSubnormal = false ∧ SignOk q zs r.sign ∧
      ((afterTinyBound f < q.abs ∧ NondetFlushFloat.Brackets f (· ≤ q) (q ≤ ·) rv) ∨
       (rv = 0 ∧ q.abs < minNormal f)) := by
  unfold NondetFlushFloat.Rounds at hr
  cases hnv : r.normVal? with
  | none => simp [hnv] at hr
  | some v =>
    rw [hnv] at hr; cases v with
    | nan => exact hr.elim
    | inf _ => exact False.elim (by grind [Rat.abs])
    | fin s rv =>
      have hs := bits_normVal?_sign_eq hnv; subst hs
      exact ⟨rv, rfl, bits_isSubnormal_false_of_normVal?_eq_some hnv, hr.1, hr.2⟩

private theorem flush_ofRat_one :
    NondetFlushFloat.ofRat (f := f) 1 (fun one => one.normVal? = some (.fin false 1)) := by
  intro r hr
  obtain ⟨rv, hnv, _, hsg, hbr | ⟨_, _⟩⟩ :=
    flush_rounds_fin (by have := one_lt_maxFinite f; grind [Rat.abs]) hr
  · have := bias_pos f
    have hrep1 : NormalRep f 1 := by
      simpa using normalRep_signed_pow2 f false (e := 0) (by unfold emin; omega) (by unfold emax; omega)
    have ⟨hlo, hhi⟩ := hbr.2 1 hrep1
    have hrv : rv = 1 := by grind [hlo Rat.le_refl, hhi Rat.le_refl]
    simpa [hsg.2.1 (by decide), hrv] using hnv
  · have := minNormal_le_one f; grind [Rat.abs]

private theorem maybeFlush_rounds_of_float {s : Bool} {rv : Rat}
    (hv : r.val = .fin s rv) (h : NondetFloat.Rounds f q zs r) :
    NondetMaybeFlushFloat.Rounds f q zs r := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal at h
  unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal
  rw [hv] at h ⊢; exact ⟨h.1, Or.inl h.2⟩

private theorem oneBits_rounds_float (f : Format) :
    NondetFloat.Rounds f 1 (some false) (oneBits f) := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal
  rw [bits_val_of_normVal? (oneBits_normVal? f)]
  exact ⟨signOk_pos (by decide), fun _ _ => ⟨id, id⟩⟩

private theorem oneBits_rounds_normal (f : Format) :
    NondetNormalFloat.Rounds f 1 (some false) (oneBits f) := by
  unfold NondetNormalFloat.Rounds; rw [oneBits_normVal?]
  exact ⟨signOk_pos (by decide), fun _ _ => ⟨id, id⟩⟩

private theorem not_zero_or_nonsub_of_allows {prog : WP (Bits f)} {b : Bits f}
    (hallows : WP.Allows prog b) (hne : b.toRat? ≠ some 0) (hsub : b.isSubnormal = true) :
    ¬ prog (fun r => r.toRat? = some 0) ∧ ¬ prog (fun r => r.isSubnormal = false) :=
  ⟨fun h => hne (hallows _ h), fun h => by have := hallows _ h; rw [hsub] at this; cases this⟩

private theorem allows_decay_of_step {step : Bits f → Bits f → WP (Bits f)}
    {decay : Nat → Bits f → Bits f → WP (Bits f)} {a b : Bits f}
    (h0 : ∀ Q, decay 0 a b Q = Q b)
    (hs : ∀ n Q, decay (n + 1) a b Q = step a b (fun r => decay n a r Q))
    (hstep : WP.Allows (step a b) b) : ∀ n, WP.Allows (decay n a b) b
  | 0, Q, hQ => (h0 Q) ▸ hQ
  | n + 1, Q, hQ => allows_decay_of_step h0 hs hstep n Q (hstep _ ((hs n Q) ▸ hQ))

end Helpers

/-! ## Section 2: Example 1 — Real-Time Audio DSP IIR Exponential Decay Filter -/

/-- **Denormal-free invariant (single step):** Under `NondetFlushFloat` (`DAZ = FTZ = 1`),
no single IIR multiply step can ever output a subnormal bit pattern — for ANY inputs `a, y`. -/
theorem iirStep_no_subnormal {f : Format} (a y : Bits f) :
    iirStep a y (fun r => r.isSubnormal = false) :=
  flush_realize_no_subnormal _

/-- **Denormal-free invariant (`n ≥ 1` steps):** After any positive number of IIR decay steps,
the output is guaranteed non-subnormal even if the initial state `y` was subnormal. -/
theorem iirDecay_no_subnormal {f : Format} {n : Nat} (hn : 1 ≤ n) (a y : Bits f) :
    iirDecay n a y (fun r => r.isSubnormal = false) := by
  match n with
  | 0 => omega
  | 1 => exact iirStep_no_subnormal a y
  | k + 2 =>
    exact WPTactic.Flush.mul_mono (fun r _ => iirDecay_no_subnormal (by omega) a r)
      (iirStep_no_subnormal a y)

/-- **Sharp `afterTinyBound` inequality:** Every representable decay factor `a` with `|a| < 1`
(all the way up to `1 - 2^(-m-1)`) satisfies `|a| * minNormal f ≤ afterTinyBound f`. -/
theorem mul_minNormal_le_afterTinyBound {f : Format} {a : Bits f} {qa : Rat}
    (ha : a.toRat? = some qa) (hlt : qa.abs < 1) :
    qa.abs * minNormal f ≤ afterTinyBound f := by
  by_cases h1 : (a.exp == -1#_) = true
  · by_cases hm : (a.mant == 0#_) = true <;> simp [Bits.toRat?, Bits.val, h1, hm] at ha
  · have hne1 : (a.exp == -1#_) = false := by cases h : (a.exp == -1#_) <;> simp_all
    by_cases h0 : (a.exp == 0#_) = true
    · simp only [Bits.toRat?, Bits.val, hne1, h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ha
      let mag : Rat := (a.mant.toNat : Rat) * (2 : Rat) ^ f.minExponent
      have hnn : 0 ≤ mag := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))
      have habs : qa.abs = mag := by rw [← ha]; cases a.sign <;> grind [Rat.abs]
      have h := rat_mul_zpow_le (show a.mant.toNat ≤ 2 ^ f.mantissaBitsWithoutImplicit - 1 by
        have := a.mant.isLt; omega) (Int.le_rfl (a := f.minExponent))
      rw [rat_natCast_pow2_sub_one, rat_sub_mul, Rat.one_mul, rat_pow2_mul, minExponent_eq,
        show (f.mantissaBitsWithoutImplicit : Int) + (emin f - f.mantissaBitsWithoutImplicit) = emin f by omega] at h
      have hmag_le : mag ≤ minNormal f - (2 : Rat) ^ f.minExponent := by
        simpa [mag, minNormal, minExponent_eq] using h
      have : mag * minNormal f ≤ mag := by simpa using Rat.mul_le_mul_of_nonneg_left (minNormal_le_one f) hnn
      have := rat_zpow_mono (e1 := f.minExponent - 1) (e2 := f.minExponent) (by omega)
      unfold afterTinyBound; grind
    · have hne0 : (a.exp == 0#_) = false := by cases h : (a.exp == 0#_) <;> simp_all
      simp only [Bits.toRat?, Bits.val, hne1, hne0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ha
      let mag : Rat := ((2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat : Nat) : Rat) *
        (2 : Rat) ^ ((a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit)
      have hnn : 0 ≤ mag := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_zpow_pos _))
      have habs : qa.abs = mag := by rw [← ha]; cases a.sign <;> grind [Rat.abs]
      rw [habs] at hlt ⊢
      have he_lt_bias : a.exp.toNat < f.exponentBias := by
        by_cases hltb : a.exp.toNat < f.exponentBias
        · exact hltb
        · have h := rat_mul_zpow_le (show 2 ^ f.mantissaBitsWithoutImplicit ≤ 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat by omega)
            (show -(f.mantissaBitsWithoutImplicit : Int) ≤ (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit by omega)
          rw [rat_pow2_mul, show (f.mantissaBitsWithoutImplicit : Int) + -(f.mantissaBitsWithoutImplicit : Int) = 0 by omega] at h
          have : (1 : Rat) ≤ mag := by simpa [mag] using h
          grind
      have := a.mant.isLt
      have : 2 ^ f.mantissaBits = 2 * 2 ^ f.mantissaBitsWithoutImplicit := by
        simpa [Format.mantissaBits] using Nat.pow_add 2 1 f.mantissaBitsWithoutImplicit
      have h := rat_mul_zpow_le (show 2 ^ f.mantissaBitsWithoutImplicit + a.mant.toNat ≤ 2 ^ f.mantissaBits - 1 by omega)
        (show (a.exp.toNat : Int) - f.exponentBias - f.mantissaBitsWithoutImplicit ≤ -1 - f.mantissaBitsWithoutImplicit by omega)
      rw [rat_natCast_pow2_sub_one, rat_sub_mul, Rat.one_mul, rat_pow2_mul,
        show (f.mantissaBits : Int) + (-1 - f.mantissaBitsWithoutImplicit) = 0 by unfold Format.mantissaBits; omega] at h
      have hmul := Rat.mul_le_mul_of_nonneg_right (show mag ≤ 1 - (2 : Rat) ^ (-1 - (f.mantissaBitsWithoutImplicit : Int)) by simpa [mag] using h)
        (Rat.le_of_lt (rat_zpow_pos (emin f)))
      rw [rat_sub_mul, Rat.one_mul, ← Rat.zpow_add (by decide),
        show (-1 - (f.mantissaBitsWithoutImplicit : Int)) + emin f = f.minExponent - 1 by
          rw [minExponent_eq]; omega] at hmul
      simpa [afterTinyBound, minNormal] using hmul

/-- Corollary of `mul_minNormal_le_afterTinyBound` for `toNormalRat?`. -/
theorem mul_minNormal_le_afterTinyBound_normal {f : Format} {a : Bits f} {qa : Rat}
    (ha : a.toNormalRat? = some qa) (hlt : qa.abs < 1) :
    qa.abs * minNormal f ≤ afterTinyBound f :=
  mul_minNormal_le_afterTinyBound (bits_toNormalRat?_imp_toRat? ha) hlt

private theorem flush_rounds_le_afterTinyBound_eq_zero {f : Format} {q : Rat} {zs : Option Bool}
    {r : Bits f} (hle : q.abs ≤ afterTinyBound f) (hr : NondetFlushFloat.Rounds f q zs r) :
    r.toNormalRat? = some 0 ∧ r.isSubnormal = false := by
  have := rat_zpow_pos (f.minExponent - 1); have := minNormal_le_one f; have := one_lt_maxFinite f
  obtain ⟨_, hnv, hns, _, _ | ⟨hrv, _⟩⟩ := flush_rounds_fin (by unfold afterTinyBound at *; grind) hr
  · exact False.elim (by grind)
  · exact ⟨by simp [Bits.toNormalRat?, hnv, hrv], hns⟩

/-- **Single-step deterministic silencing of `±minNormal`:** For EVERY representable normal-or-zero
decay factor `a` with `|a| < 1` (all the way up to `1 - 2^(-m-1)`) and EVERY `y` with
`|y| ≤ minNormal f`, a single `NondetFlushFloat.mul` step deterministically outputs exact `±0`
(and non-subnormal) across all 6 rounding modes and both tininess rules. -/
theorem iirStep_minNormal_flushes_zero {f : Format} {a y : Bits f} {qa qy : Rat}
    (ha : a.toNormalRat? = some qa) (hlt : qa.abs < 1)
    (hy : y.toNormalRat? = some qy) (hyle : qy.abs ≤ minNormal f) :
    iirStep a y (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) := by
  have hnva := bits_toNormalRat?_eq_some_iff.mp ha
  have hnvy := bits_toNormalRat?_eq_some_iff.mp hy
  unfold iirStep; wp_step
  have hle : (qa * qy).abs ≤ afterTinyBound f := by
    rw [rat_abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hyle (by grind [Rat.abs]))
      (mul_minNormal_le_afterTinyBound_normal ha hlt)
  exact flush_rounds_le_afterTinyBound_eq_zero hle hr

/-- Exact single-step silencing at `(halfBits f, minNormalBits f false)` for EVERY IEEE `Format`
(matching the exact inputs on which all 3 non-flushing models fail!). -/
theorem iirStep_half_minNormal_flushes_zero (f : Format) :
    iirStep (halfBits f) (minNormalBits f false)
      (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) := by
  by_cases he3 : 3 ≤ f.exponentBits
  · refine iirStep_minNormal_flushes_zero (qa := 1 / 2) (qy := minNormal f)
      (by simp [Bits.toNormalRat?, halfBits_normVal?_of_he3 he3]) ?_
      (by simp [Bits.toNormalRat?, minNormalBits_normVal?]) ?_
    · have := half_pos
      have : (1 / 2 : Rat) < 1 := by
        rw [half_eq_zpow]; simpa using rat_zpow_strictMono (e1 := -1) (e2 := 0) (by omega)
      grind [Rat.abs]
    · have := rat_zpow_pos (emin f); unfold minNormal; grind [Rat.abs]
  · have ⟨_, hnv, _, hs⟩ := halfMinNormalBits_props f
    have hfa : NondetFlushFloat.flushVal (halfBits f) = .fin false 0 := by
      simp [NondetFlushFloat.flushVal, halfBits, he3, hnv, hs]
    have hfy : NondetFlushFloat.flushVal (minNormalBits f false) = .fin false (minNormal f) :=
      WPTactic.Flush.flushVal_of_normVal? (by simpa using minNormalBits_normVal? f false)
    unfold iirStep NondetFlushFloat.mul; rw [hfa, hfy]; intro r hr
    exact flush_rounds_le_afterTinyBound_eq_zero
      (by have := afterTinyBound_pos f; rw [Rat.zero_mul]; grind [Rat.abs]) hr

private theorem iirStep_halves_pow2 {f : Format} {a y : Bits f} {qa qy : Rat} {k : Int}
    (ha : a.toNormalRat? = some qa) (hqahalf : qa.abs ≤ 1 / 2)
    (hfy : NondetFlushFloat.flushVal y = .fin y.sign qy) (hyle : qy.abs ≤ (2 : Rat) ^ k)
    (hklo : emin f + 1 ≤ k) (hkhi : k ≤ emax f + 1) :
    iirStep a y (fun r => ∃ rv, r.toNormalRat? = some rv ∧ rv.abs ≤ (2 : Rat) ^ (k - 1)) := by
  have hfa := WPTactic.Flush.flushVal_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
  unfold iirStep NondetFlushFloat.mul; rw [hfa, hfy]; intro r hr
  have hqle : (qa * qy).abs ≤ (2 : Rat) ^ (k - 1) := by
    rw [rat_abs_mul]
    have := Rat.mul_le_mul_of_nonneg_right hqahalf (by grind [Rat.abs] : 0 ≤ qy.abs)
    have := Rat.mul_le_mul_of_nonneg_left hyle (Rat.le_of_lt half_pos)
    have : (1 / 2 : Rat) * (2 : Rat) ^ k = (2 : Rat) ^ (k - 1) := by
      rw [half_eq_zpow, ← Rat.zpow_add (by decide)]; congr 1; omega
    grind
  have := rat_zpow_mono (by omega : k - 1 ≤ emax f); have := two_pow_emax_lt_maxFinite f
  obtain ⟨rv, hnv, _, _, hbr | ⟨hrv, _⟩⟩ := flush_rounds_fin (by grind) hr
  · refine ⟨rv, by simp [Bits.toNormalRat?, hnv], ?_⟩
    have := (hbr.2 _ (by simpa using normalRep_signed_pow2 f false (e := k - 1) (by omega) (by omega))).2
    have := (hbr.2 _ (by simpa using normalRep_signed_pow2 f true (e := k - 1) (by omega) (by omega))).1
    grind [Rat.abs]
  · have := rat_zpow_pos (k - 1); exact ⟨rv, by simp [Bits.toNormalRat?, hnv], by grind [Rat.abs]⟩

private theorem iirDecay_halves_pow2 {f : Format} {a : Bits f} {qa : Rat}
    (ha : a.toNormalRat? = some qa) (hqahalf : qa.abs ≤ 1 / 2) :
    ∀ (t : Nat) (e : Int) (y : Bits f) (qy : Rat),
      emin f ≤ e → e + (t : Int) ≤ emax f + 1 →
      NondetFlushFloat.flushVal y = .fin y.sign qy → qy.abs ≤ (2 : Rat) ^ (e + (t : Int)) →
      iirDecay t a y (fun r => ∃ q, NondetFlushFloat.flushVal r = .fin r.sign q ∧ q.abs ≤ (2 : Rat) ^ e)
  | 0, _, _, qy, _, _, hfy, hyle => ⟨qy, hfy, by simpa using hyle⟩
  | t + 1, e, y, qy, helo, hehi, hfy, hyle => by
    refine WPTactic.Flush.mul_mono (fun r ⟨rv, hrv, hrle⟩ => ?_)
      (iirStep_halves_pow2 ha hqahalf hfy hyle (by omega) hehi)
    rw [show e + ((t + 1 : Nat) : Int) - 1 = e + t by omega] at hrle
    exact iirDecay_halves_pow2 ha hqahalf t e r rv helo (by omega)
      (WPTactic.Flush.flushVal_of_normVal? (bits_toNormalRat?_eq_some_iff.mp hrv)) hrle

private theorem iirDecay_zero_absorbing {f : Format} {a : Bits f} {qa : Rat}
    (ha : a.toNormalRat? = some qa) :
    ∀ (k : Nat) (y : Bits f), y.toNormalRat? = some 0 → y.isSubnormal = false →
      iirDecay k a y (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false)
  | 0, _, hy0, hyns => ⟨hy0, hyns⟩
  | k + 1, y, hy0, _ => by
    have hnva := bits_toNormalRat?_eq_some_iff.mp ha
    have hnvy := bits_toNormalRat?_eq_some_iff.mp hy0
    unfold iirDecay iirStep; wp_step
    have ⟨hr0, hrns⟩ := flush_rounds_le_afterTinyBound_eq_zero
      (by have := afterTinyBound_pos f; rw [Rat.mul_zero]; grind [Rat.abs]) hr
    exact iirDecay_zero_absorbing ha k r hr0 hrns

private theorem iirDecay_mono {f : Format} {a : Bits f} :
    ∀ {m : Nat} {y : Bits f} {P Q : Bits f → Prop},
      (∀ r, P r → Q r) → iirDecay m a y P → iirDecay m a y Q
  | 0, _, _, _, h, hp => h _ hp
  | _ + 1, _, _, _, h, hp => WPTactic.Flush.mul_mono (fun _ => iirDecay_mono h) hp

private theorem iirDecay_add {f : Format} (a : Bits f) :
    ∀ (n1 n2 : Nat) (y : Bits f) (Q : Bits f → Prop),
      iirDecay n1 a y (fun r => iirDecay n2 a r Q) → iirDecay (n1 + n2) a y Q
  | 0, _, _, _, h => by simpa [iirDecay] using h
  | n1 + 1, n2, _, Q, h => by
    rw [Nat.succ_add]; exact WPTactic.Flush.mul_mono (fun r => iirDecay_add a n1 n2 r Q) h

/-- **Finite-time exact silencing (`iirDecay_terminates_zero`):** Under `NondetFlushFloat`,
for ANY normal-or-zero decay factor `a` with `|a| ≤ 1 / 2`, starting from ANY finite bit pattern
`y₀` (including `±maxFinite` and subnormals!), the IIR filter deterministically reaches exact `±0`
(and non-subnormal) within `2 * f.exponentBias + 1` steps — across all 6 rounding modes and both
tininess rules, for EVERY IEEE `Format`. -/
theorem iirDecay_terminates_zero {f : Format} {a y₀ : Bits f} {qa : Rat} {n : Nat}
    (ha : a.toNormalRat? = some qa) (hqahalf : qa.abs ≤ 1 / 2)
    (hy₀ : y₀.exp ≠ -1#_) (hn : 2 * f.exponentBias + 1 ≤ n) :
    iirDecay n a y₀ (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) := by
  let t := 2 * f.exponentBias; let rem := n - (t + 1)
  rw [show n = t + (rem + 1) by omega]
  apply iirDecay_add a t (rem + 1)
  obtain ⟨q0, hfy0, hq0le⟩ := flushVal_of_finite hy₀
  have hsum : emin f + (t : Int) = emax f + 1 := by unfold emin emax t; omega
  have hdecay := iirDecay_halves_pow2 ha hqahalf t (emin f) y₀ q0 Int.le_rfl (by omega) hfy0
    (hsum ▸ Rat.le_trans hq0le (Rat.le_of_lt (maxFinite_lt_two_pow_emax_succ f)))
  refine iirDecay_mono (fun r ⟨qr, hfr, hqrle⟩ => ?_) hdecay
  have hfa := WPTactic.Flush.flushVal_of_normVal? (bits_toNormalRat?_eq_some_iff.mp ha)
  unfold iirDecay iirStep NondetFlushFloat.mul; rw [hfa, hfr]; intro r1 hr1
  have hqle : (qa * qr).abs ≤ afterTinyBound f := by
    rw [rat_abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hqrle (by grind [Rat.abs]))
      (mul_minNormal_le_afterTinyBound_normal ha (by grind))
  have ⟨hr10, hr1ns⟩ := flush_rounds_le_afterTinyBound_eq_zero hqle hr1
  exact iirDecay_zero_absorbing ha rem r1 hr10 hr1ns

/-! ### Concrete `F32` and `F64` Corollaries (Example 1) -/

theorem iirStep_minNormal_flushes_zero_f32 {a y : F32} {qa qy : Rat}
    (ha : a.toNormalRat? = some qa) (hlt : qa.abs < 1)
    (hy : y.toNormalRat? = some qy) (hyle : qy.abs ≤ minNormal Format.binary32) :
    iirStep a y (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) :=
  iirStep_minNormal_flushes_zero ha hlt hy hyle

theorem iirStep_minNormal_flushes_zero_f64 {a y : F64} {qa qy : Rat}
    (ha : a.toNormalRat? = some qa) (hlt : qa.abs < 1)
    (hy : y.toNormalRat? = some qy) (hyle : qy.abs ≤ minNormal Format.binary64) :
    iirStep a y (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) :=
  iirStep_minNormal_flushes_zero ha hlt hy hyle

/-- Concrete `F32` finite-time silencing: EVERY finite `F32` input silences to exact `±0` in
`255` steps when `|a| ≤ 1/2`. -/
theorem iirDecay_terminates_zero_f32 {a y₀ : F32} {qa : Rat} {n : Nat}
    (ha : a.toNormalRat? = some qa) (hqahalf : qa.abs ≤ 1 / 2)
    (hy₀ : y₀.exp ≠ -1#_) (hn : 255 ≤ n) :
    iirDecay n a y₀ (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) :=
  iirDecay_terminates_zero ha hqahalf hy₀ (by simpa [Format.binary32, Format.exponentBias] using hn)

/-- Concrete `F64` finite-time silencing: EVERY finite `F64` input silences to exact `±0` in
`2047` steps when `|a| ≤ 1/2`. -/
theorem iirDecay_terminates_zero_f64 {a y₀ : F64} {qa : Rat} {n : Nat}
    (ha : a.toNormalRat? = some qa) (hqahalf : qa.abs ≤ 1 / 2)
    (hy₀ : y₀.exp ≠ -1#_) (hn : 2047 ≤ n) :
    iirDecay n a y₀ (fun r => r.toNormalRat? = some 0 ∧ r.isSubnormal = false) :=
  iirDecay_terminates_zero ha hqahalf hy₀ (by simpa [Format.binary64, Format.exponentBias] using hn)

/-! ### Formal Disproofs Without Flushing (Example 1) -/

private theorem halfMinNormalBits_rounds_float (f : Format) :
    NondetFloat.Rounds f ((1 / 2 : Rat) * minNormal f) (some false) (halfMinNormalBits f) := by
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal
  rw [(halfMinNormalBits_props f).1]
  exact ⟨signOk_pos (Rat.mul_pos half_pos (rat_zpow_pos _)), fun _ _ => ⟨id, id⟩⟩

private theorem halfMinNormalBits_toRat?_ne_zero (f : Format) :
    (halfMinNormalBits f).toRat? ≠ some 0 := by
  have := Rat.mul_pos half_pos (rat_zpow_pos (emin f))
  simp [Bits.toRat?, (halfMinNormalBits_props f).1, minNormal]; grind

private theorem minSubnormalBits_toRat?_ne_zero (f : Format) :
    (minSubnormalBits f).toRat? ≠ some 0 := by
  have := rat_zpow_pos f.minExponent; simp [Bits.toRat?, (minSubnormalBits_props f).1]; grind

private theorem minSubnormalBits_inVal (f : Format) :
    NondetNormalFloat.InVal (minSubnormalBits f) (.fin false ((2 : Rat) ^ f.minExponent)) := by
  have ⟨_, hnv, _, hs⟩ := minSubnormalBits_props f
  simp only [NondetNormalFloat.InVal, hnv, hs]
  exact ⟨(2 : Rat) ^ f.minExponent, rfl,
    by simp [Rat.le_of_lt (rat_zpow_pos f.minExponent), minSubnormal_lt_minNormal f]⟩

private theorem minSubnormal_sticky_rounds_float (f : Format) :
    NondetFloat.Rounds f ((1 / 2 : Rat) * (2 : Rat) ^ f.minExponent) (some false)
      (minSubnormalBits f) := by
  have hpos := rat_zpow_pos f.minExponent; have hqpos := Rat.mul_pos half_pos hpos
  unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal
  rw [(minSubnormalBits_props f).1]
  exact ⟨signOk_pos hqpos,
    fun y hy => ⟨by grind, fun _ => representable_pos_ge_minSubnormal hy (by grind)⟩⟩

private theorem bits_flush_false {f : Format} (a : Bits f) : a.flush false = a := by simp [Bits.flush]

/-- **Disproof (`NondetFloat`, single step):** Under gradual underflow (`DAZ = FTZ = 0`),
`(1/2) * minNormal` permits the nonzero subnormal `halfMinNormalBits f`, violating BOTH exact
silencing AND the denormal-free invariant for EVERY IEEE `Format`. -/
theorem iirStep_fails_nondetFloat (f : Format) :
    ¬ iirStepFloat (halfBits f) (minNormalBits f false) (fun r => r.toRat? = some 0) ∧
    ¬ iirStepFloat (halfBits f) (minNormalBits f false) (fun r => r.isSubnormal = false) :=
  not_zero_or_nonsub_of_allows (b := halfMinNormalBits f) (fun _ hQ => by
    unfold iirStepFloat NondetFloat.mul at hQ
    rw [halfBits_val, bits_val_of_normVal? (by simpa using minNormalBits_normVal? f false)] at hQ
    exact hQ _ (halfMinNormalBits_rounds_float f))
    (halfMinNormalBits_toRat?_ne_zero f) (halfMinNormalBits_props f).2.2.1

/-- **Disproof (`NondetNormalFloat`, single step):** Under flush-oblivious `NondetNormalFloat`,
`(1/2) * minNormal` permits `minSubnormalBits f` (nonzero subnormal), violating BOTH exact
silencing AND the denormal-free invariant for EVERY IEEE `Format`. -/
theorem iirStep_fails_nondetNormal (f : Format) :
    ¬ iirStepNormal (halfBits f) (minNormalBits f false) (fun r => r.toRat? = some 0) ∧
    ¬ iirStepNormal (halfBits f) (minNormalBits f false) (fun r => r.isSubnormal = false) :=
  not_zero_or_nonsub_of_allows (b := minSubnormalBits f) (fun _ hQ => by
    have ⟨_, hnv, _, hs⟩ := minSubnormalBits_props f
    have hmn_in := (WPTactic.Normal.inVal_iff_of_normVal?
      (by simpa using minNormalBits_normVal? f false)).mpr rfl
    exact hQ (.fin false (1 / 2)) (.fin false (minNormal f)) (halfBits_inVal f) hmn_in _ (by
      have := rat_zpow_pos (emin f)
      simp [NondetNormalFloat.Rounds, hnv, hs]
      exact ⟨Rat.mul_pos half_pos this, by unfold minNormal; grind⟩))
    (minSubnormalBits_toRat?_ne_zero f) (minSubnormalBits_props f).2.2.1

/-- **Disproof (`NondetMaybeFlushFloat`, single step):** Under `NondetMaybeFlushFloat`,
`(1/2) * minNormal` permits `halfMinNormalBits f` (at `d = false`), violating BOTH exact
silencing AND the denormal-free invariant for EVERY IEEE `Format`. -/
theorem iirStep_fails_nondetMaybeFlush (f : Format) :
    ¬ iirStepMaybeFlush (halfBits f) (minNormalBits f false) (fun r => r.toRat? = some 0) ∧
    ¬ iirStepMaybeFlush (halfBits f) (minNormalBits f false) (fun r => r.isSubnormal = false) :=
  not_zero_or_nonsub_of_allows (b := halfMinNormalBits f) (fun _ hQ => by
    have hd := hQ false
    rw [bits_flush_false, bits_flush_false, halfBits_val,
      bits_val_of_normVal? (by simpa using minNormalBits_normVal? f false)] at hd
    exact hd _ (maybeFlush_rounds_of_float (halfMinNormalBits_props f).1 (halfMinNormalBits_rounds_float f)))
    (halfMinNormalBits_toRat?_ne_zero f) (halfMinNormalBits_props f).2.2.1

/-- **Infinite-horizon sticky-subnormal fixed point (`NondetFloat`):** Under `DAZ = FTZ = 0`,
for EVERY `n : Nat` (arbitrarily large!) and EVERY IEEE `Format`, `iirDecayFloat n (1/2) minSubnormal`
STILL allows `minSubnormalBits f` (`RUP(minSubnormal / 2) = minSubnormal` forever!). -/
theorem iirDecay_sticky_subnormal_nondetFloat (f : Format) (n : Nat) :
    WP.Allows (iirDecayFloat n (halfBits f) (minSubnormalBits f)) (minSubnormalBits f) :=
  allows_decay_of_step (fun _ => rfl) (fun _ _ => rfl) (fun _ hQ => by
    unfold iirStepFloat NondetFloat.mul at hQ
    rw [halfBits_val, (minSubnormalBits_props f).1] at hQ
    exact hQ _ (minSubnormal_sticky_rounds_float f)) n

/-- **Impossibility of finite-time silencing (`NondetFloat`):** For EVERY `n : Nat` and EVERY
IEEE `Format`, `iirDecayFloat n (1/2) minSubnormal` guarantees NEITHER exact zero NOR subnormal
absence. -/
theorem iirDecay_never_zero_nondetFloat (f : Format) (n : Nat) :
    ¬ iirDecayFloat n (halfBits f) (minSubnormalBits f) (fun r => r.toRat? = some 0) ∧
    ¬ iirDecayFloat n (halfBits f) (minSubnormalBits f) (fun r => r.isSubnormal = false) :=
  not_zero_or_nonsub_of_allows (iirDecay_sticky_subnormal_nondetFloat f n)
    (minSubnormalBits_toRat?_ne_zero f) (minSubnormalBits_props f).2.2.1

/-- **Impossibility of finite-time silencing (`NondetMaybeFlushFloat`):** Even with optional
flushing, `minSubnormalBits f` remains a sticky fixed point for EVERY `n : Nat`. -/
theorem iirDecay_never_zero_nondetMaybeFlush (f : Format) (n : Nat) :
    WP.Allows (iirDecayMaybeFlush n (halfBits f) (minSubnormalBits f)) (minSubnormalBits f) ∧
    ¬ iirDecayMaybeFlush n (halfBits f) (minSubnormalBits f) (fun r => r.toRat? = some 0) ∧
    ¬ iirDecayMaybeFlush n (halfBits f) (minSubnormalBits f) (fun r => r.isSubnormal = false) := by
  have hallows : WP.Allows (iirDecayMaybeFlush n (halfBits f) (minSubnormalBits f)) (minSubnormalBits f) :=
    allows_decay_of_step (fun _ => rfl) (fun _ _ => rfl) (fun _ hQ => by
      have hd := hQ false; have ⟨hv, _, _, _⟩ := minSubnormalBits_props f
      rw [bits_flush_false, bits_flush_false, halfBits_val, hv] at hd
      exact hd _ (maybeFlush_rounds_of_float hv (minSubnormal_sticky_rounds_float f))) n
  exact ⟨hallows, not_zero_or_nonsub_of_allows hallows
    (minSubnormalBits_toRat?_ne_zero f) (minSubnormalBits_props f).2.2.1⟩

/-- **Impossibility of finite-time silencing (`NondetNormalFloat`):** For EVERY `n : Nat`,
`minSubnormalBits f` remains a sticky fixed point of `iirDecayNormal n (1/2) minSubnormal`. -/
theorem iirDecay_never_zero_nondetNormal (f : Format) (n : Nat) :
    WP.Allows (iirDecayNormal n (halfBits f) (minSubnormalBits f)) (minSubnormalBits f) ∧
    ¬ iirDecayNormal n (halfBits f) (minSubnormalBits f) (fun r => r.toRat? = some 0) ∧
    ¬ iirDecayNormal n (halfBits f) (minSubnormalBits f) (fun r => r.isSubnormal = false) := by
  have hallows := allows_decay_of_step (decay := iirDecayNormal) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ hQ => by
      have ⟨_, hnv, _, hs⟩ := minSubnormalBits_props f
      exact hQ (.fin false (1 / 2)) (.fin false ((2 : Rat) ^ f.minExponent))
        (halfBits_inVal f) (minSubnormalBits_inVal f) _ (by
          have hpos := rat_zpow_pos f.minExponent; have := minSubnormal_lt_minNormal f
          simp [NondetNormalFloat.Rounds, hnv, hs]; exact ⟨Rat.mul_pos half_pos hpos, by grind⟩)) n
  exact ⟨hallows, not_zero_or_nonsub_of_allows hallows
    (minSubnormalBits_toRat?_ne_zero f) (minSubnormalBits_props f).2.2.1⟩

theorem iirDecay_never_zero_nondetFloat_f32 (n : Nat) :
    ¬ iirDecayFloat n (halfBits Format.binary32) (minSubnormalBits Format.binary32)
      (fun r => r.toRat? = some 0) :=
  (iirDecay_never_zero_nondetFloat Format.binary32 n).1

theorem iirDecay_never_zero_nondetFloat_f64 (n : Nat) :
    ¬ iirDecayFloat n (halfBits Format.binary64) (minSubnormalBits Format.binary64)
      (fun r => r.toRat? = some 0) :=
  (iirDecay_never_zero_nondetFloat Format.binary64 n).1

/-! ## Section 3: Example 2 — Overflow-Free Guarded Reciprocal (`x == 0 ? 0 : 1 / x`) -/

private theorem safeRecipFlush_of_normal {f : Format} {x : Bits f} {qx : Rat} {Q : Bits f → Prop}
    (hnvx : x.normVal? = some (.fin x.sign qx)) (hqx : qx ≠ 0)
    (h : ∀ r, NondetFlushFloat.Rounds f (1 / qx) (some x.sign) r → Q r) :
    safeRecipFlush x Q := by
  unfold safeRecipFlush NondetFlushFloat.cmpPred NondetFlushFloat.compare
  rw [WPTactic.Flush.flushVal_of_normVal? hnvx,
    WPTactic.Flush.flushVal_of_normVal? (bits_normVal?_zero f false)]
  dsimp only; rw [cmp_eq_holds_fin_ne_zero hqx]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine WPTactic.Flush.ofRat_mono (fun one hone => ?_) (flush_ofRat_one (f := f))
  wp_step
  · exact hqx
  · exact h r (by simpa using hr)

/-- **Total overflow-freedom, NaN-freedom, and subnormal-freedom (`safeRecipFlush_no_overflow`):**
Under `NondetFlushFloat` (`DAZ = FTZ = 1`), for EVERY finite bit pattern `x : Bits f`
(`x.exp ≠ -1#_` — including `±0`, ALL subnormals, and `±maxFinite`, with ZERO range preconditions!),
`safeRecipFlush x` is guaranteed to return a finite non-subnormal value across all 6 rounding modes
and both tininess rules. -/
theorem safeRecipFlush_no_overflow {f : Format} (x : Bits f) (hfin : x.exp ≠ -1#_) :
    safeRecipFlush x (fun r => ∃ q, r.toNormalRat? = some q ∧ r.isSubnormal = false) := by
  have hne1 : (x.exp == -1#_) = false := beq_eq_false_iff_ne.mpr hfin
  by_cases h0 : (x.exp == 0#_) = true
  · unfold safeRecipFlush NondetFlushFloat.cmpPred NondetFlushFloat.compare
    have hfx : NondetFlushFloat.flushVal x = .fin x.sign 0 := by
      unfold NondetFlushFloat.flushVal Bits.normVal?
      by_cases hm : (x.mant == 0#_) = true <;> simp [hne1, h0, hm]
    rw [hfx, WPTactic.Flush.flushVal_of_normVal? (bits_normVal?_zero f false)]
    have hcmp : (Val.fin x.sign 0).cmp (.fin false 0) = some .eq := by simp [Val.cmp]
    rw [hcmp]
    exact ⟨0, by simp [Bits.toNormalRat?, bits_normVal?_zero],
      bits_isSubnormal_false_of_normVal?_eq_some (bits_normVal?_zero f false)⟩
  · have hne0 : (x.exp == 0#_) = false := by cases h : (x.exp == 0#_) <;> simp_all
    obtain ⟨qx, hnvx, hmn_le, _⟩ := bits_normal_abs_bounds hne1 hne0
    have hqx_ne : qx ≠ 0 := by have := rat_zpow_pos (emin f); unfold minNormal at *; grind [Rat.abs]
    refine safeRecipFlush_of_normal hnvx hqx_ne fun r hr => ?_
    have hrec_lt : (1 / qx).abs < maxFinite f := by
      rw [rat_abs_div hqx_ne, show (1 : Rat).abs = 1 by decide]
      have := rat_one_div_le_one_div (rat_zpow_pos (emin f)) hmn_le
      have := inv_minNormal_lt_maxFinite f; unfold minNormal at *; grind
    obtain ⟨rv, hnvr, hns, _, _⟩ := flush_rounds_fin hrec_lt hr
    exact ⟨rv, by simp [Bits.toNormalRat?, hnvr], hns⟩

/-- **Faithful normal-range accuracy (`safeRecipFlush_normal_accurate`):** On the entire symmetric
normal band `minNormal f ≤ |x| ≤ 1 / minNormal f`, `safeRecipFlush x` suffers ZERO overflow AND
ZERO underflow, returning a faithfully bracketed normal reciprocal in `[minNormal f, 1 / minNormal f]`. -/
theorem safeRecipFlush_normal_accurate {f : Format} {x : Bits f} {qx : Rat}
    (hx : x.toNormalRat? = some qx)
    (hlo : minNormal f ≤ qx.abs) (hhi : qx.abs ≤ 1 / minNormal f) :
    safeRecipFlush x (fun r => ∃ rv,
      r.toNormalRat? = some rv ∧
      r.isSubnormal = false ∧
      SignOk (1 / qx) (some x.sign) r.sign ∧
      NondetFlushFloat.Brackets f (· ≤ 1 / qx) (1 / qx ≤ ·) rv ∧
      minNormal f ≤ rv.abs ∧ rv.abs ≤ 1 / minNormal f) := by
  have hmn_pos : (0 : Rat) < minNormal f := rat_zpow_pos _
  have hqx_ne : qx ≠ 0 := by grind [Rat.abs]
  refine safeRecipFlush_of_normal (bits_toNormalRat?_eq_some_iff.mp hx) hqx_ne fun r hr => ?_
  have hrec_lo : minNormal f ≤ (1 / qx).abs := by
    rw [rat_abs_div hqx_ne, show (1 : Rat).abs = 1 by decide]
    have hle := rat_one_div_le_one_div (by grind : 0 < qx.abs) hhi
    rwa [show (1 : Rat) / (1 / minNormal f) = minNormal f by
      rw [inv_minNormal_eq, rat_one_div_zpow]; unfold minNormal emin emax; congr 1; omega] at hle
  have hrec_hi : (1 / qx).abs ≤ 1 / minNormal f := by
    rw [rat_abs_div hqx_ne, show (1 : Rat).abs = 1 by decide]
    exact rat_one_div_le_one_div hmn_pos hlo
  have := inv_minNormal_lt_maxFinite f
  obtain ⟨rv, hnvr, hns, hsg, hbr | ⟨_, _⟩⟩ := flush_rounds_fin (by grind) hr
  · have := bias_pos f
    have h1 := (hbr.2 _ (by simpa [minNormal] using normalRep_signed_pow2 f false Int.le_rfl (by unfold emin emax; omega))).1
    have h2 := (hbr.2 _ (by simpa [minNormal] using normalRep_signed_pow2 f true Int.le_rfl (by unfold emin emax; omega))).2
    have h3 := (hbr.2 (-(1 / minNormal f)) (by rw [inv_minNormal_eq]; simpa using normalRep_signed_pow2 f true (by unfold emin emax; omega) (by omega))).1
    have h4 := (hbr.2 (1 / minNormal f) (by rw [inv_minNormal_eq]; simpa using normalRep_signed_pow2 f false (by unfold emin emax; omega) (by omega))).2
    exact ⟨rv, by simp [Bits.toNormalRat?, hnvr], hns, hsg, hbr.2,
      by grind [Rat.abs, minNormal], by grind [Rat.abs]⟩
  · exact False.elim (by grind)

/-! ### Concrete `F32` and `F64` Corollaries (Example 2) -/

theorem safeRecipFlush_no_overflow_f32 (x : F32) (hfin : x.exp ≠ -1#_) :
    safeRecipFlush x (fun r => ∃ q, r.toNormalRat? = some q ∧ r.isSubnormal = false) :=
  safeRecipFlush_no_overflow x hfin

theorem safeRecipFlush_no_overflow_f64 (x : F64) (hfin : x.exp ≠ -1#_) :
    safeRecipFlush x (fun r => ∃ q, r.toNormalRat? = some q ∧ r.isSubnormal = false) :=
  safeRecipFlush_no_overflow x hfin

theorem safeRecipFlush_normal_accurate_f32 {x : F32} {qx : Rat}
    (hx : x.toNormalRat? = some qx)
    (hlo : minNormal Format.binary32 ≤ qx.abs) (hhi : qx.abs ≤ 1 / minNormal Format.binary32) :
    safeRecipFlush x (fun r => ∃ rv,
      r.toNormalRat? = some rv ∧ r.isSubnormal = false ∧
      SignOk (1 / qx) (some x.sign) r.sign ∧
      NondetFlushFloat.Brackets Format.binary32 (· ≤ 1 / qx) (1 / qx ≤ ·) rv ∧
      minNormal Format.binary32 ≤ rv.abs ∧ rv.abs ≤ 1 / minNormal Format.binary32) :=
  safeRecipFlush_normal_accurate hx hlo hhi

theorem safeRecipFlush_normal_accurate_f64 {x : F64} {qx : Rat}
    (hx : x.toNormalRat? = some qx)
    (hlo : minNormal Format.binary64 ≤ qx.abs) (hhi : qx.abs ≤ 1 / minNormal Format.binary64) :
    safeRecipFlush x (fun r => ∃ rv,
      r.toNormalRat? = some rv ∧ r.isSubnormal = false ∧
      SignOk (1 / qx) (some x.sign) r.sign ∧
      NondetFlushFloat.Brackets Format.binary64 (· ≤ 1 / qx) (1 / qx ≤ ·) rv ∧
      minNormal Format.binary64 ≤ rv.abs ∧ rv.abs ≤ 1 / minNormal Format.binary64) :=
  safeRecipFlush_normal_accurate hx hlo hhi

/-! ### Formal Disproofs Without Flushing (Example 2) -/

private theorem inv_minSubnormal_overflow {f : Format} (hm2 : 2 ≤ f.mantissaBitsWithoutImplicit) :
    SignOk ((1 : Rat) / (2 : Rat) ^ f.minExponent) (some false) false ∧
      ((1 : Rat) / (2 : Rat) ^ f.minExponent < -maxFinite f ∨
        maxFinite f < (1 : Rat) / (2 : Rat) ^ f.minExponent) := by
  refine ⟨signOk_pos (by rw [rat_one_div_zpow]; exact rat_zpow_pos _), Or.inr ?_⟩
  rw [rat_one_div_zpow, minExponent_eq]
  have := rat_zpow_mono (e1 := emax f + 1) (e2 := -(emin f - f.mantissaBitsWithoutImplicit))
    (by unfold emin emax; omega)
  have := maxFinite_lt_two_pow_emax_succ f; grind

private theorem not_finite_of_allows_inf {f : Format} {prog : WP (Bits f)}
    (hallows : WP.Allows prog (Bits.inf f false)) :
    WP.Allows prog (Bits.inf f false) ∧ ¬ prog (fun r => ∃ q, r.toRat? = some q) :=
  ⟨hallows, fun h => by
    obtain ⟨_, hq⟩ := hallows _ h
    simp [Bits.toRat?, bits_val_of_normVal? (bits_normVal?_inf f false)] at hq⟩

private theorem val_div_minSubnormal {f : Format} :
    (Val.fin false 1).div (.fin false ((2 : Rat) ^ f.minExponent)) =
      .fin false ((1 : Rat) / (2 : Rat) ^ f.minExponent) := by
  have hne : (2 : Rat) ^ f.minExponent ≠ 0 := by have := rat_zpow_pos f.minExponent; grind
  simp [Val.div, hne]

/-- **Disproof (`NondetFloat`):** Without `DAZ = 1`, `minSubnormalBits f` bypasses `x == 0` and
`1 / minSubnormalBits f` overflows to `+∞` for EVERY format with `2 ≤ f.mantissaBitsWithoutImplicit`. -/
theorem safeRecip_overflows_nondetFloat {f : Format} (hm2 : 2 ≤ f.mantissaBitsWithoutImplicit) :
    WP.Allows (safeRecipFloat (minSubnormalBits f)) (Bits.inf f false) ∧
    ¬ safeRecipFloat (minSubnormalBits f) (fun r => ∃ q, r.toRat? = some q) :=
  not_finite_of_allows_inf fun _ hQ => by
    have ⟨hv, _, _, _⟩ := minSubnormalBits_props f
    have hne0 : (2 : Rat) ^ f.minExponent ≠ 0 := by have := rat_zpow_pos f.minExponent; grind
    unfold safeRecipFloat NondetFloat.cmpPred NondetFloat.compare at hQ; dsimp only at hQ
    rw [hv, bits_val_of_normVal? (bits_normVal?_zero f false), cmp_eq_holds_fin_ne_zero hne0] at hQ
    have hdiv := hQ (oneBits f) (oneBits_rounds_float f)
    dsimp only at hdiv; unfold NondetFloat.div at hdiv
    rw [bits_val_of_normVal? (oneBits_normVal? f), hv, val_div_minSubnormal] at hdiv
    exact hdiv (Bits.inf f false) (by
      unfold NondetFloat.Rounds NondetFloat.RoundsVal NondetFloatCore.RoundsFullVal
      rw [bits_val_of_normVal? (bits_normVal?_inf f false)]; exact inv_minSubnormal_overflow hm2)

/-- **Disproof (`NondetNormalFloat`):** Under flush-oblivious `NondetNormalFloat`,
`minSubnormalBits f` permits `+∞` (via the consistent `DAZ = 0` trace `va = 2^f.minExponent`) for
EVERY format with `2 ≤ f.mantissaBitsWithoutImplicit`. -/
theorem safeRecip_overflows_nondetNormal {f : Format} (hm2 : 2 ≤ f.mantissaBitsWithoutImplicit) :
    WP.Allows (safeRecipNormal (minSubnormalBits f)) (Bits.inf f false) ∧
    ¬ safeRecipNormal (minSubnormalBits f) (fun r => ∃ q, r.toRat? = some q) :=
  not_finite_of_allows_inf fun _ hQ => by
    have hne0 : (2 : Rat) ^ f.minExponent ≠ 0 := by have := rat_zpow_pos f.minExponent; grind
    have hbranch := hQ (.fin false ((2 : Rat) ^ f.minExponent)) (.fin false 0)
      (minSubnormalBits_inVal f) ((WPTactic.Normal.inVal_iff_of_normVal? (bits_normVal?_zero f false)).mpr rfl)
    dsimp only at hbranch; rw [cmp_eq_holds_fin_ne_zero hne0] at hbranch
    have hreal := hbranch (oneBits f) (oneBits_rounds_normal f)
      (.fin false 1) (.fin false ((2 : Rat) ^ f.minExponent))
      ((WPTactic.Normal.inVal_iff_of_normVal? (oneBits_normVal? f)).mpr rfl) (minSubnormalBits_inVal f)
    dsimp only at hreal; rw [val_div_minSubnormal] at hreal
    exact hreal (Bits.inf f false) (by
      unfold NondetNormalFloat.Rounds; rw [bits_normVal?_inf]; exact inv_minSubnormal_overflow hm2)

/-- **Disproof (`NondetMaybeFlushFloat`):** Under `NondetMaybeFlushFloat`, `minSubnormalBits f`
permits `+∞` (at `d = false`) for EVERY format with `2 ≤ f.mantissaBitsWithoutImplicit`. -/
theorem safeRecip_overflows_nondetMaybeFlush {f : Format}
    (hm2 : 2 ≤ f.mantissaBitsWithoutImplicit) :
    WP.Allows (safeRecipMaybeFlush (minSubnormalBits f)) (Bits.inf f false) ∧
    ¬ safeRecipMaybeFlush (minSubnormalBits f) (fun r => ∃ q, r.toRat? = some q) :=
  not_finite_of_allows_inf fun _ hQ => by
    have ⟨hv, _, _, _⟩ := minSubnormalBits_props f
    have hne0 : (2 : Rat) ^ f.minExponent ≠ 0 := by have := rat_zpow_pos f.minExponent; grind
    have hbranch := hQ false; dsimp only at hbranch
    rw [bits_flush_false, bits_flush_false, hv, bits_val_of_normVal? (bits_normVal?_zero f false),
      cmp_eq_holds_fin_ne_zero hne0] at hbranch
    have hreal := (hbranch (oneBits f) (maybeFlush_rounds_of_float
      (bits_val_of_normVal? (oneBits_normVal? f)) (oneBits_rounds_float f))) false
    dsimp only at hreal
    rw [bits_flush_false, bits_flush_false, bits_val_of_normVal? (oneBits_normVal? f), hv,
      val_div_minSubnormal] at hreal
    exact hreal (Bits.inf f false) (by
      unfold NondetMaybeFlushFloat.Rounds NondetMaybeFlushFloat.RoundsVal
      rw [bits_val_of_normVal? (bits_normVal?_inf f false)]; exact inv_minSubnormal_overflow hm2)

/-! ### Concrete `F32` and `F64` Overflow Disproof Corollaries -/

theorem safeRecip_overflows_f32 :
    WP.Allows (safeRecipFloat (minSubnormalBits Format.binary32)) (Bits.inf Format.binary32 false) ∧
    WP.Allows (safeRecipNormal (minSubnormalBits Format.binary32)) (Bits.inf Format.binary32 false) ∧
    WP.Allows (safeRecipMaybeFlush (minSubnormalBits Format.binary32)) (Bits.inf Format.binary32 false) :=
  ⟨(safeRecip_overflows_nondetFloat (f := Format.binary32) (by decide)).1,
   (safeRecip_overflows_nondetNormal (f := Format.binary32) (by decide)).1,
   (safeRecip_overflows_nondetMaybeFlush (f := Format.binary32) (by decide)).1⟩

theorem safeRecip_overflows_f64 :
    WP.Allows (safeRecipFloat (minSubnormalBits Format.binary64)) (Bits.inf Format.binary64 false) ∧
    WP.Allows (safeRecipNormal (minSubnormalBits Format.binary64)) (Bits.inf Format.binary64 false) ∧
    WP.Allows (safeRecipMaybeFlush (minSubnormalBits Format.binary64)) (Bits.inf Format.binary64 false) :=
  ⟨(safeRecip_overflows_nondetFloat (f := Format.binary64) (by decide)).1,
   (safeRecip_overflows_nondetNormal (f := Format.binary64) (by decide)).1,
   (safeRecip_overflows_nondetMaybeFlush (f := Format.binary64) (by decide)).1⟩

end FlushExamples
