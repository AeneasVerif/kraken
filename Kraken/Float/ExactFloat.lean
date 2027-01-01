/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Init.Data.Float.Model
public import Init.Data.Rat
import Init.Data.Dyadic

/-!
# ExactFloat: Self-Contained Exact Finite IEEE 754 Floating-Point Model (`Option`)

Simple, zero-dependency `Option`-based model of **all** finite rational numbers **exactly
representable** in a given `Float.Model.Format` (zero, subnormals, and normals):
an operation returns `some r` when its exact mathematical result is representable in `f`,
and `none` otherwise.

Sound across **all** IEEE 754 rounding modes (plus round-to-odd) and both tininess rules
whenever subnormal flushing is disabled (`DAZ = FTZ = FZ = FIZ = 0`, e.g. standard IEEE 754,
x86-64 default MXCSR, AArch64 default FPCR, x87, C11 Annex F, and Lean core `Float`/`Float32`).
For the normal-or-zero subset that is unconditionally immune to `DAZ`/`FTZ`/`FZ`/`FIZ`
subnormal flushing, see `ExactNormalFloat`. For the direct predicate-transformer (`WP`)
formulation that avoids computable decision procedures altogether, see `ExactFloat.WP`.

## Reading Guide

1. **Representability Predicate** (`ExactFloat.Representable`): the mathematical definition
   of finite IEEE 754 floating-point representability.
2. **Computable Decidability Proof (safe to skip)**: unexposed `Decidable` instance for
   `Representable` via `Init.Data.Dyadic` and `exactRatSqrt?`. Fold `section DecidabilityProof`
   or skip straight to `## ExactFloat Specification` below to read the model without this proof.
3. **ExactFloat Specification**: the complete public model (`ExactFloat`, formats, bounds, and
   all operations) in one unbroken section.
-/

open Float.Model

/-! ## Representability Predicate -/

namespace ExactFloat

@[expose] public section

/-- Minimum quantum exponent `emin - p` (`f.minExponent`). -/
def minQExp (f : Format) : Int := f.minExponent

/-- Maximum quantum exponent `emax - p`. -/
def maxQExp (f : Format) : Int := (f.exponentBias : Int) - (f.mantissaBitsWithoutImplicit : Int)

/-- A rational `q` is finitely representable in IEEE format `f` (zero, subnormal, or normal)
iff suitable signed mantissa `m` (`|m| < 2^(p+1)`) and quantum exponent `e`
(`f.minExponent ≤ e ≤ emax - p`) exist with `q = m * 2^e`. -/
def Representable (f : Format) (q : Rat) : Prop :=
  ∃ (m : Int) (e : Int),
    m.natAbs < 2 ^ f.mantissaBits ∧
    minQExp f ≤ e ∧ e ≤ maxQExp f ∧
    q = (m : Rat) * (2 : Rat) ^ e

end

/-!
## Computable Decidability Proof (Unexposed — Safe to Skip)

Everything inside `section DecidabilityProof` is unexposed implementation/proof machinery
making `ExactFloat.ofRat?` and `ExactFloat.sqrt` computable. Skip ahead to
`## ExactFloat Specification` below if you only want to read the specification.
-/

public section

section DecidabilityProof

private theorem minQExp_le_maxQExp (f : Format) : minQExp f ≤ maxQExp f := by
  unfold minQExp maxQExp Format.minExponent Format.exponentBias Format.mantissaBits
  have : 2 ≤ 2 ^ (f.exponentBits - 1) := Nat.le_self_pow (by have := f.he; omega) 2
  have : ((2 ^ (f.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (f.exponentBits - 1) := by simp
  omega

/-- `0` is representable in every IEEE `Format`. -/
theorem zero_representable (f : Format) : Representable f 0 :=
  ⟨0, minQExp f, Nat.two_pow_pos _, Int.le_refl _, minQExp_le_maxQExp f, by simp⟩

/-- Computable Boolean test for exact finite representability `Representable f q`. -/
def isRep (f : Format) (q : Rat) : Bool :=
  q.den == 2 ^ q.den.log2 &&
    match Dyadic.ofIntWithPrec q.num q.den.log2 with
    | .zero => true
    | .ofOdd oddMant prec _ =>
      decide (minQExp f ≤ -prec ∧
        oddMant.natAbs.log2 + (-prec - maxQExp f).toNat < f.mantissaBits)

theorem isRep_eq_true_iff (f : Format) (q : Rat) :
    isRep f q = true ↔ Representable f q := by
  open Dyadic in
  rw [isRep, Bool.and_eq_true, beq_iff_eq]
  refine (and_congr_right fun hDen => ?_).trans <| and_iff_right_of_imp fun ⟨m, e, _, _, _, hEq⟩ => by
    rw [hEq, ← Int.neg_neg e, ← toRat_ofIntWithPrec_eq_mul_two_pow]
    cases ofIntWithPrec m (-e) with
    | zero => rfl
    | ofOdd _ prec _ => cases prec <;> simp only [toRat, Rat.den_intCast, Nat.log2_two_pow] <;> rfl
  have hToRat : (ofIntWithPrec q.num q.den.log2).toRat = q := by
    simp [toRat_ofIntWithPrec_eq_mkRat, Nat.one_shiftLeft, ← hDen, Rat.mkRat_self]
  generalize ofIntWithPrec q.num q.den.log2 = d at hToRat ⊢
  cases d with
  | zero => simpa [← hToRat] using zero_representable f
  | ofOdd oddMant prec hOdd =>
    rw [decide_eq_true_iff, ← hToRat, Representable]
    have hOddNe : oddMant ≠ 0 := by omega
    have hShiftLog2 (shift : Nat) :
        (oddMant <<< shift).natAbs.log2 = oddMant.natAbs.log2 + shift := by
      induction shift <;>
        simp [Int.shiftLeft_succ', Int.natAbs_mul, Nat.log2_two_mul, Nat.add_assoc, *]
    constructor
    · rintro ⟨hMinExp, hMaxLog2⟩
      have := minQExp_le_maxQExp f
      let shift := (-prec - maxQExp f).toNat
      refine ⟨oddMant <<< shift, -(prec + shift),
        by rwa [← Nat.log2_lt (by simp [hOddNe]), hShiftLog2], by omega, by omega, ?_⟩
      rw [← toRat_ofIntWithPrec_eq_mul_two_pow, ofIntWithPrec_shiftLeft_add, ← ofOdd_eq_ofIntWithPrec]
    · rintro ⟨m, e, hHi, hExpLo, hExpHi, hEq⟩
      rw [← Int.neg_neg e, ← toRat_ofIntWithPrec_eq_mul_two_pow, toRat_inj, ofIntWithPrec] at hEq
      split at hEq <;> cases hEq
      rw [← Int.shiftRight_shiftLeft_cancel (Int.two_pow_trailingZeros_dvd ‹m ≠ 0›),
        ← Nat.log2_lt (by simp [hOddNe]), hShiftLog2] at hHi
      omega

/-- Unexposed computable decision procedure for `Representable f q`. -/
@[no_expose] instance instDecidableRepresentable (f : Format) (q : Rat) :
    Decidable (Representable f q) :=
  decidable_of_iff (isRep f q = true) (isRep_eq_true_iff f q)

/-- Exact non-negative rational square root (`some r` iff `0 ≤ r ∧ r * r = q`). -/
def exactRatSqrt? (q : Rat) : Option Rat :=
  let root := mkRat q.num.natAbs.sqrt q.den.sqrt
  if root ^ 2 = q then some root else none

open Nat Rat in
theorem exactRatSqrt?_eq_some_iff {q r : Rat} :
    exactRatSqrt? q = some r ↔ 0 ≤ r ∧ r * r = q := by
  grind [exactRatSqrt?, Rat.pow_succ, num_nonneg, num_mkRat, pow_def, Int.natAbs_pow,
    Nat.pow_two, mkRat_self, sqrt_le q.num.natAbs, lt_succ_sqrt q.num.natAbs,
    sqrt_le q.den, lt_succ_sqrt q.den, mul_self_le_mul_self_iff, mul_self_lt_mul_self_iff]

end DecidabilityProof

end

end ExactFloat

/-! ## ExactFloat Specification -/

@[expose] public section

/-- A finite rational number exactly representable in IEEE format `f` (zero, subnormal, or normal). -/
structure ExactFloat (f : Format) where
  val : Rat
  exact : ExactFloat.Representable f val

namespace ExactFloat

abbrev Format := Float.Model.Format

abbrev binary16 : Format := { mantissaBitsWithoutImplicit := 10, exponentBits := 5 }
abbrev bfloat16 : Format := { mantissaBitsWithoutImplicit := 7, exponentBits := 8 }
abbrev binary128 : Format := { mantissaBitsWithoutImplicit := 112, exponentBits := 15 }

abbrev F16 := ExactFloat binary16
abbrev BF16 := ExactFloat bfloat16
abbrev F32 := ExactFloat Format.binary32
abbrev F64 := ExactFloat Format.binary64
abbrev F128 := ExactFloat binary128

/-- Smallest positive subnormal value `2^(emin - p)`. -/
def minSubnormal (f : Format) : Rat := (2 : Rat) ^ minQExp f

/-- Smallest positive normal value `2^emin`. -/
def minNormal (f : Format) : Rat := (2 : Rat) ^ (1 - (f.exponentBias : Int))

/-- Largest finite value `(2^(p+1) - 1) * 2^(emax - p)`. -/
def maxFinite (f : Format) : Rat :=
  ((2 ^ f.mantissaBits - 1 : Nat) : Rat) * (2 : Rat) ^ maxQExp f

instance {f : Format} : DecidableEq (ExactFloat f) := fun a b =>
  if h : a.val = b.val then
    isTrue (by cases a; cases b; cases h; rfl)
  else
    isFalse (fun heq => h (congrArg ExactFloat.val heq))

def ofRat? (f : Format) (q : Rat) : Option (ExactFloat f) :=
  if h : Representable f q then some ⟨q, h⟩ else none

abbrev ofInt? (f : Format) (n : Int) : Option (ExactFloat f) :=
  ofRat? f n

def ratTrunc (q : Rat) : Int :=
  if 0 ≤ q then q.floor else q.ceil

def InRange (signed : Bool) (w : Nat) (t : Int) : Prop :=
  if signed then w ≠ 0 ∧ -(2 ^ (w - 1) : Int) ≤ t ∧ t < 2 ^ (w - 1)
  else 0 ≤ t ∧ t < 2 ^ w

instance (signed : Bool) (w : Nat) (t : Int) : Decidable (InRange signed w t) := by
  unfold InRange; split <;> infer_instance

section Ops
variable {f : Format}

def zero : ExactFloat f := ⟨0, zero_representable f⟩

def neg (a : ExactFloat f) : ExactFloat f :=
  ⟨-a.val, by
    rcases a.exact with ⟨m, e, h1, h2, h3, hq⟩
    exact ⟨-m, e, by simpa using h1, h2, h3, by rw [hq, Rat.intCast_neg, Rat.neg_mul]⟩⟩

def abs (a : ExactFloat f) : ExactFloat f :=
  if 0 ≤ a.val then a else a.neg

def add (a b : ExactFloat f) : Option (ExactFloat f) := ofRat? f (a.val + b.val)
def sub (a b : ExactFloat f) : Option (ExactFloat f) := ofRat? f (a.val - b.val)
def mul (a b : ExactFloat f) : Option (ExactFloat f) := ofRat? f (a.val * b.val)
def div (a b : ExactFloat f) : Option (ExactFloat f) :=
  if b.val = 0 then none else ofRat? f (a.val / b.val)
def fma (a b c : ExactFloat f) : Option (ExactFloat f) := ofRat? f (a.val * b.val + c.val)
def convert (dst : Format) (a : ExactFloat f) : Option (ExactFloat dst) := ofRat? dst a.val

def compare (a b : ExactFloat f) : Ordering :=
  if a.val < b.val then .lt else if b.val < a.val then .gt else .eq

def min (a b : ExactFloat f) : ExactFloat f := if a.val ≤ b.val then a else b
def max (a b : ExactFloat f) : ExactFloat f := if a.val ≤ b.val then b else a

/-- Dynamic-rounding integer conversion: exact iff `a.val` is already an integer in range. -/
def toInt? (signed : Bool) (w : Nat) (a : ExactFloat f) : Option (BitVec w) :=
  let t := a.val.floor
  if (t : Rat) = a.val ∧ InRange signed w t then some (BitVec.ofInt w t) else none

/-- Truncating integer conversion: exact iff `ratTrunc a.val` is in range. -/
def toIntTrunc? (signed : Bool) (w : Nat) (a : ExactFloat f) : Option (BitVec w) :=
  let t := ratTrunc a.val
  if InRange signed w t then some (BitVec.ofInt w t) else none

/-- Exact non-negative square root (`some r` iff `0 ≤ r.val ∧ r.val * r.val = a.val`). -/
def sqrt (a : ExactFloat f) : Option (ExactFloat f) :=
  match exactRatSqrt? a.val with
  | some r => ofRat? f r
  | none => none

end Ops

end ExactFloat

end

public section

deriving instance Repr for ExactFloat

end
