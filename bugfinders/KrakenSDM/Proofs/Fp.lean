module

public import KrakenSDM.Lemmas
public import Kraken.X64.Semantics

open Kraken.X64

/-!
# The floating-point environment against Lean's `Float32` and Kraken's `sseBinOp`

`Env.lean` models the spec's unpublished IEEE 754 library with Lean core's `Float32`, which is a
kernel-transparent model (`Float.Model`). Here: its NaN test is the IEEE 754 bit pattern
(`toFloat32_isNaN`), so that the environment's `f32IsNaN` and Kraken's `Float32.isNaN` agree on
every encoding; a rounded sum or difference has Kraken's result bits (`roundedOp_bits`); and spot
checks, evaluated by the kernel, of results and flags on the cases IEEE 754 singles out.
-/

@[expose] public section

namespace KrakenSDM.Spec

open Float.Model

theorem unpack_isNaN (b : BitVec 32) :
    (UnpackedFloat.unpack Format.binary32 b).isNaN = f32IsNaN b := by
  have ha : BitVec.allOnes 8 = 255#8 := by decide
  have hb : (-1#8 : BitVec 8) = 255#8 := by decide
  unfold UnpackedFloat.unpack f32IsNaN f32Exp f32Frac
  simp only [UnpackedFloat.unpackExponent, UnpackedFloat.unpackMantissa, ha, hb]
  by_cases h1 : BitVec.extractLsb' 23 8 b = 255#8 <;>
  by_cases h2 : BitVec.extractLsb' 0 23 b = 0#23 <;>
  by_cases h3 : BitVec.extractLsb' 23 8 b = 0#8 <;>
  simp [h1, h2, h3, UnpackedFloat.isNaN]

theorem extractLsb'_exp (s : BitVec 1) (e : BitVec 8) (m : BitVec 23) :
    BitVec.extractLsb' 23 8 (s ++ e ++ m) = e := by
  ext i hi
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp (disch := omega) [show ¬ (23 + i < 23) by omega, show 23 + i - 23 = i by omega, hi]

theorem pack_isNaN (u : UnpackedFloat) :
    f32IsNaN (UnpackedFloat.pack Format.binary32 u) = u.isNaN := by
  cases u with
  | notANumber => decide
  | infinity s => cases s <;> decide
  | zero s => cases s <;> decide
  | finite s m e h =>
    simp only [UnpackedFloat.pack]
    split
    · cases s <;> rfl
    · rename_i hov
      split <;> simp only [f32IsNaN, f32Exp, UnpackedFloat.packComponents, extractLsb'_exp, UnpackedFloat.isNaN]
      · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        left
        generalize (e + ↑Format.binary32.exponentBias + ↑Format.binary32.mantissaBitsWithoutImplicit).toNat = n at hov ⊢
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes] at this
        omega
      · simp

/-- Lean's `Float32.isNaN` is the IEEE 754 bit pattern of the encoding. -/
theorem Float32.isNaN_eq (f : Float32) : f.isNaN = f32IsNaN f.toBits.toBitVec := unpack_isNaN _

theorem toFloat32_isNaN (a : BitVec 32) : a.toFloat32.isNaN = f32IsNaN a := by
  rw [Float32.isNaN_eq]
  show f32IsNaN (UnpackedFloat.pack Format.binary32 (UnpackedFloat.unpack Format.binary32 a)) = _
  rw [pack_isNaN, unpack_isNaN]


theorem roundedOp_bits (op : Float32 → Float32 → Float32) (exact : Int → Int → Int) (a b : BitVec 32)
    (ha : f32IsNaN a = false) (hb : f32IsNaN b = false) :
    ∃ u, roundedOp op exact { bits := a } { bits := b } {} = .ok u ∧
      u.bits = (let r := op a.toFloat32 b.toFloat32; if r.isNaN then 0xffc00000#32 else r.toBitVec) := by
  simp only [roundedOp, RoundingContext.covered, UFloat.isnan, ha, hb, Float32.isNaN_eq]
  simp only [BitVec.toFloat32, Float32.toBitVec]
  repeat' (first | split | simp_all)

/-! ## Spot checks

Each check evaluates the environment and Kraken's `sseBinOp` in the kernel: the result bits agree,
they are the IEEE 754 result, and the flags are IEEE 754's. A `UFloatAdd`/`UFloatSub` check covers
operands that are not NaN; `FP::Arithmetic` (translated) sends a NaN operand to `UFloatRound`,
which `round_*` checks. -/

/-- The result bits and the invalid, overflow, underflow and inexact flags, if any. -/
def fpOut : Outcome UFloat → Option (BitVec 32 × Bool × Bool × Bool × Bool)
  | .ok u => some (u.bits, u.invalid, u.overflow, u.underflow, u.inexact)
  | _ => none

def fpAdd (a b : BitVec 32) := fpOut (UFloatAdd { bits := a } { bits := b } {})
def fpSub (a b : BitVec 32) := fpOut (UFloatSub { bits := a } { bits := b } {})
def fpRound (a : BitVec 32) := fpOut (UFloatRound { bits := a } {})

-- Ties to even: `1 + 2^-24` is halfway between 1 and its successor and goes to 1 (even);
-- `1 + 3·2^-24` is halfway between `1 + 2^-23` and `1 + 2^-22` and goes to the latter.
theorem spot_tie_down : fpAdd 0x3f800000#32 0x33800000#32 = some (0x3f800000#32, false, false, false, true) ∧
    sseBinOp (· + ·) 0x3f800000#32 0x33800000#32 = 0x3f800000#32 := by decide +kernel
theorem spot_tie_up : fpAdd 0x3f800000#32 0x34400000#32 = some (0x3f800002#32, false, false, false, true) ∧
    sseBinOp (· + ·) 0x3f800000#32 0x34400000#32 = 0x3f800002#32 := by decide +kernel
-- Exact: `1 + 1 = 2`.
theorem spot_exact : fpAdd 0x3f800000#32 0x3f800000#32 = some (0x40000000#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x3f800000#32 0x3f800000#32 = 0x40000000#32 := by decide +kernel
-- Subnormals: `2^-149 + 2^-149 = 2^-148`, exact; the largest subnormal plus the least positive
-- subnormal is the least normal, exact; `2^-149 - 2^-149 = +0`.
theorem spot_subnormal : fpAdd 0x00000001#32 0x00000001#32 = some (0x00000002#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x00000001#32 0x00000001#32 = 0x00000002#32 := by decide +kernel
theorem spot_subnormal_to_normal :
    fpAdd 0x007fffff#32 0x00000001#32 = some (0x00800000#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x007fffff#32 0x00000001#32 = 0x00800000#32 := by decide +kernel
theorem spot_subnormal_cancel : fpSub 0x00000001#32 0x00000001#32 = some (0#32, false, false, false, false) ∧
    sseBinOp (· - ·) 0x00000001#32 0x00000001#32 = 0#32 := by decide +kernel
-- A subnormal operand to a normal sum is inexact: `1 + 2^-149` rounds to 1.
theorem spot_subnormal_inexact :
    fpAdd 0x3f800000#32 0x00000001#32 = some (0x3f800000#32, false, false, false, true) ∧
    sseBinOp (· + ·) 0x3f800000#32 0x00000001#32 = 0x3f800000#32 := by decide +kernel
-- Signed zeros: `+0 + -0 = +0`, `-0 + -0 = -0`, `-0 - +0 = -0`, `x - x = +0`.
theorem spot_zero_pm : fpAdd 0x00000000#32 0x80000000#32 = some (0#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x00000000#32 0x80000000#32 = 0#32 := by decide +kernel
theorem spot_zero_mm : fpAdd 0x80000000#32 0x80000000#32 = some (0x80000000#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x80000000#32 0x80000000#32 = 0x80000000#32 := by decide +kernel
theorem spot_zero_sub : fpSub 0x80000000#32 0x00000000#32 = some (0x80000000#32, false, false, false, false) ∧
    sseBinOp (· - ·) 0x80000000#32 0x00000000#32 = 0x80000000#32 := by decide +kernel
theorem spot_cancel : fpSub 0x3fc00000#32 0x3fc00000#32 = some (0#32, false, false, false, false) ∧
    sseBinOp (· - ·) 0x3fc00000#32 0x3fc00000#32 = 0#32 := by decide +kernel
-- Overflow to ±∞: the largest finite value twice, and its negative minus itself; overflow and
-- inexact.
theorem spot_overflow : fpAdd 0x7f7fffff#32 0x7f7fffff#32 = some (0x7f800000#32, false, true, false, true) ∧
    sseBinOp (· + ·) 0x7f7fffff#32 0x7f7fffff#32 = 0x7f800000#32 := by decide +kernel
theorem spot_overflow_neg : fpSub 0xff7fffff#32 0x7f7fffff#32 = some (0xff800000#32, false, true, false, true) ∧
    sseBinOp (· - ·) 0xff7fffff#32 0x7f7fffff#32 = 0xff800000#32 := by decide +kernel
-- At the top of the range: the largest finite value plus a quarter of its ulp (`2^102`) rounds
-- back to it, inexact; plus half its ulp (`2^103`) is a tie between it (odd significand) and
-- `2^128`, so it rounds to even, `2^128`, which overflows to `+∞`.
theorem spot_no_overflow : fpAdd 0x7f7fffff#32 0x72800000#32 = some (0x7f7fffff#32, false, false, false, true) ∧
    sseBinOp (· + ·) 0x7f7fffff#32 0x72800000#32 = 0x7f7fffff#32 := by decide +kernel
theorem spot_overflow_tie : fpAdd 0x7f7fffff#32 0x73000000#32 = some (0x7f800000#32, false, true, false, true) ∧
    sseBinOp (· + ·) 0x7f7fffff#32 0x73000000#32 = 0x7f800000#32 := by decide +kernel
-- Infinite operands: `∞ + 1 = ∞` (exact, not an overflow); `∞ - ∞` and `∞ + -∞` are invalid and
-- give the default NaN.
theorem spot_inf : fpAdd 0x7f800000#32 0x3f800000#32 = some (0x7f800000#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x7f800000#32 0x3f800000#32 = 0x7f800000#32 := by decide +kernel
theorem spot_inf_sub_inf : fpSub 0x7f800000#32 0x7f800000#32 = some (0xffc00000#32, true, false, false, false) ∧
    sseBinOp (· - ·) 0x7f800000#32 0x7f800000#32 = 0xffc00000#32 := by decide +kernel
theorem spot_inf_add_neg_inf : fpAdd 0x7f800000#32 0xff800000#32 = some (0xffc00000#32, true, false, false, false) ∧
    sseBinOp (· + ·) 0x7f800000#32 0xff800000#32 = 0xffc00000#32 := by decide +kernel
-- NaN operands: a QNaN is kept (sign and payload); an SNaN is quieted (bit 22 set). With a NaN
-- first operand, Kraken's result is that operand's, whatever the second is; with only the second a
-- NaN, it is the second's. `FP::Arithmetic` rounds the first NaN operand, so the two agree.
theorem spot_qnan : fpRound 0xffc00002#32 = some (0xffc00002#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x3f800000#32 0xffc00002#32 = 0xffc00002#32 := by decide +kernel
theorem spot_snan : fpRound 0x7f800001#32 = some (0x7fc00001#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0x7f800001#32 0x3f800000#32 = 0x7fc00001#32 := by decide +kernel
theorem spot_qnan_first : fpRound 0x7fc00005#32 = some (0x7fc00005#32, false, false, false, false) ∧
    sseBinOp (· - ·) 0x7fc00005#32 0x7f800001#32 = 0x7fc00005#32 := by decide +kernel
theorem spot_snan_first : fpRound 0xff800003#32 = some (0xffc00003#32, false, false, false, false) ∧
    sseBinOp (· + ·) 0xff800003#32 0x7fc00004#32 = 0xffc00003#32 := by decide +kernel

end KrakenSDM.Spec
