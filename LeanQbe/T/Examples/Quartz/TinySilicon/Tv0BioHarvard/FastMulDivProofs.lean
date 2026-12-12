/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.RISCV.Semantics
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal End-to-End `RV32M` Correctness Proofs for `FastMulDiv` (`<= std3`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
universal algebraic proofs over ALL `(opA, opB) : BitVec 32 × BitVec 32` connecting BOTH
synthesizable constant-time hardware units (**`qFastMulDiv4`** and **`qFastMulDiv2`**) directly
to **`Kraken.RISCV`** (`*`, `rvMulh`, `rvMulhsu`, `rvMulhu`, `rvDiv`, `rvDivu`, `rvRem`,
`rvRemu`):
1. **`mul4_4steps_exact`:** 4 iterations of `32×8` radix-256 shift-and-add compute exact
   64-bit unsigned product `a * b` for ALL `a, b : BitVec 32`.
2. **`mul2_2steps_exact`:** 2 iterations of `32×16` radix-65536 shift-and-add compute exact
   64-bit unsigned product `a * b` for ALL `a, b : BitVec 32`.
3. **`divStepIter_32_exact`:** 32 iterations of 33-bit restoring division compute exact
   unsigned `(a % d, a / d)` for ALL `a, d : BitVec 32` with `d ≠ 0`.
4. **`signed_div_rem_of_sign_mag`:** sign-magnitude restoration of `(aAbs / bAbs, aAbs % bAbs)`
   equals exact `Kraken.RISCV.rvDiv a b` and `Kraken.RISCV.rvRem a b` for ALL `a, b : BitVec 32`
   with `b ≠ 0` (including `INT_MIN / -1` and `INT_MIN / 1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.MulUnit
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDiv

@[expose] public section

/-! ## 1. Shared BitVec Sign-Magnitude & 64-Bit Append Lemmas (`<= std3`) -/

theorem bv64_append_toNat_eq (hi lo : BitVec 32) :
    (hi ++ lo : BitVec 64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hlt := lo.isLt
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 32
  · have hhi : (hi.toNat * 2 ^ 32).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm hi.toNat (2 ^ k), Nat.mul_assoc,
        Nat.mul_div_right _ (Nat.two_pow_pos k)]
      have hev : 2 ^ (32 - k) % 2 = 0 := by
        rw [show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ]; exact Nat.mul_mod_left _ 2
      have : (hi.toNat * 2 ^ (32 - k)) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      simp [this]
    rw [Nat.testBit_or, hhi, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (hi.toNat * 2 ^ 32 + lo.toNat) / 2 ^ k =
        hi.toNat * 2 ^ (32 - k) + lo.toNat / 2 ^ k := by
      have hm := Nat.mul_add_div (Nat.two_pow_pos k) (hi.toNat * 2 ^ (32 - k)) lo.toNat
      have hrew : 2 ^ k * (hi.toNat * 2 ^ (32 - k)) = hi.toNat * 2 ^ 32 := by
        rw [hpow]; ac_rfl
      rwa [hrew] at hm
    rw [hdiv]
    have hev : (hi.toNat * 2 ^ (32 - k)) % 2 = 0 := by
      have : 2 ^ (32 - k) % 2 = 0 := by
        rw [show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ]; exact Nat.mul_mod_left _ 2
      rw [Nat.mul_mod, this]; simp
    rw [Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod]
  · have hlo : lo.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.testBit_or, hlo, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ 32 * 2 ^ (k - 32) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hd1 : (hi.toNat * 2 ^ 32) / 2 ^ 32 = hi.toNat := Nat.mul_div_cancel _ (by decide)
    have hd2 : (hi.toNat * 2 ^ 32 + lo.toNat) / 2 ^ 32 = hi.toNat := by
      rw [Nat.mul_comm hi.toNat (2 ^ 32), Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [hd1, hd2]

theorem bv32_abs_toNat (x : BitVec 32) :
    (if x.msb then 0#32 - x else x).toNat = x.toInt.natAbs := by
  have hx := x.isLt
  have hti := BitVec.toInt_eq_toNat_cond x
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := BitVec.msb_eq_decide x
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have hm : x.msb = true := by rw [hmsb]; simp [h]
    have hlt : ¬(2 * x.toNat < 2 ^ 32) := by omega
    simp only [hm, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.add_zero, hti, hlt]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hm : x.msb = false := by rw [hmsb]; simp [h]
    have hlt : 2 * x.toNat < 2 ^ 32 := by omega
    simp only [hm, Bool.false_eq_true, ↓reduceIte, hti, hlt]
    omega

theorem bv32_signed_toInt_eq (x : BitVec 32) :
    x.toInt = if x.msb then -(x.toInt.natAbs : Int) else (x.toInt.natAbs : Int) := by
  have hti := BitVec.toInt_eq_toNat_cond x
  have hmsb : x.msb = decide (2 ^ 31 ≤ x.toNat) := BitVec.msb_eq_decide x
  have hx := x.isLt
  by_cases h : 2 ^ 31 ≤ x.toNat
  · have hm : x.msb = true := by rw [hmsb]; simp [h]
    simp only [hm, ↓reduceIte, hti, show ¬(2 * x.toNat < 2 ^ 32) by omega]
    omega
  · have hm : x.msb = false := by rw [hmsb]; simp [h]
    simp only [hm, Bool.false_eq_true, ↓reduceIte, hti, show 2 * x.toNat < 2 ^ 32 by omega]
    omega

theorem bv64_sign_restore_eq (aAbs bAbs : BitVec 32) (neg : Bool) (p : BitVec 64)
    (hp : p.toNat = aAbs.toNat * bAbs.toNat) :
    (if neg then 0#64 - p else p) =
      BitVec.ofInt 64 (if neg then -((aAbs.toNat * bAbs.toNat : Nat) : Int)
                       else ((aAbs.toNat * bAbs.toNat : Nat) : Int)) := by
  have hlt : aAbs.toNat * bAbs.toNat < 2 ^ 64 := by
    have ha := aAbs.isLt; have hb := bAbs.isLt
    calc aAbs.toNat * bAbs.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ 64 := by decide
  apply BitVec.eq_of_toNat_eq
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, hp, BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
  · simp only [↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero,
      hp, BitVec.toNat_ofInt]
    by_cases hz : aAbs.toNat * bAbs.toNat = 0
    · simp [hz]
    · have hmod1 : (2 ^ 64 - aAbs.toNat * bAbs.toNat) % 2 ^ 64 =
          2 ^ 64 - aAbs.toNat * bAbs.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod1]
      omega

theorem rvMulh_eq_ofInt (a b : BitVec 32) :
    rvMulh a b = (BitVec.ofInt 64 (a.toInt * b.toInt)).extractLsb' 32 32 := by
  unfold rvMulh
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]

theorem rvMulhsu_eq_ofInt (a b : BitVec 32) :
    rvMulhsu a b = (BitVec.ofInt 64 (a.toInt * (b.toNat : Int))).extractLsb' 32 32 := by
  unfold rvMulhsu
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt]
  have hb : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt := b.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [show 2 * b.toNat < 2 ^ 64 by omega]
  rw [hb]

theorem rvMulhu_eq_ofInt (a b : BitVec 32) :
    rvMulhu a b = (BitVec.ofInt 64 ((a.toNat * b.toNat : Nat) : Int)).extractLsb' 32 32 := by
  unfold rvMulhu
  apply congrArg (fun x : BitVec 64 => x.extractLsb' 32 32)
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hlt : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ 64 := by decide
  rw [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ (32 + 32) by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ (32 + 32) by omega),
    Nat.mod_eq_of_lt (show a.toNat * b.toNat < 2 ^ (32 + 32) by omega),
    BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
  rfl

theorem signed_prod_sign_mag (a b : BitVec 32) :
    (if a.msb ^^ b.msb then -((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int)
     else ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int)) = a.toInt * b.toInt := by
  have hA := bv32_signed_toInt_eq a
  have hB := bv32_signed_toInt_eq b
  rw [hA, hB]
  cases a.msb <;> cases b.msb <;> simp [Int.mul_neg, Int.neg_mul, Int.neg_neg]

theorem signed_unsigned_prod_sign_mag (a b : BitVec 32) :
    (if a.msb then -((a.toInt.natAbs * b.toNat : Nat) : Int)
     else ((a.toInt.natAbs * b.toNat : Nat) : Int)) = a.toInt * (b.toNat : Int) := by
  have hA := bv32_signed_toInt_eq a
  rw [hA]
  cases a.msb <;> simp [Int.neg_mul]

/-! ## 2. Exact `4`-Cycle (`32×8`) & `2`-Cycle (`32×16`) Multiplier Correctness (`<= std3`) -/

private theorem byteShift_slices (x : BitVec 8) (y : BitVec 24) :
    ((x ++ y : BitVec 32).extractLsb' 0 8 = y.extractLsb' 0 8) ∧
    ((x ++ y : BitVec 32).extractLsb' 8 8 = y.extractLsb' 8 8) ∧
    ((x ++ y : BitVec 32).extractLsb' 16 8 = y.extractLsb' 16 8) ∧
    ((x ++ y : BitVec 32).extractLsb' 24 8 = x) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    simp [hi, show i < 24 by omega]
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    simp [hi, show 8 + i < 24 by omega]
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    simp [hi, show 16 + i < 24 by omega]
  · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(24 + i < 24) by omega, show 24 + i - 24 = i by omega]

private theorem extract_hi24_byte (w : BitVec 32) (k : Nat) (hk : k + 8 ≤ 24) :
    (w.extractLsb' 8 24).extractLsb' k 8 = w.extractLsb' (8 + k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp [hi, show k + i < 24 by omega, show 8 + (k + i) = 8 + k + i by omega]

/-- One radix-256 (`32×8`) multiply step. -/
def mul4StepPair (a : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  let (hi, lo) := p
  let s40 : BitVec 40 := (0#8 ++ hi) + ((0#8 ++ a) * (0#32 ++ lo.extractLsb' 0 8))
  (s40.extractLsb' 8 32, s40.extractLsb' 0 8 ++ lo.extractLsb' 8 24)

/-- One radix-65536 (`32×16`) multiply step. -/
def mul2StepPair (a : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  let (hi, lo) := p
  let s48 : BitVec 48 := (0#16 ++ hi) + ((0#16 ++ a) * (0#32 ++ lo.extractLsb' 0 16))
  (s48.extractLsb' 16 32, s48.extractLsb' 0 16 ++ lo.extractLsb' 16 16)

private theorem mul4_arith_comb (A B0 B1 B2 B3 H1 H2 H3 H4 Q1 Q2 Q3 Q4 : Nat)
    (hE1 : H1 * 256 + Q1 = A * B0)
    (hE2 : H2 * 256 + Q2 = H1 + A * B1)
    (hE3 : H3 * 256 + Q3 = H2 + A * B2)
    (hE4 : H4 * 256 + Q4 = H3 + A * B3) :
    H4 * 2 ^ 32 + (Q1 + 256 * Q2 + 65536 * Q3 + 16777216 * Q4) =
      A * (B0 + 256 * B1 + 65536 * B2 + 16777216 * B3) := by
  have step : ∀ (c h q : Nat), c * (h * 256 + q) = (c * 256) * h + c * q := by
    intro c h q; rw [Nat.mul_add]; congr 1; ac_rfl
  calc
    H4 * 2 ^ 32 + (Q1 + 256 * Q2 + 65536 * Q3 + 16777216 * Q4)
      = Q1 + 256 * Q2 + 65536 * Q3 + 16777216 * (H4 * 256 + Q4) := by
        rw [step 16777216 H4 Q4, show (16777216 * 256 : Nat) = 2 ^ 32 from rfl,
          Nat.mul_comm (2 ^ 32) H4]; ac_rfl
    _ = Q1 + 256 * Q2 + 65536 * (H3 * 256 + Q3) + 16777216 * (A * B3) := by
        rw [hE4, Nat.mul_add, step 65536 H3 Q3, show (65536 * 256 : Nat) = 16777216 from rfl]
        ac_rfl
    _ = Q1 + 256 * (H2 * 256 + Q2) + 65536 * (A * B2) + 16777216 * (A * B3) := by
        rw [hE3, Nat.mul_add, step 256 H2 Q2, show (256 * 256 : Nat) = 65536 from rfl]; ac_rfl
    _ = (H1 * 256 + Q1) + 256 * (A * B1) + 65536 * (A * B2) + 16777216 * (A * B3) := by
        rw [hE2, Nat.mul_add, Nat.mul_comm 256 H1]; ac_rfl
    _ = A * B0 + 256 * (A * B1) + 65536 * (A * B2) + 16777216 * (A * B3) := by rw [hE1]
    _ = A * (B0 + 256 * B1 + 65536 * B2 + 16777216 * B3) := by
        simp only [Nat.mul_add]
        have hm1 : A * (256 * B1) = 256 * (A * B1) := by ac_rfl
        have hm2 : A * (65536 * B2) = 65536 * (A * B2) := by ac_rfl
        have hm3 : A * (16777216 * B3) = 16777216 * (A * B3) := by ac_rfl
        rw [hm1, hm2, hm3]

private theorem mul2_arith_comb (A B0 B1 H1 H2 Q1 Q2 : Nat)
    (hE1 : H1 * 65536 + Q1 = A * B0)
    (hE2 : H2 * 65536 + Q2 = H1 + A * B1) :
    H2 * 2 ^ 32 + (Q1 + 65536 * Q2) = A * (B0 + 65536 * B1) := by
  calc
    H2 * 2 ^ 32 + (Q1 + 65536 * Q2)
      = Q1 + 65536 * (H2 * 65536 + Q2) := by
        rw [Nat.mul_add, show 65536 * (H2 * 65536) = H2 * 2 ^ 32 by
          rw [show (2 ^ 32 : Nat) = 65536 * 65536 from rfl]; ac_rfl]; ac_rfl
    _ = (H1 * 65536 + Q1) + 65536 * (A * B1) := by
        rw [hE2, Nat.mul_add, Nat.mul_comm 65536 H1]; ac_rfl
    _ = A * (B0 + 65536 * B1) := by
        rw [hE1, Nat.mul_add]; congr 1; ac_rfl

/-- Exact 4-step radix-256 unsigned multiply theorem (`4` cycles = exact `a * b`). -/
theorem mul4_4steps_exact (a b : BitVec 32) :
    let (h1, l1) := mul4StepPair a (0#32, b)
    let (h2, l2) := mul4StepPair a (h1, l1)
    let (h3, l3) := mul4StepPair a (h2, l2)
    let (h4, l4) := mul4StepPair a (h3, l3)
    (h4 ++ l4 : BitVec 64).toNat = a.toNat * b.toNat := by
  dsimp only [mul4StepPair]
  let p1 : BitVec 40 := (0#8 ++ 0#32) + (0#8 ++ a) * (0#32 ++ b.extractLsb' 0 8)
  let h1 : BitVec 32 := p1.extractLsb' 8 32
  let l1 : BitVec 32 := p1.extractLsb' 0 8 ++ b.extractLsb' 8 24
  let p2 : BitVec 40 := (0#8 ++ h1) + (0#8 ++ a) * (0#32 ++ l1.extractLsb' 0 8)
  let h2 : BitVec 32 := p2.extractLsb' 8 32
  let l2 : BitVec 32 := p2.extractLsb' 0 8 ++ l1.extractLsb' 8 24
  let p3 : BitVec 40 := (0#8 ++ h2) + (0#8 ++ a) * (0#32 ++ l2.extractLsb' 0 8)
  let h3 : BitVec 32 := p3.extractLsb' 8 32
  let l3 : BitVec 32 := p3.extractLsb' 0 8 ++ l2.extractLsb' 8 24
  let p4 : BitVec 40 := (0#8 ++ h3) + (0#8 ++ a) * (0#32 ++ l3.extractLsb' 0 8)
  let h4 : BitVec 32 := p4.extractLsb' 8 32
  let l4 : BitVec 32 := p4.extractLsb' 0 8 ++ l3.extractLsb' 8 24
  change (h4 ++ l4 : BitVec 64).toNat = a.toNat * b.toNat
  have s1 := (mul4_step_nat a 0#32 b).1
  have s2 := (mul4_step_nat a h1 l1).1
  have s3 := (mul4_step_nat a h2 l2).1
  have s4 := (mul4_step_nat a h3 l3).1
  have hl1_0 : l1.extractLsb' 0 8 = b.extractLsb' 8 8 :=
    (byteShift_slices _ _).1.trans (extract_hi24_byte b 0 (by omega))
  have hl1_1 : l1.extractLsb' 8 8 = b.extractLsb' 16 8 :=
    (byteShift_slices _ _).2.1.trans (extract_hi24_byte b 8 (by omega))
  have hl1_2 : l1.extractLsb' 16 8 = b.extractLsb' 24 8 :=
    (byteShift_slices _ _).2.2.1.trans (extract_hi24_byte b 16 (by omega))
  have hl1_3 : l1.extractLsb' 24 8 = p1.extractLsb' 0 8 := (byteShift_slices _ _).2.2.2
  have hl2_0 : l2.extractLsb' 0 8 = b.extractLsb' 16 8 :=
    ((byteShift_slices _ _).1.trans (extract_hi24_byte l1 0 (by omega))).trans hl1_1
  have hl2_1 : l2.extractLsb' 8 8 = b.extractLsb' 24 8 :=
    ((byteShift_slices _ _).2.1.trans (extract_hi24_byte l1 8 (by omega))).trans hl1_2
  have hl2_2 : l2.extractLsb' 16 8 = p1.extractLsb' 0 8 :=
    ((byteShift_slices _ _).2.2.1.trans (extract_hi24_byte l1 16 (by omega))).trans hl1_3
  have hl2_3 : l2.extractLsb' 24 8 = p2.extractLsb' 0 8 := (byteShift_slices _ _).2.2.2
  have hl3_0 : l3.extractLsb' 0 8 = b.extractLsb' 24 8 :=
    ((byteShift_slices _ _).1.trans (extract_hi24_byte l2 0 (by omega))).trans hl2_1
  have hl3_1 : l3.extractLsb' 8 8 = p1.extractLsb' 0 8 :=
    ((byteShift_slices _ _).2.1.trans (extract_hi24_byte l2 8 (by omega))).trans hl2_2
  have hl3_2 : l3.extractLsb' 16 8 = p2.extractLsb' 0 8 :=
    ((byteShift_slices _ _).2.2.1.trans (extract_hi24_byte l2 16 (by omega))).trans hl2_3
  have hl3_3 : l3.extractLsb' 24 8 = p3.extractLsb' 0 8 := (byteShift_slices _ _).2.2.2
  have hl4_0 : l4.extractLsb' 0 8 = p1.extractLsb' 0 8 :=
    ((byteShift_slices _ _).1.trans (extract_hi24_byte l3 0 (by omega))).trans hl3_1
  have hl4_1 : l4.extractLsb' 8 8 = p2.extractLsb' 0 8 :=
    ((byteShift_slices _ _).2.1.trans (extract_hi24_byte l3 8 (by omega))).trans hl3_2
  have hl4_2 : l4.extractLsb' 16 8 = p3.extractLsb' 0 8 :=
    ((byteShift_slices _ _).2.2.1.trans (extract_hi24_byte l3 16 (by omega))).trans hl3_3
  have hl4_3 : l4.extractLsb' 24 8 = p4.extractLsb' 0 8 := (byteShift_slices _ _).2.2.2
  have hbDecomp : b.toNat =
      (b.extractLsb' 0 8).toNat + 256 * (b.extractLsb' 8 8).toNat +
      65536 * (b.extractLsb' 16 8).toNat + 16777216 * (b.extractLsb' 24 8).toNat := by
    have hlt := b.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hl4Decomp : l4.toNat =
      (p1.extractLsb' 0 8).toNat + 256 * (p2.extractLsb' 0 8).toNat +
      65536 * (p3.extractLsb' 0 8).toNat + 16777216 * (p4.extractLsb' 0 8).toNat := by
    rw [← hl4_0, ← hl4_1, ← hl4_2, ← hl4_3]
    have hlt := l4.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have e1 : h1.toNat * 256 + (p1.extractLsb' 0 8).toNat = a.toNat * (b.extractLsb' 0 8).toNat := by
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have s1' : h1.toNat * 256 + (l1.extractLsb' 24 8).toNat =
        0 + a.toNat * (b.extractLsb' 0 8).toNat := by simpa [h1, l1, p1, h0] using s1
    rw [hl1_3, Nat.zero_add] at s1'; exact s1'
  have e2 : h2.toNat * 256 + (p2.extractLsb' 0 8).toNat =
      h1.toNat + a.toNat * (b.extractLsb' 8 8).toNat := by
    have s2' : h2.toNat * 256 + (l2.extractLsb' 24 8).toNat =
        h1.toNat + a.toNat * (l1.extractLsb' 0 8).toNat := s2
    rw [hl2_3, hl1_0] at s2'; exact s2'
  have e3 : h3.toNat * 256 + (p3.extractLsb' 0 8).toNat =
      h2.toNat + a.toNat * (b.extractLsb' 16 8).toNat := by
    have s3' : h3.toNat * 256 + (l3.extractLsb' 24 8).toNat =
        h2.toNat + a.toNat * (l2.extractLsb' 0 8).toNat := s3
    rw [hl3_3, hl2_0] at s3'; exact s3'
  have e4 : h4.toNat * 256 + (p4.extractLsb' 0 8).toNat =
      h3.toNat + a.toNat * (b.extractLsb' 24 8).toNat := by
    have s4' : h4.toNat * 256 + (l4.extractLsb' 24 8).toNat =
        h3.toNat + a.toNat * (l3.extractLsb' 0 8).toNat := s4
    rw [hl4_3, hl3_0] at s4'; exact s4'
  rw [bv64_append_toNat_eq, hl4Decomp, hbDecomp]
  exact mul4_arith_comb a.toNat (b.extractLsb' 0 8).toNat (b.extractLsb' 8 8).toNat
    (b.extractLsb' 16 8).toNat (b.extractLsb' 24 8).toNat
    h1.toNat h2.toNat h3.toNat h4.toNat
    (p1.extractLsb' 0 8).toNat (p2.extractLsb' 0 8).toNat
    (p3.extractLsb' 0 8).toNat (p4.extractLsb' 0 8).toNat e1 e2 e3 e4

/-- Exact 2-step radix-65536 unsigned multiply theorem (`2` cycles = exact `a * b`). -/
theorem mul2_2steps_exact (a b : BitVec 32) :
    let (h1, l1) := mul2StepPair a (0#32, b)
    let (h2, l2) := mul2StepPair a (h1, l1)
    (h2 ++ l2 : BitVec 64).toNat = a.toNat * b.toNat := by
  dsimp only [mul2StepPair]
  let p1 : BitVec 48 := (0#16 ++ 0#32) + (0#16 ++ a) * (0#32 ++ b.extractLsb' 0 16)
  let h1 : BitVec 32 := p1.extractLsb' 16 32
  let l1 : BitVec 32 := p1.extractLsb' 0 16 ++ b.extractLsb' 16 16
  let p2 : BitVec 48 := (0#16 ++ h1) + (0#16 ++ a) * (0#32 ++ l1.extractLsb' 0 16)
  let h2 : BitVec 32 := p2.extractLsb' 16 32
  let l2 : BitVec 32 := p2.extractLsb' 0 16 ++ l1.extractLsb' 16 16
  change (h2 ++ l2 : BitVec 64).toNat = a.toNat * b.toNat
  have s1 := (mul2_step_nat a 0#32 b).1
  have s2 := (mul2_step_nat a h1 l1).1
  have hl1_0 : l1.extractLsb' 0 16 = b.extractLsb' 16 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have hl1_1 : l1.extractLsb' 16 16 = p1.extractLsb' 0 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(16 + i < 16) by omega, show 16 + i - 16 = i by omega]
  have hl2_0 : l2.extractLsb' 0 16 = p1.extractLsb' 0 16 := by
    rw [← hl1_1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  have hl2_1 : l2.extractLsb' 16 16 = p2.extractLsb' 0 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬(16 + i < 16) by omega, show 16 + i - 16 = i by omega]
  have hbDecomp : b.toNat =
      (b.extractLsb' 0 16).toNat + 65536 * (b.extractLsb' 16 16).toNat := by
    have hlt := b.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hl2Decomp : l2.toNat =
      (p1.extractLsb' 0 16).toNat + 65536 * (p2.extractLsb' 0 16).toNat := by
    rw [← hl2_0, ← hl2_1]
    have hlt := l2.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have e1 :
      h1.toNat * 65536 + (p1.extractLsb' 0 16).toNat = a.toNat * (b.extractLsb' 0 16).toNat := by
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have s1' : h1.toNat * 65536 + (l1.extractLsb' 16 16).toNat =
        0 + a.toNat * (b.extractLsb' 0 16).toNat := by simpa [h1, l1, p1, h0] using s1
    rw [hl1_1, Nat.zero_add] at s1'; exact s1'
  have e2 : h2.toNat * 65536 + (p2.extractLsb' 0 16).toNat =
      h1.toNat + a.toNat * (b.extractLsb' 16 16).toNat := by
    have s2' : h2.toNat * 65536 + (l2.extractLsb' 16 16).toNat =
        h1.toNat + a.toNat * (l1.extractLsb' 0 16).toNat := s2
    rw [hl2_1, hl1_0] at s2'; exact s2'
  rw [bv64_append_toNat_eq, hl2Decomp, hbDecomp]
  exact mul2_arith_comb a.toNat (b.extractLsb' 0 16).toNat (b.extractLsb' 16 16).toNat
    h1.toNat h2.toNat (p1.extractLsb' 0 16).toNat (p2.extractLsb' 0 16).toNat e1 e2

/-! ## 3. Exact 32-Cycle Restoring Division Correctness (`divStepIter_32_exact`, `<= std3`) -/

/-- One restoring division step on `(rem, lo)` with divisor `d`. -/
def divStepPair (d : BitVec 32) (p : BitVec 32 × BitVec 32) : BitVec 32 × BitVec 32 :=
  let (rem, lo) := p
  let trial33 : BitVec 33 := rem ++ lo.extractLsb' 31 1
  let sub33 : BitVec 33 := trial33 - (0#1 ++ d)
  let ge : Bool := !(sub33.getLsbD 32)
  let rem' : BitVec 32 := if ge then sub33.extractLsb' 0 32 else trial33.extractLsb' 0 32
  let lo' : BitVec 32 := lo.extractLsb' 0 31 ++ BitVec.ofBool ge
  (rem', lo')

/-- `k` iterations of `divStepPair`. -/
def divStepIter (d : BitVec 32) : Nat → BitVec 32 × BitVec 32 → BitVec 32 × BitVec 32
  | 0, p => p
  | k + 1, p => divStepIter d k (divStepPair d p)

private theorem divStepPair_inv (d a rem lo : BitVec 32) (k : Nat)
    (hd : 0 < d.toNat) (hk : k < 32)
    (hrem : rem.toNat < d.toNat)
    (hInv : ((lo.toNat % 2 ^ k) * d.toNat + rem.toNat) * 2 ^ (32 - k) +
            lo.toNat / 2 ^ k = a.toNat) :
    let (rem', lo') := divStepPair d (rem, lo)
    rem'.toNat < d.toNat ∧
    ((lo'.toNat % 2 ^ (k + 1)) * d.toNat + rem'.toNat) * 2 ^ (32 - (k + 1)) +
      lo'.toNat / 2 ^ (k + 1) = a.toNat := by
  dsimp only [divStepPair]
  obtain ⟨hrem', heq⟩ := div_step_nat d rem lo hd hrem
  refine ⟨hrem', ?_⟩
  let ge : Bool := !((rem ++ lo.extractLsb' 31 1) - (0#1 ++ d)).getLsbD 32
  have hlo_lt : lo.toNat < 2 ^ 32 := lo.isLt
  have hmsb : lo.toNat / 2 ^ 31 = if lo.getLsbD 31 then 1 else 0 := by
    have hq : lo.toNat / 2 ^ 31 < 2 := by omega
    have hb : lo.getLsbD 31 = decide ((lo.toNat / 2 ^ 31) % 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    rw [hb]
    by_cases h1 : (lo.toNat / 2 ^ 31) % 2 = 1
    · simp only [h1, decide_true, ↓reduceIte]; omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hlo' : (lo.extractLsb' 0 31 ++ BitVec.ofBool ge : BitVec 32).toNat =
      2 * (lo.toNat % 2 ^ 31) + (if ge then 1 else 0) := by
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftLeft_eq]
    have hge : (BitVec.ofBool ge).toNat = if ge then 1 else 0 := by cases ge <;> rfl
    rw [hge, show (lo.toNat % 2 ^ 31) * 2 ^ 1 = 2 * (lo.toNat % 2 ^ 31) by omega]
    cases ge
    · simp [Nat.or_zero]
    · simp only [↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero => simp
      | succ m =>
        have hm1 : (1 : Nat).testBit (m + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : 1 / 2 ^ (m + 1) = 0 :=
            Nat.div_eq_of_lt (by have := Nat.one_le_two_pow (n := m); omega)
          simp [this]
        rw [Nat.testBit_or, hm1, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq,
          Nat.testBit_eq_decide_div_mod_eq]
        have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hd1 : (2 * (lo.toNat % 2 ^ 31)) / 2 = lo.toNat % 2 ^ 31 := by omega
        have hd2 : (2 * (lo.toNat % 2 ^ 31) + 1) / 2 = lo.toNat % 2 ^ 31 := by omega
        rw [hd1, hd2]
  have hmod_lo' : (2 * (lo.toNat % 2 ^ 31) + (if ge then 1 else 0)) % 2 ^ (k + 1) =
      2 * (lo.toNat % 2 ^ k) + (if ge then 1 else 0) := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h31 : 2 ^ k ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 (by omega)
    have hmod_sub : (lo.toNat % 2 ^ 31) % 2 ^ k = lo.toNat % 2 ^ k := Nat.mod_mod_of_dvd _ h31
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hq_decomp :
        lo.toNat % 2 ^ 31 = 2 ^ k * ((lo.toNat % 2 ^ 31) / 2 ^ k) + lo.toNat % 2 ^ k := by
      rw [← hmod_sub]; exact (Nat.div_add_mod _ _).symm
    have hrew : 2 * (lo.toNat % 2 ^ 31) + (if ge then 1 else 0) =
        2 ^ (k + 1) * ((lo.toNat % 2 ^ 31) / 2 ^ k) +
          (2 * (lo.toNat % 2 ^ k) + (if ge then 1 else 0)) := by
      calc
        2 * (lo.toNat % 2 ^ 31) + (if ge then 1 else 0)
          = 2 * (2 ^ k * ((lo.toNat % 2 ^ 31) / 2 ^ k) + lo.toNat % 2 ^ k) +
              (if ge then 1 else 0) :=
            congrArg (fun z => 2 * z + if ge then 1 else 0) hq_decomp
        _ = (2 * 2 ^ k) * ((lo.toNat % 2 ^ 31) / 2 ^ k) + 2 * (lo.toNat % 2 ^ k) +
              (if ge then 1 else 0) := by
            rw [Nat.mul_add, Nat.mul_assoc]
        _ = 2 ^ (k + 1) * ((lo.toNat % 2 ^ 31) / 2 ^ k) +
              (2 * (lo.toNat % 2 ^ k) + (if ge then 1 else 0)) := by
            rw [← hpow, Nat.add_assoc]
    rw [hrew, Nat.mul_add_mod]
    have hlt_k1 : 2 * (lo.toNat % 2 ^ k) + (if ge then 1 else 0) < 2 ^ (k + 1) := by
      have : lo.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
      rw [hpow]; cases ge <;> simp <;> omega
    exact Nat.mod_eq_of_lt hlt_k1
  have hdiv_lo' : (2 * (lo.toNat % 2 ^ 31) + (if ge then 1 else 0)) / 2 ^ (k + 1) =
      (lo.toNat % 2 ^ 31) / 2 ^ k := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have h2 : (2 * (lo.toNat % 2 ^ 31) + (if ge then 1 else 0)) / 2 = lo.toNat % 2 ^ 31 := by
      cases ge <;> simp <;> omega
    rw [h2]
  have hdiv_split : lo.toNat / 2 ^ k =
      (if lo.getLsbD 31 then 1 else 0) * 2 ^ (31 - k) + (lo.toNat % 2 ^ 31) / 2 ^ k := by
    have h31 : lo.toNat = (lo.toNat / 2 ^ 31) * 2 ^ 31 + lo.toNat % 2 ^ 31 := by
      have := Nat.div_add_mod lo.toNat (2 ^ 31); omega
    have hpow : 2 ^ 31 = 2 ^ k * 2 ^ (31 - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hloEq : lo.toNat =
        2 ^ k * ((if lo.getLsbD 31 = true then 1 else 0) * 2 ^ (31 - k)) + lo.toNat % 2 ^ 31 := by
      calc
        lo.toNat = (lo.toNat / 2 ^ 31) * 2 ^ 31 + lo.toNat % 2 ^ 31 := h31
        _ = (if lo.getLsbD 31 = true then 1 else 0) * (2 ^ k * 2 ^ (31 - k)) +
              lo.toNat % 2 ^ 31 := by
          rw [hmsb, hpow]
        _ = 2 ^ k * ((if lo.getLsbD 31 = true then 1 else 0) * 2 ^ (31 - k)) +
              lo.toNat % 2 ^ 31 := by
          congr 1; ac_rfl
    have hm := Nat.mul_add_div (Nat.two_pow_pos k)
      ((if lo.getLsbD 31 = true then 1 else 0) * 2 ^ (31 - k)) (lo.toNat % 2 ^ 31)
    rwa [← hloEq] at hm
  change (( (lo.extractLsb' 0 31 ++ BitVec.ofBool ge).toNat % 2 ^ (k + 1) ) * d.toNat +
      (if ge = true then ((rem ++ lo.extractLsb' 31 1) - (0#1 ++ d)).extractLsb' 0 32
       else (rem ++ lo.extractLsb' 31 1).extractLsb' 0 32).toNat) * 2 ^ (32 - (k + 1)) +
      (lo.extractLsb' 0 31 ++ BitVec.ofBool ge).toNat / 2 ^ (k + 1) = a.toNat
  rw [hlo', hmod_lo', hdiv_lo']
  have hsub1 : 32 - (k + 1) = 31 - k := by omega
  have hpow2 : 2 ^ (32 - k) = 2 * 2 ^ (31 - k) := by
    rw [show 32 - k = (31 - k) + 1 by omega, Nat.pow_succ]; omega
  rw [hsub1]
  rw [hpow2, hdiv_split] at hInv
  rw [← hInv]
  have hL : ((2 * (lo.toNat % 2 ^ k) + if ge = true then 1 else 0) * d.toNat +
      (if ge = true then (((rem ++ lo.extractLsb' 31 1) - (0#1 ++ d)).extractLsb' 0 32)
       else ((rem ++ lo.extractLsb' 31 1).extractLsb' 0 32)).toNat) =
      2 * ((lo.toNat % 2 ^ k) * d.toNat + rem.toNat) + (if lo.getLsbD 31 = true then 1 else 0) := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hge_eq : (if ge = true then 1 else 0) * d.toNat +
        (if ge = true then (((rem ++ lo.extractLsb' 31 1) - (0#1 ++ d)).extractLsb' 0 32)
         else ((rem ++ lo.extractLsb' 31 1).extractLsb' 0 32)).toNat =
        2 * rem.toNat + (if lo.getLsbD 31 = true then 1 else 0) := heq.symm
    omega
  rw [hL, Nat.add_mul]
  have hMul : 2 * ((lo.toNat % 2 ^ k) * d.toNat + rem.toNat) * 2 ^ (31 - k) =
      ((lo.toNat % 2 ^ k) * d.toNat + rem.toNat) * (2 * 2 ^ (31 - k)) := by ac_rfl
  rw [hMul, Nat.add_assoc]

/-- Complete 32-iteration restoring division theorem for ANY `a, d : BitVec 32` with `d ≠ 0`:
returns exact unsigned `(a % d, a / d)`! -/
theorem divStepIter_32_exact (a d : BitVec 32) (hd : 0 < d.toNat) :
    let (rem32, quot32) := divStepIter d 32 (0#32, a)
    rem32 = a % d ∧ quot32 = a / d := by
  have hInd : ∀ (remSteps k : Nat) (rem lo : BitVec 32),
      remSteps + k = 32 →
      rem.toNat < d.toNat →
      ((lo.toNat % 2 ^ k) * d.toNat + rem.toNat) * 2 ^ (32 - k) +
        lo.toNat / 2 ^ k = a.toNat →
      (divStepIter d remSteps (rem, lo)).1.toNat < d.toNat ∧
      (divStepIter d remSteps (rem, lo)).2.toNat * d.toNat +
        (divStepIter d remSteps (rem, lo)).1.toNat = a.toNat := by
    intro remSteps
    induction remSteps with
    | zero =>
      intro k rem lo hk hrem hInv
      have hk32 : k = 32 := by omega
      subst hk32
      dsimp only [divStepIter]
      have hlo := lo.isLt
      rw [Nat.mod_eq_of_lt hlo, Nat.div_eq_of_lt hlo] at hInv
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hInv
      exact ⟨hrem, hInv⟩
    | succ m ih =>
      intro k rem lo hk hrem hInv
      dsimp only [divStepIter]
      obtain ⟨hrem', hInv'⟩ := divStepPair_inv d a rem lo k hd (by omega) hrem hInv
      exact ih (k + 1) _ _ (by omega) hrem' hInv'
  have h0 : ((a.toNat % 2 ^ 0) * d.toNat + (0#32 : BitVec 32).toNat) * 2 ^ (32 - 0) +
      a.toNat / 2 ^ 0 = a.toNat := by simp [Nat.mod_one]
  obtain ⟨hr, heq⟩ := hInd 32 0 0#32 a rfl hd h0
  generalize divStepIter d 32 (0#32, a) = res at hr heq ⊢
  rcases res with ⟨rem32, quot32⟩
  dsimp only at hr heq ⊢
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, ← heq, Nat.mul_comm quot32.toNat d.toNat,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, ← heq, Nat.mul_comm quot32.toNat d.toNat,
      Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]

/-! ## 4. Signed RISC-V `DIV` / `REM` Sign-Magnitude Equivalence (`<= std3`) -/

/-- Exact RISC-V signed `DIV` (`rvDiv`) and `REM` (`rvRem`) from unsigned magnitude division
for ALL `a, b : BitVec 32` with `b ≠ 0`, including `INT_MIN / -1` and `INT_MIN / 1`! -/
theorem signed_div_rem_of_sign_mag (a b : BitVec 32) (hb : b ≠ 0#32) :
    let aAbs : BitVec 32 := if a.msb then 0#32 - a else a
    let bAbs : BitVec 32 := if b.msb then 0#32 - b else b
    let qU : BitVec 32 := aAbs / bAbs
    let rU : BitVec 32 := aAbs % bAbs
    (if a.msb ^^ b.msb then 0#32 - qU else qU) = rvDiv a b ∧
    (if a.msb then 0#32 - rU else rU) = rvRem a b := by
  dsimp only
  have hbnz : (b == 0#32) = false := by
    cases h : (b == 0#32)
    · rfl
    · exact absurd (beq_iff_eq.mp h) hb
  unfold rvDiv rvRem
  simp only [hbnz, Bool.false_eq_true, ↓reduceIte]
  have hIntMin : BitVec.intMin 32 = 0x80000000#32 := rfl
  have hAllOnes : BitVec.allOnes 32 = 0xFFFFFFFF#32 := rfl
  by_cases hovf : a = 0x80000000#32 ∧ b = 0xFFFFFFFF#32
  · rcases hovf with ⟨rfl, rfl⟩
    decide
  · have hcond : (a == BitVec.intMin 32 && b == BitVec.allOnes 32) = false := by
      cases hc : (a == BitVec.intMin 32 && b == BitVec.allOnes 32)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq, hIntMin, hAllOnes] at hc
        exact absurd hc hovf
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hneg : ∀ x : BitVec 32, 0#32 - x = -x := fun x => BitVec.zero_sub x
    simp only [hneg]
    unfold BitVec.sdiv BitVec.srem
    cases ha : a.msb <;> cases hb : b.msb <;> exact ⟨rfl, rfl⟩

/-! ## 5. Exact `8`-Cycle `32×4` Carryless Multiply (`Zbkc` `CLMUL` / `CLMULH`) (`<= std3`) -/

/-- One `32×4` pure-XOR carryless-multiply step on `(hi, lo)` matching `qFastMulDiv4`. -/
noncomputable def clmul4StepPair (a : BitVec 32) (p : BitVec 32 × BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let (hi, lo) := p
  let n4 := lo.extractLsb' 0 4
  let p0 : BitVec 35 := if n4.getLsbD 0 then 0#3 ++ a else 0#35
  let p1 : BitVec 35 := if n4.getLsbD 1 then (0#2 ++ a) ++ 0#1 else 0#35
  let p2 : BitVec 35 := if n4.getLsbD 2 then (0#1 ++ a) ++ 0#2 else 0#35
  let p3 : BitVec 35 := if n4.getLsbD 3 then a ++ 0#3 else 0#35
  let x36 : BitVec 36 := (0#4 ++ hi) ^^^ (0#1 ++ (((p0 ^^^ p1) ^^^ p2) ^^^ p3))
  (x36.extractLsb' 4 32, x36.extractLsb' 0 4 ++ lo.extractLsb' 4 28)

/-- `k` iterations of `clmul4StepPair`. -/
noncomputable def clmul4StepIter (a : BitVec 32) :
    Nat → BitVec 32 × BitVec 32 → BitVec 32 × BitVec 32
  | 0, p => p
  | k + 1, p => clmul4StepIter a k (clmul4StepPair a p)

/-- 64-bit GF(2)[x] partial product over bits `0 .. k - 1` of `b`. -/
private def clmul64Aux (a b : BitVec 32) : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => (if b.getLsbD k then (0#32 ++ a) <<< k else 0#64) ^^^ clmul64Aux a b k

private theorem clmul64Aux_lo32 (a b : BitVec 32) :
    ∀ k : Nat, (clmul64Aux a b k).extractLsb' 0 32 = rvClmulAux a b k
  | 0 => rfl
  | k + 1 => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold clmul64Aux rvClmulAux
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have hih := congrArg (fun v => v.getLsbD i) (clmul64Aux_lo32 a b k)
    rw [BitVec.getLsbD_extractLsb'] at hih
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add] at hih ⊢
    rw [hih]
    congr 1
    cases b.getLsbD k
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hi,
        show i < 64 by omega, decide_true, Bool.true_and]
      by_cases hki : i < k
      · simp [hki]
      · simp [hki, show i - k < 32 by omega]

private theorem clmul64Aux_hi32 (a b : BitVec 32) :
    ∀ k : Nat, k ≤ 32 → (clmul64Aux a b k).extractLsb' 32 32 = rvClmulhAux a b k
  | 0, _ => by dsimp only [clmul64Aux, rvClmulhAux]; decide
  | k + 1, hk => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold clmul64Aux rvClmulhAux
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_xor]
    have hih := congrArg (fun v => v.getLsbD i) (clmul64Aux_hi32 a b k (by omega))
    rw [BitVec.getLsbD_extractLsb'] at hih
    simp only [hi, decide_true, Bool.true_and] at hih ⊢
    rw [hih]
    congr 1
    by_cases hk0 : k = 0
    · subst hk0
      cases b.getLsbD 0
      · simp
      · simp only [↓reduceIte, BitVec.shiftLeft_zero, BitVec.getLsbD_append,
          show ¬(32 + i < 32) by omega, BitVec.getLsbD_zero]
    · simp only [hk0, ↓reduceIte]
      cases b.getLsbD k
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
          BitVec.getLsbD_ushiftRight, show 32 + i < 64 by omega, show ¬(32 + i < k) by omega,
          decide_true, decide_false, Bool.true_and]
        by_cases hlt : 32 + i - k < 32
        · have heq : 32 - k + i = 32 + i - k := by omega
          simp [hlt, heq]
        · have hge : 32 ≤ 32 - k + i := by omega
          simp [hlt, BitVec.getLsbD_of_ge a _ hge]

private theorem clmul64Aux_getLsbD_lt (a b : BitVec 32) (k j : Nat) (hjk : j < k) :
    (clmul64Aux a b (k + 1)).getLsbD j = (clmul64Aux a b k).getLsbD j := by
  change ((if b.getLsbD k then (0#32 ++ a) <<< k else 0#64) ^^^ clmul64Aux a b k).getLsbD j = _
  rw [BitVec.getLsbD_xor]
  cases b.getLsbD k
  · simp
  · simp [BitVec.getLsbD_shiftLeft, hjk]

private theorem clmul64Aux_getLsbD_ge (a b : BitVec 32) (m : Nat) :
    ∀ (k j : Nat), k ≤ m → m + 32 ≤ j → (clmul64Aux a b k).getLsbD j = false
  | 0, _, _, _ => by simp [clmul64Aux]
  | k + 1, j, hk, hj => by
    unfold clmul64Aux
    rw [BitVec.getLsbD_xor, clmul64Aux_getLsbD_ge a b m k j (by omega) hj, Bool.xor_false]
    cases b.getLsbD k
    · simp
    · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
      by_cases hlt : j < 64
      · simp [hlt, show ¬(j < k) by omega, show ¬(j - k < 32) by omega]
      · simp [hlt]

private theorem clmul_p35_getLsbD (a : BitVec 32) (b0 b1 b2 b3 : Bool) (u : Nat) (hu : u < 36) :
    let p0 : BitVec 35 := if b0 then 0#3 ++ a else 0#35
    let p1 : BitVec 35 := if b1 then (0#2 ++ a) ++ 0#1 else 0#35
    let p2 : BitVec 35 := if b2 then (0#1 ++ a) ++ 0#2 else 0#35
    let p3 : BitVec 35 := if b3 then a ++ 0#3 else 0#35
    (0#1 ++ (((p0 ^^^ p1) ^^^ p2) ^^^ p3) : BitVec 36).getLsbD u =
      ((((if b0 then if u < 32 then a.getLsbD u else false else false) ^^
         (if b1 then if 1 ≤ u ∧ u - 1 < 32 then a.getLsbD (u - 1) else false else false)) ^^
        (if b2 then if 2 ≤ u ∧ u - 2 < 32 then a.getLsbD (u - 2) else false else false)) ^^
       (if b3 then if 3 ≤ u ∧ u - 3 < 32 then a.getLsbD (u - 3) else false else false)) := by
  dsimp only
  rw [BitVec.getLsbD_append]
  by_cases h35 : u < 35
  · simp only [h35, ↓reduceIte, BitVec.getLsbD_xor]
    congr 1
    · congr 1
      · congr 1
        · cases b0
          · simp
          · simp only [↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_zero]
        · cases b1
          · simp
          · simp only [↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_zero]
            by_cases h1 : u < 1
            · simp [show ¬(1 ≤ u) by omega, h1]
            · simp [h1, show 1 ≤ u by omega]
      · cases b2
        · simp
        · simp only [↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_zero]
          by_cases h2 : u < 2
          · simp [show ¬(2 ≤ u) by omega, h2]
          · simp [h2, show 2 ≤ u by omega]
    · cases b3
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_zero]
        by_cases h3 : u < 3
        · simp [show ¬(3 ≤ u) by omega, h3]
        · simp [h3, show 3 ≤ u by omega, show u - 3 < 32 by omega]
  · have hu35 : u = 35 := by omega
    subst hu35
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp

private theorem clmul4StepPair_inv (a b hi lo : BitVec 32) (m : Nat) (hm : m < 8)
    (hB : ∀ j, j < 32 - 4 * m → lo.getLsbD j = b.getLsbD (4 * m + j))
    (hLo : ∀ j, j < 4 * m → lo.getLsbD (32 - 4 * m + j) = (clmul64Aux a b (4 * m)).getLsbD j)
    (hHi : ∀ j, j < 32 → hi.getLsbD j = (clmul64Aux a b (4 * m)).getLsbD (4 * m + j)) :
    let (hi', lo') := clmul4StepPair a (hi, lo)
    (∀ j, j < 32 - 4 * (m + 1) → lo'.getLsbD j = b.getLsbD (4 * (m + 1) + j)) ∧
    (∀ j, j < 4 * (m + 1) →
      lo'.getLsbD (32 - 4 * (m + 1) + j) = (clmul64Aux a b (4 * (m + 1))).getLsbD j) ∧
    (∀ j, j < 32 → hi'.getLsbD j = (clmul64Aux a b (4 * (m + 1))).getLsbD (4 * (m + 1) + j)) := by
  dsimp only [clmul4StepPair]
  have hn0 : (lo.extractLsb' 0 4).getLsbD 0 = b.getLsbD (4 * m) := by
    simpa [BitVec.getLsbD_extractLsb'] using hB 0 (by omega)
  have hn1 : (lo.extractLsb' 0 4).getLsbD 1 = b.getLsbD (4 * m + 1) := by
    simpa [BitVec.getLsbD_extractLsb'] using hB 1 (by omega)
  have hn2 : (lo.extractLsb' 0 4).getLsbD 2 = b.getLsbD (4 * m + 2) := by
    simpa [BitVec.getLsbD_extractLsb'] using hB 2 (by omega)
  have hn3 : (lo.extractLsb' 0 4).getLsbD 3 = b.getLsbD (4 * m + 3) := by
    simpa [BitVec.getLsbD_extractLsb'] using hB 3 (by omega)
  rw [hn0, hn1, hn2, hn3]
  have hx36 : ∀ u, u < 36 →
      ((0#4 ++ hi) ^^^ (0#1 ++
        ((((if b.getLsbD (4 * m) then 0#3 ++ a else 0#35) ^^^
           (if b.getLsbD (4 * m + 1) then (0#2 ++ a) ++ 0#1 else 0#35)) ^^^
          (if b.getLsbD (4 * m + 2) then (0#1 ++ a) ++ 0#2 else 0#35)) ^^^
         (if b.getLsbD (4 * m + 3) then a ++ 0#3 else 0#35))) : BitVec 36).getLsbD u =
      (clmul64Aux a b (4 * (m + 1))).getLsbD (4 * m + u) := by
    intro u hu
    rw [BitVec.getLsbD_xor, clmul_p35_getLsbD a _ _ _ _ u hu, BitVec.getLsbD_append]
    have hhiU : (if u < 32 then hi.getLsbD u else (0#4 : BitVec 4).getLsbD (u - 32)) =
        (clmul64Aux a b (4 * m)).getLsbD (4 * m + u) := by
      by_cases h32 : u < 32
      · simp only [h32, ↓reduceIte]; exact hHi u h32
      · simp [h32, clmul64Aux_getLsbD_ge a b (4 * m) (4 * m) (4 * m + u) (Nat.le_refl _) (by omega)]
    rw [hhiU]
    have h4step : clmul64Aux a b (4 * (m + 1)) =
        (if b.getLsbD (4 * m + 3) then (0#32 ++ a) <<< (4 * m + 3) else 0#64) ^^^
        ((if b.getLsbD (4 * m + 2) then (0#32 ++ a) <<< (4 * m + 2) else 0#64) ^^^
        ((if b.getLsbD (4 * m + 1) then (0#32 ++ a) <<< (4 * m + 1) else 0#64) ^^^
        ((if b.getLsbD (4 * m) then (0#32 ++ a) <<< (4 * m) else 0#64) ^^^
         clmul64Aux a b (4 * m)))) := rfl
    rw [h4step]
    simp only [BitVec.getLsbD_xor]
    have ht : ∀ t, t ≤ 3 → 4 * m + u < 64 →
        (if b.getLsbD (4 * m + t) then (0#32 ++ a : BitVec 64) <<< (4 * m + t) else 0#64).getLsbD
          (4 * m + u) =
        (if b.getLsbD (4 * m + t) then
           if t ≤ u ∧ u - t < 32 then a.getLsbD (u - t) else false
         else false) := by
      intro t ht3 h64
      cases b.getLsbD (4 * m + t)
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, h64, decide_true,
          Bool.true_and]
        by_cases htu : t ≤ u
        · have hnot : ¬(4 * m + u < 4 * m + t) := by omega
          have hsub : 4 * m + u - (4 * m + t) = u - t := by omega
          by_cases h32 : u - t < 32
          · simp [htu, hnot, hsub, h32]
          · simp [htu, hnot, hsub, h32]
        · simp [htu, show 4 * m + u < 4 * m + t by omega]
    by_cases h64 : 4 * m + u < 64
    · rw [ht 3 (by omega) h64, ht 2 (by omega) h64, ht 1 (by omega) h64]
      have ht0 := ht 0 (by omega) h64
      simp only [Nat.add_zero, Nat.zero_le, Nat.sub_zero, true_and] at ht0
      rw [ht0]
      generalize (clmul64Aux a b (4 * m)).getLsbD (4 * m + u) = acc
      generalize (if b.getLsbD (4 * m) = true then
        if u < 32 then a.getLsbD u else false else false) = c0
      generalize (if b.getLsbD (4 * m + 1) = true then
        if 1 ≤ u ∧ u - 1 < 32 then a.getLsbD (u - 1) else false else false) = c1
      generalize (if b.getLsbD (4 * m + 2) = true then
        if 2 ≤ u ∧ u - 2 < 32 then a.getLsbD (u - 2) else false else false) = c2
      generalize (if b.getLsbD (4 * m + 3) = true then
        if 3 ≤ u ∧ u - 3 < 32 then a.getLsbD (u - 3) else false else false) = c3
      cases acc <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl
    · -- `4 * m + u ≥ 64` (only possible when `m = 7`, `u ≥ 36`, impossible since `u < 36`!)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [BitVec.getLsbD_append]
    simp only [show j < 28 by omega, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true,
      Bool.true_and]
    rw [hB (4 + j) (by omega)]
    congr 1; omega
  · intro j hj
    rw [BitVec.getLsbD_append]
    by_cases hlt : j < 4 * m
    · have h28 : 32 - 4 * (m + 1) + j < 28 := by omega
      simp only [h28, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      have hidx : 4 + (32 - 4 * (m + 1) + j) = 32 - 4 * m + j := by omega
      rw [hidx, hLo j hlt]
      have h1 := clmul64Aux_getLsbD_lt a b (4 * m) j (by omega)
      have h2 := clmul64Aux_getLsbD_lt a b (4 * m + 1) j (by omega)
      have h3 := clmul64Aux_getLsbD_lt a b (4 * m + 2) j (by omega)
      have h4 := clmul64Aux_getLsbD_lt a b (4 * m + 3) j (by omega)
      rw [show 4 * (m + 1) = (4 * m + 3) + 1 by omega, h4, h3, h2, h1]
    · have hnot28 : ¬(32 - 4 * (m + 1) + j < 28) := by omega
      simp only [hnot28, ↓reduceIte, BitVec.getLsbD_extractLsb',
        show 32 - 4 * (m + 1) + j - 28 < 4 by omega, decide_true, Bool.true_and, Nat.zero_add]
      have hu : 32 - 4 * (m + 1) + j - 28 = j - 4 * m := by omega
      rw [hu, hx36 (j - 4 * m) (by omega), show 4 * m + (j - 4 * m) = j by omega]
  · intro j hj
    rw [BitVec.getLsbD_extractLsb']
    simp only [hj, decide_true, Bool.true_and]
    rw [hx36 (4 + j) (by omega), show 4 * m + (4 + j) = 4 * (m + 1) + j by omega]

/-- Complete 8-cycle `32×4` pure-XOR carryless-multiply theorem for ALL `a, b : BitVec 32`:
returns exact `(rvClmulh a b, rvClmul a b)`! -/
theorem clmul4_8steps_exact (a b : BitVec 32) :
    clmul4StepIter a 8 (0#32, b) = (rvClmulh a b, rvClmul a b) := by
  have hInd : ∀ (rem m : Nat) (hi lo : BitVec 32),
      rem + m = 8 →
      (∀ j, j < 32 - 4 * m → lo.getLsbD j = b.getLsbD (4 * m + j)) →
      (∀ j, j < 4 * m → lo.getLsbD (32 - 4 * m + j) = (clmul64Aux a b (4 * m)).getLsbD j) →
      (∀ j, j < 32 → hi.getLsbD j = (clmul64Aux a b (4 * m)).getLsbD (4 * m + j)) →
      clmul4StepIter a rem (hi, lo) = (rvClmulh a b, rvClmul a b) := by
    intro rem
    induction rem with
    | zero =>
      intro m hi lo hm _ hLo hHi
      have hm8 : m = 8 := by omega
      subst hm8
      dsimp only [clmul4StepIter]
      ext1
      · apply BitVec.eq_of_getLsbD_eq; intro i hi'
        dsimp only [rvClmulh]
        rw [hHi i hi', show 4 * 8 = 32 from rfl, ← clmul64Aux_hi32 a b 32 (Nat.le_refl 32),
          BitVec.getLsbD_extractLsb']
        simp [hi']
      · apply BitVec.eq_of_getLsbD_eq; intro i hi'
        dsimp only [rvClmul]
        have h := hLo i (by omega)
        simp only [show 32 - 4 * 8 + i = i by omega, show 4 * 8 = 32 from rfl] at h
        rw [h, ← clmul64Aux_lo32 a b 32, BitVec.getLsbD_extractLsb']
        simp [hi']
    | succ k ih =>
      intro m hi lo hm hB hLo hHi
      dsimp only [clmul4StepIter]
      obtain ⟨hB', hLo', hHi'⟩ := clmul4StepPair_inv a b hi lo m (by omega) hB hLo hHi
      exact ih (m + 1) _ _ (by omega) hB' hLo' hHi'
  refine hInd 8 0 0#32 b rfl ?_ ?_ ?_
  · intro j _; simp
  · intro j hj; omega
  · intro j _; simp [clmul64Aux]

/-! ## 6. Exact `8`-Cycle Folded `32×4` DPCSA Multiply & Shared Negator Proofs (`<= std3`) -/

/-- One folded `32×4` DPCSA unsigned multiply step on `(hi, lo)` matching `qFastMulDiv8`. -/
noncomputable def mul8StepPair (a : BitVec 32) (p : BitVec 32 × BitVec 32) :
    BitVec 32 × BitVec 32 :=
  let (hi, lo) := p
  let n4 : BitVec 4 := lo.extractLsb' 0 4
  let cp0 : BitVec 35 := if n4.getLsbD 0 then 0#3 ++ a else 0#35
  let cp1 : BitVec 35 := if n4.getLsbD 1 then (0#2 ++ a) ++ 0#1 else 0#35
  let cp2 : BitVec 35 := if n4.getLsbD 2 then (0#1 ++ a) ++ 0#2 else 0#35
  let cp3 : BitVec 35 := if n4.getLsbD 3 then a ++ 0#3 else 0#35
  let a0 : BitVec 36 := 0#4 ++ hi
  let p0 : BitVec 36 := 0#1 ++ cp0
  let p1 : BitVec 36 := 0#1 ++ cp1
  let p2 : BitVec 36 := 0#1 ++ cp2
  let p3 : BitVec 36 := 0#1 ++ cp3
  let s1 : BitVec 36 := (a0 ^^^ p0) ^^^ p1
  let c1 : BitVec 36 := (((a0 &&& p0) ||| ((a0 ^^^ p0) &&& p1)).extractLsb' 0 35) ++ 0#1
  let s2 : BitVec 36 := (s1 ^^^ c1) ^^^ p2
  let c2 : BitVec 36 := (((s1 &&& c1) ||| ((s1 ^^^ c1) &&& p2)).extractLsb' 0 35) ++ 0#1
  let s3 : BitVec 36 := (s2 ^^^ c2) ^^^ p3
  let c3 : BitVec 36 := (((s2 &&& c2) ||| ((s2 ^^^ c2) &&& p3)).extractLsb' 0 35) ++ 0#1
  let sum36 : BitVec 36 := s3 + c3
  (sum36.extractLsb' 4 32, sum36.extractLsb' 0 4 ++ lo.extractLsb' 4 28)

/-- `k` iterations of `mul8StepPair`. -/
noncomputable def mul8StepIter (a : BitVec 32) : Nat → BitVec 32 × BitVec 32 → BitVec 32 × BitVec 32
  | 0, p => p
  | k + 1, p => mul8StepIter a k (mul8StepPair a p)

private theorem mul8StepPair_inv (a b hi lo : BitVec 32) (m : Nat) (hm : m < 8)
    (hRem : lo.toNat % 2 ^ (32 - 4 * m) = b.toNat / 2 ^ (4 * m))
    (hAcc : hi.toNat * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m) =
      a.toNat * (b.toNat % 2 ^ (4 * m))) :
    let (hi', lo') := mul8StepPair a (hi, lo)
    lo'.toNat % 2 ^ (32 - 4 * (m + 1)) = b.toNat / 2 ^ (4 * (m + 1)) ∧
    hi'.toNat * 2 ^ (4 * (m + 1)) + lo'.toNat / 2 ^ (32 - 4 * (m + 1)) =
      a.toNat * (b.toNat % 2 ^ (4 * (m + 1))) := by
  have hStep :
      let (hi', lo') := mul8StepPair a (hi, lo)
      hi'.toNat * 16 + (lo'.extractLsb' 28 4).toNat =
        hi.toNat + a.toNat * (lo.extractLsb' 0 4).toNat ∧
      lo'.extractLsb' 0 28 = lo.extractLsb' 4 28 := mul8_step_nat a hi lo
  generalize mul8StepPair a (hi, lo) = res at hStep ⊢
  rcases res with ⟨hi', lo'⟩
  rcases hStep with ⟨hStep1, hStep2⟩
  let n4 : BitVec 4 := lo.extractLsb' 0 4
  let q : BitVec 4 := lo'.extractLsb' 28 4
  let r : Nat := 32 - 4 * (m + 1)
  change lo'.toNat % 2 ^ r = b.toNat / 2 ^ (4 * (m + 1)) ∧
    hi'.toNat * 2 ^ (4 * (m + 1)) + lo'.toNat / 2 ^ r =
      a.toNat * (b.toNat % 2 ^ (4 * (m + 1)))
  have hr4 : r + 4 = 32 - 4 * m := by omega
  have hr28 : r + 4 * m = 28 := by omega
  have hlo'_decomp : lo'.toNat = q.toNat * 2 ^ 28 + (lo'.extractLsb' 0 28).toNat := by
    have hlt := lo'.isLt
    simp only [q, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hlo_shr4 : (lo.extractLsb' 4 28).toNat = lo.toNat / 16 := by
    have hlt := lo.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hlo'Eq : lo'.toNat = 2 ^ r * (q.toNat * 2 ^ (4 * m)) + lo.toNat / 16 := by
    rw [hlo'_decomp, hStep2, hlo_shr4]
    have hpow28 : 2 ^ 28 = 2 ^ r * 2 ^ (4 * m) := by rw [← Nat.pow_add, hr28]
    rw [hpow28]; congr 1; ac_rfl
  have hpowR4 : 2 ^ (32 - 4 * m) = 16 * 2 ^ r := by
    rw [← hr4, Nat.pow_add, show (2 ^ 4 : Nat) = 16 from rfl, Nat.mul_comm]
  have hpowM1 : 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 := by
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, Nat.pow_add, show (2 ^ 4 : Nat) = 16 from rfl]
  have hn4Eq : n4.toNat = (b.toNat / 2 ^ (4 * m)) % 16 := by
    have h1 : n4.toNat = lo.toNat % 16 := by
      simp only [n4, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have hdvd : 16 ∣ 2 ^ (32 - 4 * m) := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
    rw [h1, ← Nat.mod_mod_of_dvd lo.toNat hdvd, hRem]
  have hloDiv16Mod : (lo.toNat / 16) % 2 ^ r = (lo.toNat % 2 ^ (32 - 4 * m)) / 16 := by
    have hdm : lo.toNat = 16 * (2 ^ r * (lo.toNat / 2 ^ (32 - 4 * m))) +
        lo.toNat % 2 ^ (32 - 4 * m) := by
      calc lo.toNat = 2 ^ (32 - 4 * m) * (lo.toNat / 2 ^ (32 - 4 * m)) +
            lo.toNat % 2 ^ (32 - 4 * m) := (Nat.div_add_mod lo.toNat (2 ^ (32 - 4 * m))).symm
        _ = 16 * (2 ^ r * (lo.toNat / 2 ^ (32 - 4 * m))) + lo.toNat % 2 ^ (32 - 4 * m) := by
          rw [hpowR4, Nat.mul_assoc]
    have hdiv : lo.toNat / 16 = 2 ^ r * (lo.toNat / 2 ^ (32 - 4 * m)) +
        (lo.toNat % 2 ^ (32 - 4 * m)) / 16 := by
      have hm16 := Nat.mul_add_div (by decide : 0 < 16)
        (2 ^ r * (lo.toNat / 2 ^ (32 - 4 * m))) (lo.toNat % 2 ^ (32 - 4 * m))
      rwa [← hdm] at hm16
    rw [hdiv, Nat.mul_add_mod]
    have hlt : (lo.toNat % 2 ^ (32 - 4 * m)) / 16 < 2 ^ r := by
      have hmod : lo.toNat % 2 ^ (32 - 4 * m) < 16 * 2 ^ r := by
        rw [← hpowR4]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.div_lt_of_lt_mul hmod
    exact Nat.mod_eq_of_lt hlt
  constructor
  · rw [hlo'Eq, Nat.mul_add_mod, hloDiv16Mod, hRem, Nat.div_div_eq_div_mul, ← hpowM1]
  · have hdivR : lo'.toNat / 2 ^ r = q.toNat * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m) := by
      rw [hlo'Eq, Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_div_eq_div_mul, ← hpowR4]
    have hbMod : b.toNat % 2 ^ (4 * (m + 1)) =
        b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16) := by
      have h1 := (Nat.div_add_mod b.toNat (2 ^ (4 * m))).symm
      have h2 := (Nat.div_add_mod (b.toNat / 2 ^ (4 * m)) 16).symm
      have h3 : b.toNat = (2 ^ (4 * m) * 16) * ((b.toNat / 2 ^ (4 * m)) / 16) +
          (b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16)) := by
        calc b.toNat = 2 ^ (4 * m) * (b.toNat / 2 ^ (4 * m)) + b.toNat % 2 ^ (4 * m) := h1
          _ = 2 ^ (4 * m) * (16 * ((b.toNat / 2 ^ (4 * m)) / 16) +
                (b.toNat / 2 ^ (4 * m)) % 16) + b.toNat % 2 ^ (4 * m) := by rw [← h2]
          _ = (2 ^ (4 * m) * 16) * ((b.toNat / 2 ^ (4 * m)) / 16) +
                (b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
      rw [hpowM1]
      have hlt : b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16) <
          2 ^ (4 * m) * 16 := by
        have hlt1 : b.toNat % 2 ^ (4 * m) < 2 ^ (4 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hlt2 : (b.toNat / 2 ^ (4 * m)) % 16 < 16 := Nat.mod_lt _ (by decide)
        have hle : 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16) + 2 ^ (4 * m) ≤
            2 ^ (4 * m) * 16 := by
          have : 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16 + 1) ≤ 2 ^ (4 * m) * 16 :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; exact this
        omega
      calc b.toNat % (2 ^ (4 * m) * 16)
          = ((2 ^ (4 * m) * 16) * ((b.toNat / 2 ^ (4 * m)) / 16) +
              (b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16))) %
              (2 ^ (4 * m) * 16) := congrArg (· % (2 ^ (4 * m) * 16)) h3
        _ = b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16) := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdivR, hbMod, hpowM1]
    calc hi'.toNat * (2 ^ (4 * m) * 16) +
          (q.toNat * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m))
        = (hi'.toNat * 16 + q.toNat) * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m) := by
          rw [Nat.add_mul]; have : hi'.toNat * (2 ^ (4 * m) * 16) =
            hi'.toNat * 16 * 2 ^ (4 * m) := by ac_rfl
          rw [this, Nat.add_assoc]
      _ = (hi.toNat + a.toNat * n4.toNat) * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m) := by
          rw [hStep1]
      _ = (hi.toNat * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m)) +
          a.toNat * (2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16)) := by
          rw [hn4Eq, Nat.add_mul]
          have : a.toNat * ((b.toNat / 2 ^ (4 * m)) % 16) * 2 ^ (4 * m) =
              a.toNat * (2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16)) := by ac_rfl
          rw [this]; ac_rfl
      _ = a.toNat * (b.toNat % 2 ^ (4 * m) + 2 ^ (4 * m) * ((b.toNat / 2 ^ (4 * m)) % 16)) := by
          rw [hAcc, Nat.mul_add]

/-- Exact 8-step folded `32×4` DPCSA unsigned multiply theorem (`8` cycles = exact `a * b`). -/
theorem mul8_8steps_exact (a b : BitVec 32) :
    let (h8, l8) := mul8StepIter a 8 (0#32, b)
    (h8 ++ l8 : BitVec 64).toNat = a.toNat * b.toNat := by
  have hInd : ∀ (rem m : Nat) (hi lo : BitVec 32),
      rem + m = 8 →
      lo.toNat % 2 ^ (32 - 4 * m) = b.toNat / 2 ^ (4 * m) →
      hi.toNat * 2 ^ (4 * m) + lo.toNat / 2 ^ (32 - 4 * m) =
        a.toNat * (b.toNat % 2 ^ (4 * m)) →
      let (h8, l8) := mul8StepIter a rem (hi, lo)
      (h8 ++ l8 : BitVec 64).toNat = a.toNat * b.toNat := by
    intro rem
    induction rem with
    | zero =>
      intro m hi lo hm _ hAcc
      have hm8 : m = 8 := by omega
      subst hm8
      dsimp only [mul8StepIter]
      rw [bv64_append_toNat_eq]
      have hb : b.toNat < 2 ^ 32 := b.isLt
      simpa [Nat.mod_eq_of_lt hb] using hAcc
    | succ k ih =>
      intro m hi lo hm hRem hAcc
      dsimp only [mul8StepIter]
      obtain ⟨hRem', hAcc'⟩ := mul8StepPair_inv a b hi lo m (by omega) hRem hAcc
      exact ih (m + 1) _ _ (by omega) hRem' hAcc'
  have hb : b.toNat < 2 ^ 32 := b.isLt
  refine hInd 8 0 0#32 b rfl ?_ ?_
  · simp [Nat.mod_eq_of_lt hb]
  · simp [Nat.div_eq_of_lt hb, Nat.mod_one]

/-- Equivalence between carry-gated DPCSA (`carryEn = false`) and `clmul4StepPair` XOR tree. -/
theorem clmul8_dpcsa_sum36_eq (hi : BitVec 32) (cp0 cp1 cp2 cp3 : BitVec 35) :
    let a0 : BitVec 36 := 0#4 ++ hi
    let p0 : BitVec 36 := 0#1 ++ cp0
    let p1 : BitVec 36 := 0#1 ++ cp1
    let p2 : BitVec 36 := 0#1 ++ cp2
    let p3 : BitVec 36 := 0#1 ++ cp3
    ((((((a0 ^^^ p0) ^^^ p1) ^^^ 0#36) ^^^ p2) ^^^ 0#36) ^^^ p3) =
      (0#4 ++ hi) ^^^ (0#1 ++ (((cp0 ^^^ cp1) ^^^ cp2) ^^^ cp3)) := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, BitVec.getLsbD_append]
  by_cases h35 : i < 35
  · simp only [h35, ↓reduceIte]
    generalize (if i < 32 then hi.getLsbD i else false) = ha
    generalize cp0.getLsbD i = b0
    generalize cp1.getLsbD i = b1
    generalize cp2.getLsbD i = b2
    generalize cp3.getLsbD i = b3
    cases ha <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · simp [h35]

/-- Exact 32-bit two's-complement negation via bitwise NOT + 1. -/
theorem bv32_not_add_one_eq_neg (x : BitVec 32) :
    (~~~x) + (0#31 ++ 1#1) = 0#32 - x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := BitVec.toNat_not
  have hone : (0#31 ++ 1#1 : BitVec 32).toNat = 1 := rfl
  have hzero : (0#32 : BitVec 32).toNat = 0 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_sub, hzero, Nat.add_zero, hnot, hone]
  omega

/-- Exact high 32 bits of 64-bit two's-complement negation using a single 32-bit adder:
`(0#64 - (hi ++ lo))[63:32] = (~~~hi) + (if lo == 0 then 1 else 0)`. -/
theorem bv64_neg_hi32_eq (hi lo : BitVec 32) :
    (0#64 - (hi ++ lo) : BitVec 64).extractLsb' 32 32 =
      (~~~hi) + (0#31 ++ BitVec.ofBool (lo == 0#32)) := by
  apply BitVec.eq_of_toNat_eq
  have hhi := hi.isLt
  have hlo := lo.isLt
  have hnot : (~~~hi).toNat = 2 ^ 32 - 1 - hi.toNat := BitVec.toNat_not
  have hzero64 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
    hzero64, Nat.add_zero, bv64_append_toNat_eq]
  rw [BitVec.toNat_add, hnot]
  by_cases hz : lo = 0#32
  · subst hz
    have hbeq : (0#32 == 0#32) = true := rfl
    have h1 : (0#31 ++ BitVec.ofBool true : BitVec 32).toNat = 1 := rfl
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [hbeq, h1, h0]
    omega
  · have hbeq : (lo == 0#32) = false := by
      cases h : (lo == 0#32)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hz
    have h0 : (0#31 ++ BitVec.ofBool false : BitVec 32).toNat = 0 := rfl
    have hlo_pos : 0 < lo.toNat := by
      cases h : lo.toNat
      · exact absurd (BitVec.eq_of_toNat_eq h) hz
      · omega
    rw [hbeq, h0]
    omega

/-- Exact low 32 bits of 64-bit two's-complement negation:
`(0#64 - (hi ++ lo))[31:0] = (~~~lo) + 1`. -/
theorem bv64_neg_lo32_eq (hi lo : BitVec 32) :
    (0#64 - (hi ++ lo) : BitVec 64).extractLsb' 0 32 =
      (~~~lo) + (0#31 ++ 1#1) := by
  rw [BitVec.zero_sub, BitVec.neg_eq_not_add]
  have hExt : ∀ x : BitVec 64, x.extractLsb' 0 32 = x.setWidth 32 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    simp [hi']
  rw [hExt, BitVec.setWidth_add _ _ (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_not, BitVec.getLsbD_not, BitVec.getLsbD_append]
  simp [hi', show i < 64 by omega]

#assert_std3 bv64_append_toNat_eq
#assert_std3 bv32_abs_toNat
#assert_std3 bv32_signed_toInt_eq
#assert_std3 bv64_sign_restore_eq
#assert_std3 rvMulh_eq_ofInt
#assert_std3 rvMulhsu_eq_ofInt
#assert_std3 rvMulhu_eq_ofInt
#assert_std3 signed_prod_sign_mag
#assert_std3 signed_unsigned_prod_sign_mag
#assert_std3 mul4_4steps_exact
#assert_std3 mul2_2steps_exact
#assert_std3 divStepIter_32_exact
#assert_std3 signed_div_rem_of_sign_mag
#assert_std3 clmul4_8steps_exact
#assert_std3 mul8_8steps_exact
#assert_std3 clmul8_dpcsa_sum36_eq
#assert_std3 bv32_not_add_one_eq_neg
#assert_std3 bv64_neg_hi32_eq
#assert_std3 bv64_neg_lo32_eq

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.FastMulDivProofs
