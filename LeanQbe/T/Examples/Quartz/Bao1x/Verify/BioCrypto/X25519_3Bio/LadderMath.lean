/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0SgN
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Crypto.X25519.Spec

/-!
# Shared Algebraic Bridges for 3-Core X25519 (`X25519_3Bio.LadderMath`)

Zero-Kraken-TCB pure mathematical lemmas shared by `Core0Driver`, `Core1Driver`, `Core2Driver`,
and `EndToEnd`:
1. Single-pass pre-fold field addition (`addPreFold8_mod_p25519`) and subtraction
   (`subPreFold8_mod_p25519`) over 8×32-bit limbs modulo `p25519 = 2^255 - 19`.
2. Word-level constant-time conditional swap (`cswap_word_eq`) and scalar/u clamping
   (`clampScalarWords_eq`, `clearTopBitWords_eq`).
3. One-round Montgomery ladder congruence (`ladderArith_mod_congr`) matching
   `X25519.ladderArith` / `X25519.ladderBitStep`.
4. 20-round / 590-step SafeGCD + CT `cneg` bridge (`sg590_cneg_eq_feInvChain`) matching
   `SafeGcdConvergence.safeGcdInv590_eq_feInvChain_unconditional` and
   `VexPerspective.x25519SpecWords`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Native (littleEndian decodeBytesAux)

@[expose] public section

/-! ## 1. BitVec Carry/Borrow & Single-Pass Pre-Fold Add / Sub Modulo `p25519` -/

theorem p25519_eq : p25519 = 2 ^ 255 - 19 := rfl

private theorem nineteen_lt_pow255 : 19 < 2 ^ 255 :=
  Nat.lt_of_lt_of_le (by decide : 19 < 2 ^ 5)
    (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 255))

theorem p25519_pos3 : 0 < p25519 := by
  have := nineteen_lt_pow255
  unfold p25519
  omega

theorem bv32_add_carry_nat3 (a b : BitVec 32) :
    (a + b).toNat + 2 ^ 32 * (if (a + b).ult b then 1 else 0) = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hadd : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
    have hult : (a + b).ult b = false := by
      simp only [BitVec.ult, hadd, decide_eq_false_iff_not]
      omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, hadd]; omega
  · have hadd : (a + b).toNat = a.toNat + b.toNat - 2 ^ 32 := by rw [BitVec.toNat_add]; omega
    have hult : (a + b).ult b = true := by simp only [BitVec.ult, hadd, decide_eq_true_eq]; omega
    simp only [hult, ↓reduceIte, hadd]; omega

theorem bv32_sub_borrow_nat3 (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + 2 ^ 32 * (if a.ult b then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · have hult : a.ult b = true := by simp only [BitVec.ult, decide_eq_true_eq]; omega
    have hsub : (a - b).toNat = 2 ^ 32 + a.toNat - b.toNat := by rw [BitVec.toNat_sub]; omega
    simp only [hult, ↓reduceIte, hsub]; omega
  · have hult : a.ult b = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    have hsub : (a - b).toNat = a.toNat - b.toNat := by rw [BitVec.toNat_sub]; omega
    simp only [hult, Bool.false_eq_true, ↓reduceIte, hsub]; omega

/-- Single ripple-add step `r = a + b + cin`, `cout = sltu(a+b, b) + sltu(r, cin)`. -/
def addStep3 (a b cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := a + b
  let k1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
  let r := s1 + cin
  let k2 : BitVec 32 := if r.ult cin then 1#32 else 0#32
  (r, k2 + k1)

theorem addStep3_arith (a b cin : BitVec 32) (hc : cin.toNat ≤ 60) :
    let (r, cout) := addStep3 a b cin
    cout.toNat ≤ 2 ∧ r.toNat + 2 ^ 32 * cout.toNat = a.toNat + b.toNat + cin.toNat := by
  dsimp only [addStep3]
  have h1 := bv32_add_carry_nat3 a b
  have h2 := bv32_add_carry_nat3 (a + b) cin
  have ha := a.isLt; have hb := b.isLt
  have hk1 : (if (a + b).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b).ult b then 1 else 0 := by split <;> rfl
  have hk2 : (if (a + b + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b + cin).ult cin then 1 else 0 := by split <;> rfl
  have hSumLe : (if (a + b + cin).ult cin then 1 else 0) + (if (a + b).ult b then 1 else 0) ≤ 2 :=
    by
    omega
  have hcout : ((if (a + b + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      (if (a + b).ult b then 1#32 else 0#32)).toNat =
      (if (a + b + cin).ult cin then 1 else 0) + (if (a + b).ult b then 1 else 0) := by
    rw [BitVec.toNat_add, hk1, hk2, Nat.mod_eq_of_lt (by omega)]
  rw [hcout]
  exact ⟨hSumLe, by omega⟩

/-- Single ripple-sub step `tmp = a - bin`, `r = tmp - b`, `bout = sltu(tmp, b) + sltu(a, bin)`. -/
def subStep3 (a b bin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if a.ult bin then 1#32 else 0#32
  let tmp := a - bin
  let b2 : BitVec 32 := if tmp.ult b then 1#32 else 0#32
  (tmp - b, b2 + b1)

theorem subStep3_arith (a b bin : BitVec 32) (hb : bin.toNat ≤ 60) :
    let (r, bout) := subStep3 a b bin
    bout.toNat ≤ 2 ∧ r.toNat + b.toNat + bin.toNat = a.toNat + 2 ^ 32 * bout.toNat := by
  dsimp only [subStep3]
  have h1 := bv32_sub_borrow_nat3 a bin
  have h2 := bv32_sub_borrow_nat3 (a - bin) b
  have ha := a.isLt; have hbv := b.isLt
  have hb1 : (if a.ult bin then (1#32 : BitVec 32) else 0#32).toNat =
      if a.ult bin then 1 else 0 := by split <;> rfl
  have hb2 : (if (a - bin).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a - bin).ult b then 1 else 0 := by split <;> rfl
  have hSumLe : (if (a - bin).ult b then 1 else 0) + (if a.ult bin then 1 else 0) ≤ 2 := by
    omega
  have hbout : ((if (a - bin).ult b then (1#32 : BitVec 32) else 0#32) +
      (if a.ult bin then 1#32 else 0#32)).toNat =
      (if (a - bin).ult b then 1 else 0) + (if a.ult bin then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2, Nat.mod_eq_of_lt (by omega)]
  rw [hbout]
  exact ⟨hSumLe, by omega⟩

/-- Top-limb pre-fold for addition (`A = x + y`): returns `(carry0, a5_base)`. -/
def addPreFoldTop (x7 y7 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let a5 := x7 + y7
  let t0 : BitVec 32 := if a5.ult y7 then 1#32 else 0#32
  let s1 := a5.ushiftRight 31
  let cTop := (t0 <<< 1) ||| s1
  (cTop * 19#32, (a5 <<< 1).ushiftRight 1)

theorem addPreFoldTop_arith (x7 y7 : BitVec 32) :
    let (c0, base7) := addPreFoldTop x7 y7
    let q := (x7.toNat + y7.toNat) / 2 ^ 31
    q ≤ 3 ∧ c0.toNat = q * 19 ∧ base7.toNat < 2 ^ 31 ∧
    x7.toNat + y7.toNat = base7.toNat + q * 2 ^ 31 := by
  dsimp only [addPreFoldTop]
  have hx := x7.isLt; have hy := y7.isLt
  have hAdd := bv32_add_carry_nat3 x7 y7
  have hsr : ((x7 + y7).ushiftRight 31).toNat = (x7 + y7).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hst : (((x7 + y7) <<< 1).ushiftRight 1).toNat = (x7 + y7).toNat % 2 ^ 31 := by
    have h1 : ((x7 + y7) <<< 1).toNat = ((x7 + y7).toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
    have h2 : (((x7 + y7) <<< 1).ushiftRight 1).toNat = ((x7 + y7) <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]; have := (x7 + y7).isLt; omega
  let b0 : BitVec 32 := if (x7 + y7).ult y7 then 1#32 else 0#32
  let b1 : BitVec 32 := (x7 + y7).ushiftRight 31
  have hb0 : b0.toNat = if (x7 + y7).ult y7 then 1 else 0 := by dsimp only [b0]; split <;> rfl
  have hb1Lt : b1.toNat < 2 := by dsimp only [b1]; rw [hsr]; have := (x7 + y7).isLt; omega
  have hb0Case : b0 = 0#32 ∨ b0 = 1#32 := by dsimp only [b0]; split <;> simp
  have hb1Case : b1 = 0#32 ∨ b1 = 1#32 := by
    rcases (by omega : b1.toNat = 0 ∨ b1.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have hOrNat : ((b0 <<< 1) ||| b1).toNat = 2 * b0.toNat + b1.toNat := by
    rcases hb0Case with h0 | h0 <;> rcases hb1Case with h1 | h1 <;> rw [h0, h1] <;> decide
  have hqEq : (x7.toNat + y7.toNat) / 2 ^ 31 = 2 * b0.toNat + b1.toNat := by
    dsimp only [b1] at hsr ⊢; omega
  have hc0 : (((b0 <<< 1) ||| b1) * 19#32).toNat = (2 * b0.toNat + b1.toNat) * 19 := by
    rw [BitVec.toNat_mul, hOrNat, show (19#32 : BitVec 32).toNat = 19 from rfl]
    have : 2 * b0.toNat + b1.toNat ≤ 3 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hqEq, hc0, hst]
  refine ⟨by omega, rfl, by omega, by omega⟩

/-- Single-pass pre-fold 8-limb field addition: exact model of C0 `A`, C1 `DA + CB`, C2 `C`. -/
def addPreFold8 (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 32) :
    List (BitVec 32) :=
  let (c0, base7) := addPreFoldTop x7 y7
  let (r0, c1) := addStep3 x0 y0 c0
  let (r1, c2) := addStep3 x1 y1 c1
  let (r2, c3) := addStep3 x2 y2 c2
  let (r3, c4) := addStep3 x3 y3 c3
  let (r4, c5) := addStep3 x4 y4 c4
  let (r5, c6) := addStep3 x5 y5 c5
  let (r6, c7) := addStep3 x6 y6 c6
  [r0, r1, r2, r3, r4, r5, r6, base7 + c7]

theorem addPreFold8_mod_p25519 (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 32) :
    limbs32Val (addPreFold8 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7) % p25519 =
      (limbs32Val [x0, x1, x2, x3, x4, x5, x6, x7] +
       limbs32Val [y0, y1, y2, y3, y4, y5, y6, y7]) % p25519 := by
  have ht := addPreFoldTop_arith x7 y7
  rcases htop : addPreFoldTop x7 y7 with ⟨c0, base7⟩
  rw [htop] at ht
  obtain ⟨hq3, hc0, hb7, h7Eq⟩ := ht
  have h0 := addStep3_arith x0 y0 c0 (by omega)
  rcases hr0 : addStep3 x0 y0 c0 with ⟨r0, c1⟩; rw [hr0] at h0
  have h1 := addStep3_arith x1 y1 c1 (by omega)
  rcases hr1 : addStep3 x1 y1 c1 with ⟨r1, c2⟩; rw [hr1] at h1
  have h2 := addStep3_arith x2 y2 c2 (by omega)
  rcases hr2 : addStep3 x2 y2 c2 with ⟨r2, c3⟩; rw [hr2] at h2
  have h3 := addStep3_arith x3 y3 c3 (by omega)
  rcases hr3 : addStep3 x3 y3 c3 with ⟨r3, c4⟩; rw [hr3] at h3
  have h4 := addStep3_arith x4 y4 c4 (by omega)
  rcases hr4 : addStep3 x4 y4 c4 with ⟨r4, c5⟩; rw [hr4] at h4
  have h5 := addStep3_arith x5 y5 c5 (by omega)
  rcases hr5 : addStep3 x5 y5 c5 with ⟨r5, c6⟩; rw [hr5] at h5
  have h6 := addStep3_arith x6 y6 c6 (by omega)
  rcases hr6 : addStep3 x6 y6 c6 with ⟨r6, c7⟩; rw [hr6] at h6
  have hr7 : (base7 + c7).toNat = base7.toNat + c7.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hSumEq :
      limbs32Val (addPreFold8 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7) +
        ((x7.toNat + y7.toNat) / 2 ^ 31) * p25519 =
      limbs32Val [x0, x1, x2, x3, x4, x5, x6, x7] +
        limbs32Val [y0, y1, y2, y3, y4, y5, y6, y7] := by
    simp only [addPreFold8, htop, hr0, hr1, hr2, hr3, hr4, hr5, hr6, limbs32Val,
      Nat.mul_zero, Nat.add_zero, hr7]
    have hp : p25519 + 19 = 2 ^ 255 := by
      have := nineteen_lt_pow255; unfold p25519; omega
    have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
    have hq := congrArg (((x7.toNat + y7.toNat) / 2 ^ 31) * ·) hp
    have hq2 := congrArg (2 ^ 224 * ·) h7Eq
    rw [Nat.mul_add] at hq
    rw [Nat.mul_add, Nat.mul_add] at hq2
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 224) ((x7.toNat + y7.toNat) / 2 ^ 31),
      Nat.mul_assoc, h255] at hq2
    dsimp only at h0 h1 h2 h3 h4 h5 h6
    have ha0 := h0.2; have ha1 := h1.2; have ha2 := h2.2; have ha3 := h3.2
    have ha4 := h4.2; have ha5 := h5.2; have ha6 := h6.2
    grind
  rw [← hSumEq, Nat.add_mul_mod_self_right]

/-- Top-limb pre-fold for subtraction (`B = x - y`): returns `(borrow0, base7)`. -/
def subPreFoldTop (x7 y7 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b0 : BitVec 32 := if x7.ult y7 then 1#32 else 0#32
  let d7 := x7 - y7
  let s1 := d7.ushiftRight 31
  let q := ((b0 <<< 1) - s1) + 1#32
  (q * 19#32, 0x80000000#32 ||| d7)

theorem subPreFoldTop_arith (x7 y7 : BitVec 32) :
    let (b0, base7) := subPreFoldTop x7 y7
    ∃ q : Nat, q ≤ 3 ∧ b0.toNat = q * 19 ∧ 2 ^ 31 ≤ base7.toNat ∧
      base7.toNat + y7.toNat = x7.toNat + q * 2 ^ 31 := by
  dsimp only [subPreFoldTop]
  have hx := x7.isLt; have hy := y7.isLt
  have hSub := bv32_sub_borrow_nat3 x7 y7
  have hsr : ((x7 - y7).ushiftRight 31).toNat = (x7 - y7).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  let w0 : BitVec 32 := if x7.ult y7 then 1#32 else 0#32
  let w1 : BitVec 32 := (x7 - y7).ushiftRight 31
  have hw0 : w0.toNat = if x7.ult y7 then 1 else 0 := by dsimp only [w0]; split <;> rfl
  have hw0Case : w0 = 0#32 ∨ w0 = 1#32 := by dsimp only [w0]; split <;> simp
  have hw1Lt : w1.toNat < 2 := by dsimp only [w1]; rw [hsr]; have := (x7 - y7).isLt; omega
  have hw1Case : w1 = 0#32 ∨ w1 = 1#32 := by
    rcases (by omega : w1.toNat = 0 ∨ w1.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have hqVal : (((w0 <<< 1) - w1) + 1#32).toNat = 2 * w0.toNat + 1 - w1.toNat := by
    rcases hw0Case with h0 | h0 <;> rcases hw1Case with h1 | h1 <;> rw [h0, h1] <;> decide
  have hOrVal : (0x80000000#32 ||| (x7 - y7)).toNat =
      (x7 - y7).toNat + (1 - w1.toNat) * 2 ^ 31 := by
    have hd := (x7 - y7).isLt
    have hlo : (x7 - y7).toNat = (x7 - y7).toNat % 2 ^ 31 + w1.toNat * 2 ^ 31 := by
      dsimp only [w1]; rw [hsr]; omega
    rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from by decide]
    rcases (by omega : w1.toNat = 0 ∨ w1.toNat = 1) with h0 | h1
    · have hLt31 : (x7 - y7).toNat < 2 ^ 31 := by omega
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow, h0]
      simp only [Nat.sub_zero, Nat.one_mul]
      by_cases hi : i < 31
      · have hne : decide (31 = i) = false := decide_eq_false (by omega)
        have hpow : 2 ^ 31 = (2 * 2 ^ (30 - i)) * 2 ^ i := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
        simp only [hne, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp only [Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
      · by_cases heq : i = 31
        · subst heq
          have hdiv : ((x7 - y7).toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
          simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          rfl
        · have hne : decide (31 = i) = false := decide_eq_false (by omega)
          have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          simp only [hne, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (by omega : (x7 - y7).toNat < 2 ^ i),
            Nat.div_eq_of_lt (by omega : (x7 - y7).toNat + 2 ^ 31 < 2 ^ i)]
    · rw [h1, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases heq : i = 31
      · subst heq
        have hdiv : (x7 - y7).toNat / 2 ^ 31 = 1 := by omega
        simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rfl
      · have hne : decide (31 = i) = false := decide_eq_false (by omega)
        simp [hne]
  have hw1Eq : w1.toNat = (x7 - y7).toNat / 2 ^ 31 := hsr
  refine ⟨2 * w0.toNat + 1 - w1.toNat, by omega, ?_, by omega, by omega⟩
  rw [BitVec.toNat_mul, hqVal, show (19#32 : BitVec 32).toNat = 19 from rfl,
    Nat.mod_eq_of_lt (by omega)]

/-- Single-pass pre-fold 8-limb field subtraction: exact model of C0 `B`, C1 `D`, C2 `DA - CB`. -/
def subPreFold8 (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 32) :
    List (BitVec 32) :=
  let (b0, base7) := subPreFoldTop x7 y7
  let (r0, b1) := subStep3 x0 y0 b0
  let (r1, b2) := subStep3 x1 y1 b1
  let (r2, b3) := subStep3 x2 y2 b2
  let (r3, b4) := subStep3 x3 y3 b3
  let (r4, b5) := subStep3 x4 y4 b4
  let (r5, b6) := subStep3 x5 y5 b5
  let (r6, b7) := subStep3 x6 y6 b6
  [r0, r1, r2, r3, r4, r5, r6, base7 - b7]

theorem subPreFold8_mod_p25519 (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : BitVec 32) :
    (limbs32Val (subPreFold8 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7) +
      limbs32Val [y0, y1, y2, y3, y4, y5, y6, y7]) % p25519 =
      limbs32Val [x0, x1, x2, x3, x4, x5, x6, x7] % p25519 := by
  have ht := subPreFoldTop_arith x7 y7
  rcases htop : subPreFoldTop x7 y7 with ⟨b0, base7⟩
  rw [htop] at ht
  obtain ⟨q, hq3, hb0, hbase7, h7Eq⟩ := ht
  have h0 := subStep3_arith x0 y0 b0 (by omega)
  rcases hr0 : subStep3 x0 y0 b0 with ⟨r0, b1⟩; rw [hr0] at h0
  have h1 := subStep3_arith x1 y1 b1 (by omega)
  rcases hr1 : subStep3 x1 y1 b1 with ⟨r1, b2⟩; rw [hr1] at h1
  have h2 := subStep3_arith x2 y2 b2 (by omega)
  rcases hr2 : subStep3 x2 y2 b2 with ⟨r2, b3⟩; rw [hr2] at h2
  have h3 := subStep3_arith x3 y3 b3 (by omega)
  rcases hr3 : subStep3 x3 y3 b3 with ⟨r3, b4⟩; rw [hr3] at h3
  have h4 := subStep3_arith x4 y4 b4 (by omega)
  rcases hr4 : subStep3 x4 y4 b4 with ⟨r4, b5⟩; rw [hr4] at h4
  have h5 := subStep3_arith x5 y5 b5 (by omega)
  rcases hr5 : subStep3 x5 y5 b5 with ⟨r5, b6⟩; rw [hr5] at h5
  have h6 := subStep3_arith x6 y6 b6 (by omega)
  rcases hr6 : subStep3 x6 y6 b6 with ⟨r6, b7⟩; rw [hr6] at h6
  have hr7 : (base7 - b7).toNat = base7.toNat - b7.toNat := by
    rw [BitVec.toNat_sub]; have := base7.isLt; omega
  have hSumEq :
      limbs32Val (subPreFold8 x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7) +
        limbs32Val [y0, y1, y2, y3, y4, y5, y6, y7] =
      limbs32Val [x0, x1, x2, x3, x4, x5, x6, x7] + q * p25519 := by
    simp only [subPreFold8, htop, hr0, hr1, hr2, hr3, hr4, hr5, hr6, limbs32Val,
      Nat.mul_zero, Nat.add_zero, hr7]
    have hp : p25519 + 19 = 2 ^ 255 := by
      have := nineteen_lt_pow255; unfold p25519; omega
    have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
    have hq := congrArg (q * ·) hp
    have hq2 := congrArg (2 ^ 224 * ·) h7Eq
    rw [Nat.mul_add] at hq
    rw [Nat.mul_add, Nat.mul_add] at hq2
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 224) q, Nat.mul_assoc, h255] at hq2
    dsimp only at h0 h1 h2 h3 h4 h5 h6
    have hb0' := h0.2; have hb1' := h1.2; have hb2' := h2.2; have hb3' := h3.2
    have hb4' := h4.2; have hb5' := h5.2; have hb6' := h6.2
    grind
  rw [hSumEq, Nat.add_mul_mod_self_right]

/-! ## 2. Constant-Time Swap, Scalar Clamping & Montgomery Ladder Congruence -/

theorem cswap_mask_of_bit (b : Nat) (hb : b < 2) :
    (0#32 - BitVec.ofNat 32 b) = if b = 1 then 0xffffffff#32 else 0#32 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

theorem cswap_word_left (a b mask : BitVec 32) (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    a ^^^ ((b ^^^ a) &&& mask) = if mask = 0xffffffff#32 then b else a := by
  rcases hm with rfl | rfl <;> grind

theorem cswap_word_right (a b mask : BitVec 32) (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    b ^^^ ((b ^^^ a) &&& mask) = if mask = 0xffffffff#32 then a else b := by
  rcases hm with rfl | rfl <;> grind

theorem feSub_mod_eq {x y r : Nat} (h : (r + y) % p25519 = x % p25519) :
    r % p25519 = feSub (x % p25519) (y % p25519) := by
  have hx := Nat.mod_lt x p25519_pos3
  have hy := Nat.mod_lt y p25519_pos3
  have hr := Nat.mod_lt r p25519_pos3
  have hMod : (r % p25519 + y % p25519) % p25519 = x % p25519 := by
    rw [← Nat.add_mod, h]
  by_cases hsum : r % p25519 + y % p25519 < p25519
  · rw [Nat.mod_eq_of_lt hsum] at hMod
    unfold feSub
    split <;> omega
  · have hge : p25519 ≤ r % p25519 + y % p25519 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hMod
    unfold feSub
    split <;> omega

private theorem feSub_mod_self {a b : Nat} (ha : a < p25519) (hb : b < p25519) :
    feSub a b % p25519 = feSub a b := by
  apply Nat.mod_eq_of_lt
  unfold feSub
  split <;> omega

theorem ladderArith_mod_congr {x1 x2 z2 x3 z3 A B C D AA BB E t2 DA CB x2' z2' x3' z3' : Nat}
    {stX1 stX2 stZ2 stX3 stZ3 : Nat}
    (hx1 : x1 % p25519 = stX1 % p25519)
    (hx2 : x2 % p25519 = stX2 % p25519) (hz2 : z2 % p25519 = stZ2 % p25519)
    (hx3 : x3 % p25519 = stX3 % p25519) (hz3 : z3 % p25519 = stZ3 % p25519)
    (hA : A % p25519 = (x2 + z2) % p25519)
    (hB : (B + z2) % p25519 = x2 % p25519)
    (hC : C % p25519 = (x3 + z3) % p25519)
    (hD : (D + z3) % p25519 = x3 % p25519)
    (hAA : AA % p25519 = (A * A) % p25519)
    (hBB : BB % p25519 = (B * B) % p25519)
    (hE : (E + BB) % p25519 = AA % p25519)
    (hT2 : t2 % p25519 = (AA + 121665 * E) % p25519)
    (hDA : DA % p25519 = (A * D) % p25519)
    (hCB : CB % p25519 = (B * C) % p25519)
    (hX2' : x2' % p25519 = (AA * BB) % p25519)
    (hZ2' : z2' % p25519 = (t2 * E) % p25519)
    (hX3' : x3' % p25519 = ((DA + CB) * (DA + CB)) % p25519)
    (hZ3' : ∃ t : Nat, (t + CB) % p25519 = DA % p25519 ∧
      z3' % p25519 = (x1 * ((t * t) % p25519)) % p25519) :
    let r := ladderArith (stX1 % p25519) (stX2 % p25519) (stZ2 % p25519)
      (stX3 % p25519) (stZ3 % p25519)
    x2' % p25519 = r.1 ∧ z2' % p25519 = r.2.1 ∧
    x3' % p25519 = r.2.2.1 ∧ z3' % p25519 = r.2.2.2 := by
  dsimp only [ladderArith, feAdd, feMul, feSqr, feMulA24, a24]
  have hA' : A % p25519 = (stX2 % p25519 + stZ2 % p25519) % p25519 := by
    rw [hA, Nat.add_mod, hx2, hz2]
  have hB' : B % p25519 = feSub (stX2 % p25519) (stZ2 % p25519) := by
    rw [← hx2, ← hz2]; exact feSub_mod_eq hB
  have hC' : C % p25519 = (stX3 % p25519 + stZ3 % p25519) % p25519 := by
    rw [hC, Nat.add_mod, hx3, hz3]
  have hD' : D % p25519 = feSub (stX3 % p25519) (stZ3 % p25519) := by
    rw [← hx3, ← hz3]; exact feSub_mod_eq hD
  have hAA' : AA % p25519 = ((stX2 % p25519 + stZ2 % p25519) *
      (stX2 % p25519 + stZ2 % p25519)) % p25519 := by
    rw [hAA, Nat.mul_mod, hA', ← Nat.mul_mod]
  have hBB' : BB % p25519 = (feSub (stX2 % p25519) (stZ2 % p25519) *
      feSub (stX2 % p25519) (stZ2 % p25519)) % p25519 := by
    rw [hBB, Nat.mul_mod, hB']
  have hE' : E % p25519 = feSub (AA % p25519) (BB % p25519) := feSub_mod_eq hE
  have hDA' : DA % p25519 = (feSub (stX3 % p25519) (stZ3 % p25519) *
      ((stX2 % p25519 + stZ2 % p25519) % p25519)) % p25519 := by
    rw [hDA, Nat.mul_mod, hA', hD', Nat.mul_comm]
  have hCB' : CB % p25519 = ((stX3 % p25519 + stZ3 % p25519) % p25519 *
      feSub (stX2 % p25519) (stZ2 % p25519)) % p25519 := by
    rw [hCB, Nat.mul_mod, hB', hC', Nat.mul_comm]
  have h121 : 121665 % p25519 = 121665 := by
    have hlt : 121665 + 19 < 2 ^ 255 :=
      Nat.lt_of_lt_of_le (by decide : 121665 + 19 < 2 ^ 18)
        (Nat.pow_le_pow_right (by decide) (by decide : 18 ≤ 255))
    exact Nat.mod_eq_of_lt (by unfold p25519; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX2', Nat.mul_mod, hAA', hBB', Nat.mul_mod (stX2 % p25519 + stZ2 % p25519)]
  · rw [hZ2', Nat.mul_mod, hT2, hE', Nat.add_mod, Nat.mul_mod 121665 E, hE', h121,
      Nat.mul_comm 121665, ← Nat.mul_mod, Nat.mul_comm, hAA', hBB']
  · rw [hX3', Nat.mul_mod, Nat.add_mod DA CB, hDA', hCB']
  · obtain ⟨t, htSub, htZ3⟩ := hZ3'
    have ht' : t % p25519 = feSub (DA % p25519) (CB % p25519) := feSub_mod_eq htSub
    rw [htZ3, Nat.mul_mod, hx1, Nat.mod_mod, Nat.mul_mod t t, ht', hDA', hCB']

/-! ## 3. 20-Round / 590-Step SafeGCD + CT `cneg` Bridge to `feInvChain` -/

theorem cneg_mod_p25519 (d : Nat) (hd : d < p25519) (neg : Bool) :
    let out := if neg then (2 ^ 255 - 19 - d) else d
    (out : Int) % (p25519 : Int) = (if neg then -(d : Int) else (d : Int)) % (p25519 : Int) := by
  have hp : (p25519 : Int) = 2 ^ 255 - 19 := rfl
  cases neg with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    have hEq : ((2 ^ 255 - 19 - d : Nat) : Int) = (p25519 : Int) - (d : Int) := by
      have : p25519 = 2 ^ 255 - 19 := rfl
      omega
    rw [hEq, Int.sub_eq_add_neg, Int.add_comm, Int.add_emod_right]

theorem sg590_cneg_eq_feInvChain {z dOut : Nat} {fSign : BitVec 32}
    (hdLt : dOut < p25519)
    (hDMod : (dOut : Int) % (p25519 : Int) =
      ((divstep2Iter 590 1 (p25519 : Int) (z % p25519 : Nat)).2.2.2.v * (inv2_590 : Int)) %
        (p25519 : Int))
    (hSign : fSign.toInt < 0 ↔ (divstep2Iter 590 1 (p25519 : Int) (z % p25519 : Nat)).2.1 < 0) :
    (if fSign.toInt < 0 then (2 ^ 255 - 19 - dOut) else dOut) % p25519 =
      feInvChain (z % p25519) := by
  have hUncond := safeGcdInv590_eq_feInvChain_unconditional (z % p25519)
  rw [← hUncond]
  unfold safeGcdInv590 safeGcdInvGen
  rw [Nat.mod_mod]
  rcases hIt : divstep2Iter 590 1 (p25519 : Int) (z % p25519 : Nat) with ⟨d590, f590, g590, m590⟩
  rw [hIt] at hDMod hSign
  dsimp only at hDMod hSign ⊢
  have hCneg := cneg_mod_p25519 dOut hdLt (decide (fSign.toInt < 0))
  have hToInt : ((if fSign.toInt < 0 then 2 ^ 255 - 19 - dOut else dOut : Nat) : Int) %
      (p25519 : Int) =
      (((if f590 < 0 then -m590.v else m590.v) * (inv2_590 : Int)) % (p25519 : Int)) := by
    have hD1 : (if decide (fSign.toInt < 0) = true then 2 ^ 255 - 19 - dOut else dOut) =
        (if fSign.toInt < 0 then 2 ^ 255 - 19 - dOut else dOut) := by
      by_cases h : fSign.toInt < 0 <;> simp [h]
    rw [← hD1, hCneg]
    by_cases h : fSign.toInt < 0
    · have hf : f590 < 0 := hSign.mp h
      simp only [h, hf, decide_true, ↓reduceIte, Int.neg_mul]
      rw [← Int.zero_sub (dOut : Int), Int.sub_emod, hDMod, ← Int.sub_emod, Int.zero_sub]
    · have hf : ¬(f590 < 0) := fun hf => h (hSign.mpr hf)
      simp only [h, hf, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hDMod
  have hCast : ((((if fSign.toInt < 0 then 2 ^ 255 - 19 - dOut else dOut) % p25519 : Nat) : Int)) =
      ((if f590 < 0 then -m590.v else m590.v) * (inv2_590 : Int)) % (p25519 : Int) := by
    rw [Int.natCast_emod, hToInt]
  unfold modP safeGcdSteps590
  rw [hIt]
  dsimp only
  have hSignMul : (if f590 < 0 then (-1 : Int) else 1) * m590.v =
      if f590 < 0 then -m590.v else m590.v := by split <;> omega
  rw [hSignMul, ← hCast, Int.toNat_natCast]

/-- Pure 8-word LE encoding helper matching `VexPerspective.bytesToWords32`. -/
theorem words32ToBytes_vex_eq (ws : List (BitVec 32)) :
    VexPerspective.words32ToBytes ws = Concurrency.words32ToBytes ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [VexPerspective.words32ToBytes, Concurrency.words32ToBytes, ih,
      VexPerspective.u32ToLEBytes, wordToBytesLE, List.map, List.cons_append, List.nil_append]

theorem limbs32Val_eq_littleEndian_vex (ws : List (BitVec 32)) :
    limbs32Val ws = littleEndian (VexPerspective.words32ToBytes ws) := by
  rw [words32ToBytes_vex_eq, littleEndian_words32ToBytes]

theorem words8_eq_x25519SpecWords {kWords uWords outWords : List (BitVec 32)}
    (houtLen : outWords.length = 8)
    (hVal : limbs32Val outWords =
      x25519Nat (limbs32Val kWords) (limbs32Val uWords)) :
    outWords = x25519SpecWords kWords uWords := by
  have hSpec : x25519SpecWords kWords uWords =
      VexPerspective.bytesToWords32
        (encodeUCoordinate (x25519Nat (limbs32Val kWords) (limbs32Val uWords))) := by
    simp only [x25519SpecWords, x25519Spec, limbs32Val_eq_littleEndian_vex]
  rw [hSpec]
  have hLt : x25519Nat (limbs32Val kWords) (limbs32Val uWords) < p25519 := by
    unfold x25519Nat x25519Finish feMul
    exact Nat.mod_lt _ p25519_pos3
  have hEncLen : (encodeUCoordinate (x25519Nat (limbs32Val kWords) (limbs32Val uWords))).length =
    32 := by
    have hLen : ∀ n x, (decodeBytesAux x n).length = n := by
      intro n
      induction n with
      | zero =>
        intro _
        rfl
      | succ k ih =>
        intro x
        simp [decodeBytesAux, ih]
    exact hLen 32 _
  have hEncVal : limbs32Val (VexPerspective.bytesToWords32
      (encodeUCoordinate (x25519Nat (limbs32Val kWords) (limbs32Val uWords)))) =
      x25519Nat (limbs32Val kWords) (limbs32Val uWords) := by
    rw [limbs32Val_eq_littleEndian_vex,
      words32ToBytes_bytesToWords32 _ (by rw [hEncLen])]
    unfold encodeUCoordinate
    rw [Nat.mod_eq_of_lt hLt]
    have hDec : ∀ n x, x < 2 ^ (8 * n) → littleEndian (decodeBytesAux x n) = x := by
      intro n; induction n with
      | zero => intro x hx; simp [decodeBytesAux, littleEndian]; omega
      | succ k ih =>
        intro x hx
        simp only [decodeBytesAux, littleEndian]
        have hlt2 : x / 256 < 2 ^ (8 * k) := by
          have : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
            rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
          omega
        rw [ih (x / 256) hlt2]
        have hm : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
          simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]; omega
        omega
    exact hDec 32 _ (by unfold p25519 at hLt; omega)
  have hInj : ∀ {xs ys : List (BitVec 32)},
      xs.length = ys.length → limbs32Val xs = limbs32Val ys → xs = ys := by
    intro xs; induction xs with
    | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
    | cons x xs ih =>
      intro ys hl he
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        simp only [limbs32Val] at he
        have hx := x.isLt; have hy := y.isLt
        have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
        rw [hxy, ih (Nat.succ.inj hl) (by omega)]
  have hEncWLen : (VexPerspective.bytesToWords32
      (encodeUCoordinate (x25519Nat (limbs32Val kWords) (limbs32Val uWords)))).length = 8 := by
    rw [bytesToWords32_length, hEncLen]
  exact hInj (houtLen.trans hEncWLen.symm) (hVal.trans hEncVal.symm)

theorem clampScalarWords_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    let c0 := w0 &&& 0xfffffff8#32
    let c7 := ((w7 <<< 1).ushiftRight 1) ||| 0x40000000#32
    limbs32Val [c0, w1, w2, w3, w4, w5, w6, c7] =
      clampScalarNat (limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7]) := by
  dsimp only [clampScalarNat, limbs32Val]
  simp only [Nat.mul_zero, Nat.add_zero]
  have hc0 : (w0 &&& 0xfffffff8#32).toNat = (w0.toNat / 8) * 8 := by
    have hEq : w0 &&& 0xfffffff8#32 = (w0.ushiftRight 3) <<< 3 := by grind
    have hsr : (w0.ushiftRight 3).toNat = w0.toNat / 8 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hEq, BitVec.toNat_shiftLeft, hsr, Nat.shiftLeft_eq]
    have hw := w0.isLt
    omega
  have hc7 : (((w7 <<< 1).ushiftRight 1) ||| 0x40000000#32).toNat =
      w7.toNat % 2 ^ 30 + 2 ^ 30 := by
    have hlo : ((w7 <<< 1).ushiftRight 1).toNat = w7.toNat % 2 ^ 31 := by
      have h1 : (w7 <<< 1).toNat = (w7.toNat * 2) % 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
      have h2 : ((w7 <<< 1).ushiftRight 1).toNat = (w7 <<< 1).toNat / 2 := by
        simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [h2, h1]; have := w7.isLt; omega
    rw [BitVec.toNat_or, hlo, show (0x40000000#32 : BitVec 32).toNat = 2 ^ 30 from by decide]
    have hMod30 : w7.toNat % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : i < 30
    · have hne : decide (30 = i) = false := decide_eq_false (by omega)
      have hpow : 2 ^ 30 = (2 * 2 ^ (29 - i)) * 2 ^ i := by
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
      have h31 : w7.toNat % 2 ^ 31 = w7.toNat % 2 ^ 30 + (w7.toNat % 2 ^ 31 / 2 ^ 30) * 2 ^ 30 := by
        omega
      simp only [hne, Bool.or_false, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h1 : (w7.toNat % 2 ^ 31) / 2 ^ i =
          w7.toNat % 2 ^ 30 / 2 ^ i + w7.toNat % 2 ^ 31 / 2 ^ 30 * (2 * 2 ^ (29 - i)) := by
        conv => lhs; rw [h31]
        conv => lhs; arg 1; arg 2; arg 2; rw [hpow]
        rw [← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      have h2 : (w7.toNat % 2 ^ 30 + 2 ^ 30) / 2 ^ i =
          w7.toNat % 2 ^ 30 / 2 ^ i + 2 * 2 ^ (29 - i) := by
        conv => lhs; arg 1; arg 2; rw [hpow]
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      rw [h1, h2]
      have hcomm : w7.toNat % 2 ^ 31 / 2 ^ 30 * (2 * 2 ^ (29 - i)) =
          2 * (w7.toNat % 2 ^ 31 / 2 ^ 30 * 2 ^ (29 - i)) := by
        rw [Nat.mul_left_comm]
      rw [hcomm]
      simp only [Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    · by_cases heq : i = 30
      · subst heq
        have hdiv : (w7.toNat % 2 ^ 30 + 2 ^ 30) / 2 ^ 30 = 1 := by omega
        simp only [decide_true, Bool.or_true, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rfl
      · have hne : decide (30 = i) = false := decide_eq_false (by omega)
        have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [hne, Bool.or_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (by omega : w7.toNat % 2 ^ 31 < 2 ^ i),
          Nat.div_eq_of_lt (by omega : w7.toNat % 2 ^ 30 + 2 ^ 30 < 2 ^ i)]
  rw [hc0, hc7]
  let lo6 := w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat + 2 ^ 32 *
    (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * w6.toNat))))
  have hStep : ∀ {a b B : Nat}, a < 2 ^ 32 → b < B → a + 2 ^ 32 * b < 2 ^ 32 * B := by omega
  have hLo6Lt : lo6 < 2 ^ 192 := by
    have h5 := hStep w5.isLt w6.isLt; have h4 := hStep w4.isLt h5; have h3 := hStep w3.isLt h4
    have h2 := hStep w2.isLt h3; have h1 := hStep w1.isLt h2
    simpa only [lo6, ← Nat.pow_add] using h1
  have hFlat : ∀ a b : Nat,
      a + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat + 2 ^ 32 *
        (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat + 2 ^ 32 * b)))))) =
      a + 2 ^ 32 * lo6 + 2 ^ 224 * b := by
    intro a b
    have hM : ∀ c x y : Nat, c * (x + y) = c * x + c * y := Nat.mul_add
    simp only [lo6, hM, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.pow_add]
  rw [hFlat (w0.toNat / 8 * 8) (w7.toNat % 2 ^ 30 + 2 ^ 30), hFlat w0.toNat w7.toNat]
  have hw0 := w0.isLt
  have h254 : 2 ^ 224 * 2 ^ 30 = 2 ^ 254 := by rw [← Nat.pow_add]
  have hMod254 : (w0.toNat + 2 ^ 32 * lo6 + 2 ^ 224 * w7.toNat) % 2 ^ 254 =
      w0.toNat + 2 ^ 32 * lo6 + 2 ^ 224 * (w7.toNat % 2 ^ 30) := by
    have h7s : w7.toNat = w7.toNat % 2 ^ 30 + 2 ^ 30 * (w7.toNat / 2 ^ 30) := by omega
    have hLt254 : w0.toNat + 2 ^ 32 * lo6 + 2 ^ 224 * (w7.toNat % 2 ^ 30) < 2 ^ 254 := by
      have h1 : w0.toNat + 2 ^ 32 * lo6 < 2 ^ 224 := by
        have := hStep hw0 hLo6Lt; rw [← Nat.pow_add] at this; exact this
      have h2 : 2 ^ 224 * (w7.toNat % 2 ^ 30) + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 30 := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      rw [h254] at h2; omega
    conv => lhs; rw [h7s, Nat.mul_add (2 ^ 224), ← Nat.add_assoc, ← Nat.mul_assoc, h254]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLt254]
  rw [hMod254]
  have hDiv8 : (w0.toNat + 2 ^ 32 * lo6 + 2 ^ 224 * (w7.toNat % 2 ^ 30)) / 8 * 8 =
      w0.toNat / 8 * 8 + 2 ^ 32 * lo6 + 2 ^ 224 * (w7.toNat % 2 ^ 30) := by
    have h8_32 : 2 ^ 32 = 8 * 2 ^ 29 := by decide
    have h8_224 : 2 ^ 224 = 8 * 2 ^ 221 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    rw [h8_32, h8_224, Nat.mul_assoc 8, Nat.mul_assoc 8, Nat.add_assoc, ← Nat.mul_add 8,
      Nat.add_mul_div_left _ _ (by decide : 0 < 8)]
    grind
  rw [hDiv8, Nat.mul_add (2 ^ 224), h254, ← Nat.add_assoc]

theorem clearTopBitWords_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    let u7 := (w7 <<< 1).ushiftRight 1
    limbs32Val [w0, w1, w2, w3, w4, w5, w6, u7] =
      limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] % 2 ^ 255 := by
  dsimp only [limbs32Val]
  simp only [Nat.mul_zero, Nat.add_zero]
  have hu7 : ((w7 <<< 1).ushiftRight 1).toNat = w7.toNat % 2 ^ 31 := by
    have h1 : (w7 <<< 1).toNat = (w7.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
    have h2 : ((w7 <<< 1).ushiftRight 1).toNat = (w7 <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]; have := w7.isLt; omega
  rw [hu7]
  let lo7 := w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 *
    (w3.toNat + 2 ^ 32 * (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * w6.toNat)))))
  have hStep : ∀ {a b B : Nat}, a < 2 ^ 32 → b < B → a + 2 ^ 32 * b < 2 ^ 32 * B := by omega
  have hLo7Lt : lo7 < 2 ^ 224 := by
    have h6 := hStep w5.isLt w6.isLt; have h5 := hStep w4.isLt h6; have h4 := hStep w3.isLt h5
    have h3 := hStep w2.isLt h4; have h2 := hStep w1.isLt h3; have h1 := hStep w0.isLt h2
    simpa only [lo7, ← Nat.pow_add] using h1
  have hFlat : ∀ b : Nat,
      w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat + 2 ^ 32 *
        (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat + 2 ^ 32 * b)))))) =
      lo7 + 2 ^ 224 * b := by
    intro b
    have hM : ∀ c x y : Nat, c * (x + y) = c * x + c * y := Nat.mul_add
    simp only [lo7, hM, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.pow_add]
  rw [hFlat (w7.toNat % 2 ^ 31), hFlat w7.toNat]
  have h255 : 2 ^ 224 * 2 ^ 31 = 2 ^ 255 := by rw [← Nat.pow_add]
  have h7s : w7.toNat = w7.toNat % 2 ^ 31 + 2 ^ 31 * (w7.toNat / 2 ^ 31) := by omega
  have hLt255 : lo7 + 2 ^ 224 * (w7.toNat % 2 ^ 31) < 2 ^ 255 := by
    have h1 : 2 ^ 224 * (w7.toNat % 2 ^ 31) + 2 ^ 224 ≤ 2 ^ 224 * 2 ^ 31 := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [h255] at h1; omega
  conv => rhs; rw [h7s, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, h255]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLt255]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
