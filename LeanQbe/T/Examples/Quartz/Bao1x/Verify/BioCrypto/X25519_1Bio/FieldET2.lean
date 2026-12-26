/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# Fused Difference and `a24`-Accumulate `fe_e_t2` (`X25519_1Bio.FieldET2`)

Kernel-verified machine-code specification over `BioIsa.stepCore` (ZERO `Kraken` types in any
public signature) for `fe_e_t2` (`0x003c`): single-pass b30-centered pre-fold computation of
`E ≡ AA - BB (mod p25519)` and `t2 ≡ AA + 121665 * E (mod p25519)` for arbitrary 8-word
`< 2^256` inputs, supporting both in-place (`dst = src`) and disjoint 64-byte stack buffers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## Private BitVec & Arithmetic Lemmas -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  have hsum : n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem i64_0_w32 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
private theorem i64_1_w32 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := rfl
private theorem i64_4_w32 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
private theorem i64_7_w32 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := rfl
private theorem i64_19_w32 : (19 : Int64).toBitVec.setWidth 32 = 19#32 := rfl
private theorem i64_28_w32 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := rfl
private theorem i64_32_w32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := rfl
private theorem i64_60_w32 : (60 : Int64).toBitVec.setWidth 32 = 60#32 := rfl
private theorem i64_m1_w32 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := rfl
private theorem i64_1_nat : (1 : Int64).toBitVec.toNat = 1 := rfl
private theorem i64_31_nat : (31 : Int64).toBitVec.toNat = 31 := rfl
private theorem i64_lui80000 : ((524288 : Int64).toBitVec.setWidth 32) <<< 12 = 0x80000000#32 := rfl
private theorem i64_a24 :
    (((30 : Int64).toBitVec.setWidth 32) <<< 12) + (-1215 : Int64).toBitVec.setWidth 32 =
      121665#32 := rfl

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind
private theorem bv32_add_comm_const (a b c : BitVec 32) : a + b + c = a + c + b := by grind
private theorem bv32_p28_p32 (a : BitVec 32) : a + 28#32 + 32#32 = a + 60#32 := by grind
private theorem bv32_p32_p28 (a : BitVec 32) : a + 32#32 + 28#32 = a + 60#32 := by grind

private theorem v4_get0 {α : Type} (a b c d : α) : (Vec4.mk a b c d).get 0 = a := rfl
private theorem v4_set0 {α : Type} (a b c d v : α) : (Vec4.mk a b c d).set 0 v = Vec4.mk v b c d :=
  rfl

private theorem bv32_srli31_toNat (x : BitVec 32) :
    (x.ushiftRight 31).toNat = x.toNat / 2 ^ 31 := by
  simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv32_strip_top_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : ((x <<< 1).ushiftRight 1).toNat = (x <<< 1).toNat / 2 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [h2, h1]; omega

private theorem bv32_bit30_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 31).toNat = (x.toNat % 2 ^ 31) / 2 ^ 30 := by
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 32 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [bv32_srli31_toNat, h1]; omega

private theorem bv32_or_hi31_toNat (x : BitVec 32) :
    (0x80000000#32 ||| x).toNat = 2 ^ 31 + x.toNat % 2 ^ 31 := by
  have hx := x.isLt
  rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl]
  have h1 : 2 ^ 31 ||| x.toNat = 2 ^ 31 ||| (x.toNat % 2 ^ 31) := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : i < 31
    · simp [h, show 31 ≠ i by omega]
    · by_cases h31 : i = 31
      · subst h31; simp
      · have h2 : x.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow h2, show ¬(i < 31) by omega, show 31 ≠ i by omega]
  rw [h1]
  simpa [Nat.mul_one] using
    (Nat.two_pow_add_eq_or_of_lt (i := 31) (b := x.toNat % 2 ^ 31)
      (Nat.mod_lt x.toNat (by decide)) 1).symm

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

/-- Pre-fold subtraction top-limb identity for `fe_e_t2`. -/
private theorem et2_prefold_sub (a7 b7 : BitVec 32) :
    let brw : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let qE := (brw <<< 1) - d7.ushiftRight 31 + 1#32
    let s0 := qE * 19#32
    let gp := 0x80000000#32 ||| d7
    qE.toNat ≤ 3 ∧ s0.toNat = 19 * qE.toNat ∧ 2 ^ 31 ≤ gp.toNat ∧
    (gp.toNat : Int) - 2 ^ 31 * (qE.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) := by
  dsimp only
  have hbrw := bv32_sub_borrow_eq a7 b7
  have hd7 := (a7 - b7).isLt
  have hgp := bv32_or_hi31_toNat (a7 - b7)
  have hsr := bv32_srli31_toNat (a7 - b7)
  have hbrwLt : (if a7.ult b7 then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hsl : ((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1).toNat =
      2 * (if a7.ult b7 then (1#32 : BitVec 32) else 0#32).toNat := by
    split <;> decide
  have hsrLe : ((a7 - b7).ushiftRight 31).toNat ≤ 1 := by omega
  have hqE : (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32).toNat =
      2 * (if a7.ult b7 then (1#32 : BitVec 32) else 0#32).toNat + 1 -
        ((a7 - b7).ushiftRight 31).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, hsl, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
  have hs0 : ((((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32) * 19#32).toNat =
      19 * (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
        (a7 - b7).ushiftRight 31 + 1#32).toNat := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl, hqE]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨by omega, hs0, by omega, ?_⟩
  have hdiv : (a7 - b7).toNat =
      (a7 - b7).toNat % 2 ^ 31 + 2 ^ 31 * ((a7 - b7).toNat / 2 ^ 31) := by omega
  rw [hqE, hgp, hsr, ite_bv1_toNat]
  cases h : a7.ult b7 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hbrw ⊢ <;> omega

/-- Pre-fold b30-centered `t2` top-limb identity for `fe_e_t2`. -/
private theorem et2_prefold_t2 (a7 gp : BitVec 32) (hgp : 2 ^ 31 ≤ gp.toNat) :
    let prodLo := gp * 121665#32
    let prodHi := Kraken.RISCV.rvMulhu gp 121665#32
    let a4 := prodLo + a7
    let c0 : BitVec 32 := if a4.ult a7 then 1#32 else 0#32
    let top := ((prodHi + c0) <<< 1) + a4.ushiftRight 31
    let a4s := a4 <<< 1
    let negAddP := a4s.ushiftRight 31 + 0xffffffff#32
    let qT := top + negAddP
    let t0 := qT * 19#32
    let rem7 := a4s.ushiftRight 1 ||| (negAddP <<< 31)
    qT.toNat ≤ 243331 ∧ t0.toNat = 19 * qT.toNat ∧
    2 ^ 30 ≤ rem7.toNat ∧ rem7.toNat < 3 * 2 ^ 30 ∧
    rem7.toNat + 2 ^ 31 * qT.toNat = gp.toNat * 121665 + a7.toNat := by
  dsimp only
  have hmul := bv32_mul_mulhu_eq gp 121665#32
  rw [show (121665#32 : BitVec 32).toNat = 121665 from rfl] at hmul
  have hc0 := bv32_add_carry_eq (gp * 121665#32) a7
  have ha7 := a7.isLt
  have hgpLt := gp.isLt
  have hprodHiLt : (Kraken.RISCV.rvMulhu gp 121665#32).toNat < 121665 := by omega
  have hc0Le : (if (gp * 121665#32 + a7).ult a7 then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hhi : (Kraken.RISCV.rvMulhu gp 121665#32 +
      if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32).toNat =
      (Kraken.RISCV.rvMulhu gp 121665#32).toNat +
        (if (gp * 121665#32 + a7).ult a7 then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hcomb : (gp * 121665#32 + a7).toNat +
      2 ^ 32 * (Kraken.RISCV.rvMulhu gp 121665#32 +
        if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32).toNat =
      gp.toNat * 121665 + a7.toNat := by
    rw [hhi, ite_bv1_toNat]; omega
  have hhiLe : (Kraken.RISCV.rvMulhu gp 121665#32 +
      if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32).toNat ≤ 121665 := by omega
  have ha4Lt := (gp * 121665#32 + a7).isLt
  have hsrA4 := bv32_srli31_toNat (gp * 121665#32 + a7)
  have htop : (((Kraken.RISCV.rvMulhu gp 121665#32 +
      if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
      (gp * 121665#32 + a7).ushiftRight 31).toNat =
      2 * (Kraken.RISCV.rvMulhu gp 121665#32 +
        if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32).toNat +
        (gp * 121665#32 + a7).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsrA4]; omega
  have htopGe : 121665 ≤ (((Kraken.RISCV.rvMulhu gp 121665#32 +
      if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
      (gp * 121665#32 + a7).ushiftRight 31).toNat := by omega
  have htopLe : (((Kraken.RISCV.rvMulhu gp 121665#32 +
      if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
      (gp * 121665#32 + a7).ushiftRight 31).toNat ≤ 243331 := by omega
  have hstrip := bv32_strip_top_toNat (gp * 121665#32 + a7)
  have hb30 := bv32_bit30_toNat (gp * 121665#32 + a7)
  have hb30Cases : ((gp * 121665#32 + a7) <<< 1).ushiftRight 31 = 0#32 ∨
      ((gp * 121665#32 + a7) <<< 1).ushiftRight 31 = 1#32 := by
    have hlt2 : (((gp * 121665#32 + a7) <<< 1).ushiftRight 31).toNat < 2 := by
      rw [hb30]; have := Nat.mod_lt (gp * 121665#32 + a7).toNat (by decide : 0 < 2 ^ 31); omega
    by_cases h0 : (((gp * 121665#32 + a7) <<< 1).ushiftRight 31).toNat = 0
    · left; exact BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    · right; exact BitVec.eq_of_toNat_eq (by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega)
  rcases hb30Cases with hb0 | hb1
  · rw [hb0]
    have hloLt : (gp * 121665#32 + a7).toNat % 2 ^ 31 < 2 ^ 30 := by
      have h0 : (((gp * 121665#32 + a7) <<< 1).ushiftRight 31).toNat = 0 := by rw [hb0]; rfl
      omega
    have hneg : (0#32 : BitVec 32) + 0xffffffff#32 = 0xffffffff#32 := rfl
    have hshl : (0xffffffff#32 : BitVec 32) <<< 31 = 0x80000000#32 := rfl
    rw [hneg, hshl]
    have hor : (((gp * 121665#32 + a7) <<< 1).ushiftRight 1 ||| 0x80000000#32).toNat =
        2 ^ 31 + (gp * 121665#32 + a7).toNat % 2 ^ 31 := by
      rw [BitVec.or_comm, bv32_or_hi31_toNat, hstrip, Nat.mod_eq_of_lt (by omega)]
    have hqT : ((((Kraken.RISCV.rvMulhu gp 121665#32 +
        if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
        (gp * 121665#32 + a7).ushiftRight 31) + 0xffffffff#32).toNat =
        (((Kraken.RISCV.rvMulhu gp 121665#32 +
          if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
          (gp * 121665#32 + a7).ushiftRight 31).toNat - 1 := by
      rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl]; omega
    have ht0 : (((((Kraken.RISCV.rvMulhu gp 121665#32 +
        if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
        (gp * 121665#32 + a7).ushiftRight 31) + 0xffffffff#32) * 19#32).toNat =
        19 * ((((Kraken.RISCV.rvMulhu gp 121665#32 +
          if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
          (gp * 121665#32 + a7).ushiftRight 31) + 0xffffffff#32).toNat := by
      rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨by omega, ht0, by omega, by omega, by omega⟩
  · rw [hb1]
    have hloGe : 2 ^ 30 ≤ (gp * 121665#32 + a7).toNat % 2 ^ 31 := by
      have h1 : (((gp * 121665#32 + a7) <<< 1).ushiftRight 31).toNat = 1 := by rw [hb1]; rfl
      omega
    have hneg : (1#32 : BitVec 32) + 0xffffffff#32 = 0#32 := rfl
    have hshl : (0#32 : BitVec 32) <<< 31 = 0#32 := rfl
    rw [hneg, hshl, BitVec.add_zero, BitVec.or_zero]
    have ht0 : ((((Kraken.RISCV.rvMulhu gp 121665#32 +
        if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
        (gp * 121665#32 + a7).ushiftRight 31) * 19#32).toNat =
        19 * (((Kraken.RISCV.rvMulhu gp 121665#32 +
          if (gp * 121665#32 + a7).ult a7 then 1#32 else 0#32) <<< 1) +
          (gp * 121665#32 + a7).ushiftRight 31).toNat := by
      rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨by omega, ht0, by omega, by omega, by omega⟩

/-- Single-limb fused `E[i]` and `t2[i]` step identity for `.Let2_loop`. -/
private theorem et2_step_limb (ai bi s0i t0i : BitVec 32) :
    let b1 : BitVec 32 := if ai.ult s0i then 1#32 else 0#32
    let tmp := ai - s0i
    let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
    let ei := tmp - bi
    let s0n := b2 + b1
    let pLo := ei * 121665#32
    let pHi := Kraken.RISCV.rvMulhu ei 121665#32
    let a4 := pLo + t0i
    let c1 : BitVec 32 := if a4.ult t0i then 1#32 else 0#32
    let t2i := ai + a4
    let c2 : BitVec 32 := if t2i.ult a4 then 1#32 else 0#32
    let t0n := c2 + c1 + pHi
    s0n.toNat ≤ 2 ∧ t0n.toNat ≤ 121666 ∧
    (ei.toNat : Int) =
      (ai.toNat : Int) - (bi.toNat : Int) - (s0i.toNat : Int) + 2 ^ 32 * (s0n.toNat : Int) ∧
    t2i.toNat + 2 ^ 32 * t0n.toNat = ai.toNat + 121665 * ei.toNat + t0i.toNat := by
  dsimp only
  have hb1 := bv32_sub_borrow_eq ai s0i
  have hb2 := bv32_sub_borrow_eq (ai - s0i) bi
  have hb1Le : (if ai.ult s0i then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by split <;> decide
  have hb2Le : (if (ai - s0i).ult bi then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hs0n : ((if (ai - s0i).ult bi then 1#32 else 0#32) +
      if ai.ult s0i then 1#32 else 0#32).toNat =
      (if (ai - s0i).ult bi then (1#32 : BitVec 32) else 0#32).toNat +
        (if ai.ult s0i then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hmul := bv32_mul_mulhu_eq (ai - s0i - bi) 121665#32
  rw [show (121665#32 : BitVec 32).toNat = 121665 from rfl] at hmul
  have heiLt := (ai - s0i - bi).isLt
  have hpHiLt : (Kraken.RISCV.rvMulhu (ai - s0i - bi) 121665#32).toNat < 121665 := by omega
  have hc1 := bv32_add_carry_eq ((ai - s0i - bi) * 121665#32) t0i
  have hc2 := bv32_add_carry_eq ai ((ai - s0i - bi) * 121665#32 + t0i)
  have hc1Le : (if ((ai - s0i - bi) * 121665#32 + t0i).ult t0i then
      (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by split <;> decide
  have hc2Le : (if (ai + ((ai - s0i - bi) * 121665#32 + t0i)).ult
      ((ai - s0i - bi) * 121665#32 + t0i) then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  have ht0n : ((if (ai + ((ai - s0i - bi) * 121665#32 + t0i)).ult
        ((ai - s0i - bi) * 121665#32 + t0i) then 1#32 else 0#32) +
      (if ((ai - s0i - bi) * 121665#32 + t0i).ult t0i then 1#32 else 0#32) +
      Kraken.RISCV.rvMulhu (ai - s0i - bi) 121665#32).toNat =
      (if (ai + ((ai - s0i - bi) * 121665#32 + t0i)).ult
          ((ai - s0i - bi) * 121665#32 + t0i) then (1#32 : BitVec 32) else 0#32).toNat +
      (if ((ai - s0i - bi) * 121665#32 + t0i).ult t0i then (1#32 : BitVec 32) else 0#32).toNat +
      (Kraken.RISCV.rvMulhu (ai - s0i - bi) 121665#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hs0n, ite_bv1_toNat, ite_bv1_toNat]
    cases h1 : ai.ult s0i <;> cases h2 : (ai - s0i).ult bi <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hb1 hb2 ⊢ <;> omega
  · rw [ht0n, ite_bv1_toNat, ite_bv1_toNat]
    have hcomm : (ai - s0i - bi).toNat * 121665 = 121665 * (ai - s0i - bi).toNat := Nat.mul_comm _ _
    omega

/-! ## Decoded Straight-Line Blocks for `fe_e_t2` (`0x003c..0x00e2`) -/

private noncomputable def et2Pro1Ops : List (Nat × MiniOp × Nat) :=
  [(60, .lw .x13 .x11 28, 2), (62, .lw .x14 .x11 60, 2),
   (64, .bin .sltu .x8 .x13 .x14, 4), (68, .bin .sub .x15 .x13 .x14, 4),
   (72, .imm .srli .x9 .x15 31, 4), (76, .imm .slli .x8 .x8 1, 2),
   (78, .bin .sub .x8 .x8 .x9, 2), (80, .imm .addi .x8 .x8 1, 2)]

private noncomputable def et2Pro2Ops : List (Nat × MiniOp × Nat) :=
  [(82, .imm .addi .x9 .x0 19, 2), (84, .bin .mul .x8 .x8 .x9, 4),
   (88, .imm .lui .x3 .x0 524288, 4), (92, .bin .or .x3 .x3 .x15, 4),
   (96, .imm .lui .x26 .x0 30, 2), (98, .imm .addi .x12 .x0 7, 2),
   (100, .imm .addi .x26 .x26 (-1215), 4), (104, .bin .mul .x14 .x3 .x26, 4)]

private noncomputable def et2Pro3Ops : List (Nat × MiniOp × Nat) :=
  [(108, .bin .mulhu .x5 .x3 .x26, 4), (112, .bin .add .x14 .x14 .x13, 4),
   (116, .bin .sltu .x15 .x14 .x13, 4), (120, .bin .add .x5 .x5 .x15, 2),
   (122, .imm .slli .x5 .x5 1, 2), (124, .imm .srli .x15 .x14 31, 4),
   (128, .bin .add .x5 .x5 .x15, 2), (130, .imm .slli .x14 .x14 1, 2)]

private noncomputable def et2Pro4Ops : List (Nat × MiniOp × Nat) :=
  [(132, .imm .srli .x15 .x14 31, 4), (136, .imm .addi .x15 .x15 (-1), 2),
   (138, .bin .add .x5 .x5 .x15, 2), (140, .bin .mul .x5 .x5 .x9, 4),
   (144, .imm .srli .x14 .x14 1, 2), (146, .imm .slli .x15 .x15 31, 2),
   (148, .bin .or .x14 .x14 .x15, 2), (150, .bin .add .x4 .x0 .x14, 2)]

private noncomputable def et2Loop1Ops : List (Nat × MiniOp × Nat) :=
  [(152, .lw .x13 .x11 0, 2), (154, .lw .x14 .x11 32, 2),
   (156, .bin .sltu .x9 .x13 .x8, 4), (160, .bin .sub .x15 .x13 .x8, 4),
   (164, .bin .sltu .x8 .x15 .x14, 4), (168, .bin .sub .x15 .x15 .x14, 2),
   (170, .sw .x15 .x10 32, 2)]

private noncomputable def et2Loop2Ops : List (Nat × MiniOp × Nat) :=
  [(172, .bin .mul .x14 .x15 .x26, 4), (176, .bin .mulhu .x15 .x15 .x26, 4),
   (180, .bin .add .x8 .x8 .x9, 2), (182, .bin .add .x14 .x14 .x5, 2),
   (184, .bin .sltu .x7 .x14 .x5, 4), (188, .bin .add .x13 .x13 .x14, 2),
   (190, .sw .x13 .x10 0, 2)]

private noncomputable def et2Loop3Ops : List (Nat × MiniOp × Nat) :=
  [(192, .bin .sltu .x5 .x13 .x14, 4), (196, .bin .add .x5 .x5 .x7, 2),
   (198, .bin .add .x5 .x5 .x15, 2), (200, .imm .addi .x10 .x10 4, 2),
   (202, .imm .addi .x11 .x11 4, 2), (204, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def et2EpiOps : List (Nat × MiniOp × Nat) :=
  [(208, .bin .add .x13 .x0 .x3, 2), (210, .bin .sub .x13 .x13 .x8, 2),
   (212, .bin .mul .x8 .x8 .x26, 4), (216, .sw .x13 .x10 32, 2),
   (218, .bin .add .x14 .x0 .x4, 2), (220, .bin .add .x14 .x14 .x5, 2),
   (222, .bin .sub .x14 .x14 .x8, 2), (224, .sw .x14 .x10 0, 2)]

private theorem et2Pro1_dec : decodeSLBlock 0x3c 8 = some et2Pro1Ops := by decide
private theorem et2Pro2_dec : decodeSLBlock 0x52 8 = some et2Pro2Ops := by decide
private theorem et2Pro3_dec : decodeSLBlock 0x6c 8 = some et2Pro3Ops := by decide
private theorem et2Pro4_dec : decodeSLBlock 0x84 8 = some et2Pro4Ops := by decide
private theorem et2Loop1_dec : decodeSLBlock 0x98 7 = some et2Loop1Ops := by decide
private theorem et2Loop2_dec : decodeSLBlock 0xac 7 = some et2Loop2Ops := by decide
private theorem et2Loop3_dec : decodeSLBlock 0xc0 6 = some et2Loop3Ops := by decide
private theorem et2Epi_dec : decodeSLBlock 0xd0 8 = some et2EpiOps := by decide

private theorem et2_step_pres (im : Imem) (oa ia t2W eW : BitVec 32) (j : Nat)
    (hoLo : 0x0F10 ≤ oa.toNat) (hoHi : oa.toNat + 36 ≤ 0x1000) (hoAl : oa.toNat % 4 = 0)
    (hiHi : ia.toNat + 4 * j + 32 ≤ 0x1000) (hiAl : ia.toNat % 4 = 0)
    (hsep : (oa + 4#32 = ia ∧ 4 * j ≤ 28) ∨ oa.toNat + 36 ≤ ia.toNat ∨
      ia.toNat + 32 + 4 * j ≤ oa.toNat) :
    let im' := (im.writeWord ((oa + 32#32).extractLsb' 2 10) eW).writeWord (oa.extractLsb' 2 10) t2W
    readWords im' ia j = readWords im ia j ∧
    readWords im' (ia + 32#32) j = readWords im (ia + 32#32) j := by
  have ho32 : (oa + 32#32).toNat = oa.toNat + 32 := addr_add_toNat (by omega)
  have hi32 : (ia + 32#32).toNat = ia.toNat + 32 := addr_add_toNat (by omega)
  have hidx0 : (oa.extractLsb' 2 10).toNat = oa.toNat / 4 := addr_wordIdx_toNat (by omega)
  have hidx8 : ((oa + 32#32).extractLsb' 2 10).toNat = oa.toNat / 4 + 8 := by
    rw [addr_wordIdx_toNat (by omega), ho32]; omega
  have hag0 : imemAgreeOutside im (im.writeWord ((oa + 32#32).extractLsb' 2 10) eW)
      (oa.toNat / 4 + 8) (oa.toNat / 4 + 9) := imemAgreeOutside_writeWord (by omega) (by omega) _
  have hag1 : imemAgreeOutside (im.writeWord ((oa + 32#32).extractLsb' 2 10) eW)
      ((im.writeWord ((oa + 32#32).extractLsb' 2 10) eW).writeWord (oa.extractLsb' 2 10) t2W)
      (oa.toNat / 4) (oa.toNat / 4 + 1) := imemAgreeOutside_writeWord (by omega) (by omega) _
  rcases hsep with ⟨heq4, hj28⟩ | hlt | hgt
  · have hiaEq : ia.toNat = oa.toNat + 4 := by
      rw [← heq4]; exact addr_add_toNat (by omega)
    constructor
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) hiAl (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) hiAl (Or.inl (by omega))]
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) (by omega) (Or.inr (by omega))]
  · constructor
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) hiAl (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) hiAl (Or.inr (by omega))]
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inr (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) (by omega) (Or.inr (by omega))]
  · constructor
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) hiAl (Or.inl (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) hiAl (Or.inl (by omega))]
    · rw [readWords_eq_of_agreeOutside hag1 (by omega) (by omega) (Or.inl (by omega)),
          readWords_eq_of_agreeOutside hag0 (by omega) (by omega) (Or.inl (by omega))]

/-! ## Single-Iteration Helper & Loop Helper for `.Let2_loop` (`0x0098..0x00ce`) -/

@[expose] public section

def et2IterPCs : List (BitVec 32) :=
  [0x0098#32, 0x009a#32, 0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32, 0x00aa#32,
   0x00ac#32, 0x00b0#32, 0x00b4#32, 0x00b6#32, 0x00b8#32, 0x00bc#32, 0x00be#32,
   0x00c0#32, 0x00c4#32, 0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32, 0x00ce#32]

def et2LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => et2IterPCs ++ et2LoopPCs k

def feET2PCs : List (BitVec 32) :=
  [0x003c#32, 0x003e#32, 0x0040#32, 0x0044#32, 0x0048#32, 0x004c#32, 0x004e#32, 0x0050#32,
   0x0052#32, 0x0054#32, 0x0058#32, 0x005c#32, 0x0060#32, 0x0062#32, 0x0064#32, 0x0068#32,
   0x006c#32, 0x0070#32, 0x0074#32, 0x0078#32, 0x007a#32, 0x007c#32, 0x0080#32, 0x0082#32,
   0x0084#32, 0x0088#32, 0x008a#32, 0x008c#32, 0x0090#32, 0x0092#32, 0x0094#32, 0x0096#32] ++
  et2LoopPCs 7 ++
  [0x00d0#32, 0x00d2#32, 0x00d4#32, 0x00d8#32, 0x00da#32, 0x00dc#32, 0x00de#32, 0x00e0#32,
   0x00e2#32]

end

private theorem et2_loop_body {fs gp ev fe im0 im1 im2 im3 emem flt irq}
    {x1 x2 gpV tpV t0 x6 x7 s0 x9 oa ia x12 x13 x14 x15 em}
    (hload : x25519Loaded ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩)
    (hoLo : 0x0F10 ≤ oa.toNat) (hoHi : oa.toNat + 36 ≤ 0x1000) (hoAl : oa.toNat % 4 = 0)
    (hiHi : ia.toNat + 36 ≤ 0x1000) (hiAl : ia.toNat % 4 = 0) :
    let ai := im0.readWord (ia.extractLsb' 2 10)
    let bi := im0.readWord ((ia + 32#32).extractLsb' 2 10)
    let b1 : BitVec 32 := if ai.ult s0 then 1#32 else 0#32
    let tmp := ai - s0
    let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
    let ei := tmp - bi
    let s0n := b2 + b1
    let pLo := ei * 121665#32
    let pHi := Kraken.RISCV.rvMulhu ei 121665#32
    let a4 := pLo + t0
    let c1 : BitVec 32 := if a4.ult t0 then 1#32 else 0#32
    let t2i := ai + a4
    let c2 : BitVec 32 := if t2i.ult a4 then 1#32 else 0#32
    let t0n := c2 + c1 + pHi
    let im1' := (im0.writeWord ((oa +
      32#32).extractLsb' 2 10) ei).writeWord (oa.extractLsb' 2 10) t2i
    ∃ c',
      BioExecPCs
        [0x0098#32, 0x009a#32, 0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32, 0x00aa#32,
         0x00ac#32, 0x00b0#32, 0x00b4#32, 0x00b6#32, 0x00b8#32, 0x00bc#32, 0x00be#32,
         0x00c0#32, 0x00c4#32, 0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32]
        ⟨0x0098#32, ⟨x1, x2, gpV, tpV, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩,
          121665#32, em, false, none⟩
        ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        c' ⟨fs, gp, ev, fe, ⟨im1', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      x25519Loaded ⟨fs, gp, ev, fe, ⟨im1', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      BioFullFrame ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
        ⟨fs, gp, ev, fe, ⟨im1', im1, im2, im3⟩, emem, flt, irq⟩ ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x00ce#32 ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = x2 ∧ c'.regs.X3 = gpV ∧ c'.regs.X4 = tpV ∧
      c'.regs.X5 = t0n ∧ c'.regs.X8 = s0n ∧
      c'.regs.X10 = oa + 4#32 ∧ c'.regs.X11 = ia + 4#32 ∧ c'.regs.X12 = x12 + 0xffffffff#32 ∧
      c'.gpioMask = 121665#32 ∧ c'.eventMask = em := by
  have ho32 : (oa + 32#32).toNat = oa.toNat + 32 := addr_add_toNat (by omega)
  have hi32 : (ia + 32#32).toNat = ia.toNat + 32 := addr_add_toNat (by omega)
  let cIn : BioCoreState :=
    ⟨0x0098#32, ⟨x1, x2, gpV, tpV, t0, x6, x7, s0, x9, oa, ia, x12, x13, x14, x15⟩,
      121665#32, em, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre1 : SLBlockPre et2Loop1Ops cIn shIn := by
    dsimp only [cIn, shIn, et2Loop1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_0_w32, i64_32_w32, BitVec.add_zero]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
      ⟨by omega, by omega, by omega⟩, trivial⟩
  obtain ⟨hex1, hld1, hfr1, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x0098 et2Loop1Ops cIn shIn et2Loop1_dec hload rfl rfl rfl hpre1
  dsimp only [cIn, shIn, et2Loop1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex1 hld1 hfr1
  simp only [v4_get0, v4_set0, i64_0_w32, i64_32_w32, BitVec.add_zero] at hex1 hld1 hfr1
  have hpc1 : ((0x0098#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32) =
    0x00ac#32 := rfl
  rw [hpc1] at hex1
  let ai := im0.readWord (ia.extractLsb' 2 10)
  let bi := im0.readWord ((ia + 32#32).extractLsb' 2 10)
  let b1 : BitVec 32 := if ai.ult s0 then 1#32 else 0#32
  let tmp := ai - s0
  let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
  let ei := tmp - bi
  let imA := im0.writeWord ((oa + 32#32).extractLsb' 2 10) ei
  let c1 : BioCoreState :=
    ⟨0x00ac#32, ⟨x1, x2, gpV, tpV, t0, x6, x7, b2, b1, oa, ia, x12, ai, bi, ei⟩,
      121665#32, em, false, none⟩
  let sh1 : BioSharedState := ⟨fs, gp, ev, fe, ⟨imA, im1, im2, im3⟩, emem, flt, irq⟩
  have hpre2 : SLBlockPre et2Loop2Ops c1 sh1 := by
    dsimp only [c1, sh1, et2Loop2Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_0_w32, BitVec.add_zero]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨by omega, by omega, by omega⟩, trivial⟩
  obtain ⟨hex2, hld2, hfr2, _, _⟩ :=
    bioExecPCs_of_slBlock 7 0x00ac et2Loop2Ops c1 sh1 et2Loop2_dec hld1 rfl rfl rfl hpre2
  dsimp only [c1, sh1, et2Loop2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex2 hld2 hfr2
  simp only [v4_get0, v4_set0, i64_0_w32, BitVec.add_zero] at hex2 hld2 hfr2
  have hpc2 : ((0x00ac#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) =
    0x00c0#32 := rfl
  rw [hpc2] at hex2
  let s0n := b2 + b1
  let pLo := ei * 121665#32
  let pHi := Kraken.RISCV.rvMulhu ei 121665#32
  let a4 := pLo + t0
  let c1b : BitVec 32 := if a4.ult t0 then 1#32 else 0#32
  let t2i := ai + a4
  let imB := imA.writeWord (oa.extractLsb' 2 10) t2i
  let c2 : BioCoreState :=
    ⟨0x00c0#32, ⟨x1, x2, gpV, tpV, t0, x6, c1b, s0n, b1, oa, ia, x12, t2i, a4, pHi⟩,
      121665#32, em, false, none⟩
  let sh2 : BioSharedState := ⟨fs, gp, ev, fe, ⟨imB, im1, im2, im3⟩, emem, flt, irq⟩
  obtain ⟨hex3, hld3, hfr3, _, _⟩ :=
    bioExecPCs_of_slBlock 6 0x00c0 et2Loop3Ops c2 sh2 et2Loop3_dec hld2 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [c2, sh2, et2Loop3Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hex3 hld3 hfr3
  simp only [i64_4_w32, i64_m1_w32] at hex3 hld3 hfr3
  have hpc3 : ((0x00c0#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) = 0x00ce#32 := rfl
  rw [hpc3] at hex3
  exact ⟨_, (hex1.trans hex2).trans hex3, hld3, ⟨rfl, (hfr1.trans hfr2).trans hfr3⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem et2_loop_aux (k : Nat) (oa ia t0in s0in gpV tpV : BitVec 32)
    (ck : BioCoreState) (shk : BioSharedState)
    (hk0 : 0 < k) (hk7 : k ≤ 7)
    (hload : x25519Loaded shk) (hnt : ck.trapped = false) (hnp : ck.pendingWb = none)
    (hpc : ck.pc = 0x0098#32) (hgp : ck.regs.X3 = gpV) (htp : ck.regs.X4 = tpV)
    (ht0 : ck.regs.X5 = t0in) (hs0 : ck.regs.X8 = s0in)
    (ha0 : ck.regs.X10 = oa) (ha1 : ck.regs.X11 = ia) (ha2 : ck.regs.X12 = BitVec.ofNat 32 k)
    (hgm : ck.gpioMask = 121665#32)
    (hoLo : 0x0F10 ≤ oa.toNat) (hoHi : oa.toNat + 4 * k + 32 ≤ 0x1000) (hoAl : oa.toNat % 4 = 0)
    (hiHi : ia.toNat + 4 * k + 32 ≤ 0x1000) (hiAl : ia.toNat % 4 = 0)
    (hsep : oa = ia ∨ oa.toNat + 4 * k + 32 ≤ ia.toNat ∨ ia.toNat + 4 * k + 32 ≤ oa.toNat) :
    ∃ (c1 : BioCoreState) (sh1 : BioSharedState) (t0out s0out : BitVec 32),
      BioExecPCs (et2LoopPCs k) ck shk c1 sh1 ∧
      x25519Loaded sh1 ∧ BioFullFrame shk sh1 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ c1.pc = 0x00d0#32 ∧
      c1.regs.X1 = ck.regs.X1 ∧ c1.regs.X2 = ck.regs.X2 ∧
      c1.regs.X3 = gpV ∧ c1.regs.X4 = tpV ∧ c1.regs.X5 = t0out ∧ c1.regs.X8 = s0out ∧
      c1.regs.X10 = oa + BitVec.ofNat 32 (4 * k) ∧
      c1.gpioMask = 121665#32 ∧ c1.eventMask = ck.eventMask ∧
      (∀ idx : BitVec 10,
        (idx.toNat < oa.toNat / 4 ∨ oa.toNat / 4 + k ≤ idx.toNat) →
        (idx.toNat < oa.toNat / 4 + 8 ∨ oa.toNat / 4 + 8 + k ≤ idx.toNat) →
        (sh1.imems.get 0).readWord idx = (shk.imems.get 0).readWord idx) ∧
      s0out.toNat ≤ 2 ∧ t0out.toNat ≤ 121666 ∧
      (limbs32Val (readWords (sh1.imems.get 0) (oa + 32#32) k) : Int) =
        (limbs32Val (readWords (shk.imems.get 0) ia k) : Int) -
        (limbs32Val (readWords (shk.imems.get 0) (ia + 32#32) k) : Int) -
        (s0in.toNat : Int) + (2 ^ (32 * k) : Int) * (s0out.toNat : Int) ∧
      limbs32Val (readWords (sh1.imems.get 0) oa k) + 2 ^ (32 * k) * t0out.toNat =
        limbs32Val (readWords (shk.imems.get 0) ia k) +
        121665 * limbs32Val (readWords (sh1.imems.get 0) (oa + 32#32) k) + t0in.toNat := by
  induction k generalizing oa ia t0in s0in ck shk with
  | zero => omega
  | succ m ih =>
    rcases ck with ⟨pc', ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩, gm',
      em', tr', pw'⟩
    rcases shk with ⟨fs', gp', ev', fe', ⟨jm0, jm1, jm2, jm3⟩, emem', flt', irq'⟩
    dsimp only at hnt hnp hpc hgp htp ht0 hs0 ha0 ha1 ha2 hgm
    subst tr'; subst pw'; subst pc'; subst y3; subst y4; subst y5; subst y8; subst y10; subst y11;
      subst y12; subst gm'
    obtain ⟨cB, hexB, hldB, hfrB, hntB, hnpB, hpcB, hraB, hspB, hgpB, htpB, ht0B, hs0B,
      ha0B, ha1B, ha2B, hgmB, hemB⟩ :=
      et2_loop_body (x1 := y1) (x2 := y2) (gpV := gpV) (tpV := tpV) (t0 := t0in) (x6 := y6)
        (x7 := y7) (s0 := s0in) (x9 := y9) (oa := oa) (ia := ia) (x12 := BitVec.ofNat 32 (m + 1))
        (x13 := y13) (x14 := y14) (x15 := y15) (em := em')
        hload hoLo (by omega) hoAl (by omega) hiAl
    let ai := jm0.readWord (ia.extractLsb' 2 10)
    let bi := jm0.readWord ((ia + 32#32).extractLsb' 2 10)
    let b1 : BitVec 32 := if ai.ult s0in then 1#32 else 0#32
    let tmp := ai - s0in
    let b2 : BitVec 32 := if tmp.ult bi then 1#32 else 0#32
    let ei := tmp - bi
    let s0n := b2 + b1
    let pLo := ei * 121665#32
    let pHi := Kraken.RISCV.rvMulhu ei 121665#32
    let a4 := pLo + t0in
    let c1b : BitVec 32 := if a4.ult t0in then 1#32 else 0#32
    let t2i := ai + a4
    let c2b : BitVec 32 := if t2i.ult a4 then 1#32 else 0#32
    let t0n := c2b + c1b + pHi
    let imB := (jm0.writeWord ((oa +
      32#32).extractLsb' 2 10) ei).writeWord (oa.extractLsb' 2 10) t2i
    let shB : BioSharedState := ⟨fs', gp', ev', fe', ⟨imB, jm1, jm2, jm3⟩, emem', flt', irq'⟩
    have hArith := et2_step_limb ai bi s0in t0in
    rcases cB with ⟨pcB, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, gmB,
      emB, trB, pwB⟩
    dsimp only at hntB hnpB hpcB hraB hspB hgpB htpB ht0B hs0B ha0B ha1B ha2B hgmB hemB
    subst trB; subst pwB; subst pcB; subst z1; subst z2; subst z3; subst z4; subst z5; subst z8
    subst z10; subst z11; subst z12; subst gmB; subst emB
    have hm1 : BitVec.ofNat 32 (m + 1) + 0xffffffff#32 = BitVec.ofNat 32 m :=
      bv32_sub_one_eq_ofNat (by omega) (by omega)
    rw [hm1] at hexB
    have hexIter := hexB.trans (bioExecPCs_branch_tgt 0x00ce 1 .x12 .x0 (-54) 2 0x0098#32 0x00d0#32
      (by decide) (by decide) (by decide) hldB rfl rfl rfl)
    dsimp only [getSReg, BioRegs.get] at hexIter
    have ho32To : (oa + 32#32).toNat = oa.toNat + 32 := addr_add_toNat (by omega)
    let idx0 := oa.extractLsb' 2 10
    let idx8 := (oa + 32#32).extractLsb' 2 10
    have hi0N : idx0.toNat = oa.toNat / 4 := addr_wordIdx_toNat (by omega)
    have hi8N : idx8.toNat = oa.toNat / 4 + 8 := by
      rw [addr_wordIdx_toNat (by omega), ho32To]
      omega
    have hne08 : idx0 ≠ idx8 := fun h => by have := congrArg BitVec.toNat h; omega
    have hfrB' : ∀ idx : BitVec 10, idx ≠ idx0 → idx ≠ idx8 → imB.readWord idx = jm0.readWord idx :=
      fun idx h0 h8 => by
        rw [WordMem.readWord_writeWord_ne _ h0.symm, WordMem.readWord_writeWord_ne _ h8.symm]
    have hrd0 : imB.readWord idx0 = t2i := WordMem.readWord_writeWord_same _ _ _
    have hrd8 : imB.readWord idx8 = ei := by
      rw [WordMem.readWord_writeWord_ne _ hne08, WordMem.readWord_writeWord_same]
    cases m with
    | zero =>
      have htk : (BitVec.ofNat 32 0 != 0#32) = false := rfl
      simp only [htk, Bool.false_eq_true, ↓reduceIte] at hexIter
      have hpcFin : [0x0098#32, 0x009a#32, 0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32, 0x00aa#32,
          0x00ac#32, 0x00b0#32, 0x00b4#32, 0x00b6#32, 0x00b8#32, 0x00bc#32, 0x00be#32,
          0x00c0#32, 0x00c4#32, 0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32] ++ [0x00ce#32] =
          et2LoopPCs 1 := rfl
      rw [hpcFin] at hexIter
      refine ⟨_, shB, t0n, s0n, hexIter, hldB, hfrB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl,
        fun idx h1 h2 => hfrB' idx (fun h => by subst h; omega) (fun h => by subst h; omega),
        hArith.1, hArith.2.1, ?_, ?_⟩
      · change (limbs32Val (readWords imB (oa + 32#32) 1) : Int) =
          (limbs32Val (readWords jm0 ia 1) : Int) -
            (limbs32Val (readWords jm0 (ia + 32#32) 1) : Int) -
          (s0in.toNat : Int) + (2 ^ 32 : Int) * (s0n.toNat : Int)
        simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero]
        rw [show imB.readWord ((oa + 32#32).extractLsb' 2 10) = ei from hrd8]
        exact hArith.2.2.1
      · change limbs32Val (readWords imB oa 1) + 2 ^ 32 * t0n.toNat =
          limbs32Val (readWords jm0 ia 1) + 121665 * limbs32Val (readWords imB (oa + 32#32) 1) +
            t0in.toNat
        simp only [readWords, limbs32Val, Nat.mul_zero, Nat.add_zero]
        rw [show imB.readWord (oa.extractLsb' 2 10) = t2i from hrd0,
            show imB.readWord ((oa + 32#32).extractLsb' 2 10) = ei from hrd8]
        exact hArith.2.2.2
    | succ m' =>
      have htk : (BitVec.ofNat 32 (m' + 1) != 0#32) = true :=
        bv32_ofNat_bne_zero (by omega) (by omega)
      simp only [htk, ↓reduceIte] at hexIter
      have ho4To : (oa + 4#32).toNat = oa.toNat + 4 := addr_add_toNat (by omega)
      have hi4To : (ia + 4#32).toNat = ia.toNat + 4 := addr_add_toNat (by omega)
      let cNext : BioCoreState :=
        ⟨0x0098#32, ⟨y1, y2, gpV, tpV, t0n, z6, z7, s0n, z9, oa + 4#32, ia + 4#32,
          BitVec.ofNat 32 (m' + 1), z13, z14, z15⟩, 121665#32, em', false, none⟩
      obtain ⟨cR, shR, t0R, s0R, hexR, hldR, hfrR, hntR, hnpR, hpcR, hraR, hspR, hgpR, htpR,
        ht0R, hs0R, ha0R, hgmR, hemR, hagR, hs0LeR, ht0LeR, hER, hTR⟩ :=
        ih (oa + 4#32) (ia + 4#32) t0n s0n cNext shB (by omega) (by omega) hldB
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rcases hsep with rfl | hlt | hgt
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega)))
      have hpres := et2_step_pres jm0 oa (ia + 4#32) t2i ei (m' + 1) hoLo (by omega) hoAl
        (by omega) (by omega)
        (by rcases hsep with rfl | hlt | hgt
            · exact Or.inl ⟨rfl, by omega⟩
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega)))
      have hagR' : ∀ idx : BitVec 10,
          (idx.toNat < oa.toNat / 4 + 1 ∨ oa.toNat / 4 + (m' + 2) ≤ idx.toNat) →
          (idx.toNat < oa.toNat / 4 + 9 ∨ oa.toNat / 4 + 8 + (m' + 2) ≤ idx.toNat) →
          (shR.imems.get 0).readWord idx = imB.readWord idx := fun idx h1 h2 =>
        hagR idx (by omega) (by omega)
      have ha0Eq : oa + 4#32 + BitVec.ofNat 32 (4 * (m' + 1)) =
          oa + BitVec.ofNat 32 (4 * (m' + 2)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      have hexAll := hexIter.trans hexR
      have hpcCat : ([0x0098#32, 0x009a#32, 0x009c#32, 0x00a0#32, 0x00a4#32, 0x00a8#32, 0x00aa#32,
          0x00ac#32, 0x00b0#32, 0x00b4#32, 0x00b6#32, 0x00b8#32, 0x00bc#32, 0x00be#32,
          0x00c0#32, 0x00c4#32, 0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32] ++ [0x00ce#32]) ++
          et2LoopPCs (m' + 1) = et2LoopPCs (m' + 2) := rfl
      rw [hpcCat] at hexAll
      refine ⟨cR, shR, t0R, s0R, hexAll, hldR, hfrB.trans hfrR, hntR, hnpR, hpcR,
        hraR, hspR, hgpR, htpR, ht0R, hs0R, ha0R.trans ha0Eq, hgmR, hemR, ?_, hs0LeR, ht0LeR, ?_,
          ?_⟩
      · intro idx h1 h2
        rw [hagR' idx (by omega) (by omega)]
        exact hfrB' idx (fun h => by subst h; omega) (fun h => by subst h; omega)
      · have hoa32p4 : oa + 32#32 + 4#32 = oa + 4#32 + 32#32 := bv32_add_comm_const oa 32#32 4#32
        have hia32p4 : ia + 32#32 + 4#32 = ia + 4#32 + 32#32 := bv32_add_comm_const ia 32#32 4#32
        change (limbs32Val (readWords (shR.imems.get 0) (oa + 32#32) (m' + 2)) : Int) =
          (limbs32Val (readWords jm0 ia (m' + 2)) : Int) -
          (limbs32Val (readWords jm0 (ia + 32#32) (m' + 2)) : Int) -
          (s0in.toNat : Int) + (2 ^ (32 * (m' + 2)) : Int) * (s0R.toNat : Int)
        have hsp1 : readWords (shR.imems.get 0) (oa + 32#32) (m' + 2) =
            (shR.imems.get 0).readWord idx8 ::
              readWords (shR.imems.get 0) (oa + 4#32 + 32#32) (m' + 1) := by
          change (shR.imems.get 0).readWord idx8 ::
            readWords (shR.imems.get 0) (oa + 32#32 + 4#32) (m' + 1) = _
          rw [hoa32p4]
        have hsp2 : readWords jm0 ia (m' + 2) =
            ai :: readWords jm0 (ia + 4#32) (m' + 1) := rfl
        have hsp3 : readWords jm0 (ia + 32#32) (m' + 2) =
            bi :: readWords jm0 (ia + 4#32 + 32#32) (m' + 1) := by
          change bi :: readWords jm0 (ia + 32#32 + 4#32) (m' + 1) = _
          rw [hia32p4]
        rw [hsp1, hsp2, hsp3, hagR' idx8 (by omega) (by omega), hrd8]
        simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        change (limbs32Val (readWords (shR.imems.get 0) (oa + 4#32 + 32#32) (m' + 1)) : Int) =
          (limbs32Val (readWords imB (ia + 4#32) (m' + 1)) : Int) -
          (limbs32Val (readWords imB (ia + 4#32 + 32#32) (m' + 1)) : Int) -
          (s0n.toNat : Int) + (2 ^ (32 * (m' + 1)) : Int) * (s0R.toNat : Int) at hER
        rw [hpres.1, hpres.2] at hER
        have hpow : (2 ^ (32 * (m' + 2)) : Int) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Int.pow_add]
        have hE0 : (ei.toNat : Int) =
            (ai.toNat : Int) - (bi.toNat : Int) - (s0in.toNat : Int) + 2 ^ 32 * (s0n.toNat : Int) :=
          hArith.2.2.1
        rw [hER, hpow]
        have hlin : (2 ^ 32 : Int) * ((limbs32Val (readWords jm0 (ia + 4#32) (m' + 1)) : Int) -
            (limbs32Val (readWords jm0 (ia + 4#32 + 32#32) (m' + 1)) : Int) -
            (s0n.toNat : Int) + 2 ^ (32 * (m' + 1)) * (s0R.toNat : Int)) =
            2 ^ 32 * (limbs32Val (readWords jm0 (ia + 4#32) (m' + 1)) : Int) -
            2 ^ 32 * (limbs32Val (readWords jm0 (ia + 4#32 + 32#32) (m' + 1)) : Int) -
            2 ^ 32 * (s0n.toNat : Int) + 2 ^ 32 * 2 ^ (32 * (m' + 1)) * (s0R.toNat : Int) := by
          grind
        omega
      · have hoa32p4 : oa + 32#32 + 4#32 = oa + 4#32 + 32#32 := bv32_add_comm_const oa 32#32 4#32
        change limbs32Val (readWords (shR.imems.get 0) oa (m' + 2)) + 2 ^ (32 * (m' + 2)) *
          t0R.toNat =
          limbs32Val (readWords jm0 ia (m' + 2)) +
          121665 * limbs32Val (readWords (shR.imems.get 0) (oa + 32#32) (m' + 2)) + t0in.toNat
        have hsp1 : readWords (shR.imems.get 0) oa (m' + 2) =
            (shR.imems.get 0).readWord idx0 :: readWords (shR.imems.get 0) (oa + 4#32) (m' + 1) :=
              rfl
        have hsp2 : readWords jm0 ia (m' + 2) =
            ai :: readWords jm0 (ia + 4#32) (m' + 1) := rfl
        have hsp3 : readWords (shR.imems.get 0) (oa + 32#32) (m' + 2) =
            (shR.imems.get 0).readWord idx8 ::
              readWords (shR.imems.get 0) (oa + 4#32 + 32#32) (m' + 1) := by
          change (shR.imems.get 0).readWord idx8 ::
            readWords (shR.imems.get 0) (oa + 32#32 + 4#32) (m' + 1) = _
          rw [hoa32p4]
        rw [hsp1, hsp2, hsp3, hagR' idx0 (by omega) (by omega), hagR' idx8 (by omega) (by omega),
          hrd0, hrd8]
        simp only [limbs32Val]
        change limbs32Val (readWords (shR.imems.get 0) (oa + 4#32) (m' + 1)) +
            2 ^ (32 * (m' + 1)) * t0R.toNat =
          limbs32Val (readWords imB (ia + 4#32) (m' + 1)) +
          121665 * limbs32Val (readWords (shR.imems.get 0) (oa + 4#32 + 32#32) (m' + 1)) +
            t0n.toNat at hTR
        rw [hpres.1] at hTR
        have hpow : 2 ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [show 32 * (m' + 2) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
        have hT0 : t2i.toNat + 2 ^ 32 * t0n.toNat = ai.toNat + 121665 * ei.toNat + t0in.toNat :=
          hArith.2.2.2
        rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hTR]
        omega

/-! ## Public Specification of `fe_e_t2` (`0x003c`) -/

@[expose] public section

theorem fe_e_t2_spec {c : BioCoreState} {sh : BioSharedState} {out inp : BitVec 32}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x003c#32) (ha0 : c.regs.X10 = out) (ha1 : c.regs.X11 = inp)
    (hoLo : 0x0F10 ≤ out.toNat) (hoHi : out.toNat + 64 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hiHi : inp.toNat + 64 ≤ 0x1000) (hiAl : inp.toNat % 4 = 0)
    (hrel : out = inp ∨ out.toNat + 64 ≤ inp.toNat ∨ inp.toNat + 64 ≤ out.toNat) :
    ∃ c' sh',
      BioExecPCs feET2PCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = 121665#32 ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (out.toNat / 4) (out.toNat / 4 + 16) ∧
      let AA := limbs32Val (readWords (sh.imems.get 0) inp 8)
      let BB := limbs32Val (readWords (sh.imems.get 0) (inp + 32#32) 8)
      let T2 := limbs32Val (readWords (sh'.imems.get 0) out 8)
      let E := limbs32Val (readWords (sh'.imems.get 0) (out + 32#32) 8)
      ((E : Int) - ((AA : Int) - (BB : Int))) % p25519 = 0 ∧
      T2 % p25519 = (AA + 121665 * E) % p25519 := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em,
    tr, pw⟩
  rcases sh with ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  dsimp only at hnt hnp hpc ha0 ha1
  subst tr; subst pw; subst pc0; subst x10; subst x11
  let cIn : BioCoreState :=
    ⟨0x003c#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, out, inp, x12, x13, x14, x15⟩,
      gm, em, false, none⟩
  let shIn : BioSharedState := ⟨fs, gp, ev, fe, ⟨im0, im1, im2, im3⟩, emem, flt, irq⟩
  have hi28 : (inp + 28#32).toNat = inp.toNat + 28 := addr_add_toNat (by omega)
  have hi60 : (inp + 60#32).toNat = inp.toNat + 60 := addr_add_toNat (by omega)
  -- Prologue chunk 1 (8 insns: 0x3c..0x52)
  have hpre1 : SLBlockPre et2Pro1Ops cIn shIn := by
    dsimp only [cIn, shIn, et2Pro1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_28_w32, i64_60_w32]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial⟩
  obtain ⟨hexP1, hldP1, hfrP1, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x003c et2Pro1Ops cIn shIn et2Pro1_dec hload rfl rfl rfl hpre1
  dsimp only [cIn, shIn, et2Pro1Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP1 hldP1 hfrP1
  simp only [v4_get0, i64_28_w32, i64_60_w32, i64_1_nat, i64_31_nat, i64_1_w32] at hexP1 hldP1 hfrP1
  have hpcP1 : ((0x003c#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32) =
    0x0052#32 := rfl
  rw [hpcP1] at hexP1
  let a7 := im0.readWord ((inp + 28#32).extractLsb' 2 10)
  let b7 := im0.readWord ((inp + 60#32).extractLsb' 2 10)
  let brw : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
  let d7 := a7 - b7
  let srD7 := d7.ushiftRight 31
  let qE := (brw <<< 1) - srD7 + 1#32
  let s0Init := qE * 19#32
  let gpV := 0x80000000#32 ||| d7
  let prodLo := gpV * 121665#32
  let prodHi := Kraken.RISCV.rvMulhu gpV 121665#32
  let a4 := prodLo + a7
  let c0b : BitVec 32 := if a4.ult a7 then 1#32 else 0#32
  let srA4 := a4.ushiftRight 31
  let top := ((prodHi + c0b) <<< 1) + srA4
  let a4s := a4 <<< 1
  let negAddP := a4s.ushiftRight 31 + 0xffffffff#32
  let qT := top + negAddP
  let t0Init := qT * 19#32
  let rem7 := a4s.ushiftRight 1 ||| (negAddP <<< 31)
  -- Prologue chunk 2 (8 insns: 0x52..0x6c)
  let cP1 : BioCoreState :=
    ⟨0x0052#32, ⟨x1, x2, x3, x4, x5, x6, x7, qE, srD7, out, inp, x12, a7, b7, d7⟩,
      gm, em, false, none⟩
  obtain ⟨hexP2, hldP2, hfrP2, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0052 et2Pro2Ops cP1 shIn et2Pro2_dec hldP1 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cP1, shIn, et2Pro2Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP2 hldP2 hfrP2
  simp only [i64_19_w32, i64_7_w32, i64_lui80000, i64_a24, BitVec.zero_add] at hexP2 hldP2 hfrP2
  have hpcP2 : ((0x0052#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32) =
    0x006c#32 := rfl
  rw [hpcP2] at hexP2
  -- Prologue chunk 3 (8 insns: 0x6c..0x84)
  let cP2 : BioCoreState :=
    ⟨0x006c#32, ⟨x1, x2, gpV, x4, x5, x6, x7, s0Init, 19#32, out, inp, 7#32, a7, prodLo, d7⟩,
      121665#32, em, false, none⟩
  obtain ⟨hexP3, hldP3, hfrP3, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x006c et2Pro3Ops cP2 shIn et2Pro3_dec hldP2 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cP2, shIn, et2Pro3Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP3 hldP3 hfrP3
  simp only [i64_1_nat, i64_31_nat] at hexP3 hldP3 hfrP3
  have hpcP3 : ((0x006c#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32) =
    0x0084#32 := rfl
  rw [hpcP3] at hexP3
  -- Prologue chunk 4 (8 insns: 0x84..0x98)
  let cP3 : BioCoreState :=
    ⟨0x0084#32, ⟨x1, x2, gpV, x4, top, x6, x7, s0Init, 19#32, out, inp, 7#32, a7, a4s, srA4⟩,
      121665#32, em, false, none⟩
  obtain ⟨hexP4, hldP4, hfrP4, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x0084 et2Pro4Ops cP3 shIn et2Pro4_dec hldP3 rfl rfl rfl
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  dsimp only [cP3, shIn, et2Pro4Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexP4 hldP4 hfrP4
  simp only [i64_1_nat, i64_31_nat, i64_m1_w32, BitVec.zero_add] at hexP4 hldP4 hfrP4
  have hpcP4 : ((0x0084#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x0098#32 := rfl
  rw [hpcP4] at hexP4
  -- 7-iteration loop `.Let2_loop`
  let cP4 : BioCoreState :=
    ⟨0x0098#32, ⟨x1, x2, gpV, rem7, t0Init, x6, x7, s0Init, 19#32, out, inp, 7#32,
      a7, rem7, negAddP <<< 31⟩, 121665#32, em, false, none⟩
  obtain ⟨cL, shL, t0Out, s0Out, hexL, hldL, hfrL, hntL, hnpL, hpcL, hraL, hspL, hgpL, htpL,
    ht0L, hs0L, ha0L, hgmL, hemL, hagL, hs0Le, ht0Le, hEL, hTL⟩ :=
    et2_loop_aux 7 out inp t0Init s0Init gpV rem7 cP4 shIn (by decide) (by decide) hldP4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hoLo (by omega) hoAl (by omega) hiAl
      (by rcases hrel with rfl | hlt | hgt
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega)))
  -- Epilogue (8 insns: 0x00d0..0x00e2 + ret 0x00e2)
  rcases cL with ⟨pcL, ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩, gmL, emL,
    trL, pwL⟩
  rcases shL with ⟨fsL, gpL, evL, feL, ⟨imL0, imL1, imL2, imL3⟩, ememL, fltL, irqL⟩
  dsimp only [cP4] at hntL hnpL hpcL hraL hspL hgpL htpL ht0L hs0L ha0L hgmL hemL
  subst trL; subst pwL; subst pcL; subst v1; subst v2; subst v3; subst v4; subst v5; subst v8; subst
    v10; subst gmL; subst emL
  have ho28Eq : out + BitVec.ofNat 32 (4 * 7) = out + 28#32 := rfl
  have ho60Eq : out + 28#32 + 32#32 = out + 60#32 := bv32_p28_p32 out
  have ho28To : (out + 28#32).toNat = out.toNat + 28 := addr_add_toNat (by omega)
  have ho60To : (out + 60#32).toNat = out.toNat + 60 := addr_add_toNat (by omega)
  rw [ho28Eq] at hexL
  let cEpi : BioCoreState :=
    ⟨0x00d0#32, ⟨x1, x2, gpV, rem7, t0Out, v6, v7, s0Out, v9, out + 28#32, v11, v12, v13, v14, v15⟩,
      121665#32, em, false, none⟩
  let shEpi : BioSharedState := ⟨fsL, gpL, evL, feL, ⟨imL0, imL1, imL2, imL3⟩, ememL, fltL, irqL⟩
  have hpreEpi : SLBlockPre et2EpiOps cEpi shEpi := by
    dsimp only [cEpi, shEpi, et2EpiOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.get, BioRegs.set]
    rw [i64_0_w32, i64_32_w32, BitVec.add_zero, ho60Eq]
    exact ⟨trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩,
      trivial, trivial, trivial, ⟨by omega, by omega, by omega⟩, trivial⟩
  obtain ⟨hexEpi, hldEpi, hfrEpi, _, _⟩ :=
    bioExecPCs_of_slBlock 8 0x00d0 et2EpiOps cEpi shEpi et2Epi_dec hldL rfl rfl rfl hpreEpi
  dsimp only [cEpi, shEpi, et2EpiOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp,
    evalImmOp, BioRegs.set, BioRegs.get, List.map] at hexEpi hldEpi hfrEpi
  simp only [v4_get0, v4_set0, i64_0_w32, i64_32_w32, BitVec.add_zero, BitVec.zero_add,
    ho60Eq] at hexEpi hldEpi hfrEpi
  have hpcEpi : ((0x00d0#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32) =
    0x00e2#32 := rfl
  rw [hpcEpi] at hexEpi
  have hexAll := (((((hexP1.trans hexP2).trans hexP3).trans hexP4).trans hexL).trans hexEpi).trans
    (bioExecPCs_ret_at 0x00e2 (by decide) hldEpi rfl rfl rfl)
  have hpcEq :
      ((((([0x003c#32, 0x003e#32, 0x0040#32, 0x0044#32, 0x0048#32, 0x004c#32, 0x004e#32,
        0x0050#32] ++
        [0x0052#32, 0x0054#32, 0x0058#32, 0x005c#32, 0x0060#32, 0x0062#32, 0x0064#32, 0x0068#32]) ++
        [0x006c#32, 0x0070#32, 0x0074#32, 0x0078#32, 0x007a#32, 0x007c#32, 0x0080#32, 0x0082#32]) ++
        [0x0084#32, 0x0088#32, 0x008a#32, 0x008c#32, 0x0090#32, 0x0092#32, 0x0094#32, 0x0096#32]) ++
        et2LoopPCs 7) ++
        [0x00d0#32, 0x00d2#32, 0x00d4#32, 0x00d8#32, 0x00da#32, 0x00dc#32, 0x00de#32, 0x00e0#32]) ++
        [0x00e2#32] = feET2PCs := rfl
  rw [hpcEq] at hexAll
  -- Memory frame & readbacks
  let e7 := gpV - s0Out
  let s0mul := s0Out * 121665#32
  let t27 := rem7 + t0Out - s0mul
  let imE1 := imL0.writeWord ((out + 60#32).extractLsb' 2 10) e7
  let imFinal := imE1.writeWord ((out + 28#32).extractLsb' 2 10) t27
  have hfrAll : BioFullFrame shIn ⟨fsL, gpL, evL, feL, ⟨imFinal, imL1, imL2, imL3⟩, ememL, fltL,
    irqL⟩ :=
    hfrL.trans ⟨rfl, hfrEpi⟩
  have hi7N : ((out + 28#32).extractLsb' 2 10).toNat = out.toNat / 4 + 7 := by
    rw [addr_wordIdx_toNat (by omega), ho28To]; omega
  have hi15N : ((out + 60#32).extractLsb' 2 10).toNat = out.toNat / 4 + 15 := by
    rw [addr_wordIdx_toNat (by omega), ho60To]; omega
  have hagLFull : imemAgreeOutside im0 imL0 (out.toNat / 4) (out.toNat / 4 + 16) :=
    fun idx h => hagL idx (by omega) (by omega)
  have hagE1 : imemAgreeOutside imL0 imE1 (out.toNat / 4 + 15) (out.toNat / 4 + 16) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  have hagE2 : imemAgreeOutside imE1 imFinal (out.toNat / 4 + 7) (out.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord (by omega) (by omega) _
  have hagEpi : imemAgreeOutside imL0 imFinal (out.toNat / 4) (out.toNat / 4 + 16) :=
    (imemAgreeOutside_writeWord (by omega) (by omega) _).trans
      (imemAgreeOutside_writeWord (by omega) (by omega) _)
  refine ⟨_, _, hexAll, hldEpi, hfrAll, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hagLFull.trans hagEpi, ?_⟩
  -- Arithmetic proof!
  have hsub := et2_prefold_sub a7 b7
  rcases hsub with ⟨hqELe, hs0Eq, hgpGe, hEtop⟩
  have ht2 := et2_prefold_t2 a7 gpV hgpGe
  rcases ht2 with ⟨hqTLe, ht0Eq, hremGe, hremLt, hTtop⟩
  have hne715 : (out + 28#32).extractLsb' 2 10 ≠ (out + 60#32).extractLsb' 2 10 :=
    fun h => by have := congrArg BitVec.toNat h; omega
  have ho32To : (out + 32#32).toNat = out.toNat + 32 := addr_add_toNat (by omega)
  have hi32To : (inp + 32#32).toNat = inp.toNat + 32 := addr_add_toNat (by omega)
  have hT7 : readWords imFinal out 7 = readWords imL0 out 7 := by
    rw [readWords_eq_of_agreeOutside hagE2 (by omega) hoAl (Or.inl (by omega)),
        readWords_eq_of_agreeOutside hagE1 (by omega) hoAl (Or.inl (by omega))]
  have hE7 : readWords imFinal (out + 32#32) 7 = readWords imL0 (out + 32#32) 7 := by
    rw [readWords_eq_of_agreeOutside hagE2 (by omega) (by omega) (Or.inr (by omega)),
        readWords_eq_of_agreeOutside hagE1 (by omega) (by omega) (Or.inl (by omega))]
  have hT7w : imFinal.readWord ((out + 28#32).extractLsb' 2 10) = t27 :=
    WordMem.readWord_writeWord_same _ _ _
  have hE7w : imFinal.readWord ((out + 60#32).extractLsb' 2 10) = e7 := by
    rw [WordMem.readWord_writeWord_ne _ hne715, WordMem.readWord_writeWord_same]
  have hdecomp8 : ∀ (im : Imem) (b : BitVec 32), b.toNat + 32 ≤ 0x1000 →
      limbs32Val (readWords im b 8) =
        limbs32Val (readWords im b 7) +
        2 ^ 224 * (im.readWord ((b + 28#32).extractLsb' 2 10)).toNat := by
    intro im b hb
    rw [show (8 : Nat) = 7 + 1 from rfl, readWords_append im b 7 1 hb, limbs32Val_append,
      readWords_length]
    simp only [show BitVec.ofNat 32 (4 * 7) = 28#32 from rfl, readWords, limbs32Val,
      Nat.mul_zero, Nat.add_zero]
  have hAA8 := hdecomp8 im0 inp (by omega)
  have hBB8 := hdecomp8 im0 (inp + 32#32) (by omega)
  have hT8 := hdecomp8 imFinal out (by omega)
  have hE8 := hdecomp8 imFinal (out + 32#32) (by omega)
  rw [bv32_p32_p28 inp] at hBB8
  rw [hT7, hT7w] at hT8
  rw [bv32_p32_p28 out, hE7, hE7w] at hE8
  have hgpGe' : 2 ^ 31 ≤ gpV.toNat := hgpGe
  have hs0Eq' : s0Init.toNat = 19 * qE.toNat := hs0Eq
  have hEtop' : (gpV.toNat : Int) - 2 ^ 31 * (qE.toNat : Int) =
    (a7.toNat : Int) - (b7.toNat : Int) := hEtop
  have ht0Eq' : t0Init.toNat = 19 * qT.toNat := ht0Eq
  have hremGe' : 2 ^ 30 ≤ rem7.toNat := hremGe
  have hremLt' : rem7.toNat < 3 * 2 ^ 30 := hremLt
  have hTtop' : rem7.toNat + 2 ^ 31 * qT.toNat = gpV.toNat * 121665 + a7.toNat := hTtop
  have he7Nat : e7.toNat = gpV.toNat - s0Out.toNat := by
    dsimp only [e7]; rw [BitVec.toNat_sub]; omega
  have hs0mulNat : s0mul.toNat = 121665 * s0Out.toNat := by
    dsimp only [s0mul]; rw [BitVec.toNat_mul, show (121665#32 : BitVec 32).toNat = 121665 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ht27Nat : t27.toNat = rem7.toNat + t0Out.toNat - 121665 * s0Out.toNat := by
    dsimp only [t27]
    have hsum : (rem7 + t0Out).toNat = rem7.toNat + t0Out.toNat := by
      rw [BitVec.toNat_add]; omega
    rw [BitVec.toNat_sub, hsum, hs0mulNat]; omega
  change (limbs32Val (readWords imL0 (out + 32#32) 7) : Int) =
    (limbs32Val (readWords im0 inp 7) : Int) - (limbs32Val (readWords im0 (inp + 32#32) 7) : Int) -
    (s0Init.toNat : Int) + (2 ^ 224 : Int) * (s0Out.toNat : Int) at hEL
  change limbs32Val (readWords imL0 out 7) + 2 ^ 224 * t0Out.toNat =
    limbs32Val (readWords im0 inp 7) +
    121665 * limbs32Val (readWords imL0 (out + 32#32) 7) + t0Init.toNat at hTL
  have hp : p25519 = 2 ^ 255 - 19 := rfl
  dsimp only [v4_get0]
  constructor
  · have hEqE : (limbs32Val (readWords imFinal (out + 32#32) 8) : Int) -
        ((limbs32Val (readWords im0 inp 8) : Int) -
          (limbs32Val (readWords im0 (inp + 32#32) 8) : Int)) =
        (qE.toNat : Int) * (p25519 : Int) := by
      rw [hE8, hAA8, hBB8, hp]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      dsimp only [a7, b7] at hEtop'
      omega
    rw [hEqE, Int.mul_emod_left]
  · have hEqT : limbs32Val (readWords imFinal out 8) + qT.toNat * p25519 =
        limbs32Val (readWords im0 inp 8) +
        121665 * limbs32Val (readWords imFinal (out + 32#32) 8) := by
      rw [hT8, hAA8, hE8, hp]
      dsimp only [a7] at hTtop'
      have h1 : 2 ^ 224 * (rem7.toNat + 2 ^ 31 * qT.toNat) =
          2 ^ 224 * (gpV.toNat * 121665 + (im0.readWord ((inp + 28#32).extractLsb' 2 10)).toNat) :=
            by
        rw [hTtop']
      have h2 : 2 ^ 224 * e7.toNat + 2 ^ 224 * s0Out.toNat = 2 ^ 224 * gpV.toNat := by omega
      have h3 : 2 ^ 224 * t27.toNat + 2 ^ 224 * (121665 * s0Out.toNat) =
          2 ^ 224 * (rem7.toNat + t0Out.toNat) := by omega
      omega
    rw [← hEqT, Nat.add_mul_mod_self_right]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
