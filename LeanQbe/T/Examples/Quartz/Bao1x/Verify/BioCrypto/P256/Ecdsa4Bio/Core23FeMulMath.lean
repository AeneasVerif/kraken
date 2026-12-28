/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNMul

/-!
# Shared Core 2 & 3 `fe_mul` (`FE_MUL_E10_COMPACT`) Pure Arithmetic (`Ecdsa4Bio.Core23FeMulMath`)

Pure 32-bit word-level model and exact algebraic equivalence proofs connecting the shipped
`FE_MUL_E10_COMPACT` (`p256_mul_comba.inc` Mode 2) 2×(4-limb CIOS) multiplier to
`P256FieldMath.feLazyMul` and `montMul`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. 32-Bit Carry / Borrow / Bitwise Helpers -/

private theorem bv32_add_carry (x y : BitVec 32) :
    (x + y).toNat + 2 ^ 32 * (if (x + y).ult y then 1#32 else 0#32).toNat =
      x.toNat + y.toNat := by
  have ⟨h, _⟩ := u32_add_carry_spec y x
  rw [BitVec.add_comm] at h
  omega

private theorem bv32_add_carry_left (x y : BitVec 32) :
    (x + y).toNat + 2 ^ 32 * (if (x + y).ult x then 1#32 else 0#32).toNat =
      x.toNat + y.toNat :=
  (u32_add_carry_spec x y).1

private theorem bv32_not_toNat (x : BitVec 32) :
    (x ^^^ 0xffffffff#32).toNat = 2 ^ 32 - 1 - x.toNat := by
  have h1 : x ^^^ 0xffffffff#32 = ~~~x := by
    change x ^^^ BitVec.allOnes 32 = ~~~x
    exact BitVec.xor_allOnes
  rw [h1, BitVec.toNat_not]

private theorem bv32_sub_ge_carry (x y : BitVec 32) :
    (x - y).toNat + 2 ^ 32 * ((if x.ult y then 1#32 else 0#32) ^^^ 1#32).toNat =
      x.toNat + 2 ^ 32 - y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases hlt : x.toNat < y.toNat
  · have hu : x.ult y = true := by simp only [BitVec.ult, decide_eq_true_eq]; exact hlt
    rw [hu]
    simp only [↓reduceIte, show (1#32 ^^^ 1#32 : BitVec 32).toNat = 0 from rfl,
      Nat.mul_zero, Nat.add_zero, BitVec.toNat_sub]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hu : x.ult y = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; exact hlt
    rw [hu]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show (0#32 ^^^ 1#32 : BitVec 32).toNat = 1 from rfl, Nat.mul_one, BitVec.toNat_sub]
    have h1 : 2 ^ 32 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 32 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem bv32_mul_mulhu (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (rvMulhu a b).toNat = a.toNat * b.toNat := by
  have h := macLimb_spec a b 0#32 0#32
  dsimp only [macLimb] at h
  rw [BitVec.zero_add, BitVec.add_zero] at h
  have hf1 : (a * b).ult (a * b) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; omega
  have hf2 : (a * b).ult 0#32 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, show (0#32 : BitVec 32).toNat = 0 from rfl]
    omega
  rw [hf1, hf2] at h
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
    show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_add, Nat.add_zero] at h
  exact h

private theorem bv32_sltiu1_dec (x : BitVec 32) :
    (x + 0xffffffff#32).toNat + 1 =
      x.toNat + 2 ^ 32 * (if x.ult 1#32 then 1#32 else 0#32).toNat := by
  have hx := x.isLt
  have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have h0b : (0#32 : BitVec 32).toNat = 0 := rfl
  by_cases h0 : x.toNat = 0
  · have hu : x.ult 1#32 = true := by simp only [BitVec.ult, decide_eq_true_eq, h1]; omega
    rw [hu, BitVec.toNat_add, h0, hff]
    simp only [↓reduceIte, h1]
  · have hu : x.ult 1#32 = false := by simp only [BitVec.ult, decide_eq_false_iff_not, h1]; omega
    rw [hu, BitVec.toNat_add, hff]
    simp only [Bool.false_eq_true, ↓reduceIte, h0b]
    omega

private theorem bv32_small_add {x y : BitVec 32} (hx : x.toNat ≤ 16) (hy : y.toNat ≤ 16) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ite01_le (b : Bool) : (if b then 1#32 else 0#32).toNat ≤ 1 := by
  cases b <;> decide

/-! ## 2. `C1C_WMAC`, `C1C_STEP`, and 4×8 Pass Multiply -/

/-- Exact 1-limb window MAC (`C1C_WMAC`): `(w_dst', c_out)` for `ai * bj + w_dst + c_in`. -/
noncomputable def c1cWmac (ai bj wDst cIn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := ai * bj
  let hi := rvMulhu ai bj
  let a3 := lo + cIn
  let w' := wDst + a3
  let a5 : BitVec 32 := if a3.ult cIn then 1#32 else 0#32
  let c2 : BitVec 32 := if w'.ult a3 then 1#32 else 0#32
  (w', (hi + a5) + c2)

theorem c1cWmac_spec (ai bj wDst cIn : BitVec 32) :
    (c1cWmac ai bj wDst cIn).1.toNat + 2 ^ 32 * (c1cWmac ai bj wDst cIn).2.toNat =
      ai.toNat * bj.toNat + wDst.toNat + cIn.toNat := by
  dsimp only [c1cWmac]
  have hm := bv32_mul_mulhu ai bj
  have h1 := bv32_add_carry (ai * bj) cIn
  have h2 := bv32_add_carry wDst (ai * bj + cIn)
  have hai := ai.isLt; have hbj := bj.isLt; have hw := wDst.isLt; have hc := cIn.isLt
  have hprod : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum : ((rvMulhu ai bj + if (ai * bj + cIn).ult cIn then 1#32 else 0#32) +
      if (wDst + (ai * bj + cIn)).ult (ai * bj + cIn) then 1#32 else 0#32).toNat =
      (rvMulhu ai bj).toNat + (if (ai * bj + cIn).ult cIn then 1#32 else 0#32).toNat +
      (if (wDst + (ai * bj + cIn)).ult (ai * bj + cIn) then 1#32 else 0#32).toNat := by
    have hlt1 : (rvMulhu ai bj).toNat +
        (if (ai * bj + cIn).ult cIn then 1#32 else 0#32).toNat < 2 ^ 32 := by omega
    have hlt2 : (rvMulhu ai bj).toNat +
        (if (ai * bj + cIn).ult cIn then 1#32 else 0#32).toNat +
        (if (wDst + (ai * bj + cIn)).ult (ai * bj + cIn) then 1#32 else 0#32).toNat < 2 ^ 32 := by
      omega
    simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [hsum]
  omega

/-- Exact `j = 0` step of `.Lc1c_pass` (`0x01e8 .. 0x0232`). -/
noncomputable def c1cStep0 (a0 a1 a2 a3 b0 w0 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * b0
  let hi0 := rvMulhu a0 b0
  let s0 := lo0 + w0
  let c0a : BitVec 32 := if s0.ult lo0 then 1#32 else 0#32
  let c0 := hi0 + c0a
  let t1a := a1 * b0
  let h1 := rvMulhu a1 b0
  let t1 := t1a + c0
  let c1a : BitVec 32 := if t1.ult c0 then 1#32 else 0#32
  let t2a := a2 * b0
  let h2 := rvMulhu a2 b0
  let c1 := h1 + c1a
  let t2 := t2a + c1
  let c2a : BitVec 32 := if t2.ult c1 then 1#32 else 0#32
  let x26a := a3 * b0
  let h3 := rvMulhu a3 b0
  let c2 := h2 + c2a
  let x26 := x26a + c2
  let c3a : BitVec 32 := if x26.ult c2 then 1#32 else 0#32
  let t0 := h3 + c3a
  (s0, t1, t2, x26, t0)

private theorem eval4_carry_chain {B s0 c0 w0 m0 t1 c1 m1 t2 c2 m2 t3 t0 m3 : Nat}
    (e0 : s0 + B * c0 = w0 + m0)
    (e1 : t1 + B * c1 = m1 + c0)
    (e2 : t2 + B * c2 = m2 + c1)
    (e3 : t3 + B * t0 = m3 + c2) :
    s0 + B * (t1 + B * (t2 + B * (t3 + B * t0))) =
      w0 + (m0 + B * (m1 + B * (m2 + B * m3))) := by
  rw [e3]
  have h2 : t2 + B * (m3 + c2) = (t2 + B * c2) + B * m3 := by rw [Nat.mul_add]; ac_rfl
  rw [h2, e2]
  have h1 : t1 + B * (m2 + c1 + B * m3) = (t1 + B * c1) + B * (m2 + B * m3) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [h1, e1]
  have h0 : s0 + B * (m1 + c0 + B * (m2 + B * m3)) =
      (s0 + B * c0) + B * (m1 + B * (m2 + B * m3)) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [h0, e0]
  ac_rfl

private theorem eval4_carry_chain_win {B s0 c0 w0 v0 m0 t1 c1 v1 m1 t2 c2 v2 m2 t3 t0 v3 m3 : Nat}
    (e0 : s0 + B * c0 = w0 + v0 + m0)
    (e1 : t1 + B * c1 = m1 + v1 + c0)
    (e2 : t2 + B * c2 = m2 + v2 + c1)
    (e3 : t3 + B * t0 = m3 + v3 + c2) :
    s0 + B * (t1 + B * (t2 + B * (t3 + B * t0))) =
      w0 + (v0 + B * (v1 + B * (v2 + B * v3))) + (m0 + B * (m1 + B * (m2 + B * m3))) := by
  rw [e3]
  have h2 : t2 + B * (m3 + v3 + c2) = (t2 + B * c2) + B * (v3 + m3) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [h2, e2]
  have h1 : t1 + B * (m2 + v2 + c1 + B * (v3 + m3)) =
      (t1 + B * c1) + B * (v2 + m2 + B * (v3 + m3)) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [h1, e1]
  have h0 : s0 + B * (m1 + v1 + c0 + B * (v2 + m2 + B * (v3 + m3))) =
      (s0 + B * c0) + B * (v1 + m1 + B * (v2 + m2 + B * (v3 + m3))) := by
    simp only [Nat.mul_add]; ac_rfl
  rw [h0, e0]
  simp only [Nat.mul_add]
  ac_rfl

theorem c1cStep0_spec (a0 a1 a2 a3 b0 w0 : BitVec 32) :
    let (s0, c1, c2, c3, c4) := c1cStep0 a0 a1 a2 a3 b0 w0
    s0.toNat + 2 ^ 32 * evalWords32 [c1, c2, c3, c4] =
      w0.toNat + evalWords32 [a0, a1, a2, a3] * b0.toNat := by
  dsimp only [c1cStep0]
  simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
  have hm0 := bv32_mul_mulhu a0 b0
  have hm1 := bv32_mul_mulhu a1 b0
  have hm2 := bv32_mul_mulhu a2 b0
  have hm3 := bv32_mul_mulhu a3 b0
  have hadd0 := bv32_add_carry_left (a0 * b0) w0
  have hc0a := bv32_ite01_le ((a0 * b0 + w0).ult (a0 * b0))
  have hhi0 : (rvMulhu a0 b0).toNat ≤ 2 ^ 32 - 2 := by
    have := a0.isLt; have := b0.isLt
    have : a0.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc0 : (rvMulhu a0 b0 + if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32).toNat =
      (rvMulhu a0 b0).toNat + (if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e0 : (a0 * b0 + w0).toNat + 2 ^ 32 *
      (rvMulhu a0 b0 + if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32).toNat =
      w0.toNat + a0.toNat * b0.toNat := by omega
  generalize hc0_eq : (rvMulhu a0 b0 + if (a0 * b0 + w0).ult (a0 * b0) then 1#32 else 0#32) = c0
    at e0 ⊢
  have hadd1 := bv32_add_carry (a1 * b0) c0
  have hc1a := bv32_ite01_le ((a1 * b0 + c0).ult c0)
  have hhi1 : (rvMulhu a1 b0).toNat ≤ 2 ^ 32 - 2 := by
    have := a1.isLt; have := b0.isLt
    have : a1.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc1 : (rvMulhu a1 b0 + if (a1 * b0 + c0).ult c0 then 1#32 else 0#32).toNat =
      (rvMulhu a1 b0).toNat + (if (a1 * b0 + c0).ult c0 then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e1 : (a1 * b0 + c0).toNat + 2 ^ 32 *
      (rvMulhu a1 b0 + if (a1 * b0 + c0).ult c0 then 1#32 else 0#32).toNat =
      a1.toNat * b0.toNat + c0.toNat := by omega
  generalize hc1_eq : (rvMulhu a1 b0 + if (a1 * b0 + c0).ult c0 then 1#32 else 0#32) = c1 at e1 ⊢
  have hadd2 := bv32_add_carry (a2 * b0) c1
  have hc2a := bv32_ite01_le ((a2 * b0 + c1).ult c1)
  have hhi2 : (rvMulhu a2 b0).toNat ≤ 2 ^ 32 - 2 := by
    have := a2.isLt; have := b0.isLt
    have : a2.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc2 : (rvMulhu a2 b0 + if (a2 * b0 + c1).ult c1 then 1#32 else 0#32).toNat =
      (rvMulhu a2 b0).toNat + (if (a2 * b0 + c1).ult c1 then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e2 : (a2 * b0 + c1).toNat + 2 ^ 32 *
      (rvMulhu a2 b0 + if (a2 * b0 + c1).ult c1 then 1#32 else 0#32).toNat =
      a2.toNat * b0.toNat + c1.toNat := by omega
  generalize hc2_eq : (rvMulhu a2 b0 + if (a2 * b0 + c1).ult c1 then 1#32 else 0#32) = c2 at e2 ⊢
  have hadd3 := bv32_add_carry (a3 * b0) c2
  have hc3a := bv32_ite01_le ((a3 * b0 + c2).ult c2)
  have hhi3 : (rvMulhu a3 b0).toNat ≤ 2 ^ 32 - 2 := by
    have := a3.isLt; have := b0.isLt
    have : a3.toNat * b0.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc3 : (rvMulhu a3 b0 + if (a3 * b0 + c2).ult c2 then 1#32 else 0#32).toNat =
      (rvMulhu a3 b0).toNat + (if (a3 * b0 + c2).ult c2 then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e3 : (a3 * b0 + c2).toNat + 2 ^ 32 *
      (rvMulhu a3 b0 + if (a3 * b0 + c2).ult c2 then 1#32 else 0#32).toNat =
      a3.toNat * b0.toNat + c2.toNat := by omega
  simp only [Nat.add_mul, Nat.mul_assoc]
  exact eval4_carry_chain e0 e1 e2 e3

/-- Exact 4-limb CIOS `C1C_STEP`. -/
noncomputable def c1cStep (a0 a1 a2 a3 bj wj v0 v1 v2 v3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := a0 * bj
  let hi0 := rvMulhu a0 bj
  let s0a := lo0 + wj
  let c0a : BitVec 32 := if s0a.ult lo0 then 1#32 else 0#32
  let sj := s0a + v0
  let c0b : BitVec 32 := if sj.ult v0 then 1#32 else 0#32
  let c0 := (hi0 + c0a) + c0b
  let (v1', c1) := c1cWmac a1 bj v1 c0
  let (v2', c2) := c1cWmac a2 bj v2 c1
  let (v3', v0') := c1cWmac a3 bj v3 c2
  (sj, v1', v2', v3', v0')

theorem c1cStep_spec (a0 a1 a2 a3 bj wj v0 v1 v2 v3 : BitVec 32) :
    let (sj, v1', v2', v3', v0') := c1cStep a0 a1 a2 a3 bj wj v0 v1 v2 v3
    sj.toNat + 2 ^ 32 * evalWords32 [v1', v2', v3', v0'] =
      wj.toNat + evalWords32 [v0, v1, v2, v3] + evalWords32 [a0, a1, a2, a3] * bj.toNat := by
  dsimp only [c1cStep]
  simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
  have hm0 := bv32_mul_mulhu a0 bj
  have h0a := bv32_add_carry_left (a0 * bj) wj
  have h0b := bv32_add_carry (a0 * bj + wj) v0
  have ha0 := a0.isLt; have hbj := bj.isLt; have hwj := wj.isLt; have hv0 := v0.isLt
  have hprod : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hc0 : ((rvMulhu a0 bj + if (a0 * bj + wj).ult (a0 * bj) then 1#32 else 0#32) +
      if (a0 * bj + wj + v0).ult v0 then 1#32 else 0#32).toNat =
      (rvMulhu a0 bj).toNat + (if (a0 * bj + wj).ult (a0 * bj) then 1#32 else 0#32).toNat +
      (if (a0 * bj + wj + v0).ult v0 then 1#32 else 0#32).toNat := by
    have hlt1 : (rvMulhu a0 bj).toNat +
        (if (a0 * bj + wj).ult (a0 * bj) then 1#32 else 0#32).toNat < 2 ^ 32 := by omega
    have hlt2 : (rvMulhu a0 bj).toNat +
        (if (a0 * bj + wj).ult (a0 * bj) then 1#32 else 0#32).toNat +
        (if (a0 * bj + wj + v0).ult v0 then 1#32 else 0#32).toNat < 2 ^ 32 := by omega
    simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have e0 : (a0 * bj + wj + v0).toNat + 2 ^ 32 *
      ((rvMulhu a0 bj + if (a0 * bj + wj).ult (a0 * bj) then 1#32 else 0#32) +
        if (a0 * bj + wj + v0).ult v0 then 1#32 else 0#32).toNat =
      wj.toNat + v0.toNat + a0.toNat * bj.toNat := by omega
  generalize hc0_eq : ((rvMulhu a0 bj + if (a0 * bj + wj).ult (a0 * bj) then 1#32 else 0#32) +
      if (a0 * bj + wj + v0).ult v0 then 1#32 else 0#32) = c0 at e0 ⊢
  have hw1 := c1cWmac_spec a1 bj v1 c0
  have hw2 := c1cWmac_spec a2 bj v2 (c1cWmac a1 bj v1 c0).2
  have hw3 := c1cWmac_spec a3 bj v3 (c1cWmac a2 bj v2 (c1cWmac a1 bj v1 c0).2).2
  simp only [Nat.add_mul, Nat.mul_assoc]
  exact eval4_carry_chain_win e0 hw1 hw2 hw3

/-- Full 8-step 4×8 pass multiply (`j = 0..7`) of `.Lc1c_pass`. -/
noncomputable def c1cPassMul (a0 a1 a2 a3 : BitVec 32) (bs ws : List (BitVec 32)) :
    List (BitVec 32) × List (BitVec 32) :=
  let (s0, t1, t2, x26, t0) :=
    c1cStep0 a0 a1 a2 a3 (bs.getD 0 0#32) (ws.getD 0 0#32)
  let (s1, t2_1, x26_1, t0_1, t1_1) :=
    c1cStep a0 a1 a2 a3 (bs.getD 1 0#32) (ws.getD 1 0#32) t1 t2 x26 t0
  let (s2, x26_2, t0_2, t1_2, t2_2) :=
    c1cStep a0 a1 a2 a3 (bs.getD 2 0#32) (ws.getD 2 0#32) t2_1 x26_1 t0_1 t1_1
  let (s3, t0_3, t1_3, t2_3, x26_3) :=
    c1cStep a0 a1 a2 a3 (bs.getD 3 0#32) (ws.getD 3 0#32) x26_2 t0_2 t1_2 t2_2
  let (s4, t1_4, t2_4, x26_4, t0_4) :=
    c1cStep a0 a1 a2 a3 (bs.getD 4 0#32) (ws.getD 4 0#32) t0_3 t1_3 t2_3 x26_3
  let (s5, t2_5, x26_5, t0_5, t1_5) :=
    c1cStep a0 a1 a2 a3 (bs.getD 5 0#32) (ws.getD 5 0#32) t1_4 t2_4 x26_4 t0_4
  let (s6, x26_6, t0_6, t1_6, t2_6) :=
    c1cStep a0 a1 a2 a3 (bs.getD 6 0#32) (ws.getD 6 0#32) t2_5 x26_5 t0_5 t1_5
  let (s7, t0_7, t1_7, t2_7, x26_7) :=
    c1cStep a0 a1 a2 a3 (bs.getD 7 0#32) (ws.getD 7 0#32) x26_6 t0_6 t1_6 t2_6
  ([s0, s1, s2, s3, s4, s5, s6, s7], [t0_7, t1_7, t2_7, x26_7])

private theorem pass8_chain {B A s0 s1 s2 s3 s4 s5 s6 s7 c0 c1 c2 c3 c4 c5 c6 c7
    w0 w1 w2 w3 w4 w5 w6 w7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : s0 + B * c0 = w0 + A * b0)
    (h1 : s1 + B * c1 = w1 + c0 + A * b1)
    (h2 : s2 + B * c2 = w2 + c1 + A * b2)
    (h3 : s3 + B * c3 = w3 + c2 + A * b3)
    (h4 : s4 + B * c4 = w4 + c3 + A * b4)
    (h5 : s5 + B * c5 = w5 + c4 + A * b5)
    (h6 : s6 + B * c6 = w6 + c5 + A * b6)
    (h7 : s7 + B * c7 = w7 + c6 + A * b7) :
    (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7))))))) +
      B ^ 8 * c7 =
    (w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * w7))))))) +
      A * (b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7))))))) := by
  have hpush : ∀ (x y z : Nat), x + B * (y + z) = (x + B * y) + B * z := by
    intro x y z; rw [Nat.mul_add, Nat.add_assoc]
  have h8 : s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7)))))) +
      B ^ 8 * c7 =
      s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * (s7 + B * c7))))))) := by
    rw [show B ^ 8 = B * (B * (B * (B * (B * (B * (B * B)))))) by grind]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  have hrhs : (w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * w7))))))) +
      A * (b0 + B * (b1 + B * (b2 + B * (b3 + B * (b4 + B * (b5 + B * (b6 + B * b7))))))) =
      (w0 + A * b0) + B * ((w1 + A * b1) + B * ((w2 + A * b2) + B * ((w3 + A * b3) +
      B * ((w4 + A * b4) + B * ((w5 + A * b5) + B * ((w6 + A * b6) + B * (w7 + A * b7))))))) := by
    simp only [Nat.mul_add, Nat.mul_left_comm]
    ac_rfl
  have hrot : ∀ (s c k t : Nat), s + B * (k + c + t) = (s + B * c) + B * (k + t) := by
    intro s c k t; simp only [Nat.mul_add]; ac_rfl
  rw [h8, hrhs]
  rw [show s7 + B * c7 = (w7 + A * b7) + c6 + 0 by rw [h7]; ac_rfl]
  rw [hrot, show s6 + B * c6 = (w6 + A * b6) + c5 by rw [h6]; ac_rfl]
  rw [hrot, show s5 + B * c5 = (w5 + A * b5) + c4 by rw [h5]; ac_rfl]
  rw [hrot, show s4 + B * c4 = (w4 + A * b4) + c3 by rw [h4]; ac_rfl]
  rw [hrot, show s3 + B * c3 = (w3 + A * b3) + c2 by rw [h3]; ac_rfl]
  rw [hrot, show s2 + B * c2 = (w2 + A * b2) + c1 by rw [h2]; ac_rfl]
  rw [hrot, show s1 + B * c1 = (w1 + A * b1) + c0 by rw [h1]; ac_rfl]
  rw [hrot, h0]
  simp only [Nat.add_zero]

theorem c1cPassMul_spec (a0 a1 a2 a3 : BitVec 32) {bs ws : List (BitVec 32)}
    (hb : bs.length = 8) (hw : ws.length = 8) :
    let (s8, c4) := c1cPassMul a0 a1 a2 a3 bs ws
    s8.length = 8 ∧ c4.length = 4 ∧
    evalWords32 s8 + 2 ^ 256 * evalWords32 c4 =
      evalWords32 ws + evalWords32 [a0, a1, a2, a3] * evalWords32 bs := by
  match bs, hb, ws, hw with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _, [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    dsimp only [c1cPassMul, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD]
    refine ⟨rfl, rfl, ?_⟩
    have h0 := c1cStep0_spec a0 a1 a2 a3 b0 w0
    generalize c1cStep0 a0 a1 a2 a3 b0 w0 = p0 at h0 ⊢; rcases p0 with ⟨s0, t1, t2, x26, t0⟩
    have h1 := c1cStep_spec a0 a1 a2 a3 b1 w1 t1 t2 x26 t0
    generalize c1cStep a0 a1 a2 a3 b1 w1 t1 t2 x26 t0 = p1 at h1 ⊢
    rcases p1 with ⟨s1, t2_1, x26_1, t0_1, t1_1⟩
    have h2 := c1cStep_spec a0 a1 a2 a3 b2 w2 t2_1 x26_1 t0_1 t1_1
    generalize c1cStep a0 a1 a2 a3 b2 w2 t2_1 x26_1 t0_1 t1_1 = p2 at h2 ⊢
    rcases p2 with ⟨s2, x26_2, t0_2, t1_2, t2_2⟩
    have h3 := c1cStep_spec a0 a1 a2 a3 b3 w3 x26_2 t0_2 t1_2 t2_2
    generalize c1cStep a0 a1 a2 a3 b3 w3 x26_2 t0_2 t1_2 t2_2 = p3 at h3 ⊢
    rcases p3 with ⟨s3, t0_3, t1_3, t2_3, x26_3⟩
    have h4 := c1cStep_spec a0 a1 a2 a3 b4 w4 t0_3 t1_3 t2_3 x26_3
    generalize c1cStep a0 a1 a2 a3 b4 w4 t0_3 t1_3 t2_3 x26_3 = p4 at h4 ⊢
    rcases p4 with ⟨s4, t1_4, t2_4, x26_4, t0_4⟩
    have h5 := c1cStep_spec a0 a1 a2 a3 b5 w5 t1_4 t2_4 x26_4 t0_4
    generalize c1cStep a0 a1 a2 a3 b5 w5 t1_4 t2_4 x26_4 t0_4 = p5 at h5 ⊢
    rcases p5 with ⟨s5, t2_5, x26_5, t0_5, t1_5⟩
    have h6 := c1cStep_spec a0 a1 a2 a3 b6 w6 t2_5 x26_5 t0_5 t1_5
    generalize c1cStep a0 a1 a2 a3 b6 w6 t2_5 x26_5 t0_5 t1_5 = p6 at h6 ⊢
    rcases p6 with ⟨s6, x26_6, t0_6, t1_6, t2_6⟩
    have h7 := c1cStep_spec a0 a1 a2 a3 b7 w7 x26_6 t0_6 t1_6 t2_6
    generalize c1cStep a0 a1 a2 a3 b7 w7 x26_6 t0_6 t1_6 t2_6 = p7 at h7 ⊢
    rcases p7 with ⟨s7, t0_7, t1_7, t2_7, x26_7⟩
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    have hres := pass8_chain (B := 2 ^ 32) h0 h1 h2 h3 h4 h5 h6 h7
    simpa only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero,
      show ((2 ^ 32 : Nat) ^ 8) = 2 ^ 256 by decide] using hres

/-! ## 3. Exact 4-Limb P-256 Montgomery Reduction (`.Lc1c_jdone`) -/

noncomputable def mr4Add2 (a b c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := a + b
  let c1 : BitVec 32 := if s1.ult a then 1#32 else 0#32
  let w := s1 + c
  (w, (if w.ult c then 1#32 else 0#32) + c1)

noncomputable def mr4Add3 (a b c d : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := a + b
  let c1 : BitVec 32 := if s1.ult a then 1#32 else 0#32
  let s2 := s1 + c
  let c2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
  let c12 := c1 + c2
  let w := s2 + d
  (w, (if w.ult d then 1#32 else 0#32) + c12)

noncomputable def mr4L7 (s7 s0 s1 ra6 w8 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let d1 := s7 - s0
  let c1 : BitVec 32 := (if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32
  let s2 := d1 + s1
  let c2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
  let c12 := c1 + c2
  let w := s2 + ra6
  (w, ((if w.ult ra6 then 1#32 else 0#32) + c12) + w8)

noncomputable def mr4Not4 (t r x y z : BitVec 32) : BitVec 32 × BitVec 32 :=
  let nx := x ^^^ 0xffffffff#32
  let a := t + r
  let r1 : BitVec 32 := if a.ult r then 1#32 else 0#32
  let b := a + nx
  let r2 := r1 + (if b.ult nx then 1#32 else 0#32)
  let c := b + y
  let r3 := r2 + (if c.ult y then 1#32 else 0#32)
  let w := c + z
  (w, r3 + (if w.ult z then 1#32 else 0#32))

noncomputable def mr4Not3 (t r x y : BitVec 32) : BitVec 32 × BitVec 32 :=
  let nx := x ^^^ 0xffffffff#32
  let a := t + r
  let r1 : BitVec 32 := if a.ult r then 1#32 else 0#32
  let b := a + nx
  let r2 := r1 + (if b.ult nx then 1#32 else 0#32)
  let w := b + y
  (w, r2 + (if w.ult y then 1#32 else 0#32))

noncomputable def mr4L11 (x26 ra10 q3 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := x26 + ra10
  let r1 : BitVec 32 := if a.ult ra10 then 1#32 else 0#32
  let b := a + q3
  let r2 := r1 + (if b.ult q3 then 1#32 else 0#32)
  let b11 : BitVec 32 := if b.ult 1#32 then 1#32 else 0#32
  (b + 0xffffffff#32, r2, b11)

/-- Exact 1-to-1 instruction model of `.Lc1c_jdone` (`0x03e8 .. 0x04ec`). -/
noncomputable def montRed4Words (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 : BitVec 32) :
    List (BitVec 32) × BitVec 32 :=
  let q3 := s0 + s3
  let ra3 : BitVec 32 := if q3.ult s0 then 1#32 else 0#32
  let (w0, ra4) := mr4Add2 s1 s4 ra3
  let (w1, ra5) := mr4Add2 s2 s5 ra4
  let (w2, ra6) := mr4Add3 q3 s6 s0 ra5
  let (w3, ra7) := mr4L7 s7 s0 s1 ra6 w8
  let (w4, ra8) := mr4Not4 t0 ra7 s1 s2 s0
  let (w5, ra9) := mr4Not4 t1 ra8 s2 q3 s1
  let (w6, ra10) := mr4Not3 t2 ra9 q3 s2
  let (w7, r11b, b11) := mr4L11 x26 ra10 q3
  ([w0, w1, w2, w3, w4, w5, w6, w7], r11b - b11)

private theorem mr4Add2_spec (a b c : BitVec 32) :
    ((mr4Add2 a b c).1.toNat : Int) + 2 ^ 32 * (mr4Add2 a b c).2.toNat =
      (a.toNat : Int) + b.toNat + c.toNat := by
  dsimp only [mr4Add2]
  have h1 := bv32_add_carry_left a b
  have h2 := bv32_add_carry (a + b) c
  have hc1 := bv32_ite01_le ((a + b).ult a)
  have hc2 := bv32_ite01_le ((a + b + c).ult c)
  have hs := bv32_small_add (Nat.le_trans hc2 (by decide)) (Nat.le_trans hc1 (by decide))
  omega

private theorem mr4Add3_spec (a b c d : BitVec 32) :
    ((mr4Add3 a b c d).1.toNat : Int) + 2 ^ 32 * (mr4Add3 a b c d).2.toNat =
      (a.toNat : Int) + b.toNat + c.toNat + d.toNat := by
  dsimp only [mr4Add3]
  have h1 := bv32_add_carry_left a b
  have h2 := bv32_add_carry (a + b) c
  have h3 := bv32_add_carry (a + b + c) d
  have hc1 := bv32_ite01_le ((a + b).ult a)
  have hc2 := bv32_ite01_le ((a + b + c).ult c)
  have hc3 := bv32_ite01_le ((a + b + c + d).ult d)
  have hs1 := bv32_small_add (Nat.le_trans hc1 (by decide)) (Nat.le_trans hc2 (by decide))
  have hs2 := bv32_small_add (Nat.le_trans hc3 (by decide))
    (by rw [hs1]; omega :
      ((if (a + b).ult a then 1#32 else 0#32) +
       if (a + b + c).ult c then 1#32 else 0#32).toNat ≤ 16)
  omega

private theorem mr4L7_spec (s7 s0 s1 ra6 w8 : BitVec 32) (hw8 : w8.toNat ≤ 1) :
    ((mr4L7 s7 s0 s1 ra6 w8).1.toNat : Int) + 2 ^ 32 * (mr4L7 s7 s0 s1 ra6 w8).2.toNat =
      (s7.toNat : Int) - s0.toNat + 2 ^ 32 + s1.toNat + ra6.toNat + 2 ^ 32 * w8.toNat := by
  dsimp only [mr4L7]
  have h1 := bv32_sub_ge_carry s7 s0
  have h2 := bv32_add_carry (s7 - s0) s1
  have h3 := bv32_add_carry (s7 - s0 + s1) ra6
  have hc1 : ((if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32).toNat ≤ 1 := by
    cases s7.ult s0 <;> decide
  have hc2 := bv32_ite01_le ((s7 - s0 + s1).ult s1)
  have hc3 := bv32_ite01_le ((s7 - s0 + s1 + ra6).ult ra6)
  have hs1 := bv32_small_add (Nat.le_trans hc1 (by decide)) (Nat.le_trans hc2 (by decide))
  have hs2 := bv32_small_add (Nat.le_trans hc3 (by decide))
    (by rw [hs1]; omega : (((if s7.ult s0 then 1#32 else 0#32) ^^^ 1#32) + _).toNat ≤ 16)
  have hs3 := bv32_small_add
    (by rw [hs2, hs1]; omega :
      ((if (s7 - s0 + s1 + ra6).ult ra6 then 1#32 else 0#32) + _).toNat ≤ 16)
    (Nat.le_trans hw8 (by decide))
  have hs0 := s0.isLt
  omega

private theorem mr4Not4_spec (t r x y z : BitVec 32) :
    ((mr4Not4 t r x y z).1.toNat : Int) + 2 ^ 32 * (mr4Not4 t r x y z).2.toNat =
      (t.toNat : Int) + r.toNat + (2 ^ 32 - 1 - x.toNat) + y.toNat + z.toNat := by
  dsimp only [mr4Not4]
  have hn := bv32_not_toNat x
  have h1 := bv32_add_carry t r
  have h2 := bv32_add_carry (t + r) (x ^^^ 0xffffffff#32)
  have h3 := bv32_add_carry (t + r + (x ^^^ 0xffffffff#32)) y
  have h4 := bv32_add_carry (t + r + (x ^^^ 0xffffffff#32) + y) z
  have hc1 := bv32_ite01_le ((t + r).ult r)
  have hc2 := bv32_ite01_le ((t + r + (x ^^^ 0xffffffff#32)).ult (x ^^^ 0xffffffff#32))
  have hc3 := bv32_ite01_le ((t + r + (x ^^^ 0xffffffff#32) + y).ult y)
  have hc4 := bv32_ite01_le ((t + r + (x ^^^ 0xffffffff#32) + y + z).ult z)
  have hs1 := bv32_small_add (Nat.le_trans hc1 (by decide)) (Nat.le_trans hc2 (by decide))
  have hs2 := bv32_small_add
    (by rw [hs1]; omega : ((if (t + r).ult r then 1#32 else 0#32) + _).toNat ≤ 16)
    (Nat.le_trans hc3 (by decide))
  have hs3 := bv32_small_add
    (by rw [hs2, hs1]; omega :
      (((if (t + r).ult r then 1#32 else 0#32) + _) + _).toNat ≤ 16)
    (Nat.le_trans hc4 (by decide))
  have hx := x.isLt
  omega

private theorem mr4Not3_spec (t r x y : BitVec 32) :
    ((mr4Not3 t r x y).1.toNat : Int) + 2 ^ 32 * (mr4Not3 t r x y).2.toNat =
      (t.toNat : Int) + r.toNat + (2 ^ 32 - 1 - x.toNat) + y.toNat := by
  dsimp only [mr4Not3]
  have hn := bv32_not_toNat x
  have h1 := bv32_add_carry t r
  have h2 := bv32_add_carry (t + r) (x ^^^ 0xffffffff#32)
  have h3 := bv32_add_carry (t + r + (x ^^^ 0xffffffff#32)) y
  have hc1 := bv32_ite01_le ((t + r).ult r)
  have hc2 := bv32_ite01_le ((t + r + (x ^^^ 0xffffffff#32)).ult (x ^^^ 0xffffffff#32))
  have hc3 := bv32_ite01_le ((t + r + (x ^^^ 0xffffffff#32) + y).ult y)
  have hs1 := bv32_small_add (Nat.le_trans hc1 (by decide)) (Nat.le_trans hc2 (by decide))
  have hs2 := bv32_small_add
    (by rw [hs1]; omega : ((if (t + r).ult r then 1#32 else 0#32) + _).toNat ≤ 16)
    (Nat.le_trans hc3 (by decide))
  have hx := x.isLt
  omega

private theorem mr4L11_spec (x26 ra10 q3 : BitVec 32) :
    let (w7, r11b, b11) := mr4L11 x26 ra10 q3
    (w7.toNat : Int) + 2 ^ 32 * ((r11b.toNat : Int) - b11.toNat) =
      (x26.toNat : Int) + ra10.toNat + q3.toNat - 1 ∧
    r11b.toNat ≤ 2 ∧ b11.toNat ≤ 1 := by
  dsimp only [mr4L11]
  have h1 := bv32_add_carry x26 ra10
  have h2 := bv32_add_carry (x26 + ra10) q3
  have h3 := bv32_sltiu1_dec (x26 + ra10 + q3)
  have hc1 := bv32_ite01_le ((x26 + ra10).ult ra10)
  have hc2 := bv32_ite01_le ((x26 + ra10 + q3).ult q3)
  have hb := bv32_ite01_le ((x26 + ra10 + q3).ult 1#32)
  have hs := bv32_small_add (Nat.le_trans hc1 (by decide)) (Nat.le_trans hc2 (by decide))
  omega

private theorem montRed4_int_tele
    {B s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 q3 ra3 ra4 ra5 ra6 ra7 ra8 ra9 ra10
     w0 w1 w2 w3 w4 w5 w6 w7 cTop : Int}
    (e3 : q3 + B * ra3 = s0 + s3)
    (e4 : w0 + B * ra4 = s1 + s4 + ra3)
    (e5 : w1 + B * ra5 = s2 + s5 + ra4)
    (e6 : w2 + B * ra6 = q3 + s6 + s0 + ra5)
    (e7 : w3 + B * ra7 = s7 - s0 + B + s1 + ra6 + B * w8)
    (e8 : w4 + B * ra8 = t0 + ra7 + (B - 1 - s1) + s2 + s0)
    (e9 : w5 + B * ra9 = t1 + ra8 + (B - 1 - s2) + q3 + s1)
    (e10 : w6 + B * ra10 = t2 + ra9 + (B - 1 - q3) + s2)
    (e11 : w7 + B * cTop = x26 + ra10 + q3 - 1) :
    B ^ 4 * ((w0 + B * (w1 + B * (w2 + B * (w3 + B * (w4 + B * (w5 + B * (w6 + B * w7))))))) +
        B ^ 8 * cTop) =
      (s0 + B * (s1 + B * (s2 + B * (s3 + B * (s4 + B * (s5 + B * (s6 + B * s7))))))) +
      B ^ 8 * ((t0 + B * (t1 + B * (t2 + B * x26))) + w8) +
      (s0 + B * (s1 + B * (s2 + B * q3))) * (B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1) := by
  have hw0 : w0 = s1 + s4 + ra3 - B * ra4 := by omega
  have hw1 : w1 = s2 + s5 + ra4 - B * ra5 := by omega
  have hw2 : w2 = q3 + s6 + s0 + ra5 - B * ra6 := by omega
  have hw3 : w3 = s7 - s0 + B + s1 + ra6 + B * w8 - B * ra7 := by omega
  have hw4 : w4 = t0 + ra7 + (B - 1 - s1) + s2 + s0 - B * ra8 := by omega
  have hw5 : w5 = t1 + ra8 + (B - 1 - s2) + q3 + s1 - B * ra9 := by omega
  have hw6 : w6 = t2 + ra9 + (B - 1 - q3) + s2 - B * ra10 := by omega
  have hw7 : w7 = x26 + ra10 + q3 - 1 - B * cTop := by omega
  have hs3 : s3 = q3 + B * ra3 - s0 := by omega
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hs3]
  clear e3 e4 e5 e6 e7 e8 e9 e10 e11 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hs3
  grind

/-- Exact algebraic specification of `montRed4Words` matching `P256FieldMath.montRed4`. -/
theorem montRed4Words_spec (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8 : BitVec 32)
    (hw8 : w8.toNat ≤ 1) :
    let (ws, w8') := montRed4Words s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8
    let inp := evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat)
    ws.length = 8 ∧
    evalWords32 ws + 2 ^ 256 * w8'.toNat = montRed4 inp := by
  dsimp only [montRed4Words]
  refine ⟨rfl, ?_⟩
  have hL3 : ((s0 + s3).toNat : Int) + 2 ^ 32 * (if (s0 + s3).ult s0 then 1#32 else 0#32).toNat =
      (s0.toNat : Int) + s3.toNat := by exact_mod_cast bv32_add_carry_left s0 s3
  generalize (s0 + s3) = q3 at hL3 ⊢
  generalize (if q3.ult s0 then 1#32 else 0#32) = ra3 at hL3 ⊢
  have hL4 := mr4Add2_spec s1 s4 ra3
  generalize mr4Add2 s1 s4 ra3 = p4 at hL4 ⊢; rcases p4 with ⟨w0, ra4⟩
  have hL5 := mr4Add2_spec s2 s5 ra4
  generalize mr4Add2 s2 s5 ra4 = p5 at hL5 ⊢; rcases p5 with ⟨w1, ra5⟩
  have hL6 := mr4Add3_spec q3 s6 s0 ra5
  generalize mr4Add3 q3 s6 s0 ra5 = p6 at hL6 ⊢; rcases p6 with ⟨w2, ra6⟩
  have hL7 := mr4L7_spec s7 s0 s1 ra6 w8 hw8
  generalize mr4L7 s7 s0 s1 ra6 w8 = p7 at hL7 ⊢; rcases p7 with ⟨w3, ra7⟩
  have hL8 := mr4Not4_spec t0 ra7 s1 s2 s0
  generalize mr4Not4 t0 ra7 s1 s2 s0 = p8 at hL8 ⊢; rcases p8 with ⟨w4, ra8⟩
  have hL9 := mr4Not4_spec t1 ra8 s2 q3 s1
  generalize mr4Not4 t1 ra8 s2 q3 s1 = p9 at hL9 ⊢; rcases p9 with ⟨w5, ra9⟩
  have hL10 := mr4Not3_spec t2 ra9 q3 s2
  generalize mr4Not3 t2 ra9 q3 s2 = p10 at hL10 ⊢; rcases p10 with ⟨w6, ra10⟩
  have hL11 := mr4L11_spec x26 ra10 q3
  generalize mr4L11 x26 ra10 q3 = p11 at hL11 ⊢; rcases p11 with ⟨w7, r11b, b11⟩
  rcases hL11 with ⟨hL11, hr11_le, hb11_le⟩
  dsimp only at hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le ⊢
  let q : Nat := s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * q3.toNat))
  have hqEq : montQ4 (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat)) = q := by
    have hs0 := s0.isLt; have hs1 := s1.isLt; have hs2 := s2.isLt; have hs3 := s3.isLt
    have hq3 := q3.isLt
    unfold montQ4
    have hmod128 : (evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
        2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat)) % 2 ^ 128 =
        s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat)) := by
      have hlo : s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat)) <
          2 ^ 128 := by omega
      have hmul : evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
          2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat) =
          (s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat))) +
          2 ^ 128 * (s4.toNat + 2 ^ 32 * (s5.toNat + 2 ^ 32 * (s6.toNat + 2 ^ 32 * (s7.toNat +
            2 ^ 32 * (t0.toNat + 2 ^ 32 * (t1.toNat + 2 ^ 32 * (t2.toNat + 2 ^ 32 * x26.toNat)) +
              w8.toNat))))) := by
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        have h128 : (2 ^ 128 : Nat) = 2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)) := by decide
        have h256 : (2 ^ 256 : Nat) =
            2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 2 ^ 32)))))) := by
          decide
        rw [h128, h256]
        simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
      rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    rw [hmod128]
    have hqLt : q < 2 ^ 128 := by
      clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le hmod128 hw8
      dsimp only [q]
      omega
    have hcong : (s0.toNat + 2 ^ 32 * (s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat))) *
        (1 + 2 ^ 96) =
        q + 2 ^ 128 * (ra3.toNat + s1.toNat + 2 ^ 32 * (s2.toNat + 2 ^ 32 * s3.toNat)) := by
      have hL3n : q3.toNat + 2 ^ 32 * ra3.toNat = s0.toNat + s3.toNat := by
        clear hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le hmod128 hqLt hw8
        omega
      dsimp only [q]
      clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hr11_le hb11_le hmod128 hqLt hw8
      grind
    rw [hcong, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqLt]
  have hTele := montRed4_int_tele (B := 2 ^ 32) hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
  clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
  have hpForm : (p256 : Int) =
      (2 ^ 32 : Int) ^ 8 - (2 ^ 32 : Int) ^ 7 + (2 ^ 32 : Int) ^ 6 + (2 ^ 32 : Int) ^ 3 - 1 := by
    decide
  have hTele' : (2 ^ 128 : Int) * ((evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
      2 ^ 256 * ((r11b.toNat : Int) - (b11.toNat : Int))) =
      ((evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
        2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat) + q * p256 : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl]
    rw [hpForm]
    simpa only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero, Int.natCast_add,
      Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl, q,
      show ((2 ^ 32 : Int) ^ 4) = 2 ^ 128 by decide,
      show ((2 ^ 32 : Int) ^ 8) = 2 ^ 256 by decide] using hTele
  have hr11_ge : b11.toNat ≤ r11b.toNat := by
    have hw_lt : evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] < 2 ^ 256 := evalWords32_8_lt rfl
    have hnn : (0 : Int) ≤ (2 ^ 128 : Int) *
        ((evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
          2 ^ 256 * ((r11b.toNat : Int) - (b11.toNat : Int))) := by
      rw [hTele']
      exact Int.natCast_nonneg _
    have hnn2 : (0 : Int) ≤ (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
        2 ^ 256 * ((r11b.toNat : Int) - (b11.toNat : Int)) :=
      Classical.byContradiction fun hlt => by
        have hneg : (2 ^ 128 : Int) *
            ((evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) +
              2 ^ 256 * ((r11b.toNat : Int) - (b11.toNat : Int))) < 0 :=
          Int.mul_neg_of_pos_of_neg (by decide) (by omega)
        omega
    have hltI : (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] : Int) < 2 ^ 256 := by
      exact_mod_cast hw_lt
    clear hTele hTele' hqEq hnn
    exact Classical.byContradiction fun hbad => by
      have hle1 : (r11b.toNat : Int) - (b11.toNat : Int) ≤ -1 := by omega
      have hmul : (2 ^ 256 : Int) * ((r11b.toNat : Int) - (b11.toNat : Int)) ≤ -(2 ^ 256 : Int) :=
        Int.mul_le_mul_of_nonneg_left hle1 (by decide)
      omega
  have hw8'_nat : (r11b - b11).toNat = r11b.toNat - b11.toNat := by
    rw [BitVec.toNat_sub]
    have h1 : (2 ^ 32 - b11.toNat + r11b.toNat) = (r11b.toNat - b11.toNat) + 2 ^ 32 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold montRed4
  rw [hqEq]
  have hNat : 2 ^ 128 * (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] +
      2 ^ 256 * (r11b - b11).toNat) =
      evalWords32 [s0, s1, s2, s3, s4, s5, s6, s7] +
      2 ^ 256 * (evalWords32 [t0, t1, t2, x26] + w8.toNat) + q * p256 := by
    rw [hw8'_nat]
    rw [← Int.ofNat_sub hr11_ge] at hTele'
    exact_mod_cast hTele'
  rw [← hNat, Nat.mul_div_right _ (by decide)]

/-! ## 4. Complete 2-Pass `feMulWords` Matching `P256FieldMath.feLazyMul` -/

/-- Exact 8-word output of `fe_mul` (`FE_MUL_E10_COMPACT`) on `as_, bs : List (BitVec 32)`. -/
noncomputable def feMulWords (as_ bs : List (BitVec 32)) : List (BitVec 32) :=
  let (s1, c1) := c1cPassMul
    (as_.getD 0 0#32) (as_.getD 1 0#32) (as_.getD 2 0#32) (as_.getD 3 0#32)
    bs (List.replicate 8 0#32)
  let (w1, w8_1) := montRed4Words
    (s1.getD 0 0#32) (s1.getD 1 0#32) (s1.getD 2 0#32) (s1.getD 3 0#32)
    (s1.getD 4 0#32) (s1.getD 5 0#32) (s1.getD 6 0#32) (s1.getD 7 0#32)
    (c1.getD 0 0#32) (c1.getD 1 0#32) (c1.getD 2 0#32) (c1.getD 3 0#32) 0#32
  let (s2, c2) := c1cPassMul
    (as_.getD 4 0#32) (as_.getD 5 0#32) (as_.getD 6 0#32) (as_.getD 7 0#32)
    bs w1
  let (u2, c8) := montRed4Words
    (s2.getD 0 0#32) (s2.getD 1 0#32) (s2.getD 2 0#32) (s2.getD 3 0#32)
    (s2.getD 4 0#32) (s2.getD 5 0#32) (s2.getD 6 0#32) (s2.getD 7 0#32)
    (c2.getD 0 0#32) (c2.getD 1 0#32) (c2.getD 2 0#32) (c2.getD 3 0#32) w8_1
  lazyFoldAddWords
    (u2.getD 0 0#32) (u2.getD 1 0#32) (u2.getD 2 0#32) (u2.getD 3 0#32)
    (u2.getD 4 0#32) (u2.getD 5 0#32) (u2.getD 6 0#32) (u2.getD 7 0#32) c8

theorem evalWords32_feMulWords {as_ bs : List (BitVec 32)}
    (ha : as_.length = 8) (hb : bs.length = 8) :
    (feMulWords as_ bs).length = 8 ∧
    evalWords32 (feMulWords as_ bs) = feLazyMul (evalWords32 as_) (evalWords32 bs) ∧
    evalWords32 (feMulWords as_ bs) < 2 ^ 256 ∧
    evalWords32 (feMulWords as_ bs) % p256 = montMul (evalWords32 as_) (evalWords32 bs) := by
  have haLt : evalWords32 as_ < 2 ^ 256 := evalWords32_8_lt ha
  have hbLt : evalWords32 bs < 2 ^ 256 := evalWords32_8_lt hb
  match as_, ha with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    dsimp only [feMulWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD]
    have haLo : evalWords32 [a0, a1, a2, a3] =
        evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] % 2 ^ 128 := by
      have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
      omega
    have haHi : evalWords32 [a4, a5, a6, a7] =
        evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] / 2 ^ 128 := by
      have := a0.isLt; have := a1.isLt; have := a2.isLt; have := a3.isLt
      simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
      omega
    have hP1 := c1cPassMul_spec a0 a1 a2 a3 hb (show (List.replicate 8 0#32).length = 8 from rfl)
    generalize c1cPassMul a0 a1 a2 a3 bs (List.replicate 8 0#32) = p1 at hP1 ⊢
    rcases p1 with ⟨s1, c1⟩
    rcases hP1 with ⟨hs1L, hc1L, hP1E⟩
    have hZ8 : evalWords32 (List.replicate 8 0#32) = 0 := by decide
    rw [hZ8, Nat.zero_add, haLo] at hP1E
    match s1, hs1L, c1, hc1L with
    | [s10, s11, s12, s13, s14, s15, s16, s17], _, [c10, c11, c12, c13], _ =>
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      have hR1 := montRed4Words_spec s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32
        (by decide)
      generalize montRed4Words s10 s11 s12 s13 s14 s15 s16 s17 c10 c11 c12 c13 0#32 = r1 at hR1 ⊢
      rcases r1 with ⟨w1, w8_1⟩
      rcases hR1 with ⟨hw1L, hR1E⟩
      simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hR1E
      rw [hP1E] at hR1E
      change evalWords32 w1 + 2 ^ 256 * w8_1.toNat =
        feLazyMulPass1 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) at hR1E
      have ⟨_, hW1Lt⟩ := feLazyMulPass1_le_max (a :=
        evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) hbLt
      have hw8_1_le : w8_1.toNat ≤ 1 := by omega
      have hP2 := c1cPassMul_spec a4 a5 a6 a7 hb hw1L
      generalize c1cPassMul a4 a5 a6 a7 bs w1 = p2 at hP2 ⊢
      rcases p2 with ⟨s2, c2⟩
      rcases hP2 with ⟨hs2L, hc2L, hP2E⟩
      rw [haHi] at hP2E
      match s2, hs2L, c2, hc2L with
      | [s20, s21, s22, s23, s24, s25, s26, s27], _, [c20, c21, c22, c23], _ =>
        dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        have hP2Sum : evalWords32 [s20, s21, s22, s23, s24, s25, s26, s27] +
            2 ^ 256 * (evalWords32 [c20, c21, c22, c23] + w8_1.toNat) =
            feLazyMulPass1 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) +
            (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] / 2 ^ 128) * evalWords32 bs := by
          omega
        have hR2 := montRed4Words_spec s20 s21 s22 s23 s24 s25 s26 s27 c20 c21 c22 c23 w8_1
          hw8_1_le
        generalize montRed4Words s20 s21 s22 s23 s24 s25 s26 s27 c20 c21 c22 c23 w8_1 =
          r2 at hR2 ⊢
        rcases r2 with ⟨u2, c8⟩
        rcases hR2 with ⟨hu2L, hR2E⟩
        rw [hP2Sum] at hR2E
        change evalWords32 u2 + 2 ^ 256 * c8.toNat =
          feLazyMulPass2 (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) at hR2E
        have ⟨_, hU2LtP, hU2Div⟩ := feLazyMulPass2_le_max haLt hbLt
        have hu2Lt : evalWords32 u2 < 2 ^ 256 := evalWords32_8_lt hu2L
        have hc8Eq : c8.toNat =
            feLazyMulPass2 (evalWords32 [a0, a1, a2, a3, a4, a5, a6,
              a7]) (evalWords32 bs) / 2 ^ 256 := by
          omega
        have hu2Mod : evalWords32 u2 =
            feLazyMulPass2 (evalWords32 [a0, a1, a2, a3, a4, a5, a6,
              a7]) (evalWords32 bs) % 2 ^ 256 := by
          omega
        match u2, hu2L with
        | [u0, u1, u2, u3, u4, u5, u6, u7], _ =>
          dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          have hFold := evalWords32_lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 c8 (by omega)
          have hSpec := feLazyMul_spec haLt hbLt
          have hEq : evalWords32 (lazyFoldAddWords u0 u1 u2 u3 u4 u5 u6 u7 c8) =
              feLazyMul (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) (evalWords32 bs) := by
            rw [hFold, hu2Mod, hc8Eq]
            have hNoWrap : feLazyMul (evalWords32 [a0, a1, a2, a3, a4, a5, a6,
              a7]) (evalWords32 bs) <
                2 ^ 256 := hSpec.1
            unfold feLazyMul at hNoWrap ⊢
            exact Nat.mod_eq_of_lt hNoWrap
          exact ⟨rfl, hEq, hEq ▸ hSpec.1, hEq ▸ hSpec.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
