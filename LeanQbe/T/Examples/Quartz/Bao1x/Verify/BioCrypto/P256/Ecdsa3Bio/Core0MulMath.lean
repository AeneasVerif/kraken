/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Field

/-!
# Core 0 Compact 1-FIFO CIOS Multiplier Math (`P256.Ecdsa3Bio.Core0MulMath`)

Pure algebraic specification and proof of `p256_3core_c0`'s `fe_mul` (`FE_MUL_CIOS_COMPACT`,
`0x1ac..0x504` → `.Llazy_fold_add_reg`):
1. `c1cWmac`: 1-limb multiply-accumulate `w_dst' + c_out * 2^32 = ai * bj + w_dst + c_in`.
2. `c1cStep`: 1 `j`-step of 4-limb × 1-limb multiply + FIFO rotation.
3. `c1cMul4x8`: 8 `j`-steps producing 12 limbs `S[0..11] = A_half * B + W`.
4. `c1cMontRed4`: shared 4-limb P-256 Montgomery reduction (`L3..L11`) with exact telescoping
   bias identity `(eval8 W' + w8' * 2^256) * 2^128 = eval12 S + w8_prev * 2^256 + q * p256`
   and unconditional carry bound `w8' ≤ 1`.
5. `c1cFeMul`: 2-pass CIOS + `.Llazy_fold_add_reg` proving
   `eval8 out % p256 = montMul (eval8 xs) (eval8 ys)` and `eval8 out < 2^256`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. 4-Limb & 12-Limb Evaluation + `mul`/`mulhu`/Carry Helpers -/

/-- Little-endian 4-limb value in radix `2^32`. -/
noncomputable def c0Eval4 (a0 a1 a2 a3 : BitVec 32) : Nat :=
  a0.toNat + a1.toNat * 2 ^ 32 + a2.toNat * 2 ^ 64 + a3.toNat * 2 ^ 96

/-- Little-endian 12-limb value in radix `2^32`. -/
noncomputable def c0Eval12 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : BitVec 32) : Nat :=
  eval8 [s0, s1, s2, s3, s4, s5, s6, s7] +
  (s8.toNat + s9.toNat * 2 ^ 32 + s10.toNat * 2 ^ 64 + s11.toNat * 2 ^ 96) * 2 ^ 256

/-- Unsigned 32×32 high-word product matching RV32M `MULHU`. -/
noncomputable def c0Mulhu (a b : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 ((a.toNat * b.toNat) / 2 ^ 32)

/-- Carry bit `if BitVec.ult a b then 1#32 else 0#32`. -/
noncomputable def c0UltBit (a b : BitVec 32) : BitVec 32 :=
  if BitVec.ult a b then 1#32 else 0#32

theorem c0UltBit_toNat (a b : BitVec 32) :
    (c0UltBit a b).toNat = if a.toNat < b.toNat then 1 else 0 := by
  unfold c0UltBit
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> rfl

theorem c0UltBit_le1 (a b : BitVec 32) : (c0UltBit a b).toNat ≤ 1 := by
  rw [c0UltBit_toNat]
  split <;> omega

theorem c0Add_ult_right (a b : BitVec 32) :
    (a + b).toNat + (c0UltBit (a + b) b).toNat * 2 ^ 32 = a.toNat + b.toNat := by
  rw [c0UltBit_toNat, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  split <;> omega

theorem c0Add_ult_left (a b : BitVec 32) :
    (a + b).toNat + (c0UltBit (a + b) a).toNat * 2 ^ 32 = a.toNat + b.toNat := by
  rw [c0UltBit_toNat, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  split <;> omega

theorem c0Sub_bias_nat (a b : BitVec 32) :
    (a - b).toNat + (c0UltBit a b ^^^ 1#32).toNat * 2 ^ 32 = a.toNat + 2 ^ 32 - b.toNat := by
  unfold c0UltBit
  have ha := a.isLt
  have hb := b.isLt
  have hsub := BitVec.toNat_sub a b
  simp only [BitVec.ult, decide_eq_true_eq]
  by_cases h : a.toNat < b.toNat
  · simp only [h, ↓reduceIte, show (1#32 ^^^ 1#32 : BitVec 32).toNat = 0 by decide]
    omega
  · simp only [h, ↓reduceIte, show (0#32 ^^^ 1#32 : BitVec 32).toNat = 1 by decide]
    omega

theorem c0Mul_mulhu_spec (a b : BitVec 32) :
    (a * b).toNat + (c0Mulhu a b).toNat * 2 ^ 32 = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhi : (a.toNat * b.toNat) / 2 ^ 32 < 2 ^ 32 := by omega
  have h1 : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := BitVec.toNat_mul a b
  have h2 : (c0Mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    simp only [c0Mulhu, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hhi
  rw [h1, h2]
  have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 32)
  omega

theorem c0Mulhu_le_max (a b : BitVec 32) : (c0Mulhu a b).toNat ≤ 2 ^ 32 - 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhi : (a.toNat * b.toNat) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
  have h2 : (c0Mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    simp only [c0Mulhu, BitVec.toNat_ofNat]
    omega
  omega

theorem bv32_not_toNat (x : BitVec 32) : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := by
  have hx := x.isLt
  have h : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := by
    rw [BitVec.toNat_not]
  exact h

/-! ## 2. `C1C_WMAC`, `C1C_STEP`, and 4×8 Multiply Spec -/

/-- Pure limb-level model of `C1C_WMAC` (`(w_dst', c_out) = ai * bj + w_dst + c_in`). -/
noncomputable def c1cWmac (ai bj wDst cIn : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := ai * bj
  let hi := c0Mulhu ai bj
  let t := lo + cIn
  let w' := wDst + t
  let c1 := c0UltBit t cIn
  let c2 := c0UltBit w' t
  (w', hi + c1 + c2)

theorem c1cWmac_spec (ai bj wDst cIn : BitVec 32) :
    let res := c1cWmac ai bj wDst cIn
    res.1.toNat + res.2.toNat * 2 ^ 32 = ai.toNat * bj.toNat + wDst.toNat + cIn.toNat := by
  dsimp only [c1cWmac]
  have hmul := c0Mul_mulhu_spec ai bj
  have haiLt := ai.isLt
  have hbjLt := bj.isLt
  have hprod : ai.toNat * bj.toNat ≤ 18446744065119617025 := by
    have hle : ai.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans hle (by decide)
  have hc1 := c0Add_ult_right (ai * bj) cIn
  have hc2 := c0Add_ult_right wDst (ai * bj + cIn)
  have h1 := c0UltBit_le1 (ai * bj + cIn) cIn
  have h2 := c0UltBit_le1 (wDst + (ai * bj + cIn)) (ai * bj + cIn)
  have hwLt := wDst.isLt
  have hcLt := cIn.isLt
  generalize hlo : ai * bj = lo at hmul hc1 hc2 h1 h2 ⊢
  generalize hhi_v : c0Mulhu ai bj = hi at hmul ⊢
  generalize ht : lo + cIn = t at hc1 hc2 h1 h2 ⊢
  generalize hw : wDst + t = w' at hc2 h2 ⊢
  generalize hu1 : c0UltBit t cIn = u1 at hc1 h1 ⊢
  generalize hu2 : c0UltBit w' t = u2 at hc2 h2 ⊢
  generalize ai.toNat * bj.toNat = prod at hmul hprod ⊢
  have hsum : (hi + u1 + u2).toNat = hi.toNat + u1.toNat + u2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have hhiLt := hi.isLt
    have hloLt := lo.isLt
    have htLt := t.isLt
    have hw'Lt := w'.isLt
    clear hlo hhi_v ht hw hu1 hu2 haiLt hbjLt ai bj
    omega
  rw [hsum]
  clear hlo hhi_v ht hw hu1 hu2 haiLt hbjLt hprod ai bj
  lia

/-- Pure limb-level model of `C1C_STEP`: 1 `j`-step of 4×1 multiply + FIFO pop/push.
Returns `(sj, w1', w2', w3', w0')`. -/
noncomputable def c1cStep (a0 a1 a2 a3 bj wj w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo := a0 * bj
  let hi := c0Mulhu a0 bj
  let t := lo + wj
  let c0a := c0UltBit t lo
  let sj := t + w0
  let c0b := c0UltBit sj w0
  let ra := hi + c0a + c0b
  let p1 := c1cWmac a1 bj w1 ra
  let p2 := c1cWmac a2 bj w2 p1.2
  let p3 := c1cWmac a3 bj w3 p2.2
  (sj, p1.1, p2.1, p3.1, p3.2)

theorem c1cStep_spec (a0 a1 a2 a3 bj wj w0 w1 w2 w3 : BitVec 32) :
    let r := c1cStep a0 a1 a2 a3 bj wj w0 w1 w2 w3
    r.1.toNat + c0Eval4 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 * 2 ^ 32 =
      c0Eval4 a0 a1 a2 a3 * bj.toNat + wj.toNat + c0Eval4 w0 w1 w2 w3 := by
  dsimp only [c1cStep, c0Eval4]
  have hmul := c0Mul_mulhu_spec a0 bj
  have ha0Lt := a0.isLt
  have hbjLt := bj.isLt
  have hprod : a0.toNat * bj.toNat ≤ 18446744065119617025 := by
    have hle : a0.toNat * bj.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans hle (by decide)
  have hc0a := c0Add_ult_left (a0 * bj) wj
  have hc0b := c0Add_ult_right (a0 * bj + wj) w0
  have h1 := c0UltBit_le1 (a0 * bj + wj) (a0 * bj)
  have h2 := c0UltBit_le1 (a0 * bj + wj + w0) w0
  have hwjLt := wj.isLt
  have hw0Lt := w0.isLt
  generalize hlo : a0 * bj = lo at hmul hc0a hc0b h1 h2 ⊢
  generalize hhi_v : c0Mulhu a0 bj = hi at hmul ⊢
  generalize ht : lo + wj = t at hc0a hc0b h1 h2 ⊢
  generalize hsj : t + w0 = sj at hc0b h2 ⊢
  generalize hu1 : c0UltBit t lo = u1 at hc0a h1 ⊢
  generalize hu2 : c0UltBit sj w0 = u2 at hc0b h2 ⊢
  generalize hra : hi + u1 + u2 = ra
  have hra_nat : ra.toNat = hi.toNat + u1.toNat + u2.toNat := by
    generalize a0.toNat * bj.toNat = prod at hmul hprod
    rw [← hra, BitVec.toNat_add, BitVec.toNat_add]
    have hhiLt := hi.isLt
    have hloLt := lo.isLt
    have htLt := t.isLt
    have hsjLt := sj.isLt
    clear hlo hhi_v ht hsj hu1 hu2 hra ha0Lt hbjLt a0 a1 a2 a3 bj w1 w2 w3
    omega
  have h0 : sj.toNat + ra.toNat * 2 ^ 32 = a0.toNat * bj.toNat + wj.toNat + w0.toNat := by
    generalize a0.toNat * bj.toNat = prod at hmul ⊢
    clear hlo hhi_v ht hsj hu1 hu2 hra ha0Lt hbjLt hprod a0 a1 a2 a3 bj w1 w2 w3
    lia
  have hp1 := c1cWmac_spec a1 bj w1 ra
  dsimp only at hp1
  generalize hp1_eq : c1cWmac a1 bj w1 ra = p1 at hp1 ⊢
  have hp2 := c1cWmac_spec a2 bj w2 p1.2
  dsimp only at hp2
  generalize hp2_eq : c1cWmac a2 bj w2 p1.2 = p2 at hp2 ⊢
  have hp3 := c1cWmac_spec a3 bj w3 p2.2
  dsimp only at hp3
  generalize hp3_eq : c1cWmac a3 bj w3 p2.2 = p3 at hp3 ⊢
  have hmul_dist : (a0.toNat + a1.toNat * 2 ^ 32 + a2.toNat * 2 ^ 64 + a3.toNat * 2 ^ 96) *
      bj.toNat = a0.toNat * bj.toNat + a1.toNat * bj.toNat * 2 ^ 32 +
      a2.toNat * bj.toNat * 2 ^ 64 + a3.toNat * bj.toNat * 2 ^ 96 := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 32), Nat.mul_comm (2 ^ 64),
      Nat.mul_comm (2 ^ 96)]
  rw [hmul_dist]
  generalize a0.toNat * bj.toNat = p0 at h0 ⊢
  generalize a1.toNat * bj.toNat = p1v at hp1 ⊢
  generalize a2.toNat * bj.toNat = p2v at hp2 ⊢
  generalize a3.toNat * bj.toNat = p3v at hp3 ⊢
  clear hlo hhi_v ht hsj hu1 hu2 hra hp1_eq hp2_eq hp3_eq hmul hprod hc0a hc0b h1 h2 hmul_dist
  lia

/-- Full 8-step `4×8` multiply + accumulate `W`: returns `(s0..s7, s8, s9, s10, s11)`. -/
noncomputable def c1cMul4x8 (a0 a1 a2 a3 : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    List (BitVec 32) × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let r0 := c1cStep a0 a1 a2 a3 b0 w0 0#32 0#32 0#32 0#32
  let r1 := c1cStep a0 a1 a2 a3 b1 w1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2
  let r2 := c1cStep a0 a1 a2 a3 b2 w2 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2
  let r3 := c1cStep a0 a1 a2 a3 b3 w3 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2
  let r4 := c1cStep a0 a1 a2 a3 b4 w4 r3.2.1 r3.2.2.1 r3.2.2.2.1 r3.2.2.2.2
  let r5 := c1cStep a0 a1 a2 a3 b5 w5 r4.2.1 r4.2.2.1 r4.2.2.2.1 r4.2.2.2.2
  let r6 := c1cStep a0 a1 a2 a3 b6 w6 r5.2.1 r5.2.2.1 r5.2.2.2.1 r5.2.2.2.2
  let r7 := c1cStep a0 a1 a2 a3 b7 w7 r6.2.1 r6.2.2.1 r6.2.2.2.1 r6.2.2.2.2
  ([r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], r7.2.1, r7.2.2.1, r7.2.2.2.1, r7.2.2.2.2)

theorem c1cMul4x8_spec (a0 a1 a2 a3 : BitVec 32)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 32)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    let res := c1cMul4x8 a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 w3 w4 w5 w6 w7
    eval8 res.1 + c0Eval4 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 * 2 ^ 256 =
      c0Eval4 a0 a1 a2 a3 * eval8 [b0, b1, b2, b3, b4, b5, b6, b7] +
      eval8 [w0, w1, w2, w3, w4, w5, w6, w7] := by
  dsimp only [c1cMul4x8]
  have h0 := c1cStep_spec a0 a1 a2 a3 b0 w0 0#32 0#32 0#32 0#32
  dsimp only at h0
  generalize hr0 : c1cStep a0 a1 a2 a3 b0 w0 0#32 0#32 0#32 0#32 = r0 at h0 ⊢
  have h1 := c1cStep_spec a0 a1 a2 a3 b1 w1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2
  dsimp only at h1
  generalize hr1 : c1cStep a0 a1 a2 a3 b1 w1 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 = r1 at h1 ⊢
  have h2 := c1cStep_spec a0 a1 a2 a3 b2 w2 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2
  dsimp only at h2
  generalize hr2 : c1cStep a0 a1 a2 a3 b2 w2 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 = r2 at h2 ⊢
  have h3 := c1cStep_spec a0 a1 a2 a3 b3 w3 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2
  dsimp only at h3
  generalize hr3 : c1cStep a0 a1 a2 a3 b3 w3 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 = r3 at h3 ⊢
  have h4 := c1cStep_spec a0 a1 a2 a3 b4 w4 r3.2.1 r3.2.2.1 r3.2.2.2.1 r3.2.2.2.2
  dsimp only at h4
  generalize hr4 : c1cStep a0 a1 a2 a3 b4 w4 r3.2.1 r3.2.2.1 r3.2.2.2.1 r3.2.2.2.2 = r4 at h4 ⊢
  have h5 := c1cStep_spec a0 a1 a2 a3 b5 w5 r4.2.1 r4.2.2.1 r4.2.2.2.1 r4.2.2.2.2
  dsimp only at h5
  generalize hr5 : c1cStep a0 a1 a2 a3 b5 w5 r4.2.1 r4.2.2.1 r4.2.2.2.1 r4.2.2.2.2 = r5 at h5 ⊢
  have h6 := c1cStep_spec a0 a1 a2 a3 b6 w6 r5.2.1 r5.2.2.1 r5.2.2.2.1 r5.2.2.2.2
  dsimp only at h6
  generalize hr6 : c1cStep a0 a1 a2 a3 b6 w6 r5.2.1 r5.2.2.1 r5.2.2.2.1 r5.2.2.2.2 = r6 at h6 ⊢
  have h7 := c1cStep_spec a0 a1 a2 a3 b7 w7 r6.2.1 r6.2.2.1 r6.2.2.2.1 r6.2.2.2.2
  dsimp only at h7
  generalize hr7 : c1cStep a0 a1 a2 a3 b7 w7 r6.2.1 r6.2.2.1 r6.2.2.2.1 r6.2.2.2.2 = r7 at h7 ⊢
  have hz : c0Eval4 0#32 0#32 0#32 0#32 = 0 := by simp [c0Eval4]
  rw [hz] at h0
  rw [eval8_8, eval8_8, eval8_8]
  generalize c0Eval4 a0 a1 a2 a3 = A at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  generalize c0Eval4 r0.2.1 r0.2.2.1 r0.2.2.2.1 r0.2.2.2.2 = c0 at h0 h1
  generalize c0Eval4 r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 = c1 at h1 h2
  generalize c0Eval4 r2.2.1 r2.2.2.1 r2.2.2.2.1 r2.2.2.2.2 = c2 at h2 h3
  generalize c0Eval4 r3.2.1 r3.2.2.1 r3.2.2.2.1 r3.2.2.2.2 = c3 at h3 h4
  generalize c0Eval4 r4.2.1 r4.2.2.1 r4.2.2.2.1 r4.2.2.2.2 = c4 at h4 h5
  generalize c0Eval4 r5.2.1 r5.2.2.1 r5.2.2.2.1 r5.2.2.2.2 = c5 at h5 h6
  generalize c0Eval4 r6.2.1 r6.2.2.1 r6.2.2.2.1 r6.2.2.2.2 = c6 at h6 h7
  generalize c0Eval4 r7.2.1 r7.2.2.1 r7.2.2.2.1 r7.2.2.2.2 = c7 at h7 ⊢
  have hd : A * (b0.toNat + 2 ^ 32 * b1.toNat + 2 ^ 64 * b2.toNat + 2 ^ 96 * b3.toNat +
      2 ^ 128 * b4.toNat + 2 ^ 160 * b5.toNat + 2 ^ 192 * b6.toNat + 2 ^ 224 * b7.toNat) =
      A * b0.toNat + 2 ^ 32 * (A * b1.toNat) + 2 ^ 64 * (A * b2.toNat) + 2 ^ 96 * (A * b3.toNat) +
      2 ^ 128 * (A * b4.toNat) + 2 ^ 160 * (A * b5.toNat) + 2 ^ 192 * (A * b6.toNat) +
      2 ^ 224 * (A * b7.toNat) := by
    simp only [Nat.mul_add, Nat.mul_left_comm]
  rw [hd]
  omega

/-! ## 3. Shared 4-Limb P-256 Montgomery Reduction (`L3..L11`) -/

/-- Lane L4/L5 helper: `(w, ra') = a + b + ra` (with `ra ≤ 2`). -/
noncomputable def c1cRed2 (a b ra : BitVec 32) : BitVec 32 × BitVec 32 :=
  let u := a + b
  let w := u + ra
  (w, c0UltBit w ra + c0UltBit u a)

theorem c1cRed2_spec (a b ra : BitVec 32) :
    let r := c1cRed2 a b ra
    r.1.toNat + r.2.toNat * 2 ^ 32 = a.toNat + b.toNat + ra.toNat ∧ r.2.toNat ≤ 2 := by
  dsimp only [c1cRed2]
  have h1 := c0Add_ult_left a b
  have h2 := c0Add_ult_right (a + b) ra
  have hc1 := c0UltBit_le1 (a + b) a
  have hc2 := c0UltBit_le1 (a + b + ra) ra
  have hs : (c0UltBit (a + b + ra) ra + c0UltBit (a + b) a).toNat =
      (c0UltBit (a + b + ra) ra).toNat + (c0UltBit (a + b) a).toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hs]
  omega

/-- Lane L6 helper: `(w, ra') = a + b + c + ra`. -/
noncomputable def c1cRed3 (a b c ra : BitVec 32) : BitVec 32 × BitVec 32 :=
  let u1 := a + b
  let u2 := u1 + c
  let w := u2 + ra
  (w, c0UltBit w ra + (c0UltBit u1 a + c0UltBit u2 c))

theorem c1cRed3_spec (a b c ra : BitVec 32) :
    let r := c1cRed3 a b c ra
    r.1.toNat + r.2.toNat * 2 ^ 32 = a.toNat + b.toNat + c.toNat + ra.toNat ∧ r.2.toNat ≤ 3 := by
  dsimp only [c1cRed3]
  have h1 := c0Add_ult_left a b
  have h2 := c0Add_ult_right (a + b) c
  have h3 := c0Add_ult_right (a + b + c) ra
  have hc1 := c0UltBit_le1 (a + b) a
  have hc2 := c0UltBit_le1 (a + b + c) c
  have hc3 := c0UltBit_le1 (a + b + c + ra) ra
  generalize hu1 : a + b = u1 at h1 h2 h3 hc1 hc2 hc3 ⊢
  generalize hu2 : u1 + c = u2 at h2 h3 hc2 hc3 ⊢
  generalize hw : u2 + ra = w at h3 hc3 ⊢
  have hs : (c0UltBit w ra + (c0UltBit u1 a + c0UltBit u2 c)).toNat =
      (c0UltBit w ra).toNat + (c0UltBit u1 a).toNat + (c0UltBit u2 c).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  rw [hs]
  omega

/-- Lane L7 helper: `(w, ra') = (s7 - s0 + 2^32) + s1 + ra`. -/
noncomputable def c1cRedL7 (s7 s0 s1 ra : BitVec 32) : BitVec 32 × BitVec 32 :=
  let u1 := s7 - s0
  let c1 := c0UltBit s7 s0 ^^^ 1#32
  let u2 := u1 + s1
  let w := u2 + ra
  (w, c0UltBit w ra + (c1 + c0UltBit u2 s1))

theorem c1cRedL7_spec (s7 s0 s1 ra : BitVec 32) :
    let r := c1cRedL7 s7 s0 s1 ra
    r.1.toNat + r.2.toNat * 2 ^ 32 + s0.toNat =
      s7.toNat + 2 ^ 32 + s1.toNat + ra.toNat ∧ r.2.toNat ≤ 3 := by
  dsimp only [c1cRedL7]
  have h1 := c0Sub_bias_nat s7 s0
  have h2 := c0Add_ult_right (s7 - s0) s1
  have h3 := c0Add_ult_right (s7 - s0 + s1) ra
  have hc1 : (c0UltBit s7 s0 ^^^ 1#32).toNat ≤ 1 := by
    unfold c0UltBit
    split
    · decide
    · decide
  have hc2 := c0UltBit_le1 (s7 - s0 + s1) s1
  have hc3 := c0UltBit_le1 (s7 - s0 + s1 + ra) ra
  have hs0 := s0.isLt
  generalize hu1 : s7 - s0 = u1 at h1 h2 h3 hc2 hc3 ⊢
  generalize hu2 : u1 + s1 = u2 at h2 h3 hc2 hc3 ⊢
  generalize hw : u2 + ra = w at h3 hc3 ⊢
  generalize hc1v : c0UltBit s7 s0 ^^^ 1#32 = c1 at h1 hc1 ⊢
  have hs : (c0UltBit w ra + (c1 + c0UltBit u2 s1)).toNat =
      (c0UltBit w ra).toNat + c1.toNat + (c0UltBit u2 s1).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  rw [hs]
  omega

/-- Lane L8/L9 helper: `(w, ra') = t + ra + ~neg + p1 + p2`. -/
noncomputable def c1cRedNot2 (t ra neg p1 p2 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let u1 := t + ra
  let u2 := u1 + ~~~neg
  let u3 := u2 + p1
  let w := u3 + p2
  (w, c0UltBit u1 ra + c0UltBit u2 (~~~neg) + c0UltBit u3 p1 + c0UltBit w p2)

theorem c1cRedNot2_spec (t ra neg p1 p2 : BitVec 32) :
    let r := c1cRedNot2 t ra neg p1 p2
    r.1.toNat + r.2.toNat * 2 ^ 32 + neg.toNat =
      t.toNat + ra.toNat + (2 ^ 32 - 1) + p1.toNat + p2.toNat ∧ r.2.toNat ≤ 4 := by
  dsimp only [c1cRedNot2]
  have h1 := c0Add_ult_right t ra
  have h2 := c0Add_ult_right (t + ra) (~~~neg)
  have h3 := c0Add_ult_right (t + ra + ~~~neg) p1
  have h4 := c0Add_ult_right (t + ra + ~~~neg + p1) p2
  have hc1 := c0UltBit_le1 (t + ra) ra
  have hc2 := c0UltBit_le1 (t + ra + ~~~neg) (~~~neg)
  have hc3 := c0UltBit_le1 (t + ra + ~~~neg + p1) p1
  have hc4 := c0UltBit_le1 (t + ra + ~~~neg + p1 + p2) p2
  have hn := bv32_not_toNat neg
  have hneg := neg.isLt
  generalize hu1 : t + ra = u1 at h1 h2 h3 h4 hc1 hc2 hc3 hc4 ⊢
  generalize hu2 : u1 + ~~~neg = u2 at h2 h3 h4 hc2 hc3 hc4 ⊢
  generalize hu3 : u2 + p1 = u3 at h3 h4 hc3 hc4 ⊢
  generalize hw : u3 + p2 = w at h4 hc4 ⊢
  have hs : (c0UltBit u1 ra + c0UltBit u2 (~~~neg) + c0UltBit u3 p1 + c0UltBit w p2).toNat =
      (c0UltBit u1 ra).toNat + (c0UltBit u2 (~~~neg)).toNat +
      (c0UltBit u3 p1).toNat + (c0UltBit w p2).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
    omega
  rw [hs]
  omega

/-- Lane L10 helper: `(w, ra') = t + ra + ~neg + p1`. -/
noncomputable def c1cRedNot1 (t ra neg p1 : BitVec 32) : BitVec 32 × BitVec 32 :=
  let u1 := t + ra
  let u2 := u1 + ~~~neg
  let w := u2 + p1
  (w, c0UltBit u1 ra + c0UltBit u2 (~~~neg) + c0UltBit w p1)

theorem c1cRedNot1_spec (t ra neg p1 : BitVec 32) :
    let r := c1cRedNot1 t ra neg p1
    r.1.toNat + r.2.toNat * 2 ^ 32 + neg.toNat =
      t.toNat + ra.toNat + (2 ^ 32 - 1) + p1.toNat ∧ r.2.toNat ≤ 3 := by
  dsimp only [c1cRedNot1]
  have h1 := c0Add_ult_right t ra
  have h2 := c0Add_ult_right (t + ra) (~~~neg)
  have h3 := c0Add_ult_right (t + ra + ~~~neg) p1
  have hc1 := c0UltBit_le1 (t + ra) ra
  have hc2 := c0UltBit_le1 (t + ra + ~~~neg) (~~~neg)
  have hc3 := c0UltBit_le1 (t + ra + ~~~neg + p1) p1
  have hn := bv32_not_toNat neg
  have hneg := neg.isLt
  generalize hu1 : t + ra = u1 at h1 h2 h3 hc1 hc2 hc3 ⊢
  generalize hu2 : u1 + ~~~neg = u2 at h2 h3 hc2 hc3 ⊢
  generalize hw : u2 + p1 = w at h3 hc3 ⊢
  have hs : (c0UltBit u1 ra + c0UltBit u2 (~~~neg) + c0UltBit w p1).toNat =
      (c0UltBit u1 ra).toNat + (c0UltBit u2 (~~~neg)).toNat + (c0UltBit w p1).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]
    omega
  rw [hs]
  omega

/-- Lane L11 helper: `(w7, c11, b11)` for `x26 + ra10 + q3 - 1`. -/
noncomputable def c1cRedL11 (x26 ra10 q3 : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let u1 := x26 + ra10
  let u2 := u1 + q3
  let b11 := c0UltBit u2 1#32
  (u2 + 0xffffffff#32, c0UltBit u1 ra10 + c0UltBit u2 q3, b11)

theorem c1cRedL11_spec (x26 ra10 q3 : BitVec 32) :
    let r := c1cRedL11 x26 ra10 q3
    r.1.toNat + 1 + r.2.1.toNat * 2 ^ 32 =
      x26.toNat + ra10.toNat + q3.toNat + r.2.2.toNat * 2 ^ 32 ∧
    r.2.1.toNat ≤ 2 ∧ r.2.2.toNat ≤ 1 := by
  dsimp only [c1cRedL11]
  have h1 := c0Add_ult_right x26 ra10
  have h2 := c0Add_ult_right (x26 + ra10) q3
  have hc1 := c0UltBit_le1 (x26 + ra10) ra10
  have hc2 := c0UltBit_le1 (x26 + ra10 + q3) q3
  have hb := c0UltBit_le1 (x26 + ra10 + q3) 1#32
  generalize hu1 : x26 + ra10 = u1 at h1 h2 hc1 hc2 hb ⊢
  generalize hu2 : u1 + q3 = u2 at h2 hc2 hb ⊢
  have hu := u2.isLt
  have hbu := c0UltBit_toNat u2 1#32
  have h1n : (1#32 : BitVec 32).toNat = 1 := rfl
  have hfn : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
  rw [h1n] at hbu
  have hadd : (u2 + 0xffffffff#32).toNat = (u2.toNat + (2 ^ 32 - 1)) % 2 ^ 32 := by
    rw [BitVec.toNat_add, hfn]
  have h7 : (u2 + 0xffffffff#32).toNat + 1 = u2.toNat + (c0UltBit u2 1#32).toNat * 2 ^ 32 := by
    rw [hbu, hadd]
    split <;> omega
  have hcs : (c0UltBit u1 ra10 + c0UltBit u2 q3).toNat =
      (c0UltBit u1 ra10).toNat + (c0UltBit u2 q3).toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hcs]
  omega

/-- Pure limb-level model of `.Lc1c_jdone` (`0x3d4..0x4e0`), taking `S[0..7]`,
`S[8..11] = (t0, t1, t2, x26)`, and `w8Prev`, returning `(W[0..7], w8Out)`. -/
noncomputable def c1cMontRed4 (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8Prev : BitVec 32) :
    List (BitVec 32) × BitVec 32 :=
  let q3 := s0 + s3
  let ra3 := c0UltBit q3 s0
  let l4 := c1cRed2 s1 s4 ra3
  let l5 := c1cRed2 s2 s5 l4.2
  let l6 := c1cRed3 q3 s6 s0 l5.2
  let l7 := c1cRedL7 s7 s0 s1 l6.2
  let l8 := c1cRedNot2 t0 (l7.2 + w8Prev) s1 s2 s0
  let l9 := c1cRedNot2 t1 l8.2 s2 q3 s1
  let l10 := c1cRedNot1 t2 l9.2 q3 s2
  let l11 := c1cRedL11 x26 l10.2 q3
  ([l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1], l11.2.1 - l11.2.2)

private theorem c1cMontRed4_nat_combine
    {s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8Prev q3 : Nat}
    {w0 w1 w2 w3 w4 w5 w6 w7 ra3 ra4 ra5 ra6 ra7 ra8 ra9 ra10 c11 b11 : Nat}
    (hL3 : q3 + ra3 * 2 ^ 32 = s0 + s3)
    (hL4 : w0 + ra4 * 2 ^ 32 = s1 + s4 + ra3)
    (hL5 : w1 + ra5 * 2 ^ 32 = s2 + s5 + ra4)
    (hL6 : w2 + ra6 * 2 ^ 32 = q3 + s6 + s0 + ra5)
    (hL7 : w3 + ra7 * 2 ^ 32 + s0 = s7 + 2 ^ 32 + s1 + ra6)
    (hL8 : w4 + ra8 * 2 ^ 32 + s1 = t0 + ra7 + w8Prev + (2 ^ 32 - 1) + s2 + s0)
    (hL9 : w5 + ra9 * 2 ^ 32 + s2 = t1 + ra8 + (2 ^ 32 - 1) + q3 + s1)
    (hL10 : w6 + ra10 * 2 ^ 32 + q3 = t2 + ra9 + (2 ^ 32 - 1) + s2)
    (hL11 : w7 + 1 + c11 * 2 ^ 32 = x26 + ra10 + q3 + b11 * 2 ^ 32) :
    (w0 + 2 ^ 32 * w1 + 2 ^ 64 * w2 + 2 ^ 96 * w3 +
      2 ^ 128 * w4 + 2 ^ 160 * w5 + 2 ^ 192 * w6 + 2 ^ 224 * w7 + c11 * 2 ^ 256) * 2 ^ 128 =
    (s0 + 2 ^ 32 * s1 + 2 ^ 64 * s2 + 2 ^ 96 * s3 +
      2 ^ 128 * s4 + 2 ^ 160 * s5 + 2 ^ 192 * s6 + 2 ^ 224 * s7 +
      (t0 + t1 * 2 ^ 32 + t2 * 2 ^ 64 + x26 * 2 ^ 96) * 2 ^ 256) +
      w8Prev * 2 ^ 256 +
      (s0 + s1 * 2 ^ 32 + s2 * 2 ^ 64 + q3 * 2 ^ 96) * p256 +
      b11 * (2 ^ 256 * 2 ^ 128) := by
  have hp : (p256 : Int) = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by decide
  have i3 : (q3 : Int) + ra3 * 2 ^ 32 = s0 + s3 := by omega
  have i4 : (w0 : Int) + ra4 * 2 ^ 32 = s1 + s4 + ra3 := by omega
  have i5 : (w1 : Int) + ra5 * 2 ^ 32 = s2 + s5 + ra4 := by omega
  have i6 : (w2 : Int) + ra6 * 2 ^ 32 = q3 + s6 + s0 + ra5 := by omega
  have i7 : (w3 : Int) + ra7 * 2 ^ 32 + s0 = s7 + 2 ^ 32 + s1 + ra6 := by omega
  have i8 : (w4 : Int) + ra8 * 2 ^ 32 + s1 =
      t0 + ra7 + w8Prev + (2 ^ 32 - 1) + s2 + s0 := by omega
  have i9 : (w5 : Int) + ra9 * 2 ^ 32 + s2 =
      t1 + ra8 + (2 ^ 32 - 1) + q3 + s1 := by omega
  have i10 : (w6 : Int) + ra10 * 2 ^ 32 + q3 =
      t2 + ra9 + (2 ^ 32 - 1) + s2 := by omega
  have i11 : (w7 : Int) + 1 + c11 * 2 ^ 32 = x26 + ra10 + q3 + b11 * 2 ^ 32 := by omega
  have hsumI : ((w0 : Int) + 2 ^ 32 * w1 + 2 ^ 64 * w2 + 2 ^ 96 * w3 +
      2 ^ 128 * w4 + 2 ^ 160 * w5 + 2 ^ 192 * w6 + 2 ^ 224 * w7 + c11 * 2 ^ 256) * 2 ^ 128 =
      ((s0 : Int) + 2 ^ 32 * s1 + 2 ^ 64 * s2 + 2 ^ 96 * s3 +
        2 ^ 128 * s4 + 2 ^ 160 * s5 + 2 ^ 192 * s6 + 2 ^ 224 * s7 +
        (t0 + t1 * 2 ^ 32 + t2 * 2 ^ 64 + x26 * 2 ^ 96) * 2 ^ 256) +
      w8Prev * 2 ^ 256 +
      (s0 + s1 * 2 ^ 32 + s2 * 2 ^ 64 + q3 * 2 ^ 96) * (p256 : Int) +
      b11 * ((2 ^ 256 : Int) * 2 ^ 128) := by
    clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11
    rw [hp]
    omega
  exact_mod_cast hsumI

/-- Exact integer identity & carry bound for `c1cMontRed4`. -/
theorem c1cMontRed4_spec (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8Prev : BitVec 32)
    (hw8 : w8Prev.toNat ≤ 1)
    (hbound : c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 + w8Prev.toNat * 2 ^ 256 +
      c0Eval4 s0 s1 s2 (s0 + s3) * p256 < 2 * (2 ^ 256 * 2 ^ 128)) :
    let res := c1cMontRed4 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8Prev
    res.1.length = 8 ∧
    res.2.toNat ≤ 1 ∧
    (eval8 res.1 + res.2.toNat * 2 ^ 256) * 2 ^ 128 =
      c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 + w8Prev.toNat * 2 ^ 256 +
      c0Eval4 s0 s1 s2 (s0 + s3) * p256 := by
  dsimp only [c1cMontRed4]
  have hL3 := c0Add_ult_left s0 s3
  generalize hq3 : s0 + s3 = q3 at hL3 hbound ⊢
  generalize hra3 : c0UltBit q3 s0 = ra3 at hL3 ⊢
  have hL4 := c1cRed2_spec s1 s4 ra3
  dsimp only at hL4
  generalize hl4 : c1cRed2 s1 s4 ra3 = l4 at hL4 ⊢
  have hL5 := c1cRed2_spec s2 s5 l4.2
  dsimp only at hL5
  generalize hl5 : c1cRed2 s2 s5 l4.2 = l5 at hL5 ⊢
  have hL6 := c1cRed3_spec q3 s6 s0 l5.2
  dsimp only at hL6
  generalize hl6 : c1cRed3 q3 s6 s0 l5.2 = l6 at hL6 ⊢
  have hL7 := c1cRedL7_spec s7 s0 s1 l6.2
  dsimp only at hL7
  generalize hl7 : c1cRedL7 s7 s0 s1 l6.2 = l7 at hL7 ⊢
  have hra7w : (l7.2 + w8Prev).toNat = l7.2.toNat + w8Prev.toNat := by
    rw [BitVec.toNat_add]
    omega
  have hL8 := c1cRedNot2_spec t0 (l7.2 + w8Prev) s1 s2 s0
  dsimp only at hL8
  rw [hra7w] at hL8
  generalize hl8 : c1cRedNot2 t0 (l7.2 + w8Prev) s1 s2 s0 = l8 at hL8 ⊢
  have hL9 := c1cRedNot2_spec t1 l8.2 s2 q3 s1
  dsimp only at hL9
  generalize hl9 : c1cRedNot2 t1 l8.2 s2 q3 s1 = l9 at hL9 ⊢
  have hL10 := c1cRedNot1_spec t2 l9.2 q3 s2
  dsimp only at hL10
  generalize hl10 : c1cRedNot1 t2 l9.2 q3 s2 = l10 at hL10 ⊢
  have hL11 := c1cRedL11_spec x26 l10.2 q3
  dsimp only at hL11
  generalize hl11 : c1cRedL11 x26 l10.2 q3 = l11 at hL11 ⊢
  have hcomb : (eval8 [l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1] +
      l11.2.1.toNat * 2 ^ 256) * 2 ^ 128 =
      c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 + w8Prev.toNat * 2 ^ 256 +
      c0Eval4 s0 s1 s2 q3 * p256 + l11.2.2.toNat * (2 ^ 256 * 2 ^ 128) := by
    rw [eval8_8, c0Eval12, eval8_8, c0Eval4]
    exact c1cMontRed4_nat_combine hL3 hL4.1 hL5.1 hL6.1 hL7.1
      (by simpa [Nat.add_assoc] using hL8.1) hL9.1 hL10.1 hL11.1
  have hwe : eval8 [l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1] < 2 ^ 256 :=
    eval8_lt_pow256 rfl
  have hc11_le : l11.2.1.toNat ≤ 2 := hL11.2.1
  have hb11_le : l11.2.2.toNat ≤ 1 := hL11.2.2
  clear hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hq3 hra3 hl4 hl5 hl6 hl7 hra7w hl8 hl9 hl10 hl11
  generalize eval8 [l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1] = E at hcomb hwe ⊢
  generalize c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 + w8Prev.toNat * 2 ^ 256 +
    c0Eval4 s0 s1 s2 q3 * p256 = S at hcomb hbound ⊢
  have hlt1 : l11.2.2.toNat ≤ l11.2.1.toNat := by
    have : 2 ^ 256 * 2 ^ 128 = 2 ^ 384 := by decide
    rw [this] at hcomb
    omega
  have hw8_eq : (l11.2.1 - l11.2.2).toNat = l11.2.1.toNat - l11.2.2.toNat := by
    rw [BitVec.toNat_sub]
    omega
  have hmul_sub : (E + (l11.2.1.toNat - l11.2.2.toNat) * 2 ^ 256) * 2 ^ 128 = S := by
    have : (l11.2.1.toNat - l11.2.2.toNat) * 2 ^ 256 * 2 ^ 128 +
        l11.2.2.toNat * (2 ^ 256 * 2 ^ 128) = l11.2.1.toNat * 2 ^ 256 * 2 ^ 128 := by
      rw [Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel hlt1, ← Nat.mul_assoc]
    rw [Nat.add_mul] at hcomb ⊢
    lia
  refine ⟨rfl, ?_, ?_⟩
  · rw [hw8_eq]
    have : 2 * (2 ^ 256 * 2 ^ 128) = (2 * 2 ^ 256) * 2 ^ 128 := by rw [Nat.mul_assoc]
    rw [this] at hbound
    have hlt2 := Nat.lt_of_mul_lt_mul_right (a := 2 ^ 128) (by omega :
      (E + (l11.2.1.toNat - l11.2.2.toNat) * 2 ^ 256) * 2 ^ 128 < (2 * 2 ^ 256) * 2 ^ 128)
    omega
  · rw [hw8_eq]
    exact hmul_sub

/-! ## 4. Full 2-Pass CIOS + Lazy Fold Algebraic Specification -/

/-- One 4-limb CIOS pass (multiply `A_half * B + W` then 4-limb MontRed). -/
noncomputable def c1cPass (a0 a1 a2 a3 : BitVec 32) (bs ws : List (BitVec 32))
    (w8Prev : BitVec 32) : List (BitVec 32) × BitVec 32 :=
  match bs, ws with
  | [b0, b1, b2, b3, b4, b5, b6, b7], [w0, w1, w2, w3, w4, w5, w6, w7] =>
    let m := c1cMul4x8 a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 w3 w4 w5 w6 w7
    match m.1 with
    | [s0, s1, s2, s3, s4, s5, s6, s7] =>
      c1cMontRed4 s0 s1 s2 s3 s4 s5 s6 s7 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2 w8Prev
    | _ => ([], 0#32)
  | _, _ => ([], 0#32)

theorem c1cPass_spec (a0 a1 a2 a3 : BitVec 32) {bs ws : List (BitVec 32)} {w8Prev : BitVec 32}
    (hbs : bs.length = 8) (hws : ws.length = 8) (hw8 : w8Prev.toNat ≤ 1)
    (hWlt : eval8 ws + w8Prev.toNat * 2 ^ 256 < 2 ^ 256 + p256) :
    let res := c1cPass a0 a1 a2 a3 bs ws w8Prev
    res.1.length = 8 ∧
    res.2.toNat ≤ 1 ∧
    eval8 res.1 + res.2.toNat * 2 ^ 256 < 2 ^ 256 + p256 ∧
    (eval8 res.1 + res.2.toNat * 2 ^ 256) * 2 ^ 128 % p256 =
      (c0Eval4 a0 a1 a2 a3 * eval8 bs + eval8 ws + w8Prev.toNat * 2 ^ 256) % p256 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
    _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hbs
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3,
    _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hws
  have hm := c1cMul4x8_spec a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 w3 w4 w5 w6 w7
  dsimp only at hm
  have hmlen :
      (c1cMul4x8 a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 w3 w4 w5 w6 w7).1.length = 8 := by
    unfold c1cMul4x8
    rfl
  dsimp only [c1cPass]
  generalize hm_eq :
    c1cMul4x8 a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 w0 w1 w2 w3 w4 w5 w6 w7 = m at hm hmlen ⊢
  rcases m with ⟨ms, t0, t1, t2, x26⟩
  dsimp only at hm hmlen ⊢
  rcases ms with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3,
    _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hmlen
  have hev12 : c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 =
      c0Eval4 a0 a1 a2 a3 * eval8 [b0, b1, b2, b3, b4, b5, b6, b7] +
      eval8 [w0, w1, w2, w3, w4, w5, w6, w7] := by
    simpa [c0Eval12, c0Eval4] using hm
  have hA : c0Eval4 a0 a1 a2 a3 < 2 ^ 128 := by
    have h0 := a0.isLt
    have h1 := a1.isLt
    have h2 := a2.isLt
    have h3 := a3.isLt
    simp only [c0Eval4]
    omega
  have hQ : c0Eval4 s0 s1 s2 (s0 + s3) < 2 ^ 128 := by
    have h0 := s0.isLt
    have h1 := s1.isLt
    have h2 := s2.isLt
    have h3 := (s0 + s3).isLt
    simp only [c0Eval4]
    omega
  have hB := eval8_lt_pow256 (ws := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl
  have hAB : c0Eval4 a0 a1 a2 a3 * eval8 [b0, b1, b2, b3, b4, b5, b6, b7] ≤
      (2 ^ 128 - 1) * (2 ^ 256 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hQP : c0Eval4 s0 s1 s2 (s0 + s3) * p256 ≤ (2 ^ 128 - 1) * p256 :=
    Nat.mul_le_mul (by omega) (Nat.le_refl _)
  have hsumLt : c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 + w8Prev.toNat * 2 ^ 256 +
      c0Eval4 s0 s1 s2 (s0 + s3) * p256 < (2 ^ 256 + p256) * 2 ^ 128 := by
    rw [hev12]
    have hp := p256_formula
    clear hm_eq hm hmlen
    omega
  have hbound : c0Eval12 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 + w8Prev.toNat * 2 ^ 256 +
      c0Eval4 s0 s1 s2 (s0 + s3) * p256 < 2 * (2 ^ 256 * 2 ^ 128) := by
    have hp := p256_lt_pow256
    have : (2 ^ 256 + p256) * 2 ^ 128 < 2 * (2 ^ 256 * 2 ^ 128) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
    exact Nat.lt_trans hsumLt this
  have hred := c1cMontRed4_spec s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 x26 w8Prev hw8 hbound
  dsimp only at hred ⊢
  refine ⟨hred.1, hred.2.1, ?_, ?_⟩
  · have hmul := hred.2.2
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ 128) ?_
    rw [hmul]
    exact hsumLt
  · rw [hred.2.2, hev12, Nat.add_mul_mod_self_right]

/-- Full 2-pass CIOS + `.Llazy_fold_add_reg` limb specification of `fe_mul` (`0x1ac..0x504`). -/
noncomputable def c1cFeMulLimbs (xs bs : List (BitVec 32)) : List (BitVec 32) :=
  match xs with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let p1 := c1cPass a0 a1 a2 a3 bs [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] 0#32
    let p2 := c1cPass a4 a5 a6 a7 bs p1.1 p1.2
    match p2.1 with
    | [u0, u1, u2, u3, u4, u5, u6, u7] => foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 p2.2
    | _ => []
  | _ => []

/-- **Algebraic Soundness of `fe_mul` (`FE_MUL_CIOS_COMPACT`):**
for ANY 8-limb inputs `xs`, `bs`, `c1cFeMulLimbs xs bs` has length 8 and satisfies
`eval8 (c1cFeMulLimbs xs bs) % p256 = montMul (eval8 xs) (eval8 bs)`. -/
theorem c1cFeMulLimbs_spec {xs bs : List (BitVec 32)}
    (hxs : xs.length = 8) (hbs : bs.length = 8) :
    (c1cFeMulLimbs xs bs).length = 8 ∧
    eval8 (c1cFeMulLimbs xs bs) % p256 = montMul (eval8 xs) (eval8 bs) := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3,
    _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hxs
  have hz8 : eval8 [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] = 0 := by
    rw [eval8_8]
    rfl
  have hp1 := c1cPass_spec a0 a1 a2 a3 hbs
    (ws := [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]) (w8Prev := 0#32) rfl (by decide)
    (by
      rw [hz8]
      decide)
  dsimp only at hp1
  generalize hp1_eq : c1cPass a0 a1 a2 a3 bs
    [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] 0#32 = p1 at hp1
  have hp2 := c1cPass_spec a4 a5 a6 a7 hbs hp1.1 hp1.2.1 hp1.2.2.1
  dsimp only at hp2
  generalize hp2_eq : c1cPass a4 a5 a6 a7 bs p1.1 p1.2 = p2 at hp2
  have hp2len : p2.1.length = 8 := hp2.1
  rcases hp2list : p2.1 with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3,
    _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try
    (rw [hp2list] at hp2len
     simp at hp2len)
  have hfold := foldAddLimbs_eval8 u0 u1 u2 u3 u4 u5 u6 u7 p2.2 (by omega)
  have hult : eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * p256Delta < 2 ^ 256 := by
    have hlt2 := hp2.2.2.1
    rw [hp2list] at hlt2
    have hle1 := hp2.2.1
    have hu256 := eval8_lt_pow256 (ws := [u0, u1, u2, u3, u4, u5, u6, u7]) rfl
    have hpd := p256_add_delta
    by_cases hc0 : p2.2.toNat = 0
    · rw [hc0]
      simp [hu256]
    · have hc1 : p2.2.toNat = 1 := by omega
      rw [hc1] at hlt2 ⊢
      omega
  have hmod_fold : eval8 (foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 p2.2) % p256 =
      (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) % p256 := by
    rw [hfold, Nat.mod_eq_of_lt hult]
    have hpd := p256_add_delta
    have hsub : eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256 =
        (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * p256Delta) +
        p2.2.toNat * p256 := by
      have hmul : p2.2.toNat * 2 ^ 256 = p2.2.toNat * p256Delta + p2.2.toNat * p256 := by
        rw [← hpd, Nat.mul_add, Nat.add_comm]
      omega
    rw [hsub, Nat.add_mul_mod_self_right]
  have hAeq : eval8 [a0, a1, a2, a3, a4, a5, a6, a7] =
      c0Eval4 a0 a1 a2 a3 + c0Eval4 a4 a5 a6 a7 * 2 ^ 128 := by
    rw [eval8_8, c0Eval4, c0Eval4]
    omega
  have h256 : (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 256 % p256 =
      (eval8 [a0, a1, a2, a3, a4, a5, a6, a7] * eval8 bs) % p256 := by
    have h1 : (eval8 p1.1 + p1.2.toNat * 2 ^ 256) * 2 ^ 128 % p256 =
        (c0Eval4 a0 a1 a2 a3 * eval8 bs) % p256 := by
      simpa [hz8] using hp1.2.2.2
    have h2 : (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 128 % p256 =
        (c0Eval4 a4 a5 a6 a7 * eval8 bs + (eval8 p1.1 + p1.2.toNat * 2 ^ 256)) % p256 := by
      simpa [hp2list, Nat.add_assoc] using hp2.2.2.2
    have h2' : ((eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 128) *
        2 ^ 128 % p256 =
        ((c0Eval4 a4 a5 a6 a7 * eval8 bs + (eval8 p1.1 + p1.2.toNat * 2 ^ 256)) * 2 ^ 128) %
          p256 := by
      rw [Nat.mul_mod _ (2 ^ 128), h2, ← Nat.mul_mod]
    have hmul : (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 256 =
        ((eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 128) * 2 ^ 128 := by
      have h256eq : (2 ^ 256 : Nat) = 2 ^ 128 * 2 ^ 128 := by decide
      rw [h256eq, ← Nat.mul_assoc]
    have haddm : ∀ x y : Nat, (x + y) % p256 = (x + y % p256) % p256 := fun x y => by
      rw [Nat.add_mod x (y % p256), Nat.mod_mod, ← Nat.add_mod]
    calc (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 256 % p256
      _ = ((eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) * 2 ^ 128) *
            2 ^ 128 % p256 := by rw [hmul]
      _ = (c0Eval4 a4 a5 a6 a7 * eval8 bs + (eval8 p1.1 + p1.2.toNat * 2 ^ 256)) *
            2 ^ 128 % p256 := h2'
      _ = (c0Eval4 a4 a5 a6 a7 * eval8 bs * 2 ^ 128 +
            (eval8 p1.1 + p1.2.toNat * 2 ^ 256) * 2 ^ 128) % p256 := by rw [Nat.add_mul]
      _ = (c0Eval4 a4 a5 a6 a7 * eval8 bs * 2 ^ 128 +
            (eval8 p1.1 + p1.2.toNat * 2 ^ 256) * 2 ^ 128 % p256) % p256 := haddm _ _
      _ = (c0Eval4 a4 a5 a6 a7 * eval8 bs * 2 ^ 128 +
            c0Eval4 a0 a1 a2 a3 * eval8 bs % p256) % p256 := by rw [h1]
      _ = (c0Eval4 a4 a5 a6 a7 * eval8 bs * 2 ^ 128 +
            c0Eval4 a0 a1 a2 a3 * eval8 bs) % p256 := (haddm _ _).symm
      _ = (eval8 [a0, a1, a2, a3, a4, a5, a6, a7] * eval8 bs) % p256 := by
          rw [hAeq, Nat.add_mul]
          refine congrArg (· % p256) ?_
          have hc : c0Eval4 a4 a5 a6 a7 * eval8 bs * 2 ^ 128 =
              c0Eval4 a4 a5 a6 a7 * 2 ^ 128 * eval8 bs := by
            rw [Nat.mul_assoc, Nat.mul_comm (eval8 bs), ← Nat.mul_assoc]
          rw [hc, Nat.add_comm]
  have hlen8 : (foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 p2.2).length = 8 := by
    unfold foldAddLimbs
    rfl
  refine ⟨by simp only [c1cFeMulLimbs, hp1_eq, hp2_eq, hp2list, hlen8], ?_⟩
  simp only [c1cFeMulLimbs, hp1_eq, hp2_eq, hp2list]
  rw [hmod_fold]
  have hinv : (2 ^ 256 * p256RInv) % p256 = 1 := by decide
  have hL : (eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) % p256 =
      ((eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + p2.2.toNat * 2 ^ 256) *
        (2 ^ 256 * p256RInv)) % p256 := by
    rw [Nat.mul_mod _ (2 ^ 256 * p256RInv), hinv, Nat.mul_one, Nat.mod_mod]
  rw [hL, ← Nat.mul_assoc, Nat.mul_mod _ p256RInv, h256, ← Nat.mul_mod]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
