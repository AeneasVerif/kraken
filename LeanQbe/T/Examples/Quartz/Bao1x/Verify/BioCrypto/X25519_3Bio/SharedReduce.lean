/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Shared 512-to-256 Bit Field Reduction `.Lreduce512` (`X25519_3Bio.SharedReduce`)

ONE generic machine-code specification over `CoreExec` (ZERO `Kraken` types in any public
signature) for `.Lreduce512` shared by ALL THREE CORES (`c0 @ 0x0494`, `c1 @ 0x0544`,
`c2 @ 0x03bc`), reducing any 16-word 512-bit value (`t[0..11]` at `0..44(sp)` and `t[12..15]` in
`gp, x27, t1, t0`) modulo `p25519 = 2^255 - 19` into `0..28(a0)`, keeping `a2 = out[7]`, restoring
`sp += frameSz` (`60` on C0/C2, `56` on C1), and returning to `ra`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Bignum (p25519)

/-! ## 1. Pure BitVec & Modular Reduction Arithmetic -/

private theorem addr_add_toNat {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem addr_wordIdx_toNat {a : BitVec 32} (h : a.toNat < 0x1000) :
    (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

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

private theorem bv32_shl1_or_srli31 (x y : BitVec 32) :
    (x <<< 1) ||| y.ushiftRight 31 = (x <<< 1) + y.ushiftRight 31 := by
  have hdisj : ((x <<< 1) &&& y.ushiftRight 31) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    cases i with
    | zero => simp
    | succ k =>
      simp [BitVec.getLsbD_of_ge y (31 + (k + 1)) (by omega)]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm

private theorem ite_bv1_toNat (c : Bool) :
    (if c then (1#32 : BitVec 32) else 0#32).toNat = if c then 1 else 0 := by
  cases c <;> rfl

private theorem bv32_add_assoc_const (a b c : BitVec 32) : a + b + c = a + (b + c) := by grind

private theorem readWords_8_eq (im : Imem) (b : BitVec 32) :
    readWords im b 8 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]; rfl

private theorem readWords_12_eq (im : Imem) (b : BitVec 32) :
    readWords im b 12 =
      [im.readWord (b.extractLsb' 2 10),
       im.readWord ((b + 4#32).extractLsb' 2 10),
       im.readWord ((b + 8#32).extractLsb' 2 10),
       im.readWord ((b + 12#32).extractLsb' 2 10),
       im.readWord ((b + 16#32).extractLsb' 2 10),
       im.readWord ((b + 20#32).extractLsb' 2 10),
       im.readWord ((b + 24#32).extractLsb' 2 10),
       im.readWord ((b + 28#32).extractLsb' 2 10),
       im.readWord ((b + 32#32).extractLsb' 2 10),
       im.readWord ((b + 36#32).extractLsb' 2 10),
       im.readWord ((b + 40#32).extractLsb' 2 10),
       im.readWord ((b + 44#32).extractLsb' 2 10)] := by
  simp only [readWords, bv32_add_assoc_const]; rfl

private def redOut (lo hi cin : BitVec 32) : BitVec 32 := lo + (hi * 38#32 + cin)

private def redCarry (lo hi cin : BitVec 32) : BitVec 32 :=
  let a5 := hi * 38#32 + cin
  let out := lo + a5
  (if a5.ult cin then 1#32 else 0#32) + Kraken.RISCV.rvMulhu hi 38#32 +
    (if out.ult a5 then 1#32 else 0#32)

private theorem red_top_arith (t7 t15 : BitVec 32) :
    let pLo := t15 * 38#32
    let pHi := Kraken.RISCV.rvMulhu t15 38#32
    let a4 := t7 + pLo
    let c0 : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
    let top := ((pHi + c0) <<< 1) ||| a4.ushiftRight 31
    let a2 := (a4 <<< 1).ushiftRight 1
    let cInit := top * 19#32
    top.toNat ≤ 77 ∧ cInit.toNat = 19 * top.toNat ∧ a2.toNat < 2 ^ 31 ∧
    a2.toNat + 2 ^ 31 * top.toNat = t7.toNat + 38 * t15.toNat := by
  dsimp only
  rw [bv32_shl1_or_srli31]
  have hmul := bv32_mul_mulhu_eq t15 38#32
  rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hmul
  have hc0 := bv32_add_carry_eq t7 (t15 * 38#32)
  have ht15 := t15.isLt
  have hpHiLt : (Kraken.RISCV.rvMulhu t15 38#32).toNat < 38 := by omega
  have hc0Le : (if (t7 + t15 * 38#32).ult (t15 * 38#32) then (1#32 : BitVec 32) else 0#32).toNat ≤
    1 := by
    split <;> decide
  have hhi : (Kraken.RISCV.rvMulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32).toNat =
      (Kraken.RISCV.rvMulhu t15 38#32).toNat +
        (if (t7 + t15 * 38#32).ult (t15 * 38#32) then (1#32 : BitVec 32) else 0#32).toNat := by
    rw [BitVec.toNat_add]; omega
  have hsr := bv32_srli31_toNat (t7 + t15 * 38#32)
  have hst := bv32_strip_top_toNat (t7 + t15 * 38#32)
  have ha4Lt := (t7 + t15 * 38#32).isLt
  have htop : (((Kraken.RISCV.rvMulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) +
      (t7 + t15 * 38#32).ushiftRight 31).toNat =
      2 * (Kraken.RISCV.rvMulhu t15 38#32 +
        if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32).toNat +
        (t7 + t15 * 38#32).toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsr]; omega
  have hcInit : ((((Kraken.RISCV.rvMulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) +
      (t7 + t15 * 38#32).ushiftRight 31) * 19#32).toNat =
      19 * (((Kraken.RISCV.rvMulhu t15 38#32 +
        if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) +
        (t7 + t15 * 38#32).ushiftRight 31).toNat := by
    rw [BitVec.toNat_mul, show (19#32 : BitVec 32).toNat = 19 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨by omega, hcInit, by omega, ?_⟩
  rw [htop, hhi, hst, ite_bv1_toNat]; omega

private theorem red_step_arith (lo hi cin : BitVec 32) :
    (redCarry lo hi cin).toNat ≤ 39 ∧
    (redOut lo hi cin).toNat + 2 ^ 32 * (redCarry lo hi cin).toNat =
      lo.toNat + 38 * hi.toNat + cin.toNat := by
  dsimp only [redOut, redCarry]
  have hmul := bv32_mul_mulhu_eq hi 38#32
  rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hmul
  have hhiLt := hi.isLt
  have hpHiLt : (Kraken.RISCV.rvMulhu hi 38#32).toNat < 38 := by omega
  have hc1 := bv32_add_carry_eq (hi * 38#32) cin
  have hc2 := bv32_add_carry_eq lo (hi * 38#32 + cin)
  have hc1Le : (if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hc2Le : (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then
      (1#32 : BitVec 32) else 0#32).toNat ≤ 1 := by split <;> decide
  have hcout : ((if (hi * 38#32 + cin).ult cin then 1#32 else 0#32) +
    Kraken.RISCV.rvMulhu hi 38#32 +
      if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1#32 else 0#32).toNat =
      (if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat +
      (Kraken.RISCV.rvMulhu hi 38#32).toNat +
      (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then (1#32 : BitVec 32) else
        0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; omega
  refine ⟨by omega, ?_⟩
  rw [hcout, ite_bv1_toNat, ite_bv1_toNat]; omega

private theorem red_step_fold (B o w x k c restW restX restO restTop : Nat)
    (h : o + B * k = w + 38 * x + c) (hr : restO + restTop = restW + 38 * restX + k) :
    (o + B * restO) + B * restTop = (w + B * restW) + 38 * (x + B * restX) + c := by
  have h1 : B * restO + B * restTop = B * restW + B * (38 * restX) + B * k := by
    rw [← Nat.mul_add, hr, Nat.mul_add, Nat.mul_add]
  have h2 : B * (38 * restX) = 38 * (B * restX) := by
    rw [← Nat.mul_assoc, Nat.mul_comm B 38, Nat.mul_assoc]
  rw [Nat.mul_add 38]; omega

private theorem red_combine_arith
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 t12 t13 t14 t15 : Nat)
    (o0 o1 o2 o3 o4 o5 o6 o7 a2 top cInit k1 k2 k3 k4 k5 k6 k7 : Nat)
    (hcInit : cInit = 19 * top) (htop : a2 + 2 ^ 31 * top = w7 + 38 * t15)
    (h0 : o0 + 2 ^ 32 * k1 = w0 + 38 * w8 + cInit)
    (h1 : o1 + 2 ^ 32 * k2 = w1 + 38 * w9 + k1)
    (h2 : o2 + 2 ^ 32 * k3 = w2 + 38 * w10 + k2)
    (h3 : o3 + 2 ^ 32 * k4 = w3 + 38 * w11 + k3)
    (h4 : o4 + 2 ^ 32 * k5 = w4 + 38 * t12 + k4)
    (h5 : o5 + 2 ^ 32 * k6 = w5 + 38 * t13 + k5)
    (h6 : o6 + 2 ^ 32 * k7 = w6 + 38 * t14 + k6)
    (h7 : o7 = a2 + k7) :
    (o0 + 2 ^ 32 * (o1 + 2 ^ 32 * (o2 + 2 ^ 32 * (o3 + 2 ^ 32 *
      (o4 + 2 ^ 32 * (o5 + 2 ^ 32 * (o6 + 2 ^ 32 * o7))))))) + top * p25519 =
    (w0 + 2 ^ 32 * (w1 + 2 ^ 32 * (w2 + 2 ^ 32 * (w3 + 2 ^ 32 *
      (w4 + 2 ^ 32 * (w5 + 2 ^ 32 * (w6 + 2 ^ 32 * w7))))))) +
    38 * (w8 + 2 ^ 32 * (w9 + 2 ^ 32 * (w10 + 2 ^ 32 * (w11 + 2 ^ 32 *
      (t12 + 2 ^ 32 * (t13 + 2 ^ 32 * (t14 + 2 ^ 32 * t15))))))) := by
  let B := 2 ^ 32
  let H := 2 ^ 31
  have c7 : o7 + H * top = w7 + 38 * t15 + k7 := by omega
  have c6 := red_step_fold B o6 w6 t14 k7 k6 w7 t15 o7 (H * top) h6 c7
  have c5 := red_step_fold B o5 w5 t13 k6 k5 _ _ _ _ h5 c6
  have c4 := red_step_fold B o4 w4 t12 k5 k4 _ _ _ _ h4 c5
  have c3 := red_step_fold B o3 w3 w11 k4 k3 _ _ _ _ h3 c4
  have c2 := red_step_fold B o2 w2 w10 k3 k2 _ _ _ _ h2 c3
  have c1 := red_step_fold B o1 w1 w9 k2 k1 _ _ _ _ h1 c2
  have c0 := red_step_fold B o0 w0 w8 k1 cInit _ _ _ _ h0 c1
  rw [hcInit] at c0
  have htopEq : B * (B * (B * (B * (B * (B * (B * (H * top))))))) =
      top * (p25519 + 19) := by
    have hpow : B * (B * (B * (B * (B * (B * (B * H)))))) = p25519 + 19 := by decide
    rw [← hpow, Nat.mul_comm top]; simp only [← Nat.mul_assoc]
  have hma : top * (p25519 + 19) = top * p25519 + 19 * top := by
    rw [Nat.mul_add, Nat.mul_comm top 19]
  rw [htopEq, hma, ← Nat.add_assoc] at c0
  exact Nat.add_right_cancel c0

private theorem limbs32Val_16_split (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec
    32) :
    limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =
      (w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat + 2 ^ 32 *
        (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat + 2 ^ 32 * w7.toNat))))))) +
      2 ^ 256 * (w8.toNat + 2 ^ 32 * (w9.toNat + 2 ^ 32 * (w10.toNat + 2 ^ 32 *
        (w11.toNat + 2 ^ 32 * (w12.toNat + 2 ^ 32 * (w13.toNat + 2 ^ 32 *
        (w14.toNat + 2 ^ 32 * w15.toNat))))))) := by
  have hAux : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 hi : Nat),
      a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 *
        (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * (a7 + 2 ^ 32 * hi))))))) =
      (a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 *
        (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * (a6 + 2 ^ 32 * a7))))))) + 2 ^ 256 * hi := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 hi
    simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  dsimp only [limbs32Val]
  simpa only [Nat.mul_zero, Nat.add_zero] using hAux ..

private theorem red_full_mod (lo hi out top : Nat) (h : out + top * p25519 = lo + 38 * hi) :
    out % p25519 = (lo + 2 ^ 256 * hi) % p25519 := by
  have h256 : 2 ^ 256 = 2 * p25519 + 38 := by decide
  rw [h256, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm p25519]
  have h1 : lo + (2 * (hi * p25519) + 38 * hi) = out + (top + 2 * hi) * p25519 := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [h1, Nat.add_mul_mod_self_right]

/-! ## 2. Parametric `.Lreduce512` Instruction Blocks & Step Executors -/

private noncomputable def redTop1Ops (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .imm .addi .x8 .x0 38, 4), (pc + 4, .bin .mul .x15 .x5 .x8, 4),
   (pc + 8, .bin .mulhu .x5 .x5 .x8, 4), (pc + 12, .lw .x14 .x2 28, 2),
   (pc + 14, .bin .add .x14 .x14 .x15, 2), (pc + 16, .bin .sltu .x7 .x14 .x15, 4),
   (pc + 20, .bin .add .x5 .x5 .x7, 2), (pc + 22, .imm .slli .x5 .x5 1, 2)]

private noncomputable def redTop2Ops (pc : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .imm .srli .x13 .x14 31, 4), (pc + 4, .imm .slli .x14 .x14 1, 2),
   (pc + 6, .imm .addi .x15 .x0 19, 2), (pc + 8, .bin .or .x5 .x5 .x13, 4),
   (pc + 12, .imm .srli .x14 .x14 1, 2), (pc + 14, .bin .add .x12 .x0 .x14, 2),
   (pc + 16, .bin .mul .x5 .x5 .x15, 4)]

private noncomputable def redAOps (pc offLo offHi : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .lw .x14 .x2 (Int64.ofNat offLo), 2),
   (pc + 4, .bin .mul .x15 .x13 .x8, 4), (pc + 8, .bin .mulhu .x9 .x13 .x8, 4),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .add .x14 .x14 .x15, 2),
   (pc + 16, .bin .sltu .x5 .x15 .x5, 4), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2),
   (pc + 28, .sw .x14 .x10 (Int64.ofNat offLo), 2)]

private noncomputable def redBOps (pc offLo offHi : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .lw .x13 .x2 (Int64.ofNat offHi), 2), (pc + 2, .bin .mul .x15 .x13 .x8, 4),
   (pc + 6, .bin .mulhu .x9 .x13 .x8, 4), (pc + 10, .lw .x14 .x2 (Int64.ofNat offLo), 2),
   (pc + 12, .bin .add .x15 .x15 .x5, 2), (pc + 14, .bin .sltu .x5 .x15 .x5, 4),
   (pc + 18, .bin .add .x14 .x14 .x15, 2), (pc + 20, .sw .x14 .x10 (Int64.ofNat offLo), 2),
   (pc + 22, .bin .sltu .x15 .x14 .x15, 4), (pc + 26, .bin .add .x5 .x5 .x9, 2),
   (pc + 28, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redRegOps (pc offLo : Nat) (r : Kraken.RISCV.Reg) :
    List (Nat × MiniOp3 × Nat) :=
  [(pc, .bin .mul .x15 r .x8, 4), (pc + 4, .bin .mulhu .x9 r .x8, 4),
   (pc + 8, .lw .x14 .x2 (Int64.ofNat offLo), 2), (pc + 10, .bin .add .x15 .x15 .x5, 2),
   (pc + 12, .bin .sltu .x5 .x15 .x5, 4), (pc + 16, .bin .add .x14 .x14 .x15, 2),
   (pc + 18, .sw .x14 .x10 (Int64.ofNat offLo), 2), (pc + 20, .bin .sltu .x15 .x14 .x15, 4),
   (pc + 24, .bin .add .x5 .x5 .x9, 2), (pc + 26, .bin .add .x5 .x5 .x15, 2)]

private noncomputable def redEpiOps (pc frameSz : Nat) : List (Nat × MiniOp3 × Nat) :=
  [(pc, .bin .add .x12 .x12 .x5, 2), (pc + 2, .sw .x12 .x10 28, 2),
   (pc + 4, .imm .addi .x2 .x2 (Int64.ofNat frameSz), 4)]

@[expose] public section

/-- Exact PC + `.local` event trace of `.Lreduce512` starting at `basePc` (93 steps). -/
def reduce512Evs (basePc : Nat) : List (BitVec 32 × CommEvent) :=
  let loc (off : Nat) : BitVec 32 × CommEvent := (BitVec.ofNat 32 (basePc + off), .local)
  ([0x00, 0x04, 0x08, 0x0c, 0x0e, 0x10, 0x14, 0x16,
    0x18, 0x1c, 0x1e, 0x20, 0x24, 0x26, 0x28,
    0x2c, 0x2e, 0x30, 0x34, 0x38, 0x3a, 0x3c, 0x40, 0x44, 0x46, 0x48,
    0x4a, 0x4c, 0x50, 0x54, 0x56, 0x58, 0x5c, 0x5e, 0x60, 0x64, 0x66,
    0x68, 0x6a, 0x6c, 0x70, 0x74, 0x76, 0x78, 0x7c, 0x80, 0x82, 0x84,
    0x86, 0x88, 0x8c, 0x90, 0x92, 0x94, 0x98, 0x9a, 0x9c, 0xa0, 0xa2,
    0xa4, 0xa8, 0xac, 0xae, 0xb0, 0xb4, 0xb6, 0xb8, 0xbc, 0xbe,
    0xc0, 0xc4, 0xc8, 0xca, 0xcc, 0xd0, 0xd2, 0xd4, 0xd8, 0xda,
    0xdc, 0xe0, 0xe4, 0xe6, 0xe8, 0xec, 0xee, 0xf0, 0xf4, 0xf6,
    0xf8, 0xfa, 0xfc, 0x100].map loc)

end

private theorem red_step_A_exec (ci : CoreImg) (cid : CoreId) {im : Imem}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13 : BitVec 32}
    {pc offLo offHi : Nat}
    (hdec : ci.decodeSLBlock pc 11 = some (redAOps pc offLo offHi))
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hoffHi : (Int64.ofNat offHi).toBitVec.setWidth 32 = BitVec.ofNat 32 offHi)
    (hload : ci.Loaded im)
    (hspLo : isLocalWordAddr (sp + BitVec.ofNat 32 offLo))
    (hspHi : isLocalWordAddr (sp + BitVec.ofNat 32 offHi))
    (hout : ci.isStackAddr (out + BitVec.ofNat 32 offLo)) :
    let lo := im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    let hi := im.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)
    ∃ c' o cout,
      let im' := im.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      CoreExec ci cid ((redAOps pc offLo offHi).map fun t => (BitVec.ofNat 32 t.1, .local))
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩ im c' im' ∧
      ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (pc + 30) ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = t12 ∧ c'.regs.X5 = cout ∧
      c'.regs.X6 = t14 ∧ c'.regs.X8 = 38#32 ∧ c'.regs.X10 = out ∧ c'.regs.X12 = a2 ∧
      c'.gpioMask = gm ∧ c'.eventMask = t13 ∧
      cout.toNat ≤ 39 ∧ o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
      gm, t13, false, none⟩
  have hsome : (ci.decodeSLBlock pc 11).isSome = true := by rw [hdec]; rfl
  have hget : (ci.decodeSLBlock pc 11).get hsome = redAOps pc offLo offHi := by
    simp [hdec]
  have hpre : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 11).get hsome) cIn im [] := by
    rw [hget]
    dsimp only [redAOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [hoffLo, hoffHi]
    exact ⟨hspHi, hspLo, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      hout, trivial⟩
  obtain ⟨hex, hld, _, _⟩ := coreExec_of_sl ci cid pc 11 hload rfl rfl rfl hsome hpre
  rw [hget] at hex hld
  dsimp only [redAOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    evalImmOp3, BioRegs.set, BioRegs.get] at hex hld
  simp only [hoffLo, hoffHi] at hex hld
  have har := red_step_arith (im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10))
    (im.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)) cin
  have hpcN : BitVec.ofNat 32 pc + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 4#32 +
      2#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc + 30) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcN] at hex
  exact ⟨_, _, _, hex, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    har.1, har.2⟩

private theorem red_step_B_exec (ci : CoreImg) (cid : CoreId) {im : Imem}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13 : BitVec 32}
    {pc offLo offHi : Nat}
    (hdec : ci.decodeSLBlock pc 11 = some (redBOps pc offLo offHi))
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hoffHi : (Int64.ofNat offHi).toBitVec.setWidth 32 = BitVec.ofNat 32 offHi)
    (hload : ci.Loaded im)
    (hspLo : isLocalWordAddr (sp + BitVec.ofNat 32 offLo))
    (hspHi : isLocalWordAddr (sp + BitVec.ofNat 32 offHi))
    (hout : ci.isStackAddr (out + BitVec.ofNat 32 offLo)) :
    let lo := im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    let hi := im.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)
    ∃ c' o cout,
      let im' := im.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      CoreExec ci cid ((redBOps pc offLo offHi).map fun t => (BitVec.ofNat 32 t.1, .local))
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩ im c' im' ∧
      ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (pc + 30) ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = t12 ∧ c'.regs.X5 = cout ∧
      c'.regs.X6 = t14 ∧ c'.regs.X8 = 38#32 ∧ c'.regs.X10 = out ∧ c'.regs.X12 = a2 ∧
      c'.gpioMask = gm ∧ c'.eventMask = t13 ∧
      cout.toNat ≤ 39 ∧ o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
      gm, t13, false, none⟩
  have hsome : (ci.decodeSLBlock pc 11).isSome = true := by rw [hdec]; rfl
  have hget : (ci.decodeSLBlock pc 11).get hsome = redBOps pc offLo offHi := by simp [hdec]
  have hpre : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 11).get hsome) cIn im [] := by
    rw [hget]
    dsimp only [redBOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [hoffLo, hoffHi]
    exact ⟨hspHi, trivial, trivial, hspLo, trivial, trivial, trivial, hout, trivial, trivial,
      trivial, trivial⟩
  obtain ⟨hex, hld, _, _⟩ := coreExec_of_sl ci cid pc 11 hload rfl rfl rfl hsome hpre
  rw [hget] at hex hld
  dsimp only [redBOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    evalImmOp3, BioRegs.set, BioRegs.get] at hex hld
  simp only [hoffLo, hoffHi] at hex hld
  have har := red_step_arith (im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10))
    (im.readWord ((sp + BitVec.ofNat 32 offHi).extractLsb' 2 10)) cin
  have hpcN : BitVec.ofNat 32 pc + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 +
      4#32 + 2#32 + 2#32 = BitVec.ofNat 32 (pc + 30) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcN] at hex
  exact ⟨_, _, _, hex, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    har.1, har.2⟩

private theorem red_step_reg_exec (ci : CoreImg) (cid : CoreId) {im : Imem}
    {x1 sp t12 x4 cin t14 x7 x9 out x11 a2 x13 x14 x15 gm t13 : BitVec 32}
    {pc offLo : Nat} {r : Kraken.RISCV.Reg} (hr : r = .x3 ∨ r = .x27 ∨ r = .x6)
    (hdec : ci.decodeSLBlock pc 10 = some (redRegOps pc offLo r))
    (hoffLo : (Int64.ofNat offLo).toBitVec.setWidth 32 = BitVec.ofNat 32 offLo)
    (hload : ci.Loaded im)
    (hspLo : isLocalWordAddr (sp + BitVec.ofNat 32 offLo))
    (hout : ci.isStackAddr (out + BitVec.ofNat 32 offLo)) :
    let lo := im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)
    let hi := match r with | .x3 => t12 | .x27 => t13 | _ => t14
    ∃ c' o cout,
      let im' := im.writeWord ((out + BitVec.ofNat 32 offLo).extractLsb' 2 10) o
      CoreExec ci cid ((redRegOps pc offLo r).map fun t => (BitVec.ofNat 32 t.1, .local))
        ⟨BitVec.ofNat 32 pc,
          ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
          gm, t13, false, none⟩ im c' im' ∧
      ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = BitVec.ofNat 32 (pc + 28) ∧
      c'.regs.X1 = x1 ∧ c'.regs.X2 = sp ∧ c'.regs.X3 = t12 ∧ c'.regs.X5 = cout ∧
      c'.regs.X6 = t14 ∧ c'.regs.X8 = 38#32 ∧ c'.regs.X10 = out ∧ c'.regs.X12 = a2 ∧
      c'.gpioMask = gm ∧ c'.eventMask = t13 ∧
      cout.toNat ≤ 39 ∧ o.toNat + 2 ^ 32 * cout.toNat = lo.toNat + 38 * hi.toNat + cin.toNat := by
  let cIn : BioCoreState :=
    ⟨BitVec.ofNat 32 pc,
      ⟨x1, sp, t12, x4, cin, t14, x7, 38#32, x9, out, x11, a2, x13, x14, x15⟩,
      gm, t13, false, none⟩
  have hsome : (ci.decodeSLBlock pc 10).isSome = true := by rw [hdec]; rfl
  have hget : (ci.decodeSLBlock pc 10).get hsome = redRegOps pc offLo r := by simp [hdec]
  have hpcN : BitVec.ofNat 32 pc + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 +
      2#32 + 2#32 = BitVec.ofNat 32 (pc + 28) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rcases hr with rfl | rfl | rfl
  · have hpre : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 10).get hsome) cIn im [] := by
      rw [hget]
      dsimp only [redRegOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hoffLo]
      exact ⟨trivial, trivial, hspLo, trivial, trivial, trivial, hout, trivial, trivial, trivial,
        trivial⟩
    obtain ⟨hex, hld, _, _⟩ := coreExec_of_sl ci cid pc 10 hload rfl rfl rfl hsome hpre
    rw [hget] at hex hld
    dsimp only [redRegOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at hex hld
    simp only [hoffLo] at hex hld
    have har := red_step_arith (im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)) t12 cin
    rw [hpcN] at hex
    exact ⟨_, _, _, hex, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      har.1, har.2⟩
  · have hpre : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 10).get hsome) cIn im [] := by
      rw [hget]
      dsimp only [redRegOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hoffLo]
      exact ⟨trivial, trivial, hspLo, trivial, trivial, trivial, hout, trivial, trivial, trivial,
        trivial⟩
    obtain ⟨hex, hld, _, _⟩ := coreExec_of_sl ci cid pc 10 hload rfl rfl rfl hsome hpre
    rw [hget] at hex hld
    dsimp only [redRegOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at hex hld
    simp only [hoffLo] at hex hld
    have har := red_step_arith (im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)) t13 cin
    rw [hpcN] at hex
    exact ⟨_, _, _, hex, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      har.1, har.2⟩
  · have hpre : SLBlockPre3 ci cid ((ci.decodeSLBlock pc 10).get hsome) cIn im [] := by
      rw [hget]
      dsimp only [redRegOps, cIn, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
        evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
      rw [hoffLo]
      exact ⟨trivial, trivial, hspLo, trivial, trivial, trivial, hout, trivial, trivial, trivial,
        trivial⟩
    obtain ⟨hex, hld, _, _⟩ := coreExec_of_sl ci cid pc 10 hload rfl rfl rfl hsome hpre
    rw [hget] at hex hld
    dsimp only [redRegOps, cIn, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
      evalImmOp3, BioRegs.set, BioRegs.get] at hex hld
    simp only [hoffLo] at hex hld
    have har := red_step_arith (im.readWord ((sp + BitVec.ofNat 32 offLo).extractLsb' 2 10)) t14 cin
    rw [hpcN] at hex
    exact ⟨_, _, _, hex, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      har.1, har.2⟩

private theorem red_top_exec (ci : CoreImg) (cid : CoreId) {im : Imem}
    {x1 sp t12 x4 t15 t14 x7 x8 x9 out x11 x12 x13 x14 x15 gm t13 : BitVec 32} {basePc : Nat}
    (hdTop1 : ci.decodeSLBlock basePc 8 = some (redTop1Ops basePc))
    (hdTop2 : ci.decodeSLBlock (basePc + 0x18) 7 = some (redTop2Ops (basePc + 0x18)))
    (hload : ci.Loaded im) (hsp28 : isLocalWordAddr (sp + 28#32)) :
    let t7 := im.readWord ((sp + 28#32).extractLsb' 2 10)
    ∃ (cT : BioCoreState) (top cInit a2 : BitVec 32),
      CoreExec ci cid
        (((redTop1Ops basePc).map fun t => (BitVec.ofNat 32 t.1, .local)) ++
         ((redTop2Ops (basePc + 0x18)).map fun t => (BitVec.ofNat 32 t.1, .local)))
        ⟨BitVec.ofNat 32 basePc,
          ⟨x1, sp, t12, x4, t15, t14, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
          gm, t13, false, none⟩ im cT im ∧
      cT.trapped = false ∧ cT.pendingWb = none ∧
      cT.pc = BitVec.ofNat 32 (basePc + 0x2c) ∧
      cT.regs.X1 = x1 ∧ cT.regs.X2 = sp ∧ cT.regs.X3 = t12 ∧ cT.regs.X5 = cInit ∧
      cT.regs.X6 = t14 ∧ cT.regs.X8 = 38#32 ∧ cT.regs.X10 = out ∧ cT.regs.X12 = a2 ∧
      cT.gpioMask = gm ∧ cT.eventMask = t13 ∧
      top.toNat ≤ 77 ∧ cInit.toNat = 19 * top.toNat ∧ a2.toNat < 2 ^ 31 ∧
      a2.toNat + 2 ^ 31 * top.toNat = t7.toNat + 38 * t15.toNat := by
  let c0 : BioCoreState :=
    ⟨BitVec.ofNat 32 basePc,
      ⟨x1, sp, t12, x4, t15, t14, x7, x8, x9, out, x11, x12, x13, x14, x15⟩,
      gm, t13, false, none⟩
  have hsT1 : (ci.decodeSLBlock basePc 8).isSome = true := by rw [hdTop1]; rfl
  have hgT1 : (ci.decodeSLBlock basePc 8).get hsT1 = redTop1Ops basePc := by simp [hdTop1]
  have hpT1 : SLBlockPre3 ci cid ((ci.decodeSLBlock basePc 8).get hsT1) c0 im [] := by
    rw [hgT1]; dsimp only [redTop1Ops, c0, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, trivial, trivial, hsp28, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨heT1, hldT1, _, _⟩ := coreExec_of_sl ci cid basePc 8 hload rfl rfl rfl hsT1 hpT1
  rw [hgT1] at heT1 hldT1
  dsimp only [redTop1Ops, c0, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT1 hldT1
  have hpcT1 : BitVec.ofNat 32 basePc + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (basePc + 0x18) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcT1] at heT1
  have hsT2 : (ci.decodeSLBlock (basePc + 0x18) 7).isSome = true := by rw [hdTop2]; rfl
  have hgT2 : (ci.decodeSLBlock (basePc + 0x18) 7).get hsT2 = redTop2Ops (basePc + 0x18) := by
    simp [hdTop2]
  have hpT2 : ∀ cT, SLBlockPre3 ci cid ((ci.decodeSLBlock (basePc + 0x18) 7).get hsT2) cT im [] :=
    by
    intro cT
    rw [hgT2]; dsimp only [redTop2Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hRunT2 : ∀ {evs0 cA cT}, CoreExec ci cid evs0 cA im cT im →
      cT.trapped = false → cT.pendingWb = none → cT.pc = BitVec.ofNat 32 (basePc + 0x18) →
      _ := fun _ hntT hnpT hpcT =>
    coreExec_of_sl ci cid (basePc + 0x18) 7 hldT1 hntT hnpT hpcT hsT2 (hpT2 _)
  obtain ⟨heT2, _, _, _⟩ := hRunT2 heT1 rfl rfl rfl
  rw [hgT2] at heT2
  dsimp only [redTop2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heT2
  have hpcT2 : BitVec.ofNat 32 (basePc + 0x18) + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (basePc + 0x2c) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcT2] at heT2
  simp only [show (0#32 + (38 : Int64).toBitVec.setWidth 32) = 38#32 from rfl,
    show (0#32 + (19 : Int64).toBitVec.setWidth 32) = 19#32 from rfl,
    show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add] at heT2
  have htop := red_top_arith (im.readWord ((sp + 28#32).extractLsb' 2 10)) t15
  exact ⟨_, _, _, _, heT1.trans heT2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, htop.1, htop.2.1, htop.2.2.1, htop.2.2.2⟩

/-! ## 3. Generic `.Lreduce512` Theorem & Instantiations for Cores `0, 1, 2` -/

private def Reduce512DecOk (ci : CoreImg) (basePc frameSz : Nat) : Prop :=
  ci.decodeSLBlock basePc 8 = some (redTop1Ops basePc) ∧
  ci.decodeSLBlock (basePc + 0x18) 7 = some (redTop2Ops (basePc + 0x18)) ∧
  ci.decodeSLBlock (basePc + 0x2c) 11 = some (redAOps (basePc + 0x2c) 0 32) ∧
  ci.decodeSLBlock (basePc + 0x4a) 11 = some (redBOps (basePc + 0x4a) 4 36) ∧
  ci.decodeSLBlock (basePc + 0x68) 11 = some (redAOps (basePc + 0x68) 8 40) ∧
  ci.decodeSLBlock (basePc + 0x86) 11 = some (redBOps (basePc + 0x86) 12 44) ∧
  ci.decodeSLBlock (basePc + 0xa4) 10 = some (redRegOps (basePc + 0xa4) 16 .x3) ∧
  ci.decodeSLBlock (basePc + 0xc0) 10 = some (redRegOps (basePc + 0xc0) 20 .x27) ∧
  ci.decodeSLBlock (basePc + 0xdc) 10 = some (redRegOps (basePc + 0xdc) 24 .x6) ∧
  ci.decodeSLBlock (basePc + 0xf8) 3 = some (redEpiOps (basePc + 0xf8) frameSz) ∧
  ci.checkRetAt (basePc + 0x100) = true

private theorem reduce512_spec_generic (ci : CoreImg) (cid : CoreId) (basePc frameSz : Nat)
    (hchk : Reduce512DecOk ci basePc frameSz)
    (hfrSz : (Int64.ofNat frameSz).toBitVec.setWidth 32 = BitVec.ofNat 32 frameSz)
    {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : ci.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 basePc) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (_hspLo : 4 * ci.stackBaseWord ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000)
    (hspAl : sp.toNat % 4 = 0)
    (hoLo : 4 * ci.stackBaseWord ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000)
    (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat) :
    ∃ c' im',
      CoreExec ci cid (reduce512Evs basePc) c im c' im' ∧
      ci.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp + BitVec.ofNat 32 frameSz ∧
      c'.regs.X10 = out ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (out.toNat / 4) (out.toNat / 4 + 8) ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      let T16 := readWords im sp 12 ++ [c.regs.X3, c.eventMask, c.regs.X6, c.regs.X5]
      limbs32Val (readWords im' out 8) % p25519 = limbs32Val T16 % p25519 := by
  rcases hchk with ⟨hdTop1, hdTop2, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hdEpi, hdRet⟩
  rcases c with ⟨pc0, ⟨x1, x2, t12, x4, t15, t14, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, t13, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ha0
  subst tr; subst pw; subst pc0; subst x2; subst x10
  have hspOff : ∀ k, k ≤ 44 → k % 4 = 0 → isLocalWordAddr (sp + BitVec.ofNat 32 k) := fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega⟩
  have houtOff : ∀ k, k ≤ 28 → k % 4 = 0 → ci.isStackAddr (out + BitVec.ofNat 32 k) :=
    fun k hk hm =>
    ⟨by rw [addr_add_toNat (by omega)]; omega, by rw [addr_add_toNat (by omega)]; omega,
     by rw [addr_add_toNat (by omega)]; omega⟩
  have hneSO : ∀ (ks ko : BitVec 32), ks.toNat ≤ 44 → ks.toNat % 4 = 0 →
      ko.toNat ≤ 28 → ko.toNat % 4 = 0 →
      (out + ko).extractLsb' 2 10 ≠ (sp + ks).extractLsb' 2 10 := by
    intro ks ko hks hkms hko hkmo heq
    have h1 := congrArg BitVec.toNat heq
    have hspK : (sp + ks).toNat = sp.toNat + ks.toNat := by
      simp only [BitVec.toNat_add]; omega
    have houtK : (out + ko).toNat = out.toNat + ko.toNat := by
      simp only [BitVec.toNat_add]; omega
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), houtK, hspK] at h1
    omega
  have hneOO : ∀ (k1 k2 : BitVec 32), k1.toNat ≤ 28 → k1.toNat % 4 = 0 →
      k2.toNat ≤ 28 → k2.toNat % 4 = 0 → k1 ≠ k2 →
      (out + k1).extractLsb' 2 10 ≠ (out + k2).extractLsb' 2 10 := by
    intro k1 k2 h1 hm1 h2 hm2 hne heq
    have h := congrArg BitVec.toNat heq
    have hk1 : (out + k1).toNat = out.toNat + k1.toNat := by simp only [BitVec.toNat_add]; omega
    have hk2 : (out + k2).toNat = out.toNat + k2.toNat := by simp only [BitVec.toNat_add]; omega
    rw [addr_wordIdx_toNat (by omega), addr_wordIdx_toNat (by omega), hk1, hk2] at h
    exact hne (BitVec.eq_of_toNat_eq (by omega))
  have hOutRng : ∀ k, k ≤ 28 → k % 4 = 0 →
      out.toNat / 4 ≤ ((out + BitVec.ofNat 32 k).extractLsb' 2 10).toNat ∧
      ((out + BitVec.ofNat 32 k).extractLsb' 2 10).toNat < out.toNat / 4 + 8 := by
    intro k hk hm
    rw [addr_wordIdx_toNat (by rw [addr_add_toNat (by omega)]; omega), addr_add_toNat (by omega)]
    omega
  -- Top1 + Top2
  obtain ⟨cT, top, cInit, a2, heTop, htrT, hpwT, hpcT, hx1T, hx2T, hx3T, hx5T, hx6T, hx8T, hx10T,
    hx12T, hgmT, hemT, htopLe, hcInitEq, ha2Lt, htopEq⟩ :=
    red_top_exec ci cid (x1 := x1) (sp := sp) (t12 := t12) (x4 := x4) (t15 := t15) (t14 := t14)
      (x7 := x7) (x8 := x8) (x9 := x9) (out := out) (x11 := x11) (x12 := x12) (x13 := x13)
      (x14 := x14) (x15 := x15) (gm := gm) (t13 := t13) hdTop1 hdTop2 hload
      (hspOff 28 (by omega) rfl)
  rcases cT with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htrT hpwT hpcT hx1T hx2T hx3T hx5T hx6T hx8T hx10T hx12T hgmT hemT
  rcases htrT with rfl; rcases hpwT with rfl; rcases hpcT with rfl; rcases hx1T.symm with rfl
  rcases hx2T.symm with rfl; rcases hx3T.symm with rfl; rcases hx5T.symm with rfl
  rcases hx6T.symm with rfl; rcases hx8T with rfl; rcases hx10T.symm with rfl
  rcases hx12T.symm with rfl; rcases hgmT.symm with rfl; rcases hemT.symm with rfl
  -- Steps 0..6
  obtain ⟨c1, o0, k1, he0, hld0, htr0, hpw0, hpc0, hx1_0, hx2_0, hx3_0, hx5_0, hx6_0, hx8_0, hx10_0,
    hx12_0, hgm_0, hem_0, _, har0⟩ :=
    red_step_A_exec ci cid hd0 rfl rfl hload (hspOff 0 (by omega) rfl) (hspOff 32 (by omega) rfl)
      (houtOff 0 (by omega) rfl)
  rcases c1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr0 hpw0 hpc0 hx1_0 hx2_0 hx3_0 hx5_0 hx6_0 hx8_0 hx10_0 hx12_0 hgm_0 hem_0
  rcases htr0 with rfl; rcases hpw0 with rfl; rcases hpc0 with rfl; rcases hx1_0.symm with rfl
  rcases hx2_0.symm with rfl; rcases hx3_0.symm with rfl; rcases hx5_0.symm with rfl
  rcases hx6_0.symm with rfl; rcases hx8_0 with rfl; rcases hx10_0.symm with rfl
  rcases hx12_0.symm with rfl; rcases hgm_0.symm with rfl; rcases hem_0.symm with rfl
  obtain ⟨c2, o1, k2, he1, hld1, htr1, hpw1, hpc1, hx1_1, hx2_1, hx3_1, hx5_1, hx6_1, hx8_1, hx10_1,
    hx12_1, hgm_1, hem_1, _, har1⟩ :=
    red_step_B_exec ci cid hd1 rfl rfl hld0 (hspOff 4 (by omega) rfl) (hspOff 36 (by omega) rfl)
      (houtOff 4 (by omega) rfl)
  rcases c2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr1 hpw1 hpc1 hx1_1 hx2_1 hx3_1 hx5_1 hx6_1 hx8_1 hx10_1 hx12_1 hgm_1 hem_1
  rcases htr1 with rfl; rcases hpw1 with rfl; rcases hpc1 with rfl; rcases hx1_1.symm with rfl
  rcases hx2_1.symm with rfl; rcases hx3_1.symm with rfl; rcases hx5_1.symm with rfl
  rcases hx6_1.symm with rfl; rcases hx8_1 with rfl; rcases hx10_1.symm with rfl
  rcases hx12_1.symm with rfl; rcases hgm_1.symm with rfl; rcases hem_1.symm with rfl
  obtain ⟨c3, o2, k3, he2, hld2, htr2, hpw2, hpc2, hx1_2, hx2_2, hx3_2, hx5_2, hx6_2, hx8_2, hx10_2,
    hx12_2, hgm_2, hem_2, _, har2⟩ :=
    red_step_A_exec ci cid hd2 rfl rfl hld1 (hspOff 8 (by omega) rfl) (hspOff 40 (by omega) rfl)
      (houtOff 8 (by omega) rfl)
  rcases c3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr2 hpw2 hpc2 hx1_2 hx2_2 hx3_2 hx5_2 hx6_2 hx8_2 hx10_2 hx12_2 hgm_2 hem_2
  rcases htr2 with rfl; rcases hpw2 with rfl; rcases hpc2 with rfl; rcases hx1_2.symm with rfl
  rcases hx2_2.symm with rfl; rcases hx3_2.symm with rfl; rcases hx5_2.symm with rfl
  rcases hx6_2.symm with rfl; rcases hx8_2 with rfl; rcases hx10_2.symm with rfl
  rcases hx12_2.symm with rfl; rcases hgm_2.symm with rfl; rcases hem_2.symm with rfl
  obtain ⟨c4, o3, k4, he3, hld3, htr3, hpw3, hpc3, hx1_3, hx2_3, hx3_3, hx5_3, hx6_3, hx8_3, hx10_3,
    hx12_3, hgm_3, hem_3, _, har3⟩ :=
    red_step_B_exec ci cid hd3 rfl rfl hld2 (hspOff 12 (by omega) rfl) (hspOff 44 (by omega) rfl)
      (houtOff 12 (by omega) rfl)
  rcases c4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr3 hpw3 hpc3 hx1_3 hx2_3 hx3_3 hx5_3 hx6_3 hx8_3 hx10_3 hx12_3 hgm_3 hem_3
  rcases htr3 with rfl; rcases hpw3 with rfl; rcases hpc3 with rfl; rcases hx1_3.symm with rfl
  rcases hx2_3.symm with rfl; rcases hx3_3.symm with rfl; rcases hx5_3.symm with rfl
  rcases hx6_3.symm with rfl; rcases hx8_3 with rfl; rcases hx10_3.symm with rfl
  rcases hx12_3.symm with rfl; rcases hgm_3.symm with rfl; rcases hem_3.symm with rfl
  obtain ⟨c5, o4, k5, he4, hld4, htr4, hpw4, hpc4, hx1_4, hx2_4, hx3_4, hx5_4, hx6_4, hx8_4, hx10_4,
    hx12_4, hgm_4, hem_4, _, har4⟩ :=
    red_step_reg_exec ci cid (Or.inl rfl) hd4 rfl hld3 (hspOff 16 (by omega) rfl)
      (houtOff 16 (by omega) rfl)
  rcases c5 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr4 hpw4 hpc4 hx1_4 hx2_4 hx3_4 hx5_4 hx6_4 hx8_4 hx10_4 hx12_4 hgm_4 hem_4
  rcases htr4 with rfl; rcases hpw4 with rfl; rcases hpc4 with rfl; rcases hx1_4.symm with rfl
  rcases hx2_4.symm with rfl; rcases hx3_4.symm with rfl; rcases hx5_4.symm with rfl
  rcases hx6_4.symm with rfl; rcases hx8_4 with rfl; rcases hx10_4.symm with rfl
  rcases hx12_4.symm with rfl; rcases hgm_4.symm with rfl; rcases hem_4.symm with rfl
  obtain ⟨c6, o5, k6, he5, hld5, htr5, hpw5, hpc5, hx1_5, hx2_5, hx3_5, hx5_5, hx6_5, hx8_5, hx10_5,
    hx12_5, hgm_5, hem_5, _, har5⟩ :=
    red_step_reg_exec ci cid (Or.inr (Or.inl rfl)) hd5 rfl hld4 (hspOff 20 (by omega) rfl)
      (houtOff 20 (by omega) rfl)
  rcases c6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr5 hpw5 hpc5 hx1_5 hx2_5 hx3_5 hx5_5 hx6_5 hx8_5 hx10_5 hx12_5 hgm_5 hem_5
  rcases htr5 with rfl; rcases hpw5 with rfl; rcases hpc5 with rfl; rcases hx1_5.symm with rfl
  rcases hx2_5.symm with rfl; rcases hx3_5.symm with rfl; rcases hx5_5.symm with rfl
  rcases hx6_5.symm with rfl; rcases hx8_5 with rfl; rcases hx10_5.symm with rfl
  rcases hx12_5.symm with rfl; rcases hgm_5.symm with rfl; rcases hem_5.symm with rfl
  obtain ⟨c7, o6, k7, he6, hld6, htr6, hpw6, hpc6, hx1_6, hx2_6, hx3_6, hx5_6, hx6_6, hx8_6, hx10_6,
    hx12_6, hgm_6, hem_6, hk7Le, har6⟩ :=
    red_step_reg_exec ci cid (Or.inr (Or.inr rfl)) hd6 rfl hld5 (hspOff 24 (by omega) rfl)
      (houtOff 24 (by omega) rfl)
  rcases c7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
  dsimp only at htr6 hpw6 hpc6 hx1_6 hx2_6 hx3_6 hx5_6 hx6_6 hx8_6 hx10_6 hx12_6 hgm_6 hem_6
  rcases htr6 with rfl; rcases hpw6 with rfl; rcases hpc6 with rfl; rcases hx1_6.symm with rfl
  rcases hx2_6.symm with rfl; rcases hx3_6.symm with rfl; rcases hx5_6.symm with rfl
  rcases hx6_6.symm with rfl; rcases hx8_6 with rfl; rcases hx10_6.symm with rfl
  rcases hx12_6.symm with rfl; rcases hgm_6.symm with rfl; rcases hem_6.symm with rfl
  -- Epilogue + ret
  have hsEp : (ci.decodeSLBlock (basePc + 0xf8) 3).isSome = true := by rw [hdEpi]; rfl
  have hgEp : (ci.decodeSLBlock (basePc + 0xf8) 3).get hsEp = redEpiOps (basePc + 0xf8) frameSz :=
    by
    simp [hdEpi]
  have hpEp : ∀ (cE : BioCoreState) (imE : Imem), cE.regs.X10 = out →
      SLBlockPre3 ci cid ((ci.decodeSLBlock (basePc + 0xf8) 3).get hsEp) cE imE [] := by
    intro cE imE hx10E
    rw [hgEp]; dsimp only [redEpiOps, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
      evalBinOp, evalImmOp3, BioRegs.get, BioRegs.set]
    rw [hx10E]
    exact ⟨trivial, houtOff 28 (by omega) rfl, trivial, trivial⟩
  have hRunEp : ∀ {evs0 cA imA cE imE}, CoreExec ci cid evs0 cA imA cE imE →
      ci.Loaded imE → cE.trapped = false → cE.pendingWb = none →
      cE.pc = BitVec.ofNat 32 (basePc + 0xf8) → cE.regs.X10 = out → _ :=
    fun {_ _ _ cE imE} _ hldE hntE hnpE hpcE hx10E =>
      coreExec_of_sl ci cid (basePc + 0xf8) 3 hldE hntE hnpE hpcE hsEp (hpEp cE imE hx10E)
  obtain ⟨heEp, hldEp, _, _⟩ := hRunEp he6 hld6 rfl rfl rfl rfl
  rw [hgEp] at heEp hldEp
  dsimp only [redEpiOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heEp hldEp
  rw [show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl] at heEp hldEp
  rw [hfrSz] at heEp
  have hpcEp : BitVec.ofNat 32 (basePc + 0xf8) + 2#32 + 2#32 + 4#32 =
      BitVec.ofNat 32 (basePc + 0x100) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [hpcEp] at heEp
  have hRunRet : ∀ {evs0 cA imA cR imR}, CoreExec ci cid evs0 cA imA cR imR →
      ci.Loaded imR → cR.trapped = false → cR.pendingWb = none →
      cR.pc = BitVec.ofNat 32 (basePc + 0x100) → _ :=
    fun _ hldR hntR hnpR hpcR =>
      coreExec_ret_at ci cid (basePc + 0x100) hdRet hldR hntR hnpR hpcR
  have heRet := hRunRet heEp hldEp rfl rfl rfl
  -- Combine trace
  have heAll :=
    heTop.trans (he0.trans (he1.trans (he2.trans (he3.trans
      (he4.trans (he5.trans (he6.trans (heEp.trans heRet))))))))
  have hCast : ∀ {es c1 c2 im1 im2}, CoreExec ci cid es c1 im1 c2 im2 → es = reduce512Evs basePc →
      CoreExec ci cid (reduce512Evs basePc) c1 im1 c2 im2 := fun h heq => heq ▸ h
  have heFinal := hCast heAll (by
    simp only [redTop1Ops, redTop2Ops, redAOps, redBOps, redRegOps, reduce512Evs,
      List.map, List.cons_append, List.nil_append, Nat.add_assoc, Nat.add_zero])
  -- Simplify reads of sp through disjoint writes to out
  have hneSO_rw : ∀ (m : Imem) (ks ko v : BitVec 32),
      (ks.toNat ≤ 44 ∧ ks.toNat % 4 = 0 ∧ ko.toNat ≤ 28 ∧ ko.toNat % 4 = 0) →
      (m.writeWord ((out + ko).extractLsb' 2 10) v).readWord ((sp + ks).extractLsb' 2 10) =
        m.readWord ((sp + ks).extractLsb' 2 10) :=
    fun m ks ko v ⟨h1, m1, h2, m2⟩ =>
      WordMem.readWord_writeWord_ne m (hneSO ks ko h1 m1 h2 m2) v
  simp (discharger := decide) only [hneSO_rw] at har1 har2 har3 har4 har5 har6
  simp only [BitVec.add_zero] at har0
  refine ⟨_, _, heFinal, hldEp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact
      (imemAgreeOutside_writeWord (hOutRng 0 (by omega) rfl).1 (hOutRng 0 (by omega) rfl).2
        o0).trans <|
      (imemAgreeOutside_writeWord (hOutRng 4 (by omega) rfl).1 (hOutRng 4 (by omega) rfl).2
        o1).trans <|
      (imemAgreeOutside_writeWord (hOutRng 8 (by omega) rfl).1 (hOutRng 8 (by omega) rfl).2
        o2).trans <|
      (imemAgreeOutside_writeWord (hOutRng 12 (by omega) rfl).1 (hOutRng 12 (by omega) rfl).2
        o3).trans <|
      (imemAgreeOutside_writeWord (hOutRng 16 (by omega) rfl).1 (hOutRng 16 (by omega) rfl).2
        o4).trans <|
      (imemAgreeOutside_writeWord (hOutRng 20 (by omega) rfl).1 (hOutRng 20 (by omega) rfl).2
        o5).trans <|
      (imemAgreeOutside_writeWord (hOutRng 24 (by omega) rfl).1 (hOutRng 24 (by omega) rfl).2
        o6).trans <|
      imemAgreeOutside_writeWord (hOutRng 28 (by omega) rfl).1 (hOutRng 28 (by omega) rfl).2 (a2 +
        k7)
  · simp [WordMem.readWord_writeWord_same]
  · rw [readWords_8_eq, readWords_12_eq]
    have hneOO_rw : ∀ (m : Imem) (k1 k2 v : BitVec 32),
        (k1.toNat ≤ 28 ∧ k1.toNat % 4 = 0 ∧ k2.toNat ≤ 28 ∧ k2.toNat % 4 = 0 ∧ k1 ≠ k2) →
        (m.writeWord ((out + k2).extractLsb' 2 10) v).readWord ((out + k1).extractLsb' 2 10) =
          m.readWord ((out + k1).extractLsb' 2 10) :=
      fun m k1 k2 v ⟨h1, m1, h2, m2, hne⟩ =>
        WordMem.readWord_writeWord_ne m (hneOO k1 k2 h1 m1 h2 m2 hne).symm v
    have hOut0 : ∀ (im' : Imem),
        ((((((((im'.writeWord ((out + 0#32).extractLsb' 2 10) o0).writeWord
          ((out + 4#32).extractLsb' 2 10) o1).writeWord
          ((out + 8#32).extractLsb' 2 10) o2).writeWord
          ((out + 12#32).extractLsb' 2 10) o3).writeWord
          ((out + 16#32).extractLsb' 2 10) o4).writeWord
          ((out + 20#32).extractLsb' 2 10) o5).writeWord
          ((out + 24#32).extractLsb' 2 10) o6).writeWord
          ((out + 28#32).extractLsb' 2 10) (a2 + k7)).readWord (out.extractLsb' 2 10) = o0 := by
      intro im'
      rw [show out.extractLsb' 2 10 = (out + 0#32).extractLsb' 2 10 by rw [BitVec.add_zero]]
      simp (discharger := decide) only [WordMem.readWord_writeWord_same, hneOO_rw]
    rw [hOut0]
    simp (discharger := decide) only [WordMem.readWord_writeWord_same, hneOO_rw]
    have h7 : (a2 + k7).toNat = a2.toNat + k7.toNat := by
      rw [BitVec.toNat_add]; omega
    have hcomb :=
      red_combine_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hcInitEq htopEq har0 har1 har2 har3 har4 har5 har6 h7
    have hmod := red_full_mod _ _ _ _ hcomb
    simp only [List.cons_append, List.nil_append, limbs32Val_16_split]
    dsimp only [limbs32Val]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hmod

private theorem c0_red_chk : Reduce512DecOk c0Img 0x0494 60 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c1_red_chk : Reduce512DecOk c1Img 0x0544 56 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c2_red_chk : Reduce512DecOk c2Img 0x03bc 60 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

public section

/-- Core 0 `.Lreduce512` (`0x0494`, `frameSz = 60`). -/
theorem c0_reduce512_spec {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : c0Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0494#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F30 ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F30 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat) :
    ∃ c' im',
      CoreExec c0Img 0 (reduce512Evs 0x0494) c im c' im' ∧
      c0Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp + 60#32 ∧
      c'.regs.X10 = out ∧ c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (out.toNat / 4) (out.toNat / 4 + 8) ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      let T16 := readWords im sp 12 ++ [c.regs.X3, c.eventMask, c.regs.X6, c.regs.X5]
      limbs32Val (readWords im' out 8) % p25519 = limbs32Val T16 % p25519 :=
  reduce512_spec_generic c0Img 0 0x0494 60 c0_red_chk rfl hload hnt hnp hpc hsp ha0
    hspLo hspHi hspAl hoLo hoHi hoAl hdisj

/-- Core 1 `.Lreduce512` (`0x0544`, `frameSz = 56`). -/
theorem c1_reduce512_spec {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0544#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F64 ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F64 ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat) :
    ∃ c' im',
      CoreExec c1Img 1 (reduce512Evs 0x0544) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp + 56#32 ∧
      c'.regs.X10 = out ∧ c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (out.toNat / 4) (out.toNat / 4 + 8) ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      let T16 := readWords im sp 12 ++ [c.regs.X3, c.eventMask, c.regs.X6, c.regs.X5]
      limbs32Val (readWords im' out 8) % p25519 = limbs32Val T16 % p25519 :=
  reduce512_spec_generic c1Img 1 0x0544 56 c1_red_chk rfl hload hnt hnp hpc hsp ha0
    hspLo hspHi hspAl hoLo hoHi hoAl hdisj

/-- Core 2 `.Lreduce512` (`0x03bc`, `frameSz = 60`). -/
theorem c2_reduce512_spec {c : BioCoreState} {im : Imem} {sp out : BitVec 32}
    (hload : c2Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x03bc#32) (hsp : c.regs.X2 = sp) (ha0 : c.regs.X10 = out)
    (hspLo : 0x0F3C ≤ sp.toNat) (hspHi : sp.toNat + 48 ≤ 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hoLo : 0x0F3C ≤ out.toNat) (hoHi : out.toNat + 32 ≤ 0x1000) (hoAl : out.toNat % 4 = 0)
    (hdisj : sp.toNat + 48 ≤ out.toNat ∨ out.toNat + 32 ≤ sp.toNat) :
    ∃ c' im',
      CoreExec c2Img 2 (reduce512Evs 0x03bc) c im c' im' ∧
      c2Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp + 60#32 ∧
      c'.regs.X10 = out ∧ c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      imemAgreeOutside im im' (out.toNat / 4) (out.toNat / 4 + 8) ∧
      c'.regs.X12 = im'.readWord ((out + 28#32).extractLsb' 2 10) ∧
      let T16 := readWords im sp 12 ++ [c.regs.X3, c.eventMask, c.regs.X6, c.regs.X5]
      limbs32Val (readWords im' out 8) % p25519 = limbs32Val T16 % p25519 :=
  reduce512_spec_generic c2Img 2 0x03bc 60 c2_red_chk rfl hload hnt hnp hpc hsp ha0
    hspLo hspHi hspAl hoLo hoHi hoAl hdisj

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
