/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.SubrSqrCompact

/-!
# Certified Core 1 SafeGCD Kernels (`Ecdh4Bio.SubrSafeGcdC1`)

Verified execution & exact arithmetic proofs for Core 1's two SafeGCD subroutines:
1. `sg_limb0` (`c1@0x0ce0`): 20-instruction straight-line low-limb predictor
   `a3 = BitVec.ofInt 32 ((u * f + v * g) / 2^30)` preserving `a0, a1, a2, s0, s1, sp, ra`.
2. `sg_update_fg` (`c1@0x0d30`): alias-safe `(nu + 1)`-limb two's-complement linear
   combination `out = (u * f + v * g) / 2^30` (`2 ≤ nu ≤ 8`), returning `a5 = out[nu]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_even_and_not1)

@[expose] public section

/-! ## 1. Signed Multi-Limb Representation & BitVec 32 MAC Arithmetic -/

/-- Unsigned `n`-limb little-endian integer read from `im` at word-aligned `ptr`. -/
def imemReadNatLimbs (im : Imem) (ptr : BitVec 32) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    imemReadNatLimbs im ptr n +
      2 ^ (32 * n) * (im.readWord (BitVec.ofNat 10 ((ptr +
        BitVec.ofNat 32 (4 * n)).toNat / 4))).toNat

/-- Two's-complement `(nu + 1)`-limb signed integer (`0..nu-1` unsigned u32, `nu` signed s32). -/
def imemReadS32Limbs (im : Imem) (ptr : BitVec 32) (nu : Nat) : Int :=
  (imemReadNatLimbs im ptr nu : Int) +
    (2 : Int) ^ (32 * nu) *
      (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * nu)).toNat / 4))).toInt

theorem imemReadNatLimbs_congr {im₁ im₂ : Imem} {ptr : BitVec 32} {n : Nat}
    (h : ∀ k < n, im₁.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
                  im₂.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4))) :
    imemReadNatLimbs im₁ ptr n = imemReadNatLimbs im₂ ptr n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [imemReadNatLimbs]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem imemReadS32Limbs_congr {im₁ im₂ : Imem} {ptr : BitVec 32} {nu : Nat}
    (h : ∀ k ≤ nu, im₁.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4)) =
                   im₂.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4))) :
    imemReadS32Limbs im₁ ptr nu = imemReadS32Limbs im₂ ptr nu := by
  unfold imemReadS32Limbs
  rw [imemReadNatLimbs_congr (fun j hj => h j (by omega)), h nu (Nat.le_refl nu)]

theorem imemReadNatLimbs_lt (im : Imem) (ptr : BitVec 32) (n : Nat) :
    imemReadNatLimbs im ptr n < 2 ^ (32 * n) := by
  induction n with
  | zero => simp [imemReadNatLimbs]
  | succ k ih =>
    simp only [imemReadNatLimbs]
    let w := im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4))
    have hw := w.isLt
    have hpow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
      rw [← Nat.pow_add]
      rfl
    rw [hpow]
    have hmul : 2 ^ (32 * k) * w.toNat + 2 ^ (32 * k) ≤ 2 ^ (32 * k) * 2 ^ 32 := by
      rw [show 2 ^ (32 * k) * w.toNat + 2 ^ (32 * k) = 2 ^ (32 * k) * (w.toNat + 1) by grind]
      exact Nat.mul_le_mul_left _ hw
    change imemReadNatLimbs im ptr k + 2 ^ (32 * k) * w.toNat < 2 ^ (32 * k) * 2 ^ 32
    omega

theorem imemReadS32Limbs_mod64 (im : Imem) (ptr : BitVec 32) {nu : Nat} (hnu : 2 ≤ nu) :
    let w0 := im.readWord (BitVec.ofNat 10 (ptr.toNat / 4))
    let w1 := im.readWord (BitVec.ofNat 10 ((ptr + 4#32).toNat / 4))
    imemReadS32Limbs im ptr nu % (2 ^ 64 : Int) = (w0.toNat : Int) + 2 ^ 32 * (w1.toNat : Int) := by
  dsimp only
  have hlow : ∀ n, 2 ≤ n →
      ∃ q : Nat, imemReadNatLimbs im ptr n =
        (im.readWord (BitVec.ofNat 10 (ptr.toNat / 4))).toNat +
        2 ^ 32 * (im.readWord (BitVec.ofNat 10 ((ptr + 4#32).toNat / 4))).toNat +
        2 ^ 64 * q := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk
        refine ⟨0, ?_⟩
        simp only [imemReadNatLimbs, Nat.mul_zero, BitVec.add_zero, Nat.zero_add, Nat.add_zero,
          Nat.mul_one, Nat.pow_zero, Nat.one_mul]
      · obtain ⟨q, hq⟩ := ih (by omega)
        have hpow : 2 ^ (32 * k) = 2 ^ 64 * 2 ^ (32 * k - 64) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        refine ⟨q + 2 ^ (32 * k - 64) *
            (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * k)).toNat / 4))).toNat, ?_⟩
        simp only [imemReadNatLimbs]
        rw [hq, hpow]
        grind
  obtain ⟨q, hq⟩ := hlow nu hnu
  have hpow : (2 : Int) ^ (32 * nu) = 2 ^ 64 * (2 : Int) ^ (32 * nu - 64) := by
    rw [← Int.pow_add]
    congr 1
    omega
  unfold imemReadS32Limbs
  rw [hq, hpow]
  have hw0 := (im.readWord (BitVec.ofNat 10 (ptr.toNat / 4))).isLt
  have hw1 := (im.readWord (BitVec.ofNat 10 ((ptr + 4#32).toNat / 4))).isLt
  have hmul : ((im.readWord (BitVec.ofNat 10 (ptr.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im.readWord (BitVec.ofNat 10 ((ptr + 4#32).toNat / 4))).toNat : Int) +
      2 ^ 64 * ((q : Int) + (2 : Int) ^ (32 * nu - 64) *
        (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * nu)).toNat / 4))).toInt) =
      ((im.readWord (BitVec.ofNat 10 (ptr.toNat / 4))).toNat +
        2 ^ 32 * (im.readWord (BitVec.ofNat 10 ((ptr + 4#32).toNat / 4))).toNat + 2 ^ 64 *
          q : Nat) +
      2 ^ 64 * (2 : Int) ^ (32 * nu - 64) *
        (im.readWord (BitVec.ofNat 10 ((ptr + BitVec.ofNat 32 (4 * nu)).toNat / 4))).toInt := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    grind
  rw [← hmul, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem bv64_split_toInt_sg (p : BitVec 64) :
    p.toInt = ((p.extractLsb' 0 32).toNat : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt := by
  have hlo : (p.extractLsb' 0 32).toNat = p.toNat % 2 ^ 32 := by
    simp [BitVec.extractLsb']
  have hhi : (p.extractLsb' 32 32).toNat = p.toNat / 2 ^ 32 := by
    have := p.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hp := p.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hlo, hhi]
  split <;> split <;> omega

private theorem bv32_signExtend64_mod32_sg (x : BitVec 32) :
    (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
  have := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  cases x.msb <;> simp <;> omega

theorem bv32_mul_mulhsu_exact (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (rvMulhsu a b).toInt = a.toInt * (b.toNat : Int) := by
  let p : BitVec 64 := a.signExtend 64 * b.zeroExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hb : (b.setWidth 64).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_signExtend64_mod32_sg, hb,
      Nat.mod_eq_of_lt b.isLt]
  have hpInt : p.toInt = a.toInt * (b.toNat : Int) := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := a.isLt
      split <;> omega
    have hb : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2 ^ 32 :=
      ⟨Int.natCast_nonneg _, by have := b.isLt; omega⟩
    have hloB : -2 ^ 63 ≤ a.toInt * (b.toNat : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_right ha.1 hb.1
      omega
    have hhiB : a.toInt * (b.toNat : Int) < 2 ^ 33 * 2 ^ 30 := by
      have h1 := Int.mul_le_mul_of_nonneg_right (show a.toInt ≤ 2 ^ 31 - 1 by omega) hb.1
      omega
    have hse : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]
      simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hze : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      change (b.setWidth 64).toInt = (b.toNat : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      have := b.isLt
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.zeroExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hse, hze, Int.bmod_def]
    omega
  have hs := bv64_split_toInt_sg p
  rw [hpInt, hlo] at hs
  have hhiEq : p.extractLsb' 32 32 = rvMulhsu a b := by
    apply BitVec.eq_of_toNat_eq
    unfold rvMulhsu
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, p]
  rw [hhiEq] at hs
  exact hs.symm

theorem bv32_mul_mulh_exact (a b : BitVec 32) (hno : a.toInt * b.toInt < 2 ^ 63) :
    ((a * b).toNat : Int) + 2 ^ 32 * (rvMulh a b).toInt = a.toInt * b.toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.signExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.signExtend 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_signExtend64_mod32_sg,
      bv32_signExtend64_mod32_sg]
  have hpInt : p.toInt = a.toInt * b.toInt := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := a.isLt
      split <;> omega
    have hb : -2 ^ 31 ≤ b.toInt ∧ b.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := b.isLt
      split <;> omega
    have hloB : -2 ^ 63 ≤ a.toInt * b.toInt := by
      by_cases hb0 : 0 ≤ b.toInt
      · have h1 := Int.mul_le_mul_of_nonneg_right ha.1 hb0
        omega
      · have h1 := Int.mul_le_mul_of_nonpos_right (show a.toInt ≤ 2 ^ 31 - 1 by omega)
          (show b.toInt ≤ 0 by omega)
        have h2 : (-2 ^ 31 : Int) * (2 ^ 31 - 1) ≤ b.toInt * (2 ^ 31 - 1) :=
          Int.mul_le_mul_of_nonneg_right hb.1 (by decide)
        rw [Int.mul_comm] at h2
        omega
    have hseA : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]
      simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hseB : (b.signExtend 64).toInt = b.toInt := by
      rw [BitVec.toInt_signExtend]
      simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.signExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hseA, hseB, Int.bmod_def]
    omega
  have hs := bv64_split_toInt_sg p
  rw [hpInt, hlo] at hs
  have hhiEq : p.extractLsb' 32 32 = rvMulh a b := by
    apply BitVec.eq_of_toNat_eq
    unfold rvMulh
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, p]
  rw [hhiEq] at hs
  exact hs.symm

theorem bv32_add_carry_int (a b : BitVec 32) :
    ((a + b).toNat : Int) + 2 ^ 32 * ((if (a + b).ult b then 1#32 else 0#32).toNat : Int) =
      (a.toNat : Int) + (b.toNat : Int) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.ult, BitVec.toNat_add]
  by_cases h : (a.toNat + b.toNat) % 2 ^ 32 < b.toNat <;>
    simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
      show (1#32 : BitVec 32).toNat = 1 from rfl, show (0#32 : BitVec 32).toNat = 0 from rfl] <;>
    omega

theorem bv32_srai31_int (x : BitVec 32) :
    (x.toNat : Int) + 2 ^ 32 * (x.sshiftRight 31).toInt = x.toInt := by
  have hx := x.isLt
  have hs : (x.sshiftRight 31).toInt = if x.toNat < 2 ^ 31 then 0 else -1 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  rw [hs, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem bv32_toInt_add_of_bounds {a b : BitVec 32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_def]
  omega

theorem bv32_shr16_14_or_shl2_toNat (lo hi : BitVec 32) :
    (((lo.ushiftRight 16).ushiftRight 14) ||| (hi <<< 2)).toNat =
      lo.toNat / 2 ^ 30 + 4 * (hi.toNat % 2 ^ 30) := by
  have hlo := lo.isLt
  have hhi := hi.isLt
  have ha : ((lo.ushiftRight 16).ushiftRight 14).toNat = lo.toNat / 2 ^ 30 := by
    change ((lo >>> 16) >>> 14).toNat = lo.toNat / 2 ^ 30
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have hb : (hi <<< 2).toNat = 4 * (hi.toNat % 2 ^ 30) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hdisj : (((lo.ushiftRight 16).ushiftRight 14) &&& (hi <<< 2)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2 : k < 2
    · simp [h2]
    · simp only [h2, decide_false, Bool.not_false, Bool.and_eq_false_iff]
      left
      change ((lo >>> 16) >>> 14).getLsbD k = false
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      exact BitVec.getLsbD_of_ge lo (16 + (14 + k)) (by omega)
  have hadd : ((lo.ushiftRight 16).ushiftRight 14) ||| (hi <<< 2) =
      ((lo.ushiftRight 16).ushiftRight 14) + (hi <<< 2) :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm
  rw [hadd, BitVec.toNat_add, ha, hb]
  exact Nat.mod_eq_of_lt (by omega)

theorem bv32_shr16_14_or_shl2_toInt (lo hi : BitVec 32)
    (hloB : -(2 ^ 29 : Int) ≤ hi.toInt) (hhiB : hi.toInt < 2 ^ 29) :
    (((lo.ushiftRight 16).ushiftRight 14) ||| (hi <<< 2)).toInt =
      ((lo.toNat / 2 ^ 30 : Nat) : Int) + 4 * hi.toInt := by
  have hlo := lo.isLt
  have hhi := hi.isLt
  have hnat := bv32_shr16_14_or_shl2_toNat lo hi
  have hmod : (hi.toNat % 2 ^ 30 : Int) =
      if hi.toInt < 0 then hi.toInt + 2 ^ 30 else hi.toInt := by
    rw [BitVec.toInt_eq_toNat_cond] at hloB hhiB ⊢
    split at hloB <;> split at hhiB <;> omega
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  split <;> omega

/-! ## 2. Core 1 `sg_limb0` (`0x0ce0 .. 0x0d2e`) -/

def sgLimb0Block1 : List (Nat × MiniOp4 × Nat) :=
  [(0x0ce0, .lw .a3 .a1 0, 4),
   (0x0ce4, .lw .a4 .a2 0, 4),
   (0x0ce8, .bin .mul .a5 .s0 .a3, 4),
   (0x0cec, .bin .mulhsu .gp .s0 .a3, 4),
   (0x0cf0, .bin .mul .a3 .s1 .a4, 4),
   (0x0cf4, .bin .mulhsu .tp .s1 .a4, 4),
   (0x0cf8, .bin .add .a5 .a5 .a3, 4),
   (0x0cfc, .bin .sltu .t0 .a5 .a3, 4),
   (0x0d00, .bin .add .gp .gp .tp, 4),
   (0x0d04, .bin .add .gp .gp .t0, 4)]

def sgLimb0Block2 : List (Nat × MiniOp4 × Nat) :=
  [(0x0d08, .imm .srli .a5 .a5 16, 2),
   (0x0d0a, .imm .srli .a5 .a5 14, 2),
   (0x0d0c, .lw .a3 .a1 4, 4),
   (0x0d10, .lw .a4 .a2 4, 4),
   (0x0d14, .bin .mul .t1 .s0 .a3, 4),
   (0x0d18, .bin .mul .t2 .s1 .a4, 4),
   (0x0d1c, .bin .add .t1 .t1 .t2, 4),
   (0x0d20, .bin .add .t1 .t1 .gp, 4),
   (0x0d24, .imm .slli .t1 .t1 2, 4),
   (0x0d28, .bin .or .a3 .a5 .t1, 4)]

noncomputable def checkSgLimb0C1 : Bool :=
  (decodeSLBlock4 1 0x0ce0 10 == some sgLimb0Block1) &&
  (decodeSLBlock4 1 0x0d08 10 == some sgLimb0Block2) &&
  checkRetAt 1 0x0d2c 2

theorem c1_sgLimb0_cert : checkSgLimb0C1 = true := by decide +kernel

def sgLimb0C1Trace (fPtr gPtr : BitVec 32) : List CoreStepSpec :=
  [(0x0ce0#32, some (false, fPtr, 4), .pure),
   (0x0ce4#32, some (false, gPtr, 4), .pure),
   (0x0ce8#32, none, .pure), (0x0cec#32, none, .pure),
   (0x0cf0#32, none, .pure), (0x0cf4#32, none, .pure),
   (0x0cf8#32, none, .pure), (0x0cfc#32, none, .pure),
   (0x0d00#32, none, .pure), (0x0d04#32, none, .pure),
   (0x0d08#32, none, .pure), (0x0d0a#32, none, .pure),
   (0x0d0c#32, some (false, fPtr + 4#32, 4), .pure),
   (0x0d10#32, some (false, gPtr + 4#32, 4), .pure),
   (0x0d14#32, none, .pure), (0x0d18#32, none, .pure),
   (0x0d1c#32, none, .pure), (0x0d20#32, none, .pure),
   (0x0d24#32, none, .pure), (0x0d28#32, none, .pure),
   (0x0d2c#32, none, .pure)]

private theorem sgLimb0_c1_arith (u v f0 f1 g0 g1 : BitVec 32) {f g : Int}
    (hf : f % (2 ^ 64 : Int) = (f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int))
    (hg : g % (2 ^ 64 : Int) = (g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * f + v.toInt * g) :
    let a5 := u * f0 + v * g0
    let t0 := if a5.ult (v * g0) then 1#32 else 0#32
    let gp := rvMulhsu u f0 + rvMulhsu v g0 + t0
    let t1 := u * f1 + v * g1 + gp
    (((a5.ushiftRight 16).ushiftRight 14) ||| (t1 <<< 2)) =
      BitVec.ofInt 32 ((u.toInt * f + v.toInt * g) / 2 ^ 30) := by
  dsimp only
  let a5 := u * f0 + v * g0
  let c0 := if a5.ult (v * g0) then 1#32 else 0#32
  let gp := rvMulhsu u f0 + rvMulhsu v g0 + c0
  let t1 := u * f1 + v * g1 + gp
  have hm0 := bv32_mul_mulhsu_exact u f0
  have hm1 := bv32_mul_mulhsu_exact v g0
  have hc0 := bv32_add_carry_int (u * f0) (v * g0)
  have hmodAdd : ∀ (m a b c d : Int), a % m = c % m → b % m = d % m →
      (a + b) % m = (c + d) % m := fun m a b c d h1 h2 => by
    rw [Int.add_emod, h1, h2, ← Int.add_emod]
  have haddM : ∀ x y : BitVec 32, ((x + y).toNat : Int) % (2 ^ 32 : Int) =
      ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 32 : Int) := fun x y => by
    rw [BitVec.toNat_add]
    omega
  have htoI : ∀ x : BitVec 32, (x.toNat : Int) % (2 ^ 32 : Int) = x.toInt % (2 ^ 32 : Int) :=
    fun x => by
      rw [BitVec.toInt_eq_toNat_cond]
      have := x.isLt
      split <;> omega
  have hgpMod : (gp.toNat : Int) % (2 ^ 32 : Int) =
      ((rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int)) % (2 ^ 32 : Int) := by
    dsimp only [gp]
    rw [haddM]
    exact hmodAdd _ _ _ _ _ ((haddM _ _).trans (hmodAdd _ _ _ _ _ (htoI _) (htoI _))) rfl
  have huf1 : ((u * f1).toNat : Int) % (2 ^ 32 : Int) =
      (u.toInt * (f1.toNat : Int)) % (2 ^ 32 : Int) := by
    have h := congrArg (· % (2 ^ 32 : Int)) (bv32_mul_mulhsu_exact u f1)
    rw [Int.add_mul_emod_self_left] at h
    exact h
  have hvg1 : ((v * g1).toNat : Int) % (2 ^ 32 : Int) =
      (v.toInt * (g1.toNat : Int)) % (2 ^ 32 : Int) := by
    have h := congrArg (· % (2 ^ 32 : Int)) (bv32_mul_mulhsu_exact v g1)
    rw [Int.add_mul_emod_self_left] at h
    exact h
  have ht1Mod : (t1.toNat : Int) % (2 ^ 32 : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        ((rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int))) % (2 ^ 32 : Int) := by
    dsimp only [t1]
    rw [haddM]
    exact hmodAdd _ _ _ _ _ ((haddM _ _).trans (hmodAdd _ _ _ _ _ huf1 hvg1)) hgpMod
  have hlo64 : (u.toInt * f + v.toInt * g) % (2 ^ 64 : Int) =
      ((a5.toNat : Int) + 2 ^ 32 * (t1.toNat : Int)) % (2 ^ 64 : Int) := by
    have hmod : (u.toInt * f + v.toInt * g) % (2 ^ 64 : Int) =
        (u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) +
         v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int))) % (2 ^ 64 : Int) := by
      have hf0 := f0.isLt
      have hf1 := f1.isLt
      have hg0 := g0.isLt
      have hg1 := g1.isLt
      have hfB : ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) % (2 ^ 64 : Int) =
          (f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      have hgB : ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) % (2 ^ 64 : Int) =
          (g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod, Int.mul_emod u.toInt f, hf, ← hfB, ← Int.mul_emod,
        Int.mul_emod v.toInt g, hg, ← hgB, ← Int.mul_emod, ← Int.add_emod, hfB, hgB]
    rw [hmod]
    have hlow : u.toInt * (f0.toNat : Int) + v.toInt * (g0.toNat : Int) =
        (a5.toNat : Int) + 2 ^ 32 *
          ((rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int)) := by
      dsimp only [a5, c0]
      omega
    have heq1 : u.toInt * ((f0.toNat : Int) + 2 ^ 32 * (f1.toNat : Int)) +
        v.toInt * ((g0.toNat : Int) + 2 ^ 32 * (g1.toNat : Int)) =
        (a5.toNat : Int) + 2 ^ 32 * (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
          ((rvMulhsu u f0).toInt + (rvMulhsu v g0).toInt + (c0.toNat : Int))) := by
      grind
    rw [heq1]
    have hmul32 : ∀ x y : Int, x % (2 ^ 32 : Int) = y % (2 ^ 32 : Int) →
        (2 ^ 32 * x) % (2 ^ 64 : Int) = (2 ^ 32 * y) % (2 ^ 64 : Int) := fun x y h => by
      have hq : x = y + 2 ^ 32 * (x / 2 ^ 32 - y / 2 ^ 32) := by omega
      have h64 : (2 ^ 32 : Int) * 2 ^ 32 = 2 ^ 64 := by decide
      rw [hq, Int.mul_add, ← Int.mul_assoc, h64, Int.add_mul_emod_self_left]
    rw [Int.add_emod, hmul32 _ _ ht1Mod.symm, ← Int.add_emod]
  apply BitVec.eq_of_toNat_eq
  rw [bv32_shr16_14_or_shl2_toNat, BitVec.toNat_ofInt]
  have ha5 := a5.isLt
  have ht1 := t1.isLt
  have hmod32 : (((u.toInt * f + v.toInt * g) / 2 ^ 30) % (2 ^ 32 : Int)) =
      (((u.toInt * f + v.toInt * g) % (2 ^ 64 : Int)) / 2 ^ 30) % (2 ^ 32 : Int) := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk]
    have h1 : 2 ^ 30 * k / (2 ^ 30 : Int) = k := Int.mul_ediv_cancel_left k (by decide)
    rw [h1]
    omega
  rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, hmod32, hlo64]
  have hpos : 0 ≤ (a5.toNat : Int) + 2 ^ 32 * (t1.toNat : Int) := by omega
  have hlt64 : (a5.toNat : Int) + 2 ^ 32 * (t1.toNat : Int) < 2 ^ 64 := by omega
  rw [Int.emod_eq_of_lt hpos hlt64]
  change a5.toNat / 2 ^ 30 + 4 * (t1.toNat % 2 ^ 30) = _
  omega

/-- Certified execution of Core 1 `sg_limb0` (`0x0ce0`). -/
theorem sgLimb0_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {fPtr gPtr u v ra : BitVec 32}
    {f g : Int}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0ce0#32)
    (ha1 : c₀.regs.get .a1 = fPtr) (ha2 : c₀.regs.get .a2 = gPtr)
    (hs0 : c₀.regs.get .s0 = u) (hs1 : c₀.regs.get .s1 = v) (hra : c₀.regs.get .ra = ra)
    (hfLoc : isLocalWordAddr fPtr ∧ fPtr.toNat + 8 ≤ 0x1000)
    (hgLoc : isLocalWordAddr gPtr ∧ gPtr.toNat + 8 ≤ 0x1000)
    (hfMod : f % (2 ^ 64 : Int) =
      ((im₀.readWord (BitVec.ofNat 10 (fPtr.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im₀.readWord (BitVec.ofNat 10 ((fPtr + 4#32).toNat / 4))).toNat : Int))
    (hgMod : g % (2 ^ 64 : Int) =
      ((im₀.readWord (BitVec.ofNat 10 (gPtr.toNat / 4))).toNat : Int) +
      2 ^ 32 * ((im₀.readWord (BitVec.ofNat 10 ((gPtr + 4#32).toNat / 4))).toNat : Int))
    (hdvd : (2 ^ 30 : Int) ∣ u.toInt * f + v.toInt * g) :
    CoreObsIoExec 1 (sgLimb0C1Trace fPtr gPtr)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        im' = im₀ ∧ coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧
        c'.regs.get .a3 = BitVec.ofInt 32 ((u.toInt * f + v.toInt * g) / 2 ^ 30) ∧
        RegsPreservedExcept c₀ c' [.a3, .a4, .a5, .gp, .tp, .t0, .t1, .t2]) := by
  have hc := c1_sgLimb0_cert
  unfold checkSgLimb0C1 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  let r₀ := SRegs.ofCore c₀
  have hc0Eq : r₀.toCore (BitVec.ofNat 32 0x0ce0) = c₀ := by
    rw [← hpc]
    exact SRegs.toCore_ofCore hnt hnp
  have ha1' : r₀.a1 = fPtr := ha1
  have ha2' : r₀.a2 = gPtr := ha2
  have hs0' : r₀.s0 = u := hs0
  have hs1' : r₀.s1 = v := hs1
  have hra' : r₀.ra = ra := hra
  have hIdx : ∀ (p : BitVec 32) (k : Nat), p.toNat % 4 = 0 → p.toNat + 4 * k < 0x1000 →
      (p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
        BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4) := by
    intro p k hal hlt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_eq_div_pow]
  have hf0Idx : fPtr.extractLsb' 2 10 = BitVec.ofNat 10 (fPtr.toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using hIdx fPtr 0 hfLoc.1.2 (by omega)
  have hg0Idx : gPtr.extractLsb' 2 10 = BitVec.ofNat 10 (gPtr.toNat / 4) := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using hIdx gPtr 0 hgLoc.1.2 (by omega)
  have hf1Idx : (fPtr + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 ((fPtr + 4#32).toNat / 4) :=
    hIdx fPtr 1 hfLoc.1.2 (by omega)
  have hg1Idx : (gPtr + 4#32).extractLsb' 2 10 = BitVec.ofNat 10 ((gPtr + 4#32).toNat / 4) :=
    hIdx gPtr 1 hgLoc.1.2 (by omega)
  let f0 := im₀.readWord (BitVec.ofNat 10 (fPtr.toNat / 4))
  let g0 := im₀.readWord (BitVec.ofNat 10 (gPtr.toNat / 4))
  let f1 := im₀.readWord (BitVec.ofNat 10 ((fPtr + 4#32).toNat / 4))
  let g1 := im₀.readWord (BitVec.ofNat 10 ((gPtr + 4#32).toNat / 4))
  let a5_1 := u * f0 + v * g0
  let t0_1 := if a5_1.ult (v * g0) then 1#32 else 0#32
  let gp_1 := rvMulhsu u f0 + rvMulhsu v g0 + t0_1
  let r1 := { r₀ with
    a3 := v * g0, a4 := g0, a5 := a5_1, gp := gp_1, tp := rvMulhsu v g0, t0 := t0_1 }
  let a5_2 := (a5_1.ushiftRight 16).ushiftRight 14
  let t1_2 := (u * f1 + v * g1 + gp_1) <<< 2
  let r2 := { r1 with a3 := a5_2 ||| t1_2, a4 := g1, a5 := a5_2, t1 := t1_2, t2 := v * g1 }
  have hz64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hb1 := slBlock4S_exec hc.1.1 (r := r₀) (r' := r1) (im := im₀) (im' := im₀)
    (pops := []) (pops' := [])
    (tr := [(0x0ce0#32, some (false, fPtr, 4), .pure),
            (0x0ce4#32, some (false, gPtr, 4), .pure),
            (0x0ce8#32, none, .pure), (0x0cec#32, none, .pure),
            (0x0cf0#32, none, .pure), (0x0cf4#32, none, .pure),
            (0x0cf8#32, none, .pure), (0x0cfc#32, none, .pure),
            (0x0d00#32, none, .pure), (0x0d04#32, none, .pure)]) hload
    (by
      dsimp only [sgLimb0Block1, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set]
      simp only [ha1', ha2', hz64, BitVec.add_zero]
      exact ⟨hfLoc.1, hgLoc.1, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial⟩)
    (by
      dsimp only [sgLimb0Block1, evalSLBlock4S, execMini4S, evalBinOp4,
        SRegs.get, SRegs.set, r1, a5_1, t0_1, gp_1, f0, g0]
      simp only [ha1', ha2', hs0', hs1', hz64, BitVec.add_zero, hf0Idx, hg0Idx])
  have he1 : slBlockEndPc 0x0ce0 sgLimb0Block1 = 0x0d08 := rfl
  rw [he1] at hb1
  have hb2 := slBlock4S_exec hc.1.2 (r := r1) (r' := r2) (im := im₀) (im' := im₀)
    (pops := []) (pops' := [])
    (tr := [(0x0d08#32, none, .pure), (0x0d0a#32, none, .pure),
            (0x0d0c#32, some (false, fPtr + 4#32, 4), .pure),
            (0x0d10#32, some (false, gPtr + 4#32, 4), .pure),
            (0x0d14#32, none, .pure), (0x0d18#32, none, .pure),
            (0x0d1c#32, none, .pure), (0x0d20#32, none, .pure),
            (0x0d24#32, none, .pure), (0x0d28#32, none, .pure)]) hload
    (by
      dsimp only [sgLimb0Block2, SLBlock4PreS, Mini4PreS, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, r1]
      simp only [ha1', ha2', h4]
      exact ⟨trivial, trivial, isLocalWordAddr_off hfLoc.1 (k := 1) (by omega),
        isLocalWordAddr_off hgLoc.1 (k := 1) (by omega),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (by
      dsimp only [sgLimb0Block2, evalSLBlock4S, execMini4S, evalBinOp4, evalImmOp4,
        SRegs.get, SRegs.set, r2, r1, a5_2, t1_2, f1, g1]
      simp only [ha1', ha2', hs0', hs1', h4, hf1Idx, hg1Idx,
        show (16 : Int64).toBitVec.toNat = 16 from rfl,
        show (14 : Int64).toBitVec.toNat = 14 from rfl,
        show (2 : Int64).toBitVec.toNat = 2 from rfl])
  have he2 : slBlockEndPc 0x0d08 sgLimb0Block2 = 0x0d2c := rfl
  rw [he2] at hb2
  have hret := retS_exec hc.2 r2 im₀ hload
  have hall := (hb1.1.trans hb2.1).trans hret
  refine hall.conseq (fun c im ⟨hc', him'⟩ => ⟨hc'.trans hc0Eq.symm, him'⟩)
    fun c' im' ⟨hc', him'⟩ => ?_
  rw [hc', him']
  have hr2ra : r2.ra = ra := hra'
  have harith := sgLimb0_c1_arith u v f0 f1 g0 g1 hfMod hgMod hdvd
  refine ⟨rfl, hload, rfl, rfl, by rw [hr2ra]; rfl, ?_, ?_⟩
  · exact harith
  · rw [← hc0Eq]
    exact regsPreservedExcept_toCore r₀ r2 _ _ _ fun reg _ hni => by
      cases reg <;> first | rfl | (exfalso; simp at hni)

/-- Core integer-only MAC carry bound (zero `natAbs` splits in `omega`!). -/
theorem sgFg_mac_core {p0 p1 hi0 hi1 cin : BitVec 32} {prod0 prod1 U V : Int}
    (_hU : 0 ≤ U) (_hV : 0 ≤ V) (hUV : U + V ≤ 2 ^ 30)
    (hcinLo : -(2 ^ 30 : Int) ≤ cin.toInt) (hcinHi : cin.toInt ≤ 2 ^ 30)
    (hm0 : (p0.toNat : Int) + 2 ^ 32 * hi0.toInt = prod0)
    (hm1 : (p1.toNat : Int) + 2 ^ 32 * hi1.toInt = prod1)
    (hb0 : -U * (2 ^ 32 - 1) ≤ prod0 ∧ prod0 ≤ U * (2 ^ 32 - 1))
    (hb1 : -V * (2 ^ 32 - 1) ≤ prod1 ∧ prod1 ≤ V * (2 ^ 32 - 1)) :
    let a5_1 := p0 + p1
    let c1 := if a5_1.ult p1 then 1#32 else 0#32
    let a5_2 := a5_1 + cin
    let c2 := if a5_2.ult cin then 1#32 else 0#32
    let cout := cin.sshiftRight 31 + (hi0 + hi1) + c1 + c2
    (a5_2.toNat : Int) + 2 ^ 32 * cout.toInt = cin.toInt + prod0 + prod1 ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  dsimp only
  have ha1 := bv32_add_carry_int p0 p1
  have ha2 := bv32_add_carry_int (p0 + p1) cin
  have hs31 := bv32_srai31_int cin
  have hp0 := p0.isLt
  have hp1 := p1.isLt
  have ha5 := (p0 + p1 + cin).isLt
  have hcinNat := cin.isLt
  let c1 := if (p0 + p1).ult p1 then 1#32 else 0#32
  let c2 := if (p0 + p1 + cin).ult cin then 1#32 else 0#32
  have hc1B : c1.toInt = (c1.toNat : Int) ∧ (0 : Int) ≤ c1.toNat ∧ (c1.toNat : Int) ≤ 1 := by
    dsimp only [c1]
    split <;> decide
  have hc2B : c2.toInt = (c2.toNat : Int) ∧ (0 : Int) ≤ c2.toNat ∧ (c2.toNat : Int) ≤ 1 := by
    dsimp only [c2]
    split <;> decide
  have hsB : -1 ≤ (cin.sshiftRight 31).toInt ∧ (cin.sshiftRight 31).toInt ≤ 0 := by omega
  have hintB : ∀ (p hi pr M : Int), 0 ≤ p → p < 2 ^ 32 → p + 2 ^ 32 * hi = pr →
      -M * (2 ^ 32 - 1) ≤ pr → pr ≤ M * (2 ^ 32 - 1) → -M - 1 ≤ hi ∧ hi ≤ M + 1 := by
    intro p hi pr M _ _ _ _ _
    omega
  have hhi0 := hintB p0.toNat hi0.toInt prod0 U (Int.natCast_nonneg _) (by omega) hm0 hb0.1 hb0.2
  have hhi1 := hintB p1.toNat hi1.toInt prod1 V (Int.natCast_nonneg _) (by omega) hm1 hb1.1 hb1.2
  have haddB : ∀ (x y lx ux ly uy : Int),
      lx ≤ x → x ≤ ux → ly ≤ y → y ≤ uy → -(2 ^ 31 : Int) ≤ lx + ly → ux + uy < 2 ^ 31 →
      -(2 ^ 31 : Int) ≤ x + y ∧ x + y < 2 ^ 31 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    omega
  have hb12 := haddB hi0.toInt hi1.toInt (-U - 1) (U + 1) (-V - 1) (V + 1)
    hhi0.1 hhi0.2 hhi1.1 hhi1.2 (by omega) (by omega)
  have h1 := bv32_toInt_add_of_bounds (a := hi0) (b := hi1) hb12.1 hb12.2
  have hb23 := haddB (cin.sshiftRight 31).toInt (hi0 + hi1).toInt (-1) 0 (-U - V - 2) (U + V + 2)
    hsB.1 hsB.2 (by omega) (by omega) (by omega) (by omega)
  have h2 := bv32_toInt_add_of_bounds (a := cin.sshiftRight 31) (b := hi0 + hi1) hb23.1 hb23.2
  have hb34 := haddB (cin.sshiftRight 31 + (hi0 + hi1)).toInt c1.toInt (-U - V - 3) (U + V + 2) 0 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 := bv32_toInt_add_of_bounds (a := cin.sshiftRight 31 + (hi0 + hi1)) (b :=
    c1) hb34.1 hb34.2
  have hb45 := haddB (cin.sshiftRight 31 + (hi0 + hi1) + c1).toInt c2.toInt (-U - V - 3) (U + V +
    3) 0 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 := bv32_toInt_add_of_bounds (a := cin.sshiftRight 31 + (hi0 + hi1) + c1) (b :=
    c2) hb45.1 hb45.2
  have hcout : (cin.sshiftRight 31 + (hi0 + hi1) + c1 + c2).toInt =
      (cin.sshiftRight 31).toInt + hi0.toInt + hi1.toInt + (c1.toNat : Int) + (c2.toNat : Int) := by
    rw [h4, h3, h2, h1, hc1B.1, hc2B.1]
    omega
  change ((p0 + p1 + cin).toNat : Int) +
      2 ^ 32 * (cin.sshiftRight 31 + (hi0 + hi1) + c1 + c2).toInt = cin.toInt + prod0 + prod1 ∧
    (cin.sshiftRight 31 + (hi0 + hi1) + c1 + c2).toInt.natAbs ≤ 2 ^ 30
  rw [hcout]
  have hpure : ∀ (a5 a51 p0n p1n cn sc h0 h1 c1n c2n ci pr0 pr1 Uv Vv : Int),
      0 ≤ a5 → a5 < 2 ^ 32 →
      p0n + 2 ^ 32 * h0 = pr0 → p1n + 2 ^ 32 * h1 = pr1 →
      a51 + 2 ^ 32 * c1n = p0n + p1n → a5 + 2 ^ 32 * c2n = a51 + cn →
      cn + 2 ^ 32 * sc = ci →
      -Uv * (2 ^ 32 - 1) ≤ pr0 → pr0 ≤ Uv * (2 ^ 32 - 1) →
      -Vv * (2 ^ 32 - 1) ≤ pr1 → pr1 ≤ Vv * (2 ^ 32 - 1) →
      Uv + Vv ≤ 2 ^ 30 → -(2 ^ 30 : Int) ≤ ci → ci ≤ 2 ^ 30 →
      a5 + 2 ^ 32 * (sc + h0 + h1 + c1n + c2n) = ci + pr0 + pr1 ∧
      -(2 ^ 30 : Int) ≤ sc + h0 + h1 + c1n + c2n ∧ sc + h0 + h1 + c1n + c2n ≤ 2 ^ 30 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    omega
  have ⟨heq, hlo, hhi⟩ := hpure (p0 + p1 + cin).toNat (p0 + p1).toNat p0.toNat p1.toNat cin.toNat
    (cin.sshiftRight 31).toInt hi0.toInt hi1.toInt c1.toNat c2.toNat cin.toInt prod0 prod1 U V
    (Int.natCast_nonneg _) (by omega) hm0 hm1 ha1 ha2 hs31 hb0.1 hb0.2 hb1.1 hb1.2 hUV hcinLo hcinHi
  exact ⟨heq, by omega⟩

/-- Signed MAC step arithmetic (unsigned limb `fk, gk`, `|u|+|v| ≤ 2^30`, `|cin| ≤ 2^30`). -/
theorem sgFg_macU_arith (u v fk gk cin : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : cin.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := u * fk
    let p1 := v * gk
    let a5_1 := p0 + p1
    let c1 := if a5_1.ult p1 then 1#32 else 0#32
    let a5_2 := a5_1 + cin
    let c2 := if a5_2.ult cin then 1#32 else 0#32
    let cout := cin.sshiftRight 31 + (rvMulhsu u fk + rvMulhsu v gk) + c1 + c2
    (a5_2.toNat : Int) + 2 ^ 32 * cout.toInt =
      cin.toInt + u.toInt * (fk.toNat : Int) + v.toInt * (gk.toNat : Int) ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  have hprodB : ∀ (s x : BitVec 32),
      -(s.toInt.natAbs : Int) * (2 ^ 32 - 1) ≤ s.toInt * (x.toNat : Int) ∧
      s.toInt * (x.toNat : Int) ≤ (s.toInt.natAbs : Int) * (2 ^ 32 - 1) := by
    intro s x
    have hx : 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ 2 ^ 32 - 1 := by
      have := x.isLt
      omega
    have h1 := Int.mul_le_mul_of_nonneg_right (show -(s.toInt.natAbs : Int) ≤ s.toInt by omega) hx.1
    have h2 := Int.mul_le_mul_of_nonneg_right (show s.toInt ≤ (s.toInt.natAbs : Int) by omega) hx.1
    have h3 := Int.mul_le_mul_of_nonneg_left hx.2 (Int.natCast_nonneg s.toInt.natAbs)
    have h4 : -(s.toInt.natAbs : Int) * (2 ^ 32 - 1) ≤ -(s.toInt.natAbs : Int) *
      (x.toNat : Int) := by rw [Int.neg_mul, Int.neg_mul]; omega
    omega
  exact sgFg_mac_core (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega)
    (by omega) (by omega) (bv32_mul_mulhsu_exact u fk) (bv32_mul_mulhsu_exact v gk)
    (hprodB u fk) (hprodB v gk)

/-- Signed MAC step arithmetic (top signed limb `fk, gk`, `|u|+|v| ≤ 2^30`, `|cin| ≤ 2^30`). -/
theorem sgFg_macS_arith (u v fk gk cin : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) (hc : cin.toInt.natAbs ≤ 2 ^ 30) :
    let p0 := u * fk
    let p1 := v * gk
    let a5_1 := p0 + p1
    let c1 := if a5_1.ult p1 then 1#32 else 0#32
    let a5_2 := a5_1 + cin
    let c2 := if a5_2.ult cin then 1#32 else 0#32
    let cout := cin.sshiftRight 31 + (rvMulh u fk + rvMulh v gk) + c1 + c2
    (a5_2.toNat : Int) + 2 ^ 32 * cout.toInt =
      cin.toInt + u.toInt * fk.toInt + v.toInt * gk.toInt ∧
    cout.toInt.natAbs ≤ 2 ^ 30 := by
  have hprodS : ∀ (s x : BitVec 32),
      -(s.toInt.natAbs : Int) * (2 ^ 32 - 1) ≤ s.toInt * x.toInt ∧
      s.toInt * x.toInt ≤ (s.toInt.natAbs : Int) * (2 ^ 32 - 1) := by
    intro s x
    have hx : -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]
      have := x.isLt
      split <;> omega
    by_cases hs0 : 0 ≤ s.toInt
    · have h3 : s.toInt = (s.toInt.natAbs : Int) := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left hx.1 hs0
      have h2 := Int.mul_le_mul_of_nonneg_left (show x.toInt ≤ 2 ^ 31 by omega) hs0
      rw [h3] at h1 h2 ⊢
      omega
    · have h3 : s.toInt = -(s.toInt.natAbs : Int) := by omega
      have hnn : (0 : Int) ≤ (s.toInt.natAbs : Int) := Int.natCast_nonneg _
      have h1 := Int.mul_le_mul_of_nonneg_left hx.1 hnn
      have h2 := Int.mul_le_mul_of_nonneg_left (show x.toInt ≤ 2 ^ 31 by omega) hnn
      have hmul : s.toInt * x.toInt = -((s.toInt.natAbs : Int) * x.toInt) := by
        rw [← Int.neg_mul]
        exact congrArg (· * x.toInt) h3
      rw [hmul, Int.neg_mul]
      omega
  have huf := hprodS u fk
  have hvg := hprodS v gk
  exact sgFg_mac_core (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega)
    (by omega) (by omega) (bv32_mul_mulh_exact u fk (by omega))
      (bv32_mul_mulh_exact v gk (by omega))
    huf hvg

/-- Initial MAC step (`k = 0`) arithmetic (`|u|+|v| ≤ 2^30`). -/
theorem sgFg_pro_arith (u v f0 g0 : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30) :
    let t2 := u * f0 + v * g0
    let c0 := if t2.ult (v * g0) then 1#32 else 0#32
    let t0 := rvMulhsu u f0 + rvMulhsu v g0 + c0
    (t2.toNat : Int) + 2 ^ 32 * t0.toInt = u.toInt * (f0.toNat : Int) + v.toInt * (g0.toNat : Int) ∧
    t0.toInt.natAbs ≤ 2 ^ 30 := by
  have h := sgFg_macU_arith u v f0 g0 0#32 huv (by decide)
  have h0s : (0#32 : BitVec 32).sshiftRight 31 = 0#32 := rfl
  have h0u : ∀ x : BitVec 32, x.ult 0#32 = false := fun x => by
    simp only [BitVec.ult, show (0#32 : BitVec 32).toNat = 0 from rfl, decide_eq_false_iff_not]
    omega
  simpa only [BitVec.add_zero, BitVec.zero_add, h0s, h0u, Bool.false_eq_true, ↓reduceIte,
    show (0#32 : BitVec 32).toInt = 0 from rfl, Int.zero_add] using h

theorem sgFg_ptr_add (p : BitVec 32) (k : Nat) :
    p + BitVec.ofNat 32 (4 * k) + 4#32 = p + BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sgFg_idx_eq {p : BitVec 32} {k : Nat}
    (hal : p.toNat % 4 = 0) (hlt : p.toNat + 4 * k < 0x1000) :
    (p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, bv32_add_const_toNat (by omega), BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow]

theorem sgFg_out_idx {outPtr : BitVec 32} {nu k : Nat}
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000) (hk : k ≤ nu) :
    (outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
  have hal := hout.1.2.2
  have hfit := hout.2
  rw [sgFg_idx_eq hal (by omega), bv32_add_const_toNat (by omega)]
  congr 1
  omega

theorem sgFg_write_agr {im₀ im : Imem} {outPtr : BitVec 32} {nu k : Nat} {v : BitVec 32}
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000) (hk : k ≤ nu)
    (hagr : imemAgreeOutside im₀ im (outPtr.toNat / 4) (outPtr.toNat / 4 + k)) :
    imemAgreeOutside im₀ (im.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v)
      (outPtr.toNat / 4) (outPtr.toNat / 4 + (k + 1)) := by
  intro w hw1024 hwOut
  have hfit := hout.2
  rw [sgFg_out_idx hout hk]
  have hne : BitVec.ofNat 10 w ≠ BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : w < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + k < 2 ^ 10)] at h1
    omega
  rw [imemReadWord_writeWord_ne _ hne.symm _]
  exact hagr w hw1024 (by omega)

theorem sgFg_read_safe {im₀ im : Imem} {outPtr p : BitVec 32} {nu k : Nat}
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000)
    (hal : p.toNat % 4 = 0) (hfit : p.toNat + 4 * (nu + 1) ≤ 0x1000)
    (halias : p = outPtr ∨ p.toNat + 4 * (nu + 1) ≤ outPtr.toNat ∨
      outPtr.toNat + 4 * (nu + 1) ≤ p.toNat)
    (hk : k ≤ nu)
    (hagr : imemAgreeOutside im₀ im (outPtr.toNat / 4) (outPtr.toNat / 4 + k)) :
    im.readWord ((p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      im₀.readWord (BitVec.ofNat 10 ((p + BitVec.ofNat 32 (4 * k)).toNat / 4)) := by
  rw [sgFg_idx_eq hal (by omega)]
  have hdiv : (p + BitVec.ofNat 32 (4 * k)).toNat / 4 = p.toNat / 4 + k := by
    rw [bv32_add_const_toNat (by omega)]
    omega
  rw [hdiv]
  have houtAl := hout.1.2.2
  have houtLt := hout.2
  refine hagr (p.toNat / 4 + k) (by omega) ?_
  rcases halias with rfl | hle | hge
  · right
    omega
  · left
    omega
  · right
    omega

theorem sgFg_write_limbs {im : Imem} {outPtr : BitVec 32} {nu k : Nat} {v : BitVec 32}
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 4 * (nu + 1) ≤ 0x1000) (hk : k ≤ nu) :
    imemReadNatLimbs (im.writeWord ((outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v)
      outPtr (k + 1) =
    imemReadNatLimbs im outPtr k + 2 ^ (32 * k) * v.toNat := by
  simp only [imemReadNatLimbs]
  have houtAl := hout.1.2.2
  have houtLt := hout.2
  have hidxK : BitVec.ofNat 10 ((outPtr + BitVec.ofNat 32 (4 * k)).toNat / 4) =
      (outPtr + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 :=
    (sgFg_idx_eq houtAl (by omega)).symm
  rw [hidxK, WordMem.readWord_writeWord_same]
  congr 1
  refine imemReadNatLimbs_congr fun j hj => ?_
  rw [sgFg_out_idx hout hk, bv32_add_const_toNat (by omega)]
  have hne : BitVec.ofNat 10 ((outPtr.toNat + 4 * j) / 4) ≠
      BitVec.ofNat 10 (outPtr.toNat / 4 + k) := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (outPtr.toNat + 4 * j) / 4 < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : outPtr.toNat / 4 + k < 2 ^ 10)] at h1
    omega
  exact imemReadWord_writeWord_ne _ hne.symm _

theorem sgFg_pack_step (k : Nat) (t2p a5 : BitVec 32) (hk1 : 1 ≤ k) :
    let w := ((t2p.ushiftRight 16).ushiftRight 14) ||| (a5 <<< 2)
    (2 : Int) ^ 30 * ((2 : Int) ^ (32 * (k - 1)) * (w.toNat : Int)) +
      (2 : Int) ^ (32 * k + 30) * ((a5.toNat / 2 ^ 30 : Nat) : Int) =
    (2 : Int) ^ (32 * (k - 1) + 30) * ((t2p.toNat / 2 ^ 30 : Nat) : Int) +
      (2 : Int) ^ (32 * k) * (a5.toNat : Int) := by
  dsimp only
  rw [bv32_shr16_14_or_shl2_toNat]
  have hpow1 : (2 : Int) ^ 30 * (2 : Int) ^ (32 * (k - 1)) = (2 : Int) ^ (32 * (k - 1) + 30) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hpow2 : (2 : Int) ^ (32 * (k - 1) + 30) * 4 = (2 : Int) ^ (32 * k) := by
    rw [show (4 : Int) = 2 ^ 2 from rfl, ← Int.pow_add]
    congr 1
    omega
  have hpow3 : (2 : Int) ^ (32 * k + 30) = (2 : Int) ^ (32 * k) * 2 ^ 30 := by
    rw [← Int.pow_add]
  have hdiv : (a5.toNat : Int) =
      ((a5.toNat % 2 ^ 30 : Nat) : Int) + 2 ^ 30 * ((a5.toNat / 2 ^ 30 : Nat) : Int) := by
    omega
  simp only [Int.natCast_add, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
  rw [hpow3]
  have hl : (2 : Int) ^ 30 * ((2 : Int) ^ (32 * (k - 1)) *
      (((t2p.toNat / 2 ^ 30 : Nat) : Int) + 4 * ((a5.toNat % 2 ^ 30 : Nat) : Int))) =
      (2 : Int) ^ (32 * (k - 1) + 30) * ((t2p.toNat / 2 ^ 30 : Nat) : Int) +
      (2 : Int) ^ (32 * k) * ((a5.toNat % 2 ^ 30 : Nat) : Int) := by
    rw [← Int.mul_assoc, hpow1, Int.mul_add, ← Int.mul_assoc, hpow2]
  rw [hl, hdiv, Int.mul_add, ← Int.mul_assoc ((2 : Int) ^ (32 * k)), Int.mul_comm _ (2 ^ 30 : Int)]
  omega

/-- Single-instruction step rule for `SLBlock4PreS` + `evalSLBlock4S` (O(1) per instruction!). -/
theorem slBlock4S_step_eval {cid : CoreId} {pc sz : Nat} {op : MiniOp4}
    {rest : List (Nat × MiniOp4 × Nat)} {r r1 r2 : SRegs} {im im1 im2 : Imem}
    {pops pops1 pops2 : List (BitVec 32)} {st : CoreStepSpec} {tr : List CoreStepSpec}
    (hp : Mini4PreS cid op r pops)
    (he : execMini4S op pc sz r im pops = (r1, im1, pops1, st))
    (hrest : SLBlock4PreS cid rest r1 im1 pops1 ∧
      evalSLBlock4S rest r1 im1 pops1 = (r2, im2, pops2, tr)) :
    SLBlock4PreS cid ((pc, op, sz) :: rest) r im pops ∧
    evalSLBlock4S ((pc, op, sz) :: rest) r im pops = (r2, im2, pops2, st :: tr) := by
  unfold SLBlock4PreS evalSLBlock4S
  rw [he]
  dsimp only
  rw [hrest.2]
  exact ⟨⟨hp, hrest.1⟩, rfl⟩

theorem sgFg_inv_step {rem0 outPrev wOut t2Div a5Div a5 t0Prev t0' Fk Gk u fk v gk P P1 P2 P3 : Int}
    (hInv : rem0 + 2 ^ 30 * outPrev + P1 * t2Div + P * t0Prev = u * Fk + v * Gk)
    (hpk : 2 ^ 30 * (P2 * wOut) + P3 * a5Div = P1 * t2Div + P * a5)
    (hMac : a5 + 2 ^ 32 * t0' = t0Prev + u * fk + v * gk) :
    rem0 + 2 ^ 30 * (outPrev + P2 * wOut) + P3 * a5Div + P * 2 ^ 32 * t0' =
      u * (Fk + P * fk) + v * (Gk + P * gk) := by
  have h1 : P * (a5 + 2 ^ 32 * t0') = P * (t0Prev + u * fk + v * gk) := congrArg (P * ·) hMac
  rw [Int.mul_add, Int.mul_add, Int.mul_add, ← Int.mul_assoc P (2 ^ 32),
    show P * (u * fk) = u * (P * fk) by rw [← Int.mul_assoc, Int.mul_comm P u, Int.mul_assoc],
    show P * (v * gk) = v * (P * gk) by rw [← Int.mul_assoc, Int.mul_comm P v, Int.mul_assoc]] at h1
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  omega


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
