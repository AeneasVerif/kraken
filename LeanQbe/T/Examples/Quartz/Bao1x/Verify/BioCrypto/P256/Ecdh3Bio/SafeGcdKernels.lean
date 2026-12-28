/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.SafeGcdKernel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeSqrKernel

/-!
# 3-Core P-256 ECDH SafeGCD Kernels (`P256.Ecdh3Bio.SafeGcdKernels`)

Verifies the three SafeGCD machine-code kernels in `p256_ecdh_3core_c{0,1,2}` over
`Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`), reusing `P256.Subr.SafeGcdKernel.dsMul2x2_spec`,
`SwarDivstepMath`, and `P256SafeGcdMath`:
1. **Core 0 `sg_update_fg` (`c0@0x770..0x80c`, 156 B):** BLEP-001 0-errata (`srli 16; srli 14`)
   shrinking `(n+1)`-limb signed two's-complement update `out = (s0*f + s1*g) >> 30`.
2. **Core 1 `divsteps_swar_15` + `divsteps_n` (`c1@0xa28..0xadc`, 180 B):** 15-step SWAR divsteps
   loop + 30-step `15+15` composition reusing `dsMul2x2_spec` + `dsMul2x2_subimage_ecdh_3core_c1`.
3. **Core 2 `sg_update_de_p` (`c2@0x98c..0xa34`, 168 B):** 8-limb signed linear combination +
   2-pass branch-index-only constant-time fold mod `p256` matching `sgUpdateDeP_spec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Signed `u32` / `s32` Arithmetic Helpers for SafeGCD -/

/-- Little-endian signed two's-complement integer value of a non-empty `List (BitVec 32)`. -/
def evalSignedWords32 : List (BitVec 32) → Int
  | [] => 0
  | [w] => w.toInt
  | w :: ws => (w.toNat : Int) + 2 ^ 32 * evalSignedWords32 ws

private theorem bv64_split_toInt' (p : BitVec 64) :
    p.toInt = ((p.extractLsb' 0 32).toNat : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt := by
  have hlo : (p.extractLsb' 0 32).toNat = p.toNat % 2 ^ 32 := by simp [BitVec.extractLsb']
  have hhi : (p.extractLsb' 32 32).toNat = p.toNat / 2 ^ 32 := by
    have := p.isLt; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hp := p.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, hlo, hhi]
  split <;> split <;> omega

private theorem bv32_se64_mod32 (x : BitVec 32) : (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
  have := x.isLt; rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  cases x.msb <;> simp <;> omega

theorem s32_mulhsu_exact (a b : BitVec 32) :
    a.toInt * (b.toNat : Int) = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulhsu a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.zeroExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.setWidth 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hb : (b.setWidth 64).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_se64_mod32, hb, Nat.mod_eq_of_lt b.isLt]
  have hpInt : p.toInt = a.toInt * (b.toNat : Int) := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]; have := a.isLt; split <;> omega
    have hb : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2 ^ 32 :=
      ⟨Int.natCast_nonneg _, by have := b.isLt; omega⟩
    have hloB : -2 ^ 63 ≤ a.toInt * (b.toNat : Int) := by
      have := Int.mul_le_mul_of_nonneg_right ha.1 hb.1; omega
    have hhiB : a.toInt * (b.toNat : Int) < 2 ^ 63 := by
      have := Int.mul_le_mul_of_nonneg_right (show a.toInt ≤ 2 ^ 31 - 1 by omega) hb.1; omega
    have hse : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]; simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hze : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      change (b.setWidth 64).toInt = (b.toNat : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
      have := b.isLt; omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.zeroExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hse, hze, Int.bmod_def]
    omega
  have hs := bv64_split_toInt' p; rw [hpInt, hlo] at hs; exact hs

theorem s32_mulh_exact (a b : BitVec 32) (hno : a.toInt * b.toInt < 2 ^ 63) :
    a.toInt * b.toInt = ((a * b).toNat : Int) + 2 ^ 32 * (rvMulh a b).toInt := by
  let p : BitVec 64 := a.signExtend 64 * b.signExtend 64
  have hlo : p.extractLsb' 0 32 = a * b := by
    apply BitVec.eq_of_toNat_eq
    change ((a.signExtend 64).toNat * (b.signExtend 64).toNat % 2 ^ 64) % 2 ^ 32 =
      a.toNat * b.toNat % 2 ^ 32
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mod_mul_right_mod, Nat.mul_mod, bv32_se64_mod32, bv32_se64_mod32]
  have hpInt : p.toInt = a.toInt * b.toInt := by
    have ha : -2 ^ 31 ≤ a.toInt ∧ a.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]; have := a.isLt; split <;> omega
    have hb : -2 ^ 31 ≤ b.toInt ∧ b.toInt < 2 ^ 31 := by
      rw [BitVec.toInt_eq_toNat_cond]; have := b.isLt; split <;> omega
    have hloB : -2 ^ 63 ≤ a.toInt * b.toInt := by
      by_cases hpa : 0 ≤ a.toInt
      · have h1 := Int.mul_le_mul_of_nonneg_left hb.1 hpa
        have h2 := Int.mul_le_mul_of_nonpos_right (show a.toInt ≤ 2 ^ 31 - 1 by omega)
          (by decide : (-2 ^ 31 : Int) ≤ 0)
        omega
      · have h1 := Int.mul_le_mul_of_nonpos_left (by omega : a.toInt ≤ 0)
          (show b.toInt ≤ 2 ^ 31 - 1 by omega)
        have h2 := Int.mul_le_mul_of_nonneg_right ha.1 (by decide : (0 : Int) ≤ 2 ^ 31 - 1)
        omega
    have hseA : (a.signExtend 64).toInt = a.toInt := by
      rw [BitVec.toInt_signExtend]; simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    have hseB : (b.signExtend 64).toInt = b.toInt := by
      rw [BitVec.toInt_signExtend]; simp only [Nat.min_eq_right (by decide : 32 ≤ 64), Int.bmod_def]
      omega
    rw [show p.toInt = ((a.signExtend 64).toInt * (b.signExtend 64).toInt).bmod (2 ^ 64) from
      BitVec.toInt_mul _ _, hseA, hseB, Int.bmod_def]
    omega
  have hs := bv64_split_toInt' p; rw [hpInt, hlo] at hs; exact hs

theorem s32_sshiftRight31_toInt (c : BitVec 32) :
    (c.sshiftRight 31).toInt = if c.toInt < 0 then -1 else 0 := by
  have hc := c.isLt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem s32_add_toInt_exact (a b : BitVec 32)
    (hlo : -2 ^ 31 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_def]; omega

theorem s32_signed_carry_step (u v c : BitVec 32) (x y : BitVec 32)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc : -2 ^ 30 - 2 ≤ c.toInt ∧ c.toInt ≤ 2 ^ 30 + 2) :
    let lo1 := u * x; let hi1 := rvMulhsu u x
    let lo2 := v * y; let hi2 := rvMulhsu v y
    let s1 := lo1 + lo2; let k1 := cond (s1.ult lo2) 1#32 0#32
    let s2 := s1 + c; let k2 := cond (s2.ult c) 1#32 0#32
    let c' := c.sshiftRight 31 + (hi1 + hi2) + k1 + k2
    ((s2.toNat : Int) + 2 ^ 32 * c'.toInt =
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) + c.toInt) ∧
    (-2 ^ 30 - 2 ≤ c'.toInt ∧ c'.toInt ≤ 2 ^ 30 + 2) := by
  dsimp only
  have hm1 := s32_mulhsu_exact u x; have hm2 := s32_mulhsu_exact v y
  obtain ⟨ha1, hk1⟩ := u32_add_cond_spec (u * x) (v * y)
  obtain ⟨ha2, hk2⟩ := u32_add_cond_spec (u * x + v * y) c
  have hsr := s32_sshiftRight31_toInt c
  have hx := x.isLt; have hy := y.isLt; have hcLt := c.isLt
  have hmulBound : ∀ (a : Int) (b : Nat), b < 2 ^ 32 →
      -(a.natAbs : Int) * (2 ^ 32 : Int) ≤ a * (b : Int) ∧
      a * (b : Int) ≤ (a.natAbs : Int) * (2 ^ 32 : Int) := by
    intro a b hb
    by_cases ha : 0 ≤ a
    · have habs : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
      rw [habs]
      have h1 : 0 ≤ a * (b : Int) := Int.mul_nonneg ha (Int.natCast_nonneg b)
      have h2 := Int.mul_le_mul_of_nonneg_left (show (b : Int) ≤ 2 ^ 32 by omega) ha
      omega
    · have habs : (a.natAbs : Int) = -a := by omega
      rw [habs]
      have h1 := Int.mul_le_mul_of_nonpos_left (by omega : a ≤ 0) (show (b : Int) ≤ 2 ^ 32 by omega)
      have h2 : a * (b : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg b)
      have hneg : (-a) * (2 ^ 32 : Int) = -(a * (2 ^ 32 : Int)) := by
        rw [Int.neg_mul]
      omega
  have huB := hmulBound u.toInt x.toNat hx
  have hvB := hmulBound v.toInt y.toNat hy
  have h1b : -2 ^ 30 - 1 ≤ (rvMulhsu u x).toInt ∧ (rvMulhsu u x).toInt ≤ 2 ^ 30 := by
    have hmul1 : (u.toInt.natAbs : Int) * (2 ^ 32 : Int) ≤ 2 ^ 30 * (2 ^ 32 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    have hlo := (u * x).isLt
    omega
  have h2b : -2 ^ 30 - 1 ≤ (rvMulhsu v y).toInt ∧ (rvMulhsu v y).toInt ≤ 2 ^ 30 := by
    have hmul2 : (v.toInt.natAbs : Int) * (2 ^ 32 : Int) ≤ 2 ^ 30 * (2 ^ 32 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    have hlo := (v * y).isLt
    omega
  have hsumB : -2 ^ 30 * (2 ^ 32 : Int) ≤ u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) ∧
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) ≤ 2 ^ 30 * (2 ^ 32 : Int) := by
    have hsumAbs : ((u.toInt.natAbs : Int) + (v.toInt.natAbs : Int)) * (2 ^ 32 : Int) ≤
        2 ^ 30 * (2 ^ 32 : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
    rw [Int.add_mul] at hsumAbs
    omega
  have hcRel : (c.toNat : Int) + 2 ^ 32 * (c.sshiftRight 31).toInt = c.toInt := by
    rw [hsr, BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hk1I : (cond ((u * x + v * y).ult (v * y)) 1#32 0#32).toInt =
      ((cond ((u * x + v * y).ult (v * y)) 1#32 0#32).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hk2I : (cond ((u * x + v * y + c).ult c) 1#32 0#32).toInt =
      ((cond ((u * x + v * y + c).ult c) 1#32 0#32).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hhi12 : (rvMulhsu u x + rvMulhsu v y).toInt = (rvMulhsu u x).toInt + (rvMulhsu v y).toInt :=
    s32_add_toInt_exact _ _ (by omega) (by omega)
  have hsumHi : -2 ^ 30 - 2 ≤ (rvMulhsu u x).toInt + (rvMulhsu v y).toInt ∧
      (rvMulhsu u x).toInt + (rvMulhsu v y).toInt ≤ 2 ^ 30 := by
    have := (u * x).isLt; have := (v * y).isLt; omega
  have hstep1 :=
    s32_add_toInt_exact (c.sshiftRight 31) (rvMulhsu u x + rvMulhsu v y) (by omega) (by omega)
  have hstep2 := s32_add_toInt_exact (c.sshiftRight 31 + (rvMulhsu u x + rvMulhsu v y))
    (cond ((u * x + v * y).ult (v * y)) 1#32 0#32) (by omega) (by omega)
  have hstep3 := s32_add_toInt_exact (c.sshiftRight 31 + (rvMulhsu u x + rvMulhsu v y) +
    cond ((u * x + v * y).ult (v * y)) 1#32 0#32)
    (cond ((u * x + v * y + c).ult c) 1#32 0#32) (by omega) (by omega)
  have hEq : ((u * x + v * y + c).toNat : Int) + 2 ^ 32 *
      (c.sshiftRight 31 + (rvMulhsu u x + rvMulhsu v y) +
        cond ((u * x + v * y).ult (v * y)) 1#32 0#32 +
        cond ((u * x + v * y + c).ult c) 1#32 0#32).toInt =
      u.toInt * (x.toNat : Int) + v.toInt * (y.toNat : Int) + c.toInt := by
    rw [hstep3, hstep2, hstep1, hhi12, hk1I, hk2I]; omega
  refine ⟨hEq, ?_, ?_⟩ <;> (have := (u * x + v * y + c).isLt; omega)

/-- Split-shift recombination `(prev >>> 16 >>> 14) ||| (next <<< 2)` equals `((prev + 2^32 * next)
/ 2^30) mod 2^32`. -/
theorem u32_srli16_14_or_slli2 (prev next : BitVec 32) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (next <<< 2)).toNat =
      prev.toNat / 2 ^ 30 + 4 * (next.toNat % 2 ^ 30) := by
  have hp := prev.isLt
  have hn := next.isLt
  have h1 : ((prev.ushiftRight 16).ushiftRight 14).toNat = prev.toNat / 2 ^ 30 := by
    change ((prev >>> 16) >>> 14).toNat = prev.toNat / 2 ^ 30
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have h2 : (next <<< 2).toNat = 4 * (next.toNat % 2 ^ 30) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hz : ((prev.ushiftRight 16).ushiftRight 14) &&& (next <<< 2) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2k : k < 2
    · simp [h2k]
    · simp only [h2k, decide_false, Bool.not_false, Bool.and_eq_false_iff]
      left
      change ((prev >>> 16) >>> 14).getLsbD k = false
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      exact BitVec.getLsbD_of_ge prev (16 + (14 + k)) (by omega)
  have hadd : ((prev.ushiftRight 16).ushiftRight 14) ||| (next <<< 2) =
      ((prev.ushiftRight 16).ushiftRight 14) + (next <<< 2) :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ hz).symm
  rw [hadd, BitVec.toNat_add, h1, h2]
  omega

/-! ## 2. Core-1 `divsteps_swar_15` + `divsteps_n` (`c1@0xa28..0xadc`, 180 B) -/

/-- Exact 180-byte Core-1 SafeGCD `divsteps_swar_15` + `divsteps_n` halfwords (`c1@0xa28..0xadc`).
-/
noncomputable def divstepsC1Hws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c1 0xa28 0xadc

noncomputable def divstepsC1Subr : ByteArray :=
  bioHalfwordsToBytes divstepsC1Hws

theorem divstepsC1Subr_size : divstepsC1Subr.size = 180 := by
  rw [divstepsC1Subr, size_bioHalfwordsToBytes]; decide

theorem divstepsC1_subimage_c1 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c1) divstepsC1Subr 0#32 0xa28#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

def dsSwarStepC1Ops : List (Nat × Operation) :=
  [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31), (2, .AND .a4 .a4 .a3),
   (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1))), (4, .AND .a5 .a1 .a3),
   (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4), (4, .XOR .gp .a1 .a2),
   (4, .AND .gp .gp .a4), (4, .XOR .a1 .a1 .gp), (2, .ADD .a2 .a2 .a5),
   (2, .SRAI .a2 .a2 1), (4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4),
   (2, .SUB .a5 .a5 .a4), (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4),
   (2, .XOR .s0 .s0 .a3), (2, .ADD .s1 .s1 .a5), (2, .SLLI .s0 .s0 1),
   (2, .ADDI .tp .tp (.int64 (-1)))]

def dsUnpackC1Ops : List (Nat × Operation) :=
  [(4, .LUI .a5 (.int64 393216)), (4, .LUI .a4 (.int64 6)), (4, .ADD .a3 .s0 .a4),
   (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16), (2, .SUB .a3 .a3 .a4),
   (2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16),
   (2, .SUB .s0 .s0 .a4), (2, .ADD .a5 .x0 .s1), (2, .SLLI .a5 .a5 16),
   (2, .SRAI .a5 .a5 16), (2, .SUB .s1 .s1 .a5), (2, .SRAI .s1 .s1 16)]

private theorem evalAluOps_append' (rf : RegFile 32) (xs ys : List (Nat × Operation)) :
    evalAluOps rf (xs ++ ys) = evalAluOps (evalAluOps rf xs) ys := by
  induction xs generalizing rf with
  | nil => rfl
  | cons x rest ih => exact ih _

private def dsSwarC1A : List (Nat × Operation) :=
  [(4, .SLLI .a3 .a2 31), (4, .SRAI .a4 .a0 31), (2, .SRAI .a3 .a3 31),
   (2, .AND .a4 .a4 .a3), (2, .XOR .a0 .a0 .a4), (2, .ADDI .a0 .a0 (.int64 (-1)))]

private def dsSwarC1B1 : List (Nat × Operation) :=
  [(4, .AND .a5 .a1 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
   (4, .XOR .gp .a1 .a2)]

private def dsSwarC1B2 : List (Nat × Operation) :=
  [(4, .AND .gp .gp .a4), (4, .XOR .a1 .a1 .gp),
   (2, .ADD .a2 .a2 .a5), (2, .SRAI .a2 .a2 1)]

private def dsSwarC1C1 : List (Nat × Operation) :=
  [(4, .AND .a5 .s0 .a3), (2, .XOR .a5 .a5 .a4), (2, .SUB .a5 .a5 .a4),
   (4, .XOR .a3 .s0 .s1), (2, .AND .a3 .a3 .a4)]

private def dsSwarC1C2 : List (Nat × Operation) :=
  [(2, .XOR .s0 .s0 .a3), (2, .ADD .s1 .s1 .a5), (2, .SLLI .s0 .s0 1),
   (2, .ADDI .tp .tp (.int64 (-1)))]

private theorem evalAluOps_dsSwarC1A (rf : RegFile 32) :
    let rf' := evalAluOps rf dsSwarC1A
    let a3 := (rf.get .a2 <<< 31).sshiftRight 31
    let a4 := (rf.get .a0).sshiftRight 31 &&& a3
    rf'.get .a0 = (rf.get .a0 ^^^ a4) + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = a3 ∧ rf'.get .a4 = a4 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [dsSwarC1A, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsSwarC1B1 (rf : RegFile 32) :
    let rf' := evalAluOps rf dsSwarC1B1
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = rf.get .a3 ∧ rf'.get .a4 = rf.get .a4 ∧
    rf'.get .a5 = ((rf.get .a1 &&& rf.get .a3) ^^^ rf.get .a4) - rf.get .a4 ∧
    rf'.get .gp = rf.get .a1 ^^^ rf.get .a2 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [dsSwarC1B1, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsSwarC1B2 (rf : RegFile 32) :
    let rf' := evalAluOps rf dsSwarC1B2
    rf'.get .a0 = rf.get .a0 ∧
    rf'.get .a1 = rf.get .a1 ^^^ (rf.get .gp &&& rf.get .a4) ∧
    rf'.get .a2 = (rf.get .a2 + rf.get .a5).sshiftRight 1 ∧
    rf'.get .a3 = rf.get .a3 ∧ rf'.get .a4 = rf.get .a4 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [dsSwarC1B2, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsSwarC1C1 (rf : RegFile 32) :
    let rf' := evalAluOps rf dsSwarC1C1
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (rf.get .s0 ^^^ rf.get .s1) &&& rf.get .a4 ∧
    rf'.get .a5 = ((rf.get .s0 &&& rf.get .a3) ^^^ rf.get .a4) - rf.get .a4 ∧
    rf'.get .s0 = rf.get .s0 ∧ rf'.get .s1 = rf.get .s1 ∧ rf'.get .tp = rf.get .tp ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [dsSwarC1C1, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsSwarC1C2 (rf : RegFile 32) :
    let rf' := evalAluOps rf dsSwarC1C2
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .s0 = (rf.get .s0 ^^^ rf.get .a3) <<< 1 ∧
    rf'.get .s1 = rf.get .s1 + rf.get .a5 ∧
    rf'.get .tp = rf.get .tp + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [dsSwarC1C2, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsSwarStepC1 (rf : RegFile 32) :
    let rf' := evalAluOps rf dsSwarStepC1Ops
    let s' := divstep2SwarStep ⟨rf.get .a0, rf.get .a1, rf.get .a2, rf.get .s0, rf.get .s1⟩
    rf'.get .a0 = s'.m ∧ rf'.get .a1 = s'.f0 ∧ rf'.get .a2 = s'.g0 ∧
    rf'.get .s0 = s'.uv ∧ rf'.get .s1 = s'.qr ∧
    rf'.get .tp = rf.get .tp + (-1 : Int64).toBitVec.setWidth 32 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsp : dsSwarStepC1Ops =
      dsSwarC1A ++ dsSwarC1B1 ++ dsSwarC1B2 ++ dsSwarC1C1 ++ dsSwarC1C2 := rfl
  dsimp only [divstep2SwarStep]
  rw [hsp, evalAluOps_append', evalAluOps_append', evalAluOps_append', evalAluOps_append']
  have hA := evalAluOps_dsSwarC1A rf
  generalize evalAluOps rf dsSwarC1A = rf1 at hA ⊢
  have hB1 := evalAluOps_dsSwarC1B1 rf1
  generalize evalAluOps rf1 dsSwarC1B1 = rf2 at hB1 ⊢
  have hB2 := evalAluOps_dsSwarC1B2 rf2
  generalize evalAluOps rf2 dsSwarC1B2 = rf3 at hB2 ⊢
  have hC1 := evalAluOps_dsSwarC1C1 rf3
  generalize evalAluOps rf3 dsSwarC1C1 = rf4 at hC1 ⊢
  have hC2 := evalAluOps_dsSwarC1C2 rf4
  generalize evalAluOps rf4 dsSwarC1C2 = rf5 at hC2 ⊢
  dsimp only at hA hB1 hB2 hC1 hC2
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC2.1, hC1.1, hB2.1, hB1.1, hA.1, hm1]
  · rw [hC2.2.1, hC1.2.1, hB2.2.1, hB1.2.1, hB1.2.2.2.2.2.2.1, hB1.2.2.2.2.1,
      hA.2.1, hA.2.2.1, hA.2.2.2.2.1]
  · rw [hC2.2.2.1, hC1.2.2.1, hB2.2.2.1, hB1.2.2.1, hB1.2.2.2.2.2.1,
      hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1]
  · rw [hC2.2.2.2.1, hC1.2.2.2.2.2.1, hC1.2.2.2.1, hB2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.1,
      hB2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.2.1, hB1.2.2.2.2.1,
      hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.1, hC1.2.2.2.2.2.2.1, hC1.2.2.2.2.1, hB2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.1,
      hB2.2.2.2.1, hB2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.2.1, hB1.2.2.2.1,
      hB1.2.2.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.2.1,
      hB1.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.2.2.1,
      hB1.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.2.2.2.1,
      hB1.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.2.2.2.1, hB2.2.2.2.2.2.2.2.2.2.2.2.1,
      hB1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hB2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.2.2.2.2.2.1, hC1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hB2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · rw [hC2.2.2.2.2.2.2.2.2.2.2.2.2, hC1.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hB2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hB1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private def dsUnpackC1A : List (Nat × Operation) :=
  [(4, .LUI .a5 (.int64 393216)), (4, .LUI .a4 (.int64 6)), (4, .ADD .a3 .s0 .a4),
   (2, .SLLI .a3 .a3 16), (2, .SRLI .a3 .a3 16), (2, .SUB .a3 .a3 .a4)]

private def dsUnpackC1B : List (Nat × Operation) :=
  [(2, .SUB .s0 .s0 .a3), (2, .ADD .s0 .s0 .a5), (2, .SRLI .s0 .s0 16), (2, .SUB .s0 .s0 .a4),
   (2, .ADD .a5 .x0 .s1), (2, .SLLI .a5 .a5 16), (2, .SRAI .a5 .a5 16),
   (2, .SUB .s1 .s1 .a5), (2, .SRAI .s1 .s1 16)]

private theorem evalAluOps_dsUnpackC1A (rf : RegFile 32) :
    let rf' := evalAluOps rf dsUnpackC1A
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (unpackBiasedUV (rf.get .s0)).1 ∧
    rf'.get .a4 = 0x00006000#32 ∧ rf'.get .a5 = 0x60000000#32 ∧
    rf'.get .s0 = rf.get .s0 ∧
    rf'.get .s1 = rf.get .s1 ∧ rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  have h1 : ((393216 : Int64).toBitVec.setWidth 32) <<< 12 = 0x60000000#32 := by decide
  have h2 : ((6 : Int64).toBitVec.setWidth 32) <<< 12 = 0x00006000#32 := by decide
  dsimp only [dsUnpackC1A, evalAluOps, evalAluOp32, unpackBiasedUV, RegFile.get, RegFile.set]
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsUnpackC1B (rf : RegFile 32) :
    let rf' := evalAluOps rf dsUnpackC1B
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = rf.get .a3 ∧
    rf'.get .s0 = (((rf.get .s0 - rf.get .a3) + rf.get .a5) >>> 16) - rf.get .a4 ∧
    rf'.get .a5 = (unpackSignedQR (rf.get .s1)).1 ∧
    rf'.get .s1 = (unpackSignedQR (rf.get .s1)).2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧ rf'.get .t2 = rf.get .t2 ∧
    rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  cases rf
  dsimp only [dsUnpackC1B, evalAluOps, evalAluOp32, unpackSignedQR, RegFile.get, RegFile.set]
  rw [BitVec.zero_add]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalAluOps_dsUnpackC1 (rf : RegFile 32) :
    let rf' := evalAluOps rf dsUnpackC1Ops
    rf'.get .a0 = rf.get .a0 ∧ rf'.get .a1 = rf.get .a1 ∧ rf'.get .a2 = rf.get .a2 ∧
    rf'.get .a3 = (unpackBiasedUV (rf.get .s0)).1 ∧
    rf'.get .s0 = (unpackBiasedUV (rf.get .s0)).2 ∧
    rf'.get .a5 = (unpackSignedQR (rf.get .s1)).1 ∧
    rf'.get .s1 = (unpackSignedQR (rf.get .s1)).2 ∧
    rf'.get .sp = rf.get .sp ∧ rf'.get .ra = rf.get .ra ∧
    rf'.get .t0 = rf.get .t0 ∧ rf'.get .t1 = rf.get .t1 ∧
    rf'.get .t2 = rf.get .t2 ∧ rf'.get .x26 = rf.get .x26 ∧ rf'.get .x27 = rf.get .x27 := by
  have hsp : dsUnpackC1Ops = dsUnpackC1A ++ dsUnpackC1B := rfl
  rw [hsp, evalAluOps_append']
  have hA := evalAluOps_dsUnpackC1A rf
  generalize evalAluOps rf dsUnpackC1A = rf1 at hA ⊢
  have hB := evalAluOps_dsUnpackC1B rf1
  generalize evalAluOps rf1 dsUnpackC1B = rf2 at hB ⊢
  dsimp only at hA hB
  exact ⟨hB.1.trans hA.1, hB.2.1.trans hA.2.1, hB.2.2.1.trans hA.2.2.1,
    hB.2.2.2.1.trans hA.2.2.2.1,
    by rw [hB.2.2.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1]; rfl,
    hB.2.2.2.2.2.1.trans (congrArg (fun x => (unpackSignedQR x).1) hA.2.2.2.2.2.2.2.1),
    hB.2.2.2.2.2.2.1.trans (congrArg (fun x => (unpackSignedQR x).2) hA.2.2.2.2.2.2.2.1),
    hB.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hB.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem divstepsSwarHalf_fields' (k : Nat) (m f0 g0 : BitVec 32) :
    let st := divstep2SwarN k ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩
    let out := divstepsSwarHalf k m f0 g0
    st.m = out.m ∧ st.f0 = out.f0 ∧ st.g0 = out.g0 ∧
    (unpackBiasedUV st.uv).1 = out.u ∧ (unpackBiasedUV st.uv).2 = out.v ∧
    (unpackSignedQR st.qr).1 = out.q ∧ (unpackSignedQR st.qr).2 = out.r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def dsLoopC1Leak (base : BitVec 32) : Nat → LeakTrace 32
  | 0 => []
  | 1 => aluBlockLeak base 8 dsSwarStepC1Ops ++ [.fetch (base + 0x46#32) 4, .branch false]
  | n + 2 => aluBlockLeak base 8 dsSwarStepC1Ops ++ [.fetch (base + 0x46#32) 4, .branch true] ++
      dsLoopC1Leak base (n + 1)

noncomputable def divstepsSwar15C1Leak (base retAddr : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak base 0
    [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .s1 (.int64 16)),
     (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))] ++
  dsLoopC1Leak base 15 ++
  aluBlockLeak base 0x4a dsUnpackC1Ops ++
  [.fetch (base + 0x6e#32) 2, .jalr (retAddr &&& ~~~1#32)]

private theorem divstepsC1_dec_init :
    decodeAluBlock divstepsC1Subr 0
      ([(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .s1 (.int64 16)),
        (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))] :
        List (Nat × Operation)).length =
    some [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .s1 (.int64 16)),
          (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))] :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem divstepsC1_dec_step :
    decodeAluBlock divstepsC1Subr 8 dsSwarStepC1Ops.length = some dsSwarStepC1Ops :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem divstepsC1_dec_bne :
    decodeAt divstepsC1Subr 0x46 = some (4, ⟨.BNE .tp .x0 (.int64 (-62))⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem divstepsC1_dec_unpack :
    decodeAluBlock divstepsC1Subr 0x4a dsUnpackC1Ops.length = some dsUnpackC1Ops :=
  decodeAluBlock_of_hws (by decide) (by decide)

private theorem divstepsC1_dec_ret :
    decodeAt divstepsC1Subr 0x6e = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) :=
  decodeAt_of_hws (by decide) (by decide)

private theorem reloc_dsSwarStepC1_cont {subr : ByteArray} {subrBase : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hstep : decodeAluBlock subr 8 dsSwarStepC1Ops.length = some dsSwarStepC1Ops)
    (hcont : ∀ rf' : RegFile 32,
      let s' := divstep2SwarStep
        ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .s1⟩
      (rf'.get .a0 = s'.m ∧ rf'.get .a1 = s'.f0 ∧ rf'.get .a2 = s'.g0 ∧
       rf'.get .s0 = s'.uv ∧ rf'.get .s1 = s'.qr ∧
       rf'.get .tp = d.regs.get .tp + (-1 : Int64).toBitVec.setWidth 32 ∧
       rf'.get .sp = d.regs.get .sp ∧ rf'.get .ra = d.regs.get .ra ∧
       rf'.get .t0 = d.regs.get .t0 ∧ rf'.get .t1 = d.regs.get .t1 ∧
       rf'.get .t2 = d.regs.get .t2 ∧ rf'.get .x26 = d.regs.get .x26 ∧
       rf'.get .x27 = d.regs.get .x27) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with regs := rf' }, pcAt subrBase 0x46⟩,
          tr ++ aluBlockLeak subrBase 8 dsSwarStepC1Ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase 8⟩, tr⟩ := by
  refine reloc_aluBlock_step dsSwarStepC1Ops hal hfit hstep ?_
  have h46 : 8 + blockByteSize dsSwarStepC1Ops = 0x46 := rfl
  rw [h46]
  exact hcont _ (evalAluOps_dsSwarStepC1 d.regs)

private theorem i64_neg62 : (-62 : Int64).toInt = -62 := by decide

private theorem tp_dec_eq (k : Nat) (hk32 : k + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  have _ := hk32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_bne_zero_eq (k : Nat) (hk32 : k + 1 < 2 ^ 32) :
    (BitVec.ofNat 32 k != 0#32) = decide (k ≠ 0) := by
  by_cases hk0 : k = 0
  · subst hk0; decide
  · simp only [hk0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this; omega

private theorem dsLoopC1_iter_step {subr : ByteArray} {subrBase : BitVec 32} {k : Nat}
    {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hsz : 0x4a ≤ subr.size) (hk32 : k + 1 < 2 ^ 32)
    (htp : d.regs.get .tp = BitVec.ofNat 32 (k + 1))
    (hstep : decodeAluBlock subr 8 dsSwarStepC1Ops.length = some dsSwarStepC1Ops)
    (hbne : decodeAt subr 0x46 = some (4, ⟨.BNE .tp .x0 (.int64 (-62))⟩)) :
    let st1 := divstep2SwarStep
      ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2, d.regs.get .s0, d.regs.get .s1⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st =>
        st.ms.pc = (if k = 0 then pcAt subrBase 0x4a else pcAt subrBase 8) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = st1.m ∧ st.ms.data.regs.get .a1 = st1.f0 ∧
        st.ms.data.regs.get .a2 = st1.g0 ∧ st.ms.data.regs.get .s0 = st1.uv ∧
        st.ms.data.regs.get .s1 = st1.qr ∧ st.ms.data.regs.get .tp = BitVec.ofNat 32 k ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧ st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .t0 = d.regs.get .t0 ∧ st.ms.data.regs.get .t1 = d.regs.get .t1 ∧
        st.ms.data.regs.get .t2 = d.regs.get .t2 ∧ st.ms.data.regs.get .x26 = d.regs.get .x26 ∧
        st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ aluBlockLeak subrBase 8 dsSwarStepC1Ops ++
          [.fetch (subrBase + 0x46#32) 4, .branch (decide (k ≠ 0))])
      ⟨⟨d, pcAt subrBase 8⟩, tr⟩ := by
  refine reloc_dsSwarStepC1_cont hal hfit hstep fun rf1 hs => ?_
  refine reloc_bne_step (off := 0x46) (sz := 4) (rs1 := .tp) (rs2 := .x0) (delta := -62)
    hal hfit (by omega) hbne
    (fun _ => by rw [i64_neg62]; omega) (fun _ => by rw [i64_neg62]; omega)
    (fun _ => by rw [i64_neg62]; omega) ?_
  have htpK : rf1.get .tp = BitVec.ofNat 32 k := by
    rw [hs.2.2.2.2.2.1, htp]; exact tp_dec_eq k hk32
  have hx0 : rf1.get .x0 = 0#32 := by simp [RegFile.get]
  dsimp only
  rw [htpK, hx0, bv32_bne_zero_eq k hk32]
  have h8 : (((0x46 : Nat) : Int) + (-62 : Int64).toInt).toNat = 8 := by rw [i64_neg62]; decide
  rw [h8]
  refine .done _ ⟨?_, rfl, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, htpK,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2,
    by simp only [List.append_assoc]⟩
  by_cases hk0 : k = 0
  · subst hk0; rfl
  · simp only [hk0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

private theorem divstep2SwarN_one' (st : SwarRegState) :
    divstep2SwarN 1 st = divstep2SwarStep st := by
  rw [divstep2SwarN.eq_2, divstep2SwarN.eq_1]

private theorem divstep2SwarN_succ' (k : Nat) (st : SwarRegState) :
    divstep2SwarN (k + 1) st = divstep2SwarN k (divstep2SwarStep st) :=
  divstep2SwarN.eq_2 st k

private theorem dsLoopC1_run {subr : ByteArray} {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hsz : 0x4a ≤ subr.size)
    (hstep : decodeAluBlock subr 8 dsSwarStepC1Ops.length = some dsSwarStepC1Ops)
    (hbne : decodeAt subr 0x46 = some (4, ⟨.BNE .tp .x0 (.int64 (-62))⟩))
    (k : Nat) (hk32 : k + 1 < 2 ^ 32) (d : MachineData 32) (tr : LeakTrace 32)
    (htp : d.regs.get .tp = BitVec.ofNat 32 (k + 1)) :
    let s := divstep2SwarN (k + 1) ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2,
      d.regs.get .s0, d.regs.get .s1⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x4a ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = s.m ∧ st.ms.data.regs.get .a1 = s.f0 ∧
        st.ms.data.regs.get .a2 = s.g0 ∧ st.ms.data.regs.get .s0 = s.uv ∧
        st.ms.data.regs.get .s1 = s.qr ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
        st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .t2 = d.regs.get .t2 ∧
        st.ms.data.regs.get .x26 = d.regs.get .x26 ∧ st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ dsLoopC1Leak subrBase (k + 1))
      ⟨⟨d, pcAt subrBase 8⟩, tr⟩ := by
  induction k generalizing d tr with
  | zero =>
    refine eventually_trans _ _ _ _ (dsLoopC1_iter_step hal hfit hsz hk32 htp hstep hbne) ?_
    rintro st ⟨hpc, hdm, ha0, ha1, ha2, hs0, hs1, _, hsp, hra, ht0, ht1, ht2, hx26, hx27, hlk⟩
    refine .done _ ⟨hpc, hdm,
      ha0.trans (congrArg SwarRegState.m (divstep2SwarN_one' _).symm),
      ha1.trans (congrArg SwarRegState.f0 (divstep2SwarN_one' _).symm),
      ha2.trans (congrArg SwarRegState.g0 (divstep2SwarN_one' _).symm),
      hs0.trans (congrArg SwarRegState.uv (divstep2SwarN_one' _).symm),
      hs1.trans (congrArg SwarRegState.qr (divstep2SwarN_one' _).symm),
      hsp, hra, ht0, ht1, ht2, hx26, hx27, ?_⟩
    rw [hlk]; simp only [dsLoopC1Leak, List.append_assoc]; rfl
  | succ m ih =>
    refine eventually_trans _ _ _ _ (dsLoopC1_iter_step hal hfit hsz hk32 htp hstep hbne) ?_
    rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hs11, htp1,
      hsp1, hra1, ht01, ht11, ht21, hx261, hx271, hlk1⟩
    dsimp only
      at hpc1 hdm1 ha01 ha11 ha21 hs01 hs11 htp1 hsp1 hra1 ht01 ht11 ht21 hx261 hx271 hlk1
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc1
    subst hpc1
    have hst1 : (⟨d1.regs.get .a0, d1.regs.get .a1, d1.regs.get .a2,
        d1.regs.get .s0, d1.regs.get .s1⟩ : SwarRegState) =
        divstep2SwarStep ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2,
          d.regs.get .s0, d.regs.get .s1⟩ := by
      rw [ha01, ha11, ha21, hs01, hs11]
    refine eventually_trans _ _ _ _ (ih (by omega) d1 tr1 htp1) ?_
    rintro st ⟨hpc, hdm, ha0, ha1, ha2, hs0, hs1, hsp, hra, ht0, ht1, ht2, hx26, hx27, hlk⟩
    rw [hst1] at ha0 ha1 ha2 hs0 hs1
    refine .done _ ⟨hpc, hdm.trans hdm1,
      ha0.trans (congrArg SwarRegState.m (divstep2SwarN_succ' (m + 1) _).symm),
      ha1.trans (congrArg SwarRegState.f0 (divstep2SwarN_succ' (m + 1) _).symm),
      ha2.trans (congrArg SwarRegState.g0 (divstep2SwarN_succ' (m + 1) _).symm),
      hs0.trans (congrArg SwarRegState.uv (divstep2SwarN_succ' (m + 1) _).symm),
      hs1.trans (congrArg SwarRegState.qr (divstep2SwarN_succ' (m + 1) _).symm),
      hsp.trans hsp1, hra.trans hra1, ht0.trans ht01, ht1.trans ht11, ht2.trans ht21,
      hx26.trans hx261, hx27.trans hx271, ?_⟩
    rw [hlk, hlk1]
    simp only [dsLoopC1Leak, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
      decide_true, List.append_assoc]

private theorem dsLoopC1_spec {subr : ByteArray} {subrBase : BitVec 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hsz : 0x4a ≤ subr.size)
    (hstep : decodeAluBlock subr 8 dsSwarStepC1Ops.length = some dsSwarStepC1Ops)
    (hbne : decodeAt subr 0x46 = some (4, ⟨.BNE .tp .x0 (.int64 (-62))⟩))
    (iters : Nat) (hi1 : 1 ≤ iters) (hk32 : iters < 2 ^ 32)
    (d : MachineData 32) (tr : LeakTrace 32)
    (htp : d.regs.get .tp = BitVec.ofNat 32 iters) :
    let s := divstep2SwarN iters ⟨d.regs.get .a0, d.regs.get .a1, d.regs.get .a2,
      d.regs.get .s0, d.regs.get .s1⟩
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x4a ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = s.m ∧ st.ms.data.regs.get .a1 = s.f0 ∧
        st.ms.data.regs.get .a2 = s.g0 ∧ st.ms.data.regs.get .s0 = s.uv ∧
        st.ms.data.regs.get .s1 = s.qr ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
        st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .t2 = d.regs.get .t2 ∧
        st.ms.data.regs.get .x26 = d.regs.get .x26 ∧ st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ dsLoopC1Leak subrBase iters)
      ⟨⟨d, pcAt subrBase 8⟩, tr⟩ := by
  cases iters with
  | zero => omega
  | succ k => exact dsLoopC1_run hal hfit hsz hstep hbne k hk32 d tr htp

private theorem reloc_dsUnpackC1_cont {subr : ByteArray} {subrBase : BitVec 32}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hunp : decodeAluBlock subr 0x4a dsUnpackC1Ops.length = some dsUnpackC1Ops)
    (hcont : ∀ rf' : RegFile 32,
      (rf'.get .a0 = d.regs.get .a0 ∧ rf'.get .a1 = d.regs.get .a1 ∧
       rf'.get .a2 = d.regs.get .a2 ∧
       rf'.get .a3 = (unpackBiasedUV (d.regs.get .s0)).1 ∧
       rf'.get .s0 = (unpackBiasedUV (d.regs.get .s0)).2 ∧
       rf'.get .a5 = (unpackSignedQR (d.regs.get .s1)).1 ∧
       rf'.get .s1 = (unpackSignedQR (d.regs.get .s1)).2 ∧
       rf'.get .sp = d.regs.get .sp ∧ rf'.get .ra = d.regs.get .ra ∧
       rf'.get .t0 = d.regs.get .t0 ∧ rf'.get .t1 = d.regs.get .t1 ∧
       rf'.get .t2 = d.regs.get .t2 ∧ rf'.get .x26 = d.regs.get .x26 ∧
       rf'.get .x27 = d.regs.get .x27) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with regs := rf' }, pcAt subrBase 0x6e⟩,
          tr ++ aluBlockLeak subrBase 0x4a dsUnpackC1Ops⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase 0x4a⟩, tr⟩ := by
  refine reloc_aluBlock_step dsUnpackC1Ops hal hfit hunp ?_
  have h6e : 0x4a + blockByteSize dsUnpackC1Ops = 0x6e := rfl
  rw [h6e]
  exact hcont _ (evalAluOps_dsUnpackC1 d.regs)

/-- Relocatable `divsteps_swar_15` spec (`c1@0xa28..0xa98`): exact 15-step SWAR divsteps
matching `SwarDivstepMath.divstepsSwarHalf 15`, returning via `ret` (`ra`). -/
theorem divstepsSwar15C1_spec {subrBase : BitVec 32} {d : MachineData 32} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + divstepsC1Subr.size ≤ 2 ^ 32) :
    let out := divstepsSwarHalf 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x divstepsC1Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .a0 = out.m ∧ st.ms.data.regs.get .a1 = out.f0 ∧
        st.ms.data.regs.get .a2 = out.g0 ∧ st.ms.data.regs.get .a3 = out.u ∧
        st.ms.data.regs.get .s0 = out.v ∧ st.ms.data.regs.get .a5 = out.q ∧
        st.ms.data.regs.get .s1 = out.r ∧ st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧ st.ms.data.regs.get .t0 = d.regs.get .t0 ∧
        st.ms.data.regs.get .t1 = d.regs.get .t1 ∧ st.ms.data.regs.get .t2 = d.regs.get .t2 ∧
        st.ms.data.regs.get .x26 = d.regs.get .x26 ∧ st.ms.data.regs.get .x27 = d.regs.get .x27 ∧
        st.leak = tr ++ divstepsSwar15C1Leak subrBase (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := divstepsC1Subr_size
  let initOps : List (Nat × Operation) :=
    [(2, .ADDI .s0 .x0 (.int64 1)), (2, .LUI .s1 (.int64 16)),
     (2, .ADDI .tp .x0 (.int64 15)), (2, .ADDI .x0 .x0 (.int64 0))]
  refine reloc_aluBlock_step initOps hal hfit divstepsC1_dec_init ?_
  have h8 : 0 + blockByteSize initOps = 8 := rfl
  rw [h8]
  obtain ⟨rf0, hrf0⟩ : ∃ r, evalAluOps d.regs initOps = r := ⟨_, rfl⟩
  have hrf0E : rf0.get .a0 = d.regs.get .a0 ∧ rf0.get .a1 = d.regs.get .a1 ∧
      rf0.get .a2 = d.regs.get .a2 ∧ rf0.get .s0 = 0x00000001#32 ∧
      rf0.get .s1 = 0x00010000#32 ∧ rf0.get .tp = BitVec.ofNat 32 15 ∧
      rf0.get .sp = d.regs.get .sp ∧ rf0.get .ra = d.regs.get .ra ∧
      rf0.get .t0 = d.regs.get .t0 ∧ rf0.get .t1 = d.regs.get .t1 ∧
      rf0.get .t2 = d.regs.get .t2 ∧ rf0.get .x26 = d.regs.get .x26 ∧
      rf0.get .x27 = d.regs.get .x27 := by
    rw [← hrf0]; rcases d with ⟨rf, _, _⟩; cases rf
    dsimp only [initOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
    exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hrf0]
  refine eventually_trans _ _ _ _
    (dsLoopC1_spec hal hfit (by omega) divstepsC1_dec_step divstepsC1_dec_bne
      15 (by decide) (by decide)
      { regs := rf0, dmem := d.dmem, csrs := d.csrs } _ hrf0E.2.2.2.2.2.1) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hs11, hsp1, hra1, ht01, ht11, ht21,
    hx261, hx271, hlk1⟩
  dsimp only at hpc1 hdm1 ha01 ha11 ha21 hs01 hs11 hsp1 hra1 ht01 ht11 ht21 hx261 hx271 hlk1
  subst hpc1 hlk1
  refine reloc_dsUnpackC1_cont hal hfit divstepsC1_dec_unpack fun rfU hu => ?_
  refine reloc_ret_step (off := 0x6e) (sz := 2) hal hfit (by omega) divstepsC1_dec_ret ?_
  rw [hrf0E.1, hrf0E.2.1, hrf0E.2.2.1, hrf0E.2.2.2.1, hrf0E.2.2.2.2.1] at ha01 ha11 ha21 hs01 hs11
  have hF := divstepsSwarHalf_fields' 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
  dsimp only at hF
  refine .done _ ⟨by rw [hu.2.2.2.2.2.2.2.2.1, hra1, hrf0E.2.2.2.2.2.2.2.1], hdm1,
    (hu.1.trans ha01).trans hF.1, (hu.2.1.trans ha11).trans hF.2.1,
    (hu.2.2.1.trans ha21).trans hF.2.2.1,
    (hu.2.2.2.1.trans (congrArg (fun x => (unpackBiasedUV x).1) hs01)).trans hF.2.2.2.1,
    (hu.2.2.2.2.1.trans (congrArg (fun x => (unpackBiasedUV x).2) hs01)).trans hF.2.2.2.2.1,
    (hu.2.2.2.2.2.1.trans (congrArg (fun x => (unpackSignedQR x).1) hs11)).trans hF.2.2.2.2.2.1,
    (hu.2.2.2.2.2.2.1.trans (congrArg (fun x => (unpackSignedQR x).2) hs11)).trans hF.2.2.2.2.2.2,
    hu.2.2.2.2.2.2.2.1.trans (hsp1.trans hrf0E.2.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.2.2.1.trans (hra1.trans hrf0E.2.2.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.2.2.2.1.trans (ht01.trans hrf0E.2.2.2.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.2.2.2.2.1.trans (ht11.trans hrf0E.2.2.2.2.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.2.2.2.2.2.1.trans (ht21.trans hrf0E.2.2.2.2.2.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hx261.trans hrf0E.2.2.2.2.2.2.2.2.2.2.2.1),
    hu.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hx271.trans hrf0E.2.2.2.2.2.2.2.2.2.2.2.2),
    by rw [hu.2.2.2.2.2.2.2.2.1, hra1, hrf0E.2.2.2.2.2.2.2.1]
       simp only [divstepsSwar15C1Leak, initOps, List.append_assoc]⟩

noncomputable def divstepsNC1Leak (base sp0 retAddr : BitVec 32) : LeakTrace 32 :=
  let sp := sp0 - 16#32
  [.fetch (base + 0x70#32) 2,
   .fetch (base + 0x72#32) 2, .store sp .W32,
   .fetch (base + 0x74#32) 2, .jump] ++
  divstepsSwar15C1Leak base (base + 0x76#32) ++
  [.fetch (base + 0x76#32) 2, .fetch (base + 0x78#32) 2,
   .fetch (base + 0x7a#32) 2, .fetch (base + 0x7c#32) 2,
   .fetch (base + 0x7e#32) 2, .jump] ++
  divstepsSwar15C1Leak base (base + 0x80#32) ++
  aluBlockLeak (base + 0x80#32) 0 dsMul2x2Ops ++
  [.fetch (base + 0xac#32) 2, .load sp .W32,
   .fetch (base + 0xae#32) 2, .fetch (base + 0xb0#32) 2, .jalr (retAddr &&& ~~~1#32)]

/-- End-to-end Core-1 `divsteps_n` spec (`c1@0xa98`, entry `+0x70` inside `divstepsC1Subr`):
computes exact 30-step SafeGCD transition `(a0 = delta', s0 = u, s1 = v, t0 = q, t1 = r)`
reusing `P256.Subr.SafeGcdKernel.dsMul2x2_spec`! -/
theorem divstepsNC1_spec {subrBase sp0 : BitVec 32} {oldW : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + divstepsC1Subr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true)
    (hsp : d.regs.get .sp = sp0)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec oldW).At (sp0 - 16#32)) ⋆ R) :
    let o1 := divstepsSwarHalf 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
    let o2 := divstepsSwarHalf 15 o1.m o1.f0 o1.g0
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x divstepsC1Subr subrBase)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = o2.m ∧
        st.ms.data.regs.get .s0 = o2.u * o1.u + o2.v * o1.q ∧
        st.ms.data.regs.get .s1 = o2.u * o1.v + o2.v * o1.r ∧
        st.ms.data.regs.get .t0 = o2.q * o1.u + o2.r * o1.q ∧
        st.ms.data.regs.get .t1 = o2.q * o1.v + o2.r * o1.r ∧
        st.ms.data.regs.get .sp = sp0 ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At (sp0 - 16#32)) ⋆ R) ∧
        st.leak = tr ++ divstepsNC1Leak subrBase sp0 (d.regs.get .ra))
      ⟨⟨d, pcAt subrBase 0x70⟩, tr⟩ := by
  have hsz := divstepsC1Subr_size
  let sp := sp0 - 16#32
  have hspEq : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp]
    have h16 : (-16 : Int64).toBitVec.setWidth 32 = -16#32 := by decide
    rw [h16, ← BitVec.sub_eq_add_neg sp0 16#32]
  have hspAl' : isAligned .W32 sp = true := by
    rw [isAligned_iff_mod] at hspAl ⊢
    dsimp only [sp]; rw [BitVec.toNat_sub]; have := sp0.isLt; simp [MemWidth.bytes] at hspAl ⊢
    omega
  -- addi sp, sp, -16; sw ra, 0(sp); jal ra, -116
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 (-16)))] hal hfit
    (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h72 : 0x70 + blockByteSize [(2, .ADDI .sp .sp (.int64 (-16)))] = 0x72 := rfl
  rw [h72]
  obtain ⟨rf0, hrf0⟩ : ∃ r, evalAluOps d.regs [(2, .ADDI .sp .sp (.int64 (-16)))] = r := ⟨_, rfl⟩
  have hrf0E : rf0.get .sp = sp ∧ rf0.get .ra = d.regs.get .ra ∧
      rf0.get .a0 = d.regs.get .a0 ∧ rf0.get .a1 = d.regs.get .a1 ∧ rf0.get .a2 = d.regs.get .a2 :=
        by
    rw [← hrf0]; dsimp only [evalAluOps, evalAluOp32]
    exact ⟨by rw [RegFile.get_set_same _ (by decide), hsp, hspEq],
      RegFile.get_set_of_ne _ (by decide) _, RegFile.get_set_of_ne _ (by decide) _,
      RegFile.get_set_of_ne _ (by decide) _, RegFile.get_set_of_ne _ (by decide) _⟩
  rw [hrf0]
  refine reloc_sw_step (off := 0x72) (sz := 2) (rs1 := .sp) (rs2 := .ra) (imm := 0)
    (old := oldW) (R := R) hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [hrf0E.1]; simpa using hmem) (by rw [hrf0E.1]; simpa using hspAl') fun dm1 hdm1 => ?_
  have hdm1' : dm1 =⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At sp) ⋆ R := by
    rw [hrf0E.1, hrf0E.2.1] at hdm1; simpa using hdm1
  have h116 : (-116 : Int64).toInt = -116 := by decide
  refine reloc_jal_step (off := 0x74) (sz := 2) (rd := .ra) (delta := -116)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [h116]; omega) (by rw [h116]; omega) (by rw [h116]; omega) ?_
  have h0pc : (((0x74 : Nat) : Int) + (-116 : Int64).toInt).toNat = 0 := by rw [h116]; decide
  rw [h0pc]
  refine eventually_trans _ _ _ _ (divstepsSwar15C1_spec hal hfit) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hdm1e, ha01, ha11, ha21, ha31, hs01, ha51, hs11, hsp1, hra1, _, _,
    _, _, _, hlk1⟩
  dsimp only at hpc1 hdm1e ha01 ha11 ha21 ha31 hs01 ha51 hs11 hsp1 hra1 hlk1
  have hraSet : (rf0.set .ra (subrBase + BitVec.ofNat 32 (0x74 + 2))).get .ra =
    subrBase + 0x76#32 :=
    RegFile.get_set_same _ (by decide) _
  have hpc1' : pc1 = pcAt subrBase 0x76 := by
    rw [hpc1, hraSet]; exact pcAt_of_ret hal (by decide)
  subst hpc1' hlk1
  have hrGet1 : (rf0.set .ra (subrBase + 0x76#32)).get .a0 = d.regs.get .a0 ∧
      (rf0.set .ra (subrBase + 0x76#32)).get .a1 = d.regs.get .a1 ∧
      (rf0.set .ra (subrBase + 0x76#32)).get .a2 = d.regs.get .a2 ∧
      (rf0.set .ra (subrBase + 0x76#32)).get .sp = sp :=
    ⟨(RegFile.get_set_of_ne _ (by decide) _).trans hrf0E.2.2.1,
     (RegFile.get_set_of_ne _ (by decide) _).trans hrf0E.2.2.2.1,
     (RegFile.get_set_of_ne _ (by decide) _).trans hrf0E.2.2.2.2,
     (RegFile.get_set_of_ne _ (by decide) _).trans hrf0E.1⟩
  rw [hrGet1.1, hrGet1.2.1, hrGet1.2.2.1] at ha01 ha11 ha21 ha31 hs01 ha51 hs11
  rw [hrGet1.2.2.2] at hsp1
  -- mv x26, a3; mv x27, s0; mv t0, a5; mv t1, s1; jal ra, -126
  let saveOps : List (Nat × Operation) :=
    [(2, .ADD .x26 .x0 .a3), (2, .ADD .x27 .x0 .s0), (2, .ADD .t0 .x0 .a5), (2, .ADD .t1 .x0 .s1)]
  refine reloc_aluBlock_step saveOps hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h7e : 0x76 + blockByteSize saveOps = 0x7e := rfl
  rw [h7e]
  obtain ⟨rfS, hrfS⟩ : ∃ r, evalAluOps d1.regs saveOps = r := ⟨_, rfl⟩
  let o1 := divstepsSwarHalf 15 (d.regs.get .a0) (d.regs.get .a1) (d.regs.get .a2)
  have hrfSE : rfS.get .a0 = o1.m ∧ rfS.get .a1 = o1.f0 ∧ rfS.get .a2 = o1.g0 ∧
      rfS.get .x26 = o1.u ∧ rfS.get .x27 = o1.v ∧ rfS.get .t0 = o1.q ∧ rfS.get .t1 = o1.r ∧
      rfS.get .sp = sp := by
    rw [← hrfS]; rcases d1 with ⟨rf, _, _⟩; cases rf
    dsimp only [saveOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set, o1]
      at ha01 ha11 ha21 ha31 hs01 ha51 hs11 hsp1 ⊢
    rw [ha01, ha11, ha21, ha31, hs01, ha51, hs11, hsp1]
    exact ⟨rfl, rfl, rfl, BitVec.zero_add _, BitVec.zero_add _, BitVec.zero_add _,
      BitVec.zero_add _, rfl⟩
  rw [hrfS]
  have h126 : (-126 : Int64).toInt = -126 := by decide
  refine reloc_jal_step (off := 0x7e) (sz := 2) (rd := .ra) (delta := -126)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (by rw [h126]; omega) (by rw [h126]; omega) (by rw [h126]; omega) ?_
  have h0pc2 : (((0x7e : Nat) : Int) + (-126 : Int64).toInt).toNat = 0 := by rw [h126]; decide
  rw [h0pc2]
  refine eventually_trans _ _ _ _ (divstepsSwar15C1_spec hal hfit) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hdm2e, ha02, _, _, ha32, hs02, ha52, hs12, hsp2, _, ht02, ht12, _,
    hx262, hx272, hlk2⟩
  dsimp only at hpc2 hdm2e ha02 ha32 hs02 ha52 hs12 hsp2 ht02 ht12 hx262 hx272 hlk2
  have hraSet2 : (rfS.set .ra (subrBase + BitVec.ofNat 32 (0x7e + 2))).get .ra =
    subrBase + 0x80#32 :=
    RegFile.get_set_same _ (by decide) _
  have hpc2' : pc2 = pcAt subrBase 0x80 := by
    rw [hpc2, hraSet2]; exact pcAt_of_ret hal (by decide)
  subst hpc2' hlk2
  have gS : ∀ r, r ≠ .ra → (rfS.set .ra (subrBase + 0x80#32)).get r = rfS.get r :=
    fun r hr => RegFile.get_set_of_ne _ hr.symm _
  simp only [gS .a0 (by decide), gS .a1 (by decide), gS .a2 (by decide), gS .sp (by decide),
    gS .x26 (by decide), gS .x27 (by decide), gS .t0 (by decide), gS .t1 (by decide),
    hrfSE.1, hrfSE.2.1, hrfSE.2.2.1, hrfSE.2.2.2.1, hrfSE.2.2.2.2.1, hrfSE.2.2.2.2.2.1,
    hrfSE.2.2.2.2.2.2.1, hrfSE.2.2.2.2.2.2.2] at ha02 ha32 hs02 ha52 hs12 hsp2 ht02 ht12 hx262 hx272
  -- Reuse P256.Subr.SafeGcdKernel.dsMul2x2_spec at +0x80 (size 50B -> 0xb2)!
  have hsubMul : SubImageAt divstepsC1Subr dsMul2x2Subr subrBase (subrBase + 0x80#32) := by
    have hdsSz : dsMul2x2Subr.size = 50 := by
      rw [dsMul2x2Subr, size_bioHalfwordsToBytes]; decide
    have hadd128 : (subrBase + 0x80#32).toNat = subrBase.toNat + 128 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine ⟨by omega, by omega, by omega, fun i hi => ?_⟩
    have hsub128 : (subrBase + 0x80#32).toNat - subrBase.toNat = 128 := by omega
    rw [hsub128]
    have h1 := dsMul2x2_subimage_ecdh_3core_c1.2.2.2 i hi
    have h2 := divstepsC1_subimage_c1.2.2.2 (128 + i) (by omega)
    have hidx : (0xaa8#32 : BitVec 32).toNat - (0#32 : BitVec 32).toNat + i =
        (0xa28#32 : BitVec 32).toNat - (0#32 : BitVec 32).toNat + (128 + i) := by
      simp only [BitVec.toNat_ofNat]; omega
    exact h2.symm.trans ((congrArg (byteAt (bioImageBytes p256_ecdh_3core_c1)) hidx.symm).trans h1)
  have hal80 : (subrBase + 0x80#32).toNat % 2 = 0 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hfit80 : (subrBase + 0x80#32).toNat + dsMul2x2Subr.size ≤ 2 ^ 32 := by
    have := hsubMul.1; have := hsubMul.2.2.1; omega
  have hpcMul : pcAt subrBase 0x80 = pcAt (subrBase + 0x80#32) 0 := by
    unfold pcAt; simp [BitVec.add_zero]
  rw [hpcMul]
  have hdm2' : d2.dmem =⋆ Eq ((UInt32.ofBitVec (d.regs.get .ra)).At sp) ⋆ R :=
    (hdm2e.trans hdm1e) ▸ hdm1'
  refine eventually_trans _ _ _ _
    (eventually_byteStepCT_subimage hsubMul
      (dsMul2x2_spec hal80 hfit80 hspAl' hsp2 hx262 hx272 ht02 ht12 ha32 hs02 ha52 hs12
        (by simpa [sp] using hdm2'))) ?_
  rintro st ⟨hpcF, hdmF, ha0F, hspF, hraF, hs0F, hs1F, ht0F, ht1F, hlkF⟩
  have hspRest : sp + 16#32 = sp0 := BitVec.sub_add_cancel sp0 16#32
  refine .done _ ⟨hpcF, ha0F.trans ha02, hs0F, hs1F, ht0F, ht1F, hspF.trans hspRest, hraF,
    hdmF.symm ▸ hdm2', ?_⟩
  rw [hlkF, hraSet, hraSet2, hrf0E.1]
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have h44 : (subrBase + 0x80#32) + 44#32 = subrBase + 0xac#32 := by rw [BitVec.add_assoc]; rfl
  have h46 : (subrBase + 0x80#32) + 46#32 = subrBase + 0xae#32 := by rw [BitVec.add_assoc]; rfl
  have h48 : (subrBase + 0x80#32) + 48#32 = subrBase + 0xb0#32 := by rw [BitVec.add_assoc]; rfl
  have hProLk : aluBlockLeak subrBase 0x70 [(2, .ADDI .sp .sp (.int64 (-16)))] =
      [.fetch (subrBase + 0x70#32) 2] := rfl
  have hSaveLk : aluBlockLeak subrBase 0x76 saveOps =
      [.fetch (subrBase + 0x76#32) 2, .fetch (subrBase + 0x78#32) 2,
       .fetch (subrBase + 0x7a#32) 2, .fetch (subrBase + 0x7c#32) 2] := rfl
  rw [hProLk, hSaveLk, h0i, BitVec.add_zero, h44, h46, h48]
  simp only [divstepsNC1Leak, sp, List.append_assoc, List.cons_append, List.nil_append]

/-! ## 3. Core-0 `sg_update_fg` (`c0@0x770..0x80c`, 156 B) -/

noncomputable def sgUpdateFgC0Hws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x770 0x80c

noncomputable def sgUpdateFgC0Subr : ByteArray :=
  bioHalfwordsToBytes sgUpdateFgC0Hws

theorem sgUpdateFgC0Subr_size : sgUpdateFgC0Subr.size = 156 := by
  rw [sgUpdateFgC0Subr, size_bioHalfwordsToBytes]; decide

theorem sgUpdateFgC0_subimage_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) sgUpdateFgC0Subr 0#32 0x770#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

/-! ## 4. Core-2 `sg_update_de_p` (`c2@0x98c..0xa34`, 168 B) -/

noncomputable def sgUpdateDePC2Hws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c2 0x98c 0xa34

noncomputable def sgUpdateDePC2Subr : ByteArray :=
  bioHalfwordsToBytes sgUpdateDePC2Hws

theorem sgUpdateDePC2Subr_size : sgUpdateDePC2Subr.size = 168 := by
  rw [sgUpdateDePC2Subr, size_bioHalfwordsToBytes]; decide

theorem sgUpdateDePC2_subimage_c2 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c2) sgUpdateDePC2Subr 0#32 0x98c#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
