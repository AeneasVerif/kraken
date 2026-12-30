/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3Subrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.FieldMath

/-!
# Core 3 CIOS Mod-`N` Montgomery Multiplier (`P256.Verify4Bio.Core3ModN`)

Exact `CoreIoExec 3` proof of `fe_mul_mod_n` (`0x288..0x378`) in `p256_verify_mega_c3.S`,
proving exact agreement with `natToWords32 8 (ordMontMul (words32Nat as) (words32Nat bs))`
via `ciosModN_spec` from `FieldMath.lean`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem mp0 {cid c im p} : MegaBlockPre cid [] c im p = True := rfl
private theorem mpC {cid pc op sz r c im p} :
    MegaBlockPre cid ((pc, op, sz) :: r) c im p =
      (MegaMiniPre cid op c p ∧
       let q := execMegaMini op sz c im p
       MegaBlockPre cid r q.1 q.2.1 q.2.2.1) := rfl
private theorem mpB {cid b d r1 r2 c p} : MegaMiniPre cid (.bin b d r1 r2) c p = True := rfl
private theorem mpI {cid i d r1 v c p} : MegaMiniPre cid (.imm i d r1 v) c p = True := rfl
private theorem mpL {cid d b o c p} :
    MegaMiniPre cid (.lw d b o) c p = isLocalWordAddr (getSReg c b + o.toBitVec.setWidth 32) :=
  rfl
private theorem mpS {cid s b o c p} :
    MegaMiniPre cid (.sw s b o) c p =
      isMegaStackWordAddr cid (getSReg c b + o.toBitVec.setWidth 32) := rfl
private theorem ev0 {c im p} : evalMegaBlock [] c im p = (c, im, p, []) := rfl
private theorem evC {pc op sz r c im p} :
    evalMegaBlock ((pc, op, sz) :: r) c im p =
      let q := execMegaMini op sz c im p
      let t := evalMegaBlock r q.1 q.2.1 q.2.2.1
      (t.1, t.2.1, t.2.2.1, (w32 pc, q.2.2.2) :: t.2.2.2) := rfl
private theorem exB {b d r1 r2 sz c im p} :
    execMegaMini (.bin b d r1 r2) sz c im p =
      ({ setSReg c d (evalMegaBinOp b (getSReg c r1) (getSReg c r2))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exI {i d r1 v sz c im p} :
    execMegaMini (.imm i d r1 v) sz c im p =
      ({ setSReg c d (evalMegaImmOp c.pc i (getSReg c r1) v)
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exL {d b o sz c im p} :
    execMegaMini (.lw d b o) sz c im p =
      ({ setSReg c d (im.readWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10))
         with pc := c.pc + w32 sz }, im, p, .pure) := rfl
private theorem exS {s b o sz c im p} :
    execMegaMini (.sw s b o) sz c im p =
      ({ c with pc := c.pc + w32 sz },
       im.writeWord ((getSReg c b + o.toBitVec.setWidth 32).extractLsb' 2 10) (getSReg c s),
       p, .pure) := rfl
private theorem ebA {a b} : evalMegaBinOp .add a b = a + b := rfl
private theorem ebU {a b} : evalMegaBinOp .sltu a b = (if a.ult b then 1#32 else 0#32) := rfl
private theorem ebM {a b} : evalMegaBinOp .mul a b = a * b := rfl
private theorem ebHu {a b} : evalMegaBinOp .mulhu a b = rvMulhu a b := rfl
private theorem eiA {pc a v} : evalMegaImmOp pc .addi a v = a + v.toBitVec.setWidth 32 := rfl
private theorem eiU {pc a v} :
    evalMegaImmOp pc .auipc a v = pc + ((v.toBitVec.setWidth 32) <<< 12) := rfl


private theorem c3m_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c3m_w32_add_neg1 (n : Nat) :
    w32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 n := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-- Exact 32-bit MAC step: `t + x * y + c_in = out + c_out * 2^32`. -/
private theorem bv32_mac_exact (t x y cin : W32) :
    let lo := x * y
    let hi := rvMulhu x y
    let s1 := t + lo
    let c1 : W32 := if s1.ult lo then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : W32 := if s2.ult cin then 1#32 else 0#32
    let cout := c2 + hi + c1
    s2.toNat + cout.toNat * 2 ^ 32 = t.toNat + x.toNat * y.toNat + cin.toNat := by
  dsimp only
  have hmul := bv32_mul_mulhu32 x y
  rw [← rvMulhu_eq_mulhu32] at hmul
  have ha1 := bv32_add_carry t (x * y)
  have ha2 := bv32_add_carry (t + x * y) cin
  have ht := t.isLt
  have hx := x.isLt
  have hy := y.isLt
  have hc := cin.isLt
  have hprod : (x * y).toNat + (rvMulhu x y).toNat * 2 ^ 32 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [hmul]; exact Nat.mul_le_mul (by lia) (by lia)
  have hhiLe : (rvMulhu x y).toNat ≤ 2 ^ 32 - 2 := by lia
  have hadd1L : (1#32 + rvMulhu x y).toNat = 1 + (rvMulhu x y).toNat := by
    rw [BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by lia)]
  have hadd1R : (rvMulhu x y + 1#32).toNat = (rvMulhu x y).toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by lia)]
  rw [← hmul]
  clear hmul
  have h1 : (rvMulhu x y).toNat < 2 ^ 32 := (rvMulhu x y).isLt
  cases hu1 : (t + x * y).ult (x * y) <;> cases hu2 : (t + x * y + cin).ult cin <;>
    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
      BitVec.zero_add] at ha1 ha2 ⊢
  · rw [Nat.zero_mul, Nat.add_zero] at ha1 ha2
    clear hu1 hu2 h1 hhiLe hadd1L hadd1R
    grind
  · simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ha1 ha2
    rw [hadd1L]
    clear hu1 hu2 h1 hhiLe hadd1L hadd1R
    grind
  · simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at ha1 ha2
    rw [hadd1R]
    clear hu1 hu2 h1 hhiLe hadd1L hadd1R
    grind
  · rw [Nat.one_mul] at ha1 ha2
    have hhiLt : (rvMulhu x y).toNat < 2 ^ 32 - 2 := by
      have : (t + x * y).toNat + cin.toNat < 2 * 2 ^ 32 := by lia
      have hlo : (x * y).toNat < 2 ^ 32 := (x * y).isLt
      have : (t + x * y).toNat < 2 ^ 32 := (t + x * y).isLt
      have : (t + x * y + cin).toNat < 2 ^ 32 := (t + x * y + cin).isLt
      clear hu1 hu2 h1 hadd1L hadd1R
      grind
    have hadd2 : (1#32 + rvMulhu x y + 1#32).toNat = 1 + (rvMulhu x y).toNat + 1 := by
      rw [BitVec.toNat_add, hadd1L, show (1#32 : W32).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by lia)]
    rw [hadd2]
    clear hu1 hu2 h1 hhiLe hhiLt hadd1L hadd1R hadd2
    grind

/-- Exact CIOS Montgomery cancellation at limb 0:
`t0 + (t0 * n0inv) * N[0] = 0 + cout * 2^32`. -/
private theorem cios_limb0_cancel (t0 : W32) :
    let q := t0 * constN0InvNWord
    let n0 : W32 := 0xfc632551#32
    let lo := q * n0
    let hi := rvMulhu q n0
    let s := t0 + lo
    let c1 : W32 := if s.ult lo then 1#32 else 0#32
    let cout := hi + c1
    s = 0#32 ∧ t0.toNat + q.toNat * n0.toNat = cout.toNat * 2 ^ 32 := by
  dsimp only
  have hmul := bv32_mul_mulhu32 (t0 * constN0InvNWord) 0xfc632551#32
  rw [← rvMulhu_eq_mulhu32] at hmul
  have hadd := bv32_add_carry t0 (t0 * constN0InvNWord * 0xfc632551#32)
  have hinv : constN0InvNWord * 0xfc632551#32 = 0xffffffff#32 := by decide
  have hs0 : t0 + t0 * constN0InvNWord * 0xfc632551#32 = 0#32 := by
    rw [BitVec.mul_assoc, hinv]
    have h1 : t0 + t0 * 0xffffffff#32 = t0 * (1#32 + 0xffffffff#32) := by
      rw [BitVec.mul_add, BitVec.mul_one]
    rw [h1, show (1#32 + 0xffffffff#32 : W32) = 0#32 from rfl, BitVec.mul_zero]
  refine ⟨hs0, ?_⟩
  have h1 := (t0 * constN0InvNWord).isLt
  have h2 := (0xfc632551#32 : W32).isLt
  have hp' : (t0 * constN0InvNWord * 0xfc632551#32).toNat +
      (rvMulhu (t0 * constN0InvNWord) 0xfc632551#32).toNat * 2 ^ 32 ≤
      (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    rw [hmul]; exact Nat.mul_le_mul (by lia) (by lia)
  have hhiLe : (rvMulhu (t0 * constN0InvNWord) 0xfc632551#32).toNat ≤ 2 ^ 32 - 2 := by lia
  rw [hs0, show (0#32 : W32).toNat = 0 from rfl, Nat.zero_add] at hadd
  rw [← hmul, hs0]
  clear hmul hs0 hinv
  cases hu : (0#32 : W32).ult (t0 * constN0InvNWord * 0xfc632551#32)
  · simp only [hu, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hadd ⊢; grind
  · simp only [hu, ↓reduceIte] at hadd ⊢
    rw [BitVec.toNat_add, show (1#32 : W32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by lia)]
    grind

/-! ## 1. Certified Instruction Blocks for `fe_mul_mod_n` (`0x288..0x378`) -/

private noncomputable def c3MnProSp : List (Nat × MegaMiniOp × Nat) :=
  [(0x288, .imm .addi .x2 .x2 (-64), 2)]
private noncomputable def c3MnProBody : List (Nat × MegaMiniOp × Nat) :=
  [(0x28a, .sw .x1 .x2 36, 2), (0x28c, .sw .x10 .x2 40, 2),
   (0x28e, .sw .x11 .x2 44, 2), (0x290, .sw .x12 .x2 48, 2),
   (0x292, .bin .add .x13 .x0 .x2, 2), (0x294, .imm .addi .x14 .x0 9, 2)]
private noncomputable def c3MnZeroOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x296, .sw .x0 .x13 0, 4), (0x29a, .imm .addi .x13 .x13 4, 2),
   (0x29c, .imm .addi .x14 .x14 (-1), 2)]
private noncomputable def c3MnOutInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x2a0, .imm .addi .x9 .x0 8, 2), (0x2a2, .sw .x9 .x2 56, 2)]
private noncomputable def c3MnOutPreA : List (Nat × MegaMiniOp × Nat) :=
  [(0x2a4, .lw .x11 .x2 44, 2), (0x2a6, .lw .x8 .x11 0, 2),
   (0x2a8, .imm .addi .x11 .x11 4, 2), (0x2aa, .sw .x11 .x2 44, 2)]
private noncomputable def c3MnOutPreB : List (Nat × MegaMiniOp × Nat) :=
  [(0x2ac, .lw .x12 .x2 48, 2), (0x2ae, .bin .add .x10 .x0 .x2, 2),
   (0x2b0, .imm .addi .x5 .x0 0, 2), (0x2b2, .imm .addi .x7 .x0 8, 2)]
private noncomputable def c3MnMulA : List (Nat × MegaMiniOp × Nat) :=
  [(0x2b4, .lw .x14 .x12 0, 2), (0x2b6, .lw .x13 .x10 0, 2),
   (0x2b8, .bin .mul .x15 .x8 .x14, 4), (0x2bc, .bin .mulhu .x14 .x8 .x14, 4),
   (0x2c0, .bin .add .x13 .x13 .x15, 2), (0x2c2, .bin .sltu .x15 .x13 .x15, 4)]
private noncomputable def c3MnMulB : List (Nat × MegaMiniOp × Nat) :=
  [(0x2c6, .bin .add .x13 .x13 .x5, 2), (0x2c8, .sw .x13 .x10 0, 2),
   (0x2ca, .bin .sltu .x5 .x13 .x5, 4), (0x2ce, .bin .add .x5 .x5 .x14, 2),
   (0x2d0, .bin .add .x5 .x5 .x15, 2), (0x2d2, .imm .addi .x10 .x10 4, 2),
   (0x2d4, .imm .addi .x12 .x12 4, 2), (0x2d6, .imm .addi .x7 .x7 (-1), 2)]
private noncomputable def c3MnMidA : List (Nat × MegaMiniOp × Nat) :=
  [(0x2dc, .lw .x13 .x2 32, 2), (0x2de, .bin .add .x13 .x13 .x5, 2),
   (0x2e0, .bin .sltu .x6 .x13 .x5, 4), (0x2e4, .sw .x13 .x2 32, 2)]
private noncomputable def c3MnMidB : List (Nat × MegaMiniOp × Nat) :=
  [(0x2e6, .imm .auipc .x11 .x0 0, 4), (0x2ea, .imm .addi .x11 .x11 1962, 4),
   (0x2ee, .lw .x13 .x2 0, 2), (0x2f0, .imm .auipc .x14 .x0 0, 4),
   (0x2f4, .imm .addi .x14 .x14 2000, 4), (0x2f8, .lw .x14 .x14 0, 2),
   (0x2fa, .bin .mul .x8 .x13 .x14, 4)]
private noncomputable def c3MnMidC : List (Nat × MegaMiniOp × Nat) :=
  [(0x2fe, .lw .x14 .x11 0, 2), (0x300, .bin .mul .x15 .x8 .x14, 4),
   (0x304, .bin .mulhu .x5 .x8 .x14, 4), (0x308, .bin .add .x13 .x13 .x15, 2),
   (0x30a, .bin .sltu .x15 .x13 .x15, 4), (0x30e, .bin .add .x5 .x5 .x15, 2),
   (0x310, .bin .add .x10 .x0 .x2, 2), (0x312, .imm .addi .x11 .x11 4, 2),
   (0x314, .imm .addi .x7 .x0 7, 2)]
private noncomputable def c3MnRedA : List (Nat × MegaMiniOp × Nat) :=
  [(0x316, .lw .x14 .x11 0, 2), (0x318, .lw .x13 .x10 4, 2),
   (0x31a, .bin .mul .x15 .x8 .x14, 4), (0x31e, .bin .mulhu .x14 .x8 .x14, 4),
   (0x322, .bin .add .x13 .x13 .x15, 2), (0x324, .bin .sltu .x15 .x13 .x15, 4)]
private noncomputable def c3MnRedB : List (Nat × MegaMiniOp × Nat) :=
  [(0x328, .bin .add .x13 .x13 .x5, 2), (0x32a, .sw .x13 .x10 0, 2),
   (0x32c, .bin .sltu .x5 .x13 .x5, 4), (0x330, .bin .add .x5 .x5 .x14, 2),
   (0x332, .bin .add .x5 .x5 .x15, 2), (0x334, .imm .addi .x10 .x10 4, 2),
   (0x336, .imm .addi .x11 .x11 4, 2), (0x338, .imm .addi .x7 .x7 (-1), 2)]
private noncomputable def c3MnOutEndA : List (Nat × MegaMiniOp × Nat) :=
  [(0x33e, .lw .x13 .x2 32, 2), (0x340, .bin .add .x13 .x13 .x5, 2),
   (0x342, .sw .x13 .x2 28, 2), (0x344, .bin .sltu .x5 .x13 .x5, 4),
   (0x348, .bin .add .x5 .x5 .x6, 2), (0x34a, .sw .x5 .x2 32, 2)]
private noncomputable def c3MnOutEndB : List (Nat × MegaMiniOp × Nat) :=
  [(0x34c, .lw .x9 .x2 56, 2), (0x34e, .imm .addi .x9 .x9 (-1), 2),
   (0x350, .sw .x9 .x2 56, 2)]
private noncomputable def c3MnPostOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x354, .lw .x13 .x2 32, 2), (0x356, .bin .add .x8 .x0 .x2, 2),
   (0x358, .imm .auipc .x12 .x0 0, 4), (0x35c, .imm .addi .x12 .x12 1848, 4)]
private noncomputable def c3MnSubPrep : List (Nat × MegaMiniOp × Nat) :=
  [(0x366, .bin .add .x10 .x0 .x2, 2), (0x368, .bin .add .x11 .x0 .x2, 2)]
private noncomputable def c3MnCopyPrep : List (Nat × MegaMiniOp × Nat) :=
  [(0x36c, .lw .x10 .x2 40, 2), (0x36e, .bin .add .x11 .x0 .x2, 2),
   (0x370, .imm .addi .x12 .x0 8, 2)]
private noncomputable def c3MnEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x374, .lw .x1 .x2 36, 2), (0x376, .imm .addi .x2 .x2 64, 2)]

private theorem cert_mnProSp : decodeMegaBlock 3 0x288 1 = some c3MnProSp := by decide
private theorem cert_mnProBody : decodeMegaBlock 3 0x28a 6 = some c3MnProBody := by decide
private theorem cert_mnZero : decodeMegaBlock 3 0x296 3 = some c3MnZeroOps := by decide
private theorem cert_mnZeroBr : checkBranchAt 3 0x29e 1 .x14 .x0 (-8) 2 = true := by decide
private theorem cert_mnOutInit : decodeMegaBlock 3 0x2a0 2 = some c3MnOutInitOps := by decide
private theorem cert_mnOutPreA : decodeMegaBlock 3 0x2a4 4 = some c3MnOutPreA := by decide
private theorem cert_mnOutPreB : decodeMegaBlock 3 0x2ac 4 = some c3MnOutPreB := by decide
private theorem cert_mnMulA : decodeMegaBlock 3 0x2b4 6 = some c3MnMulA := by decide
private theorem cert_mnMulB : decodeMegaBlock 3 0x2c6 8 = some c3MnMulB := by decide
private theorem cert_mnMulBr : checkBranchAt 3 0x2d8 1 .x7 .x0 (-36) 4 = true := by decide
private theorem cert_mnMidA : decodeMegaBlock 3 0x2dc 4 = some c3MnMidA := by decide
private theorem cert_mnMidB : decodeMegaBlock 3 0x2e6 7 = some c3MnMidB := by decide
private theorem cert_mnMidC : decodeMegaBlock 3 0x2fe 9 = some c3MnMidC := by decide
private theorem cert_mnRedA : decodeMegaBlock 3 0x316 6 = some c3MnRedA := by decide
private theorem cert_mnRedB : decodeMegaBlock 3 0x328 8 = some c3MnRedB := by decide
private theorem cert_mnRedBr : checkBranchAt 3 0x33a 1 .x7 .x0 (-36) 4 = true := by decide
private theorem cert_mnOutEndA : decodeMegaBlock 3 0x33e 6 = some c3MnOutEndA := by decide
private theorem cert_mnOutEndB : decodeMegaBlock 3 0x34c 3 = some c3MnOutEndB := by decide
private theorem cert_mnOutBr : checkBranchAt 3 0x352 1 .x9 .x0 (-174) 2 = true := by decide
private theorem cert_mnPost : decodeMegaBlock 3 0x354 4 = some c3MnPostOps := by decide
private theorem cert_mnBrTop : checkBranchAt 3 0x360 1 .x13 .x0 6 2 = true := by decide
private theorem cert_mnJRed : checkJalAt 3 0x362 .x1 (c3RelI64 0x264 0x362) 2 = true := by decide
private theorem cert_mnJSkip : checkJalAt 3 0x364 .x0 8 2 = true := by decide
private theorem cert_mnSubPrep : decodeMegaBlock 3 0x366 2 = some c3MnSubPrep := by decide
private theorem cert_mnJSub : checkJalAt 3 0x36a .x1 (c3RelI64 0x238 0x36a) 2 = true := by decide
private theorem cert_mnCopyPrep : decodeMegaBlock 3 0x36c 3 = some c3MnCopyPrep := by decide
private theorem cert_mnJCopy : checkJalAt 3 0x372 .x1 (c3RelI64 0x228 0x372) 2 = true := by decide
private theorem cert_mnEpi : decodeMegaBlock 3 0x374 2 = some c3MnEpiOps := by decide
private theorem cert_mnRet : checkJalrAt 3 0x378 .x1 = true := by decide

/-! ## 2. Inner Loops: Zero-Fill (`0x296`), Mul-Add (`0x2b4`), & Reduce-Shift (`0x316`) -/

private theorem c3_mn_zero_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∀ (c0 : CSt) (im0 : Imem) (ptr : W32),
      megaImageBytes 3 ≤ ptr.toNat → ptr.toNat % 4 = 0 → ptr.toNat + 4 * k ≤ 0x1000 →
      c0.pc = 0x296#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x13 = ptr → getSReg c0 .x14 = w32 k →
      ∃ tr c1 im1,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x2a0#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + k) ∧
        readWords im1 ptr k = List.replicate k 0#32 ∧
        ∀ reg, reg ≠ .x13 → reg ≠ .x14 → getSReg c1 reg = getSReg c0 reg := by
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 ptr hpLo hp4 hpHi hpc hnt hnp hld h13 h14
    have hstk : isMegaStackWordAddr 3 (ptr + 0#32) := by
      rw [BitVec.add_zero]; exact ⟨hpLo, by lia, hp4⟩
    let r0 := evalMegaBlock c3MnZeroOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 3 3 0x296 c3MnZeroOps cert_mnZero c0 im0 []
      hpc hnt hnp hld (by simp only [c3MnZeroOps, mpC, mp0, mpI, mpS, h13, i64w (0 : Int64) 0#32,
                hstk, and_self])
    dsimp only at hblk
    let im1 := im0.writeWord (ptr.extractLsb' 2 10) 0#32
    have him1 : r0.2.1 = im1 := by
      simp only [r0, c3MnZeroOps, evC, ev0, exI, exS, c3m_getSReg_x0, h13,
          i64w (0 : Int64) 0#32, BitVec.add_zero, im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld (by simpa using hstk)
    have hag1 : imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (a := ptr) (by lia) (by lia) (by lia)
    have hpc0 : r0.1.pc = 0x29e#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have hreg0 : getSReg r0.1 .x13 = ptr + 4#32 ∧ getSReg r0.1 .x14 = w32 m := by
      simp only [r0, c3MnZeroOps, evC, ev0, exI, exS, eiA, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq,
          ↓reduceIte, h13, h14, i64w (4 : Int64) 4#32, c3m_w32_add_neg1, and_self]
    have hfr0 : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → getSReg r0.1 reg = getSReg c0 reg :=
      fun reg h13n h14n => by
        simp only [r0, c3MnZeroOps, evC, ev0, exI, exS, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, ite_eq_right h13n,
            ite_eq_right h14n]
    have hbr := coreIoExec_branch_tgt 3 0x29e 1 .x14 .x0 (-8) 2 0x296#32 0x2a0#32 cert_mnZeroBr
      (by decide) (by decide) (by decide) r0.1 im1 hpc0 hnt0 hnp0 hld1
    have hblk' : CoreIoExec 3 (evalMegaBlock c3MnZeroOps c0 im0 []).2.2.2
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = im1) :=
      hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
    cases m with
    | zero =>
      have hcF : branchCond 1 (getSReg r0.1 .x14) (getSReg r0.1 .x0) = false := by
        rw [hreg0.2, c3m_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x29e#32, .pure)] (fun c im => c = r0.1 ∧ im = im1)
          (fun c im => c = { r0.1 with pc := 0x2a0#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      refine ⟨_, { r0.1 with pc := 0x2a0#32 }, im1, ?_, hblk'.trans hbr', rfl, hnt0, hnp0, hld1,
        hag1, ?_, fun reg h1 h2 => by rw [getSReg_with_pc]; exact hfr0 reg h1 h2⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3MnZeroOps c0 im0 []).2.2.2 =
          [] from rfl, show commProj [(0x29e#32, .pure)] = [] from rfl, List.nil_append]
      · rw [readWords_cons im1 ptr 0 (by lia)]; exact congrArg (· :: [])
          (WordMem.readWord_writeWord_same ..)
    | succ m' =>
      have hne0 : w32 (m' + 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hN; lia
      have hcT : branchCond 1 (getSReg r0.1 .x14) (getSReg r0.1 .x0) = true := by
        rw [hreg0.2, c3m_getSReg_x0]; exact bne_iff_ne.mpr hne0
      have hbr' : CoreIoExec 3 [(0x29e#32, .pure)] (fun c im => c = r0.1 ∧ im = im1)
          (fun c im => c = { r0.1 with pc := 0x296#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hp4' : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by lia)
      obtain ⟨trR, c1, im2, hcmR, hexR, hpc1, hnt1, hnp1, hld2, hag2, hrd2, hfrR⟩ :=
        ih (by lia) (by lia) { r0.1 with pc := 0x296#32 } im1 (ptr + 4#32)
          (by lia) (by lia) (by lia) rfl hnt0 hnp0 hld1
          (by rw [getSReg_with_pc]; exact hreg0.1) (by rw [getSReg_with_pc]; exact hreg0.2)
      refine ⟨_, c1, im2, ?_,
        (hblk'.trans hbr').trans (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc1, hnt1, hnp1, hld2,
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hag2 (by lia) (by lia)), ?_,
        fun reg h1 h2 => (hfrR reg h1 h2).trans ((getSReg_with_pc ..).trans (hfr0 reg h1 h2))⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3MnZeroOps c0 im0 []).2.2.2 =
          [] from rfl, show commProj [(0x29e#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · rw [readWords_cons im2 ptr (m' + 1) hpHi, hrd2]
        have hidx : (ptr.extractLsb' 2 10).toNat = ptr.toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
        rw [hag2 _ (Or.inl (by lia)), WordMem.readWord_writeWord_same]; rfl

private theorem c3_mn_mul_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (pT pB ai cin : W32) (ts bs : L32),
      ts.length = k → bs.length = k →
      megaImageBytes 3 ≤ pT.toNat → pT.toNat % 4 = 0 → pT.toNat + 4 * k ≤ 0x1000 →
      readWords im0 pT k = ts →
      pB.toNat % 4 = 0 → pB.toNat + 4 * k ≤ 0x1000 → readWords im0 pB k = bs →
      (pT.toNat + 4 * k ≤ pB.toNat ∨ pB.toNat + 4 * k ≤ pT.toNat) →
      c0.pc = 0x2b4#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x8 = ai → getSReg c0 .x10 = pT → getSReg c0 .x12 = pB →
      getSReg c0 .x5 = cin → getSReg c0 .x7 = w32 k →
      ∃ tr c1 im1 ts' cout,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x2dc#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pT.toNat / 4) (pT.toNat / 4 + k) ∧
        ts'.length = k ∧ readWords im1 pT k = ts' ∧ getSReg c1 .x5 = cout ∧
        words32Nat ts' + cout.toNat * 2 ^ (32 * k) =
          words32Nat ts + ai.toNat * words32Nat bs + cin.toNat ∧
        ∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 →
          reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 pT pB ai cin ts bs htsL hbsL htLo ht4 htHi htRd hb4 hbHi hbRd hdisj
      hpc hnt hnp hld h8 h10 h12 h5 h7
    cases ts with | nil => simp at htsL | cons t ttl =>
    cases bs with | nil => simp at hbsL | cons b btl =>
    have hstkT : isMegaStackWordAddr 3 (pT + 0#32) := by
      rw [BitVec.add_zero]; exact ⟨htLo, by lia, ht4⟩
    have hlocT : isLocalWordAddr (pT + 0#32) := isMegaStackWordAddr_local hstkT
    have hlocB : isLocalWordAddr (pB + 0#32) := by rw [BitVec.add_zero]; exact ⟨by lia, hb4⟩
    have htEq : im0.readWord (pT.extractLsb' 2 10) = t := by
      have h := readWords_getElem im0 pT (m + 1) 0 (by lia) htHi
      simpa [htRd, BitVec.add_zero] using h.symm
    have hbEq : im0.readWord (pB.extractLsb' 2 10) = b := by
      have h := readWords_getElem im0 pB (m + 1) 0 (by lia) hbHi
      simpa [hbRd, BitVec.add_zero] using h.symm
    let rA := evalMegaBlock c3MnMulA c0 im0 []
    have hblkA := coreIoExec_of_megaBlock 3 6 0x2b4 c3MnMulA cert_mnMulA c0 im0 []
      hpc hnt hnp hld (by simp only [c3MnMulA, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq,
                ↓reduceIte, h10, h12, i64w (0 : Int64) 0#32, hlocB, hlocT,
                and_self])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x2c6#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    let lo := ai * b
    let hi := rvMulhu ai b
    let s1 := t + lo
    let c1 : W32 := if s1.ult lo then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : W32 := if s2.ult cin then 1#32 else 0#32
    let cout := c2 + hi + c1
    have hregA : getSReg rA.1 .x13 = s1 ∧ getSReg rA.1 .x14 = hi ∧ getSReg rA.1 .x15 = c1 ∧
        getSReg rA.1 .x5 = cin ∧ getSReg rA.1 .x7 = w32 (m + 1) ∧ getSReg rA.1 .x8 = ai ∧
        getSReg rA.1 .x10 = pT ∧ getSReg rA.1 .x12 = pB := by
      simp only [rA, c3MnMulA, evC, ev0, exB, exL, ebA, ebM, ebHu,
          ebU, getSReg_with_pc, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
          ↓reduceIte, h5, h7, h8, h10, h12, i64w (0 : Int64) 0#32, BitVec.add_zero, htEq,
          hbEq, lo, hi, s1, c1, and_self]
    have hfrA : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rA.1 reg = getSReg c0 reg :=
      fun reg h13n h14n h15n => by
        simp only [rA, c3MnMulA, evC, ev0, exB, exL, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
            getSReg_setSReg_ite _ hw15, ite_eq_right h13n, ite_eq_right h14n,
            ite_eq_right h15n]
    let rB := evalMegaBlock c3MnMulB rA.1 im0 []
    have hblkB := coreIoExec_of_megaBlock 3 8 0x2c6 c3MnMulB cert_mnMulB rA.1 im0 []
      hpcA hntA hnpA hld (by simp only [c3MnMulB, mpC, mp0, mpB, mpI, mpS, exB, exI,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, hregA.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32, hstkT,
                and_self])
    dsimp only at hblkB
    let im1 := im0.writeWord (pT.extractLsb' 2 10) s2
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3MnMulB, evC, ev0, exB, exI, exS, ebA, ebU,
          getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregA.1,
          hregA.2.2.2.1, hregA.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, s2,
          im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld (by simpa using hstkT)
    have hag1 : imemAgreeOutside im0 im1 (pT.toNat / 4) (pT.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (a := pT) (by lia) (by lia) (by lia)
    have hpcB : rB.1.pc = 0x2d8#32 := by rw [evalMegaBlock_pc, hpcA]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntA
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA
    have hregB : getSReg rB.1 .x5 = cout ∧ getSReg rB.1 .x7 = w32 m ∧
        getSReg rB.1 .x8 = ai ∧ getSReg rB.1 .x10 = pT + 4#32 ∧ getSReg rB.1 .x12 = pB + 4#32 := by
      simp only [rB, c3MnMulB, evC, ev0, exB, exI, exS, eiA, ebA,
          ebU, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
          getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13, reduceCtorEq,
          ↓reduceIte, hregA.1, hregA.2.1, hregA.2.2.1, hregA.2.2.2.1, hregA.2.2.2.2.1,
          hregA.2.2.2.2.2.1, hregA.2.2.2.2.2.2.1, hregA.2.2.2.2.2.2.2,
          i64w (4 : Int64) 4#32, c3m_w32_add_neg1, s2, c2, cout, and_self]
    have hfrB : ∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rB.1 reg = getSReg c0 reg :=
      fun reg h5n h7n h10n h12n h13n h14n h15n => by
        have h : getSReg rB.1 reg = getSReg rA.1 reg := by
          simp only [rB, c3MnMulB, evC, ev0, exB, exI, exS, getSReg_with_pc,
              getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw7,
              getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12,
              getSReg_setSReg_ite _ hw13, ite_eq_right h5n, ite_eq_right h7n,
              ite_eq_right h10n, ite_eq_right h12n, ite_eq_right h13n]
        exact h.trans (hfrA reg h13n h14n h15n)
    have hbr := coreIoExec_branch_tgt 3 0x2d8 1 .x7 .x0 (-36) 4 0x2b4#32 0x2dc#32 cert_mnMulBr
      (by decide) (by decide) (by decide) rB.1 im1 hpcB hntB hnpB hld1
    have hmac : s2.toNat + cout.toNat * 2 ^ 32 = t.toNat + ai.toNat * b.toNat + cin.toNat :=
      bv32_mac_exact t ai b cin
    have hblkB' : CoreIoExec 3 (evalMegaBlock c3MnMulB rA.1 im0 []).2.2.2
        (fun c im => c = rA.1 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
    cases m with
    | zero =>
      cases ttl with | cons _ _ => simp at htsL | nil =>
      cases btl with | cons _ _ => simp at hbsL | nil =>
      have hcF : branchCond 1 (getSReg rB.1 .x7) (getSReg rB.1 .x0) = false := by
        rw [hregB.2.1, c3m_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x2d8#32, .pure)] (fun c im => c = rB.1 ∧ im = im1)
          (fun c im => c = { rB.1 with pc := 0x2dc#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      refine ⟨_, { rB.1 with pc := 0x2dc#32 }, im1, [s2], cout, ?_,
        (hblkA.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hbr',
        rfl, hntB, hnpB, hld1, hag1, rfl, ?_, by rw [getSReg_with_pc]; exact hregB.1, ?_,
        fun reg h1 h2 h3 h4 h5' h6 h7' =>
          by rw [getSReg_with_pc]; exact hfrB reg h1 h2 h3 h4 h5' h6 h7'⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3MnMulA c0 im0 []).2.2.2 =
          [] from rfl, show commProj (evalMegaBlock c3MnMulB rA.1 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x2d8#32, .pure)] = [] from rfl, List.nil_append]
      · rw [readWords_cons im1 pT 0 (by lia)]; exact congrArg (· :: [])
          (WordMem.readWord_writeWord_same ..)
      · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]; exact hmac
    | succ m' =>
      have hne0 : w32 (m' + 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hN; lia
      have hcT : branchCond 1 (getSReg rB.1 .x7) (getSReg rB.1 .x0) = true := by
        rw [hregB.2.1, c3m_getSReg_x0]; exact bne_iff_ne.mpr hne0
      have hbr' : CoreIoExec 3 [(0x2d8#32, .pure)] (fun c im => c = rB.1 ∧ im = im1)
          (fun c im => c = { rB.1 with pc := 0x2b4#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hpT4 : (pT + 4#32).toNat = pT.toNat + 4 := w32_add_nat_eq pT 4 (by lia)
      have hpB4 : (pB + 4#32).toNat = pB.toNat + 4 := w32_add_nat_eq pB 4 (by lia)
      have httlRd : readWords im1 (pT + 4#32) (m' + 1) = ttl := by
        rw [readWords_cons im0 pT (m' + 1) htHi] at htRd
        rw [← (List.cons.inj htRd).2]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia) (Or.inr (by lia))
      have hbtlRd : readWords im1 (pB + 4#32) (m' + 1) = btl := by
        rw [readWords_cons im0 pB (m' + 1) hbHi] at hbRd
        rw [← (List.cons.inj hbRd).2]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases hdisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))
      obtain ⟨trR, c1, im2, tsTl, coutEnd, hcmR, hexR, hpc1, hnt1, hnp1, hld2, hag2, htsTlL,
          htsTlRd, h5_1, hsumR, hfrR⟩ :=
        ih (by lia) (by lia) { rB.1 with pc := 0x2b4#32 } im1 (pT + 4#32) (pB + 4#32)
          ai cout ttl btl (by simp at htsL; exact htsL) (by simp at hbsL; exact hbsL)
          (by lia) (by lia) (by lia) httlRd (by lia) (by lia) hbtlRd
          (by rcases hdisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
          rfl hntB hnpB hld1
          (by rw [getSReg_with_pc]; exact hregB.2.2.1)
            (by rw [getSReg_with_pc]; exact hregB.2.2.2.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.2) (by rw [getSReg_with_pc]; exact hregB.1)
          (by rw [getSReg_with_pc]; exact hregB.2.1)
      have hag12 : imemAgreeOutside im0 im2 (pT.toNat / 4) (pT.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hag2 (by lia) (by lia))
      have htRd2 : readWords im2 pT (m' + 2) = s2 :: tsTl := by
        rw [readWords_cons im2 pT (m' + 1) htHi, htsTlRd]
        refine congrArg (· :: tsTl) ?_
        have hidx : (pT.extractLsb' 2 10).toNat = pT.toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
        rw [hag2 _ (Or.inl (by lia))]; exact WordMem.readWord_writeWord_same ..
      refine ⟨_, c1, im2, s2 :: tsTl, coutEnd, ?_,
        ((hblkA.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
          h))).trans hbr').trans
          (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc1, hnt1, hnp1, hld2, hag12, by simp [htsTlL], htRd2, h5_1, ?_,
        fun reg h1 h2 h3 h4 h5' h6 h7' =>
          (hfrR reg h1 h2 h3 h4 h5' h6 h7').trans
            ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6 h7'))⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3MnMulA c0 im0 []).2.2.2 =
          [] from rfl, show commProj (evalMegaBlock c3MnMulB rA.1 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x2d8#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · simp only [words32Nat_cons]
        have hpow : 2 ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [← Nat.pow_add, show 32 + 32 * (m' + 1) = 32 * (m' + 2) by lia]
        rw [hpow]
        have h1 := congrArg (2 ^ 32 * ·) hsumR
        simp only [Nat.mul_add, Nat.mul_left_comm] at h1 ⊢
        rw [Nat.mul_comm (2 ^ 32) cout.toNat] at h1
        lia

private theorem c3_mn_red_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    ∀ (c0 : CSt) (im0 : Imem) (pT pN qi cin : W32) (ts ns : L32),
      ts.length = k → ns.length = k →
      megaImageBytes 3 ≤ pT.toNat → pT.toNat % 4 = 0 → pT.toNat + 4 * (k + 1) ≤ 0x1000 →
      readWords im0 (pT + 4#32) k = ts →
      pN.toNat % 4 = 0 → pN.toNat + 4 * k ≤ 0x1000 → readWords im0 pN k = ns →
      (pT.toNat + 4 * k ≤ pN.toNat ∨ pN.toNat + 4 * k ≤ pT.toNat) →
      c0.pc = 0x316#32 → c0.trapped = false → c0.pendingWb = none → MegaImemLoaded 3 im0 →
      getSReg c0 .x8 = qi → getSReg c0 .x10 = pT → getSReg c0 .x11 = pN →
      getSReg c0 .x5 = cin → getSReg c0 .x7 = w32 k →
      ∃ tr c1 im1 ts' cout,
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x33e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        imemAgreeOutside im0 im1 (pT.toNat / 4) (pT.toNat / 4 + k) ∧
        ts'.length = k ∧ readWords im1 pT k = ts' ∧ getSReg c1 .x5 = cout ∧
        words32Nat ts' + cout.toNat * 2 ^ (32 * k) =
          words32Nat ts + qi.toNat * words32Nat ns + cin.toNat ∧
        ∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
          reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg c1 reg = getSReg c0 reg := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 pT pN qi cin ts ns htsL hnsL htLo ht4 htHi htRd hn4 hnHi hnRd hdisj
      hpc hnt hnp hld h8 h10 h11 h5 h7
    cases ts with | nil => simp at htsL | cons t ttl =>
    cases ns with | nil => simp at hnsL | cons n ntl =>
    have hstkT : isMegaStackWordAddr 3 (pT + 0#32) := by
      rw [BitVec.add_zero]; exact ⟨htLo, by lia, ht4⟩
    have hlocT4 : isLocalWordAddr (pT + 4#32) := addr_off_local pT 4 (by lia) ht4 (by decide)
    have hlocN : isLocalWordAddr (pN + 0#32) := by rw [BitVec.add_zero]; exact ⟨by lia, hn4⟩
    have hpT4 : (pT + 4#32).toNat = pT.toNat + 4 := w32_add_nat_eq pT 4 (by lia)
    have htEq : im0.readWord ((pT + 4#32).extractLsb' 2 10) = t := by
      have h := readWords_getElem im0 (pT + 4#32) (m + 1) 0 (by lia) (by lia)
      simpa [htRd, BitVec.add_zero] using h.symm
    have hnEq : im0.readWord (pN.extractLsb' 2 10) = n := by
      have h := readWords_getElem im0 pN (m + 1) 0 (by lia) hnHi
      simpa [hnRd, BitVec.add_zero] using h.symm
    let rA := evalMegaBlock c3MnRedA c0 im0 []
    have hblkA := coreIoExec_of_megaBlock 3 6 0x316 c3MnRedA cert_mnRedA c0 im0 []
      hpc hnt hnp hld (by simp only [c3MnRedA, mpC, mp0, mpB, mpL, exB, exL,
                getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq,
                ↓reduceIte, h10, h11, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
                hlocN, hlocT4, and_self])
    dsimp only at hblkA
    have hpcA : rA.1.pc = 0x328#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntA : rA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpA : rA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    let lo := qi * n
    let hi := rvMulhu qi n
    let s1 := t + lo
    let c1 : W32 := if s1.ult lo then 1#32 else 0#32
    let s2 := s1 + cin
    let c2 : W32 := if s2.ult cin then 1#32 else 0#32
    let cout := c2 + hi + c1
    have hregA : getSReg rA.1 .x13 = s1 ∧ getSReg rA.1 .x14 = hi ∧ getSReg rA.1 .x15 = c1 ∧
        getSReg rA.1 .x5 = cin ∧ getSReg rA.1 .x7 = w32 (m + 1) ∧ getSReg rA.1 .x8 = qi ∧
        getSReg rA.1 .x10 = pT ∧ getSReg rA.1 .x11 = pN := by
      simp only [rA, c3MnRedA, evC, ev0, exB, exL, ebA, ebM, ebHu,
          ebU, getSReg_with_pc, getSReg_setSReg_ite _ hw13,
          getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq,
          ↓reduceIte, h5, h7, h8, h10, h11, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
          BitVec.add_zero, htEq, hnEq, lo, hi, s1, c1, and_self]
    have hfrA : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rA.1 reg = getSReg c0 reg :=
      fun reg h13n h14n h15n => by
        simp only [rA, c3MnRedA, evC, ev0, exB, exL, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
            getSReg_setSReg_ite _ hw15, ite_eq_right h13n, ite_eq_right h14n,
            ite_eq_right h15n]
    let rB := evalMegaBlock c3MnRedB rA.1 im0 []
    have hblkB := coreIoExec_of_megaBlock 3 8 0x328 c3MnRedB cert_mnRedB rA.1 im0 []
      hpcA hntA hnpA hld (by simp only [c3MnRedB, mpC, mp0, mpB, mpI, mpS, exB, exI,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq,
                ↓reduceIte, hregA.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32, hstkT,
                and_self])
    dsimp only at hblkB
    let im1 := im0.writeWord (pT.extractLsb' 2 10) s2
    have him1 : rB.2.1 = im1 := by
      simp only [rB, c3MnRedB, evC, ev0, exB, exI, exS, ebA, ebU,
          getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hregA.1,
          hregA.2.2.2.1, hregA.2.2.2.2.2.2.1, i64w (0 : Int64) 0#32, BitVec.add_zero, s2,
          im1]
    have hld1 : MegaImemLoaded 3 im1 := megaImemLoaded_writeWord_stack hld (by simpa using hstkT)
    have hag1 : imemAgreeOutside im0 im1 (pT.toNat / 4) (pT.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (a := pT) (by lia) (by lia) (by lia)
    have hpcB : rB.1.pc = 0x33a#32 := by rw [evalMegaBlock_pc, hpcA]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntA
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpA
    have hregB : getSReg rB.1 .x5 = cout ∧ getSReg rB.1 .x7 = w32 m ∧
        getSReg rB.1 .x8 = qi ∧ getSReg rB.1 .x10 = pT + 4#32 ∧ getSReg rB.1 .x11 = pN + 4#32 := by
      simp only [rB, c3MnRedB, evC, ev0, exB, exI, exS, eiA, ebA,
          ebU, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
          getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13, reduceCtorEq,
          ↓reduceIte, hregA.1, hregA.2.1, hregA.2.2.1, hregA.2.2.2.1, hregA.2.2.2.2.1,
          hregA.2.2.2.2.2.1, hregA.2.2.2.2.2.2.1, hregA.2.2.2.2.2.2.2,
          i64w (4 : Int64) 4#32, c3m_w32_add_neg1, s2, c2, cout, and_self]
    have hfrB : ∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x10 → reg ≠ .x11 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → getSReg rB.1 reg = getSReg c0 reg :=
      fun reg h5n h7n h10n h11n h13n h14n h15n => by
        have h : getSReg rB.1 reg = getSReg rA.1 reg := by
          simp only [rB, c3MnRedB, evC, ev0, exB, exI, exS, getSReg_with_pc,
              getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw7,
              getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
              getSReg_setSReg_ite _ hw13, ite_eq_right h5n, ite_eq_right h7n,
              ite_eq_right h10n, ite_eq_right h11n, ite_eq_right h13n]
        exact h.trans (hfrA reg h13n h14n h15n)
    have hbr := coreIoExec_branch_tgt 3 0x33a 1 .x7 .x0 (-36) 4 0x316#32 0x33e#32 cert_mnRedBr
      (by decide) (by decide) (by decide) rB.1 im1 hpcB hntB hnpB hld1
    have hmac : s2.toNat + cout.toNat * 2 ^ 32 = t.toNat + qi.toNat * n.toNat + cin.toNat :=
      bv32_mac_exact t qi n cin
    have hblkB' : CoreIoExec 3 (evalMegaBlock c3MnRedB rA.1 im0 []).2.2.2
        (fun c im => c = rA.1 ∧ im = im0) (fun c im => c = rB.1 ∧ im = im1) :=
      hblkB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
    cases m with
    | zero =>
      cases ttl with | cons _ _ => simp at htsL | nil =>
      cases ntl with | cons _ _ => simp at hnsL | nil =>
      have hcF : branchCond 1 (getSReg rB.1 .x7) (getSReg rB.1 .x0) = false := by
        rw [hregB.2.1, c3m_getSReg_x0]; rfl
      have hbr' : CoreIoExec 3 [(0x33a#32, .pure)] (fun c im => c = rB.1 ∧ im = im1)
          (fun c im => c = { rB.1 with pc := 0x33e#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcF] using hbr
      refine ⟨_, { rB.1 with pc := 0x33e#32 }, im1, [s2], cout, ?_,
        (hblkA.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hbr',
        rfl, hntB, hnpB, hld1, hag1, rfl, ?_, by rw [getSReg_with_pc]; exact hregB.1, ?_,
        fun reg h1 h2 h3 h4 h5' h6 h7' =>
          by rw [getSReg_with_pc]; exact hfrB reg h1 h2 h3 h4 h5' h6 h7'⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3MnRedA c0 im0 []).2.2.2 =
          [] from rfl, show commProj (evalMegaBlock c3MnRedB rA.1 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x33a#32, .pure)] = [] from rfl, List.nil_append]
      · rw [readWords_cons im1 pT 0 (by lia)]; exact congrArg (· :: [])
          (WordMem.readWord_writeWord_same ..)
      · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]; exact hmac
    | succ m' =>
      have hne0 : w32 (m' + 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hN; lia
      have hcT : branchCond 1 (getSReg rB.1 .x7) (getSReg rB.1 .x0) = true := by
        rw [hregB.2.1, c3m_getSReg_x0]; exact bne_iff_ne.mpr hne0
      have hbr' : CoreIoExec 3 [(0x33a#32, .pure)] (fun c im => c = rB.1 ∧ im = im1)
          (fun c im => c = { rB.1 with pc := 0x316#32 } ∧ im = im1 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 3 im) := by simpa [hcT] using hbr
      have hpN4 : (pN + 4#32).toNat = pN.toNat + 4 := w32_add_nat_eq pN 4 (by lia)
      have httlRd : readWords im1 (pT + 4#32 + 4#32) (m' + 1) = ttl := by
        rw [readWords_cons im0 (pT + 4#32) (m' + 1) (by lia)] at htRd
        rw [← (List.cons.inj htRd).2]
        have hp8 : (pT + 4#32 + 4#32).toNat = pT.toNat + 8 := by
          rw [w32_add_nat_eq (pT + 4#32) 4 (by lia), hpT4]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia) (Or.inr (by lia))
      have hntlRd : readWords im1 (pN + 4#32) (m' + 1) = ntl := by
        rw [readWords_cons im0 pN (m' + 1) hnHi] at hnRd
        rw [← (List.cons.inj hnRd).2]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases hdisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))
      obtain ⟨trR, c1, im2, tsTl, coutEnd, hcmR, hexR, hpc1, hnt1, hnp1, hld2, hag2, htsTlL,
          htsTlRd, h5_1, hsumR, hfrR⟩ :=
        ih (by lia) (by lia) { rB.1 with pc := 0x316#32 } im1 (pT + 4#32) (pN + 4#32)
          qi cout ttl ntl (by simp at htsL; exact htsL) (by simp at hnsL; exact hnsL)
          (by lia) (by lia) (by lia) httlRd (by lia) (by lia) hntlRd
          (by rcases hdisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
          rfl hntB hnpB hld1
          (by rw [getSReg_with_pc]; exact hregB.2.2.1)
            (by rw [getSReg_with_pc]; exact hregB.2.2.2.1)
          (by rw [getSReg_with_pc]; exact hregB.2.2.2.2) (by rw [getSReg_with_pc]; exact hregB.1)
          (by rw [getSReg_with_pc]; exact hregB.2.1)
      have hag12 : imemAgreeOutside im0 im2 (pT.toNat / 4) (pT.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by lia))
          (imemAgreeOutside_mono hag2 (by lia) (by lia))
      have htRd2 : readWords im2 pT (m' + 2) = s2 :: tsTl := by
        rw [readWords_cons im2 pT (m' + 1) (by lia), htsTlRd]
        refine congrArg (· :: tsTl) ?_
        have hidx : (pT.extractLsb' 2 10).toNat = pT.toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
        rw [hag2 _ (Or.inl (by lia))]; exact WordMem.readWord_writeWord_same ..
      refine ⟨_, c1, im2, s2 :: tsTl, coutEnd, ?_,
        ((hblkA.trans (hblkB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
          h))).trans hbr').trans
          (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc1, hnt1, hnp1, hld2, hag12, by simp [htsTlL], htRd2, h5_1, ?_,
        fun reg h1 h2 h3 h4 h5' h6 h7' =>
          (hfrR reg h1 h2 h3 h4 h5' h6 h7').trans
            ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4 h5' h6 h7'))⟩
      · simp only [commProj_append, show commProj (evalMegaBlock c3MnRedA c0 im0 []).2.2.2 =
          [] from rfl, show commProj (evalMegaBlock c3MnRedB rA.1 im0 []).2.2.2 = [] from rfl,
          show commProj [(0x33a#32, .pure)] = [] from rfl, hcmR, List.nil_append]
      · simp only [words32Nat_cons]
        have hpow : 2 ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [← Nat.pow_add, show 32 + 32 * (m' + 1) = 32 * (m' + 2) by lia]
        rw [hpow]
        have h1 := congrArg (2 ^ 32 * ·) hsumR
        simp only [Nat.mul_add, Nat.mul_left_comm] at h1 ⊢
        rw [Nat.mul_comm (2 ^ 32) cout.toNat] at h1
        lia

/-! ## 3. Outer CIOS Loop (`0x2a4..0x352`) & Top-Level `fe_mul_mod_n_exec` (`0x288..0x378`) -/

/-- Pure arithmetic identity for one CIOS outer step over arbitrary limb base `B` and `B7 = B^7`
(`B8 = B7 * B`): eliminates large constant powers from `lia` and closes via `grobner` in < 5ms. -/
private theorem cios_outer_step_alg {B B7 ts8 t8 ai bs tm0 tmTl cOutM t8' c1
    qi n0 nTl c0Red ts7R cOutR t7' c2 : Nat}
    (hsumM : tm0 + B * tmTl + cOutM * (B7 * B) = ts8 + ai * bs)
    (hadd1 : t8' + c1 * B = t8 + cOutM)
    (hcan : tm0 + qi * n0 = c0Red * B)
    (hsumR : ts7R + cOutR * B7 = tmTl + qi * nTl + c0Red)
    (hadd2 : t7' + c2 * B = t8' + cOutR) :
    (ts7R + t7' * B7 + (c2 + c1) * (B7 * B)) * B =
      (ts8 + (B7 * B) * t8) + ai * bs + qi * (n0 + B * nTl) := by
  apply Int.ofNat.inj
  have hM : (tm0 : Int) + B * tmTl + cOutM * (B7 * B) = ts8 + ai * bs := by exact_mod_cast hsumM
  have hA1 : (t8' : Int) + c1 * B = t8 + cOutM := by exact_mod_cast hadd1
  have hC : (tm0 : Int) + qi * n0 = c0Red * B := by exact_mod_cast hcan
  have hR : (ts7R : Int) + cOutR * B7 = tmTl + qi * nTl + c0Red := by exact_mod_cast hsumR
  have hA2 : (t7' : Int) + c2 * B = t8' + cOutR := by exact_mod_cast hadd2
  push_cast
  grobner

private theorem c3_mn_outer_mul_stage (c0 : CSt) (im0 : Imem) (sp aCur bPtr : W32)
    (ai : W32) (ts9 bs : L32) (htsL : ts9.length = 9) (hbsL : bs.length = 8)
    (hspLo : megaImageBytes 3 ≤ sp.toNat) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (htRd : readWords im0 sp 9 = ts9)
    (haCur4 : aCur.toNat % 4 = 0) (haCurHi : aCur.toNat + 4 ≤ 0x1000)
    (haCurRd : im0.readWord (aCur.extractLsb' 2 10) = ai)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 bPtr 8 = bs)
    (hbDisj : sp.toNat + 64 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp.toNat)
    (hspA : im0.readWord ((sp + 44#32).extractLsb' 2 10) = aCur)
    (hspB : im0.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr)
    (hpc : c0.pc = 0x2a4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp) :
    ∃ (tr : IoTr) (cMA : CSt) (imMA : Imem) (ts8M : L32) (cOutM t8' t1c : W32),
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cMA ∧ im = imMA ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cMA.pc = 0x2e6#32 ∧ cMA.trapped = false ∧ cMA.pendingWb = none ∧ MegaImemLoaded 3 imMA ∧
      getSReg cMA .x2 = sp ∧ getSReg cMA .x6 = t1c ∧
      t8' = (ts9[8]'(by lia)) + cOutM ∧
      t1c = (if t8'.ult cOutM then 1#32 else 0#32) ∧
      ts8M.length = 8 ∧ readWords imMA sp 8 = ts8M ∧
      imMA.readWord ((sp + 32#32).extractLsb' 2 10) = t8' ∧
      imMA.readWord ((sp + 36#32).extractLsb' 2 10) = im0.readWord ((sp + 36#32).extractLsb' 2 10) ∧
      imMA.readWord ((sp + 40#32).extractLsb' 2 10) = im0.readWord ((sp + 40#32).extractLsb' 2 10) ∧
      imMA.readWord ((sp + 44#32).extractLsb' 2 10) = aCur + 4#32 ∧
      imMA.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr ∧
      imMA.readWord ((sp + 56#32).extractLsb' 2 10) = im0.readWord ((sp + 56#32).extractLsb' 2 10) ∧
      imemAgreeOutside im0 imMA (sp.toNat / 4) (sp.toNat / 4 + 12) ∧
      words32Nat ts8M + cOutM.toNat * 2 ^ 256 =
        words32Nat (ts9.take 8) + ai.toNat * words32Nat bs := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hstk : ∀ o : Nat, o % 4 = 0 → o < 64 → isMegaStackWordAddr 3 (sp + w32 o) := fun o h4 hlt =>
    addr_off_stack 3 sp o (by lia) (by lia) hsp4 h4
  have hloc : ∀ o : Nat, o % 4 = 0 → o < 64 → isLocalWordAddr (sp + w32 o) := fun o h4 hlt =>
    isMegaStackWordAddr_local (hstk o h4 hlt)
  have hlocAC : isLocalWordAddr (aCur + 0#32) := by rw [BitVec.add_zero]; exact ⟨by lia, haCur4⟩
  let rPA := evalMegaBlock c3MnOutPreA c0 im0 []
  have hblkPA := coreIoExec_of_megaBlock 3 4 0x2a4 c3MnOutPreA cert_mnOutPreA c0 im0 []
    hpc hnt hnp hld (by simp only [c3MnOutPreA, mpC, mp0, mpI, mpL, mpS, exI, exL,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw8,
                getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hsp,
                i64w (44 : Int64) 44#32, i64w (0 : Int64) 0#32, hspA,
                hloc 44 (by decide) (by decide), hlocAC,
                hstk 44 (by decide) (by decide), and_self])
  dsimp only at hblkPA
  let imPA := im0.writeWord ((sp + 44#32).extractLsb' 2 10) (aCur + 4#32)
  have himPA : rPA.2.1 = imPA := by
    simp only [rPA, c3MnOutPreA, evC, ev0, exI, exL, exS, eiA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, hsp, i64w (44 : Int64) 44#32, i64w (4 : Int64) 4#32,
        hspA, imPA]
  have hldPA : MegaImemLoaded 3 imPA :=
    megaImemLoaded_writeWord_stack hld (hstk 44 (by decide) (by decide))
  have hagPA : imemAgreeOutside im0 imPA (sp.toNat / 4 + 11) (sp.toNat / 4 + 12) :=
    imemAgreeOutside_writeWord_addr (a :=
      sp + 44#32) (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
  have hpcPA : rPA.1.pc = 0x2ac#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntPA : rPA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpPA : rPA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregPA : getSReg rPA.1 .x2 = sp ∧ getSReg rPA.1 .x8 = ai := by
    simp only [rPA, c3MnOutPreA, evC, ev0, exI, exL, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte,
        hsp, i64w (44 : Int64) 44#32, i64w (0 : Int64) 0#32, BitVec.add_zero, hspA,
        haCurRd, and_self]
  have hspBPA : imPA.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr := by
    rw [hagPA _ (Or.inr (by rw [w32_extract_eq_of_add sp 48 (by lia)]; lia)), hspB]
  let rPB := evalMegaBlock c3MnOutPreB rPA.1 imPA []
  have hblkPB := coreIoExec_of_megaBlock 3 4 0x2ac c3MnOutPreB cert_mnOutPreB rPA.1 imPA []
    hpcPA hntPA hnpPA hldPA (by simp only [c3MnOutPreB, mpC, mp0, mpB, mpI, mpL, hregPA.1,
                i64w (48 : Int64) 48#32, hloc 48 (by decide) (by decide), and_self])
  dsimp only at hblkPB
  have hpcPB : rPB.1.pc = 0x2b4#32 := by rw [evalMegaBlock_pc, hpcPA]; decide
  have hntPB : rPB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPA
  have hnpPB : rPB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPA
  have hregPB : getSReg rPB.1 .x2 = sp ∧ getSReg rPB.1 .x8 = ai ∧ getSReg rPB.1 .x10 = sp ∧
      getSReg rPB.1 .x12 = bPtr ∧ getSReg rPB.1 .x5 = 0#32 ∧ getSReg rPB.1 .x7 = w32 8 := by
    simp only [rPB, c3MnOutPreB, evC, ev0, exB, exI, exL, eiA, ebA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw7,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        c3m_getSReg_x0, BitVec.zero_add, hregPA.1, hregPA.2, i64w (48 : Int64) 48#32,
        i64w (0 : Int64) 0#32, i64w (8 : Int64) 8#32, hspBPA, and_self]
  have hsp9 := readWords_append im0 sp 8 1 (by lia)
  rw [htRd] at hsp9
  let ts8 := ts9.take 8
  have hts8L : ts8.length = 8 := by simp [ts8, htsL]
  have hts8Rd0 : readWords im0 sp 8 = ts8 := by
    have h := congrArg (List.take 8) hsp9
    simpa [ts8, List.take_append_of_le_length, readWords_length] using h.symm
  let t8 : W32 := ts9[8]'(by lia)
  have ht8Rd0 : im0.readWord ((sp + 32#32).extractLsb' 2 10) = t8 := by
    have h := readWords_getElem im0 sp 9 8 (by decide) (by lia)
    simpa [htRd, t8] using h.symm
  have hts8RdPA : readWords imPA sp 8 = ts8 := by
    rw [readWords_eq_of_agreeOutside hagPA (by lia) hsp4 (Or.inl (by lia)), hts8Rd0]
  have hbRdPA : readWords imPA bPtr 8 = bs := by
    rw [readWords_eq_of_agreeOutside hagPA hbHi hb4
      (by rcases hbDisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia)), hbRd]
  obtain ⟨trM, cM, imM, ts8M, cOutM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hagM, hts8ML, hts8MRd,
      h5M, hsumM, hfrM⟩ :=
    c3_mn_mul_loop_exec 8 (by decide) (by decide) rPB.1 imPA sp bPtr ai 0#32 ts8 bs hts8L hbsL
      hspLo hsp4 (by lia) hts8RdPA hb4 hbHi hbRdPA
      (by rcases hbDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
      hpcPB hntPB hnpPB hldPA hregPB.2.1 hregPB.2.2.1 hregPB.2.2.2.1 hregPB.2.2.2.2.1
      hregPB.2.2.2.2.2
  have hspM : getSReg cM .x2 = sp := by
    rw [hfrM .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide),
      hregPB.1]
  have ht8RdM : imM.readWord ((sp + 32#32).extractLsb' 2 10) = t8 := by
    have hidx := w32_extract_eq_of_add sp 32 (by lia)
    rw [hagM _ (Or.inr (by lia)), hagPA _ (Or.inl (by lia)), ht8Rd0]
  let rMA := evalMegaBlock c3MnMidA cM imM []
  have hblkMA := coreIoExec_of_megaBlock 3 4 0x2dc c3MnMidA cert_mnMidA cM imM []
    hpcM hntM hnpM hldM (by simp only [c3MnMidA, mpC, mp0, mpB, mpL, mpS, exB, exL,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw6,
                getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspM,
                i64w (32 : Int64) 32#32, hloc 32 (by decide) (by decide),
                hstk 32 (by decide) (by decide), and_self])
  dsimp only at hblkMA
  let t8' := t8 + cOutM
  let t1c : W32 := if t8'.ult cOutM then 1#32 else 0#32
  let imMA := imM.writeWord ((sp + 32#32).extractLsb' 2 10) t8'
  have himMA : rMA.2.1 = imMA := by
    simp only [rMA, c3MnMidA, evC, ev0, exB, exL, exS, ebA, ebU,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspM, h5M, i64w (32 : Int64) 32#32, ht8RdM, t8', imMA]
  have hldMA : MegaImemLoaded 3 imMA :=
    megaImemLoaded_writeWord_stack hldM (hstk 32 (by decide) (by decide))
  have hagMA : imemAgreeOutside imM imMA (sp.toNat / 4 + 8) (sp.toNat / 4 + 9) :=
    imemAgreeOutside_writeWord_addr (a :=
      sp + 32#32) (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
  have hpcMA : rMA.1.pc = 0x2e6#32 := by rw [evalMegaBlock_pc, hpcM]; decide
  have hntMA : rMA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntM
  have hnpMA : rMA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpM
  have hregMA : getSReg rMA.1 .x2 = sp ∧ getSReg rMA.1 .x6 = t1c := by
    simp only [rMA, c3MnMidA, evC, ev0, exB, exL, exS, ebA, ebU,
        getSReg_with_pc, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspM, h5M, i64w (32 : Int64) 32#32, ht8RdM, t8', t1c,
        and_self]
  have hagAll : imemAgreeOutside im0 imMA (sp.toNat / 4) (sp.toNat / 4 + 12) :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagPA (by lia) (by lia))
      (imemAgreeOutside_trans (imemAgreeOutside_mono hagM (Nat.le_refl _) (by lia))
        (imemAgreeOutside_mono hagMA (by lia) (by lia)))
  have hblkPA' : CoreIoExec 3 (evalMegaBlock c3MnOutPreA c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = rPA.1 ∧ im = imPA) :=
    hblkPA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himPA ▸ h.2.1⟩)
  have hblkMA' : CoreIoExec 3 (evalMegaBlock c3MnMidA cM imM []).2.2.2
      (fun c im => c = cM ∧ im = imM)
      (fun c im => c = rMA.1 ∧ im = imMA ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 3 im) :=
    hblkMA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himMA ▸ h.2.1, h.2.2⟩)
  have hsumM' : words32Nat ts8M + cOutM.toNat * 2 ^ 256 =
      words32Nat ts8 + ai.toNat * words32Nat bs := by
    simpa [show (0#32 : W32).toNat = 0 from rfl] using hsumM
  refine ⟨_, rMA.1, imMA, ts8M, cOutM, t8', t1c, ?_,
    ((hblkPA'.trans hblkPB).trans
      (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkMA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcMA, hntMA, hnpMA, hldMA, hregMA.1, hregMA.2, rfl, rfl, hts8ML,
    by rw [readWords_eq_of_agreeOutside hagMA (by lia) hsp4 (Or.inl (by lia)), hts8MRd],
    WordMem.readWord_writeWord_same ..,
    by have hidx := w32_extract_eq_of_add sp 36 (by lia)
       rw [hagMA _ (Or.inr (by lia)), hagM _ (Or.inr (by lia)), hagPA _ (Or.inl (by lia))],
    by have hidx := w32_extract_eq_of_add sp 40 (by lia)
       rw [hagMA _ (Or.inr (by lia)), hagM _ (Or.inr (by lia)), hagPA _ (Or.inl (by lia))],
    by have hidx := w32_extract_eq_of_add sp 44 (by lia)
       rw [hagMA _ (Or.inr (by lia)),
         hagM _ (Or.inr (by lia))]; exact WordMem.readWord_writeWord_same ..,
    by have hidx := w32_extract_eq_of_add sp 48 (by lia)
       rw [hagMA _ (Or.inr (by lia)), hagM _ (Or.inr (by lia)), hspBPA],
    by have hidx := w32_extract_eq_of_add sp 56 (by lia)
       rw [hagMA _ (Or.inr (by lia)), hagM _ (Or.inr (by lia)), hagPA _ (Or.inr (by lia))],
    hagAll, hsumM'⟩
  simp only [commProj_append, show commProj (evalMegaBlock c3MnOutPreA c0 im0 []).2.2.2 =
    [] from rfl, show commProj (evalMegaBlock c3MnOutPreB rPA.1 imPA []).2.2.2 = [] from rfl,
    hcmM, show commProj (evalMegaBlock c3MnMidA cM imM []).2.2.2 = [] from rfl, List.nil_append]

private theorem c3_mn_outer_red_stage (cMA : CSt) (imMA : Imem) (sp t8' t1c : W32)
    (ts8M : L32) (rem : Nat) (hrem1 : 1 ≤ rem) (hrem8 : rem ≤ 8) (hts8ML : ts8M.length = 8)
    (hspLo : megaImageBytes 3 ≤ sp.toNat) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hts8MRd : readWords imMA sp 8 = ts8M)
    (ht8'Rd : imMA.readWord ((sp + 32#32).extractLsb' 2 10) = t8')
    (hremRd : imMA.readWord ((sp + 56#32).extractLsb' 2 10) = w32 rem)
    (hpc : cMA.pc = 0x2e6#32) (hnt : cMA.trapped = false) (hnp : cMA.pendingWb = none)
    (hld : MegaImemLoaded 3 imMA) (hsp : getSReg cMA .x2 = sp) (h6 : getSReg cMA .x6 = t1c) :
    ∃ (tr : IoTr) (c1 : CSt) (imEB : Imem) (ts7R : L32) (qi c0Red cOutR t7' t8'' : W32),
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = cMA ∧ im = imMA)
        (fun c im => c = c1 ∧ im = imEB ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = (if rem = 1 then 0x354#32 else 0x2a4#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 imEB ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside imMA imEB (sp.toNat / 4) (sp.toNat / 4 + 15) ∧
      imEB.readWord ((sp + 36#32).extractLsb' 2 10) =
        imMA.readWord ((sp + 36#32).extractLsb' 2 10) ∧
      imEB.readWord ((sp + 40#32).extractLsb' 2 10) =
        imMA.readWord ((sp + 40#32).extractLsb' 2 10) ∧
      imEB.readWord ((sp + 44#32).extractLsb' 2 10) =
        imMA.readWord ((sp + 44#32).extractLsb' 2 10) ∧
      imEB.readWord ((sp + 48#32).extractLsb' 2 10) =
        imMA.readWord ((sp + 48#32).extractLsb' 2 10) ∧
      imEB.readWord ((sp + 56#32).extractLsb' 2 10) = w32 (rem - 1) ∧
      ts7R.length = 7 ∧ readWords imEB sp 9 = ts7R ++ [t7', t8''] ∧
      qi = (ts8M[0]'(by lia)) * constN0InvNWord ∧
      (ts8M[0]'(by lia)).toNat + qi.toNat * (0xfc632551#32 : W32).toNat = c0Red.toNat * 2 ^ 32 ∧
      words32Nat ts7R + cOutR.toNat * 2 ^ 224 =
        words32Nat ts8M.tail + qi.toNat * words32Nat constNWords.tail + c0Red.toNat ∧
      t7' = t8' + cOutR ∧ t8'' = (if t7'.ult cOutR then 1#32 else 0#32) + t1c := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hstk : ∀ o : Nat, o % 4 = 0 → o < 64 → isMegaStackWordAddr 3 (sp + w32 o) := fun o h4 hlt =>
    addr_off_stack 3 sp o (by lia) (by lia) hsp4 h4
  have hloc : ∀ o : Nat, o % 4 = 0 → o < 64 → isLocalWordAddr (sp + w32 o) := fun o h4 hlt =>
    isMegaStackWordAddr_local (hstk o h4 hlt)
  rcases ts8M with _ | ⟨tm0, tmTl⟩
  · simp at hts8ML
  have htm0Rd : imMA.readWord (sp.extractLsb' 2 10) = tm0 := by
    have h := readWords_getElem imMA sp 8 0 (by decide) (by lia)
    simpa [hts8MRd, BitVec.add_zero] using h.symm
  have hn0InvRd : imMA.readWord ((0x0ac0#32 : W32).extractLsb' 2 10) = constN0InvNWord :=
    c3_rodata_const_N0InvN hld
  have hconstN : readWords imMA 0x0a90#32 8 = constNWords := c3_rodata_const_N hld
  have hn0Rd : imMA.readWord ((0x0a90#32 : W32).extractLsb' 2 10) = 0xfc632551#32 := by
    have h := readWords_getElem imMA 0x0a90#32 8 0 (by decide) (by decide)
    simpa [hconstN, constNWords, BitVec.add_zero] using h.symm
  have hpcN : (0x2e6#32 + (0#32 <<< 12) + 1962#32) = 0x0a90#32 := by decide
  have hpcInv : (0x2e6#32 + 4#32 + 4#32 + 2#32 + (0#32 <<< 12) + 2000#32) = 0x0ac0#32 := by decide
  have hlocInv : isLocalWordAddr (0x0ac0#32 + 0#32) := by refine ⟨?_, ?_⟩ <;> decide
  have hlocN0 : isLocalWordAddr (0x0a90#32 + 0#32) := by refine ⟨?_, ?_⟩ <;> decide
  let rMB := evalMegaBlock c3MnMidB cMA imMA []
  have hblkMB := coreIoExec_of_megaBlock 3 7 0x2e6 c3MnMidB cert_mnMidB cMA imMA []
    hpc hnt hnp hld (by simp only [c3MnMidB, mpC, mp0, mpB, mpI, mpL, exB, exI,
                exL, eiA, eiU, getSReg_with_pc,
                getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw14,
                reduceCtorEq, ↓reduceIte, hpc, hsp, i64w (0 : Int64) 0#32,
                i64w (2000 : Int64) 2000#32, hpcInv,
                hloc 0 (by decide) (by decide), hlocInv, and_self])
  dsimp only at hblkMB
  have hpcMB : rMB.1.pc = 0x2fe#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntMB : rMB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpMB : rMB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  let qi := tm0 * constN0InvNWord
  have hregMB : getSReg rMB.1 .x2 = sp ∧ getSReg rMB.1 .x6 = t1c ∧ getSReg rMB.1 .x8 = qi ∧
      getSReg rMB.1 .x11 = 0x0a90#32 ∧ getSReg rMB.1 .x13 = tm0 := by
    simp only [rMB, c3MnMidB, evC, ev0, exB, exI, exL, eiA, eiU,
        ebM, getSReg_with_pc, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        hpc, hsp, h6, i64w (0 : Int64) 0#32, i64w (1962 : Int64) 1962#32,
        i64w (2000 : Int64) 2000#32, hpcN, hpcInv, BitVec.add_zero, htm0Rd, hn0InvRd, qi,
        and_self]
  let rMC := evalMegaBlock c3MnMidC rMB.1 imMA []
  have hblkMC := coreIoExec_of_megaBlock 3 9 0x2fe c3MnMidC cert_mnMidC rMB.1 imMA []
    hpcMB hntMB hnpMB hld (by simp only [c3MnMidC, mpC, mp0, mpB, mpI, mpL, hregMB.2.2.2.1,
                i64w (0 : Int64) 0#32, hlocN0, and_self])
  dsimp only at hblkMC
  have hpcMC : rMC.1.pc = 0x316#32 := by rw [evalMegaBlock_pc, hpcMB]; decide
  have hntMC : rMC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntMB
  have hnpMC : rMC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpMB
  let n0 : W32 := 0xfc632551#32
  let c0Red : W32 := rvMulhu qi n0 + (if (tm0 + qi * n0).ult (qi * n0) then 1#32 else 0#32)
  have hregMC : getSReg rMC.1 .x2 = sp ∧ getSReg rMC.1 .x6 = t1c ∧ getSReg rMC.1 .x8 = qi ∧
      getSReg rMC.1 .x10 = sp ∧ getSReg rMC.1 .x11 = 0x0a94#32 ∧ getSReg rMC.1 .x5 = c0Red ∧
      getSReg rMC.1 .x7 = w32 7 := by
    simp only [rMC, c3MnMidC, evC, ev0, exB, exI, exL, eiA, ebA,
        ebM, ebHu, ebU, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
        getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
        reduceCtorEq, ↓reduceIte, c3m_getSReg_x0, BitVec.zero_add, BitVec.add_zero,
        hregMB.1, hregMB.2.1, hregMB.2.2.1, hregMB.2.2.2.1, hregMB.2.2.2.2,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (7 : Int64) 7#32, hn0Rd, n0,
        c0Red]
    exact ⟨trivial, trivial, trivial, trivial, by decide, trivial, trivial⟩
  have htmTlRd : readWords imMA (sp + 4#32) 7 = tmTl := by
    rw [readWords_cons imMA sp 7 (by lia)] at hts8MRd
    exact (List.cons.inj hts8MRd).2
  have hnTlRd : readWords imMA 0x0a94#32 7 = constNWords.tail := by
    rw [readWords_cons imMA 0x0a90#32 7 (by decide)] at hconstN
    exact (List.cons.inj hconstN).2
  have hImg3 : megaImageBytes 3 = 2788 := by decide
  obtain ⟨trR, cR, imR, ts7R, cOutR, hcmR, hexR, hpcR, hntR, hnpR, hldR, hagR, hts7RL, hts7RRd,
      h5R, hsumR, hfrR⟩ :=
    c3_mn_red_loop_exec 7 (by decide) (by decide) rMC.1 imMA sp 0x0a94#32 qi c0Red
      tmTl constNWords.tail (by simp at hts8ML; exact hts8ML) (by decide)
      hspLo hsp4 (by lia) htmTlRd (by decide) (by decide) hnTlRd
      (Or.inr (by have : (0x0a94#32 : W32).toNat = 2708 := rfl; lia))
      hpcMC hntMC hnpMC hld hregMC.2.2.1 hregMC.2.2.2.1 hregMC.2.2.2.2.1 hregMC.2.2.2.2.2.1
      hregMC.2.2.2.2.2.2
  have hspR : getSReg cR .x2 = sp := by
    rw [hfrR .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide),
      hregMC.1]
  have h6R : getSReg cR .x6 = t1c := by
    rw [hfrR .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide),
      hregMC.2.1]
  have ht8'RdR : imR.readWord ((sp + 32#32).extractLsb' 2 10) = t8' := by
    have hidx := w32_extract_eq_of_add sp 32 (by lia)
    rw [hagR _ (Or.inr (by lia)), ht8'Rd]
  let rEA := evalMegaBlock c3MnOutEndA cR imR []
  have hblkEA := coreIoExec_of_megaBlock 3 6 0x33e c3MnOutEndA cert_mnOutEndA cR imR []
    hpcR hntR hnpR hldR (by simp only [c3MnOutEndA, mpC, mp0, mpB, mpL, mpS, exB, exL,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
                getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspR,
                i64w (32 : Int64) 32#32, i64w (28 : Int64) 28#32,
                hloc 32 (by decide) (by decide), hstk 28 (by decide) (by decide),
                hstk 32 (by decide) (by decide), and_self])
  dsimp only at hblkEA
  let t7' := t8' + cOutR
  let t8'' := (if t7'.ult cOutR then 1#32 else 0#32) + t1c
  let imEA1 := imR.writeWord ((sp + 28#32).extractLsb' 2 10) t7'
  let imEA := imEA1.writeWord ((sp + 32#32).extractLsb' 2 10) t8''
  have himEA : rEA.2.1 = imEA := by
    simp only [rEA, c3MnOutEndA, evC, ev0, exB, exL, exS, ebA, ebU,
        getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hspR, h5R, h6R, i64w (32 : Int64) 32#32,
        i64w (28 : Int64) 28#32, ht8'RdR, t7', t8'', imEA, imEA1]
  have hldEA : MegaImemLoaded 3 imEA :=
    megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hldR (hstk 28 (by decide) (by decide)))
      (hstk 32 (by decide) (by decide))
  have hagEA1 : imemAgreeOutside imR imEA1 (sp.toNat / 4 + 7) (sp.toNat / 4 + 8) :=
    imemAgreeOutside_writeWord_addr (a :=
      sp + 28#32) (by rw [w32_add_nat_eq sp 28 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 28 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 28 (by lia)]; lia)
  have hagEA2 : imemAgreeOutside imEA1 imEA (sp.toNat / 4 + 8) (sp.toNat / 4 + 9) :=
    imemAgreeOutside_writeWord_addr (a :=
      sp + 32#32) (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 32 (by lia)]; lia)
  have hpcEA : rEA.1.pc = 0x34c#32 := by rw [evalMegaBlock_pc, hpcR]; decide
  have hntEA : rEA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntR
  have hnpEA : rEA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpR
  have hspEA : getSReg rEA.1 .x2 = sp := by
    simp only [rEA, c3MnOutEndA, evC, ev0, exB, exL, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
        hspR]
  have hremRdEA : imEA.readWord ((sp + 56#32).extractLsb' 2 10) = w32 rem := by
    have hidx := w32_extract_eq_of_add sp 56 (by lia)
    rw [hagEA2 _ (Or.inr (by lia)), hagEA1 _ (Or.inr (by lia)), hagR _ (Or.inr (by lia)),
      hremRd]
  let rEB := evalMegaBlock c3MnOutEndB rEA.1 imEA []
  have hblkEB := coreIoExec_of_megaBlock 3 3 0x34c c3MnOutEndB cert_mnOutEndB rEA.1 imEA []
    hpcEA hntEA hnpEA hldEA (by simp only [c3MnOutEndB, mpC, mp0, mpI, mpL, mpS, exI, exL,
                exS, getSReg_with_pc, getSReg_setSReg_ite _ hw9, reduceCtorEq,
                ↓reduceIte, hspEA, i64w (56 : Int64) 56#32,
                hloc 56 (by decide) (by decide), hstk 56 (by decide) (by decide),
                and_self])
  dsimp only at hblkEB
  have hremPred : w32 rem + (-1 : Int64).toBitVec.setWidth 32 = w32 (rem - 1) := by
    rw [show rem = (rem - 1) + 1 by lia]; exact c3m_w32_add_neg1 (rem - 1)
  let imEB := imEA.writeWord ((sp + 56#32).extractLsb' 2 10) (w32 (rem - 1))
  have himEB : rEB.2.1 = imEB := by
    simp only [rEB, c3MnOutEndB, evC, ev0, exI, exL, exS, eiA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hspEA,
        i64w (56 : Int64) 56#32, hremRdEA, hremPred, imEB]
  have hldEB : MegaImemLoaded 3 imEB :=
    megaImemLoaded_writeWord_stack hldEA (hstk 56 (by decide) (by decide))
  have hagEB : imemAgreeOutside imEA imEB (sp.toNat / 4 + 14) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_writeWord_addr (a :=
      sp + 56#32) (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
  have hpcEB : rEB.1.pc = 0x352#32 := by rw [evalMegaBlock_pc, hpcEA]; decide
  have hntEB : rEB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntEA
  have hnpEB : rEB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpEA
  have hregEB : getSReg rEB.1 .x2 = sp ∧ getSReg rEB.1 .x9 = w32 (rem - 1) := by
    simp only [rEB, c3MnOutEndB, evC, ev0, exI, exL, exS, eiA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hspEA,
        i64w (56 : Int64) 56#32, hremRdEA, hremPred, and_self]
  have hbr := coreIoExec_branch_tgt 3 0x352 1 .x9 .x0 (-174) 2 0x2a4#32 0x354#32 cert_mnOutBr
    (by decide) (by decide) (by decide) rEB.1 imEB hpcEB hntEB hnpEB hldEB
  have hbrCond : branchCond 1 (getSReg rEB.1 .x9) (getSReg rEB.1 .x0) = decide (rem ≠ 1) := by
    rw [hregEB.2, c3m_getSReg_x0]
    dsimp only [branchCond]
    by_cases h1 : rem = 1
    · subst h1; rfl
    · have hne : w32 (rem - 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hN; lia
      rw [bne_iff_ne.mpr hne]; exact (decide_eq_true h1).symm
  have hnextPc : (if branchCond 1 (getSReg rEB.1 .x9) (getSReg rEB.1 .x0) = true then 0x2a4#32
      else 0x354#32) = (if rem = 1 then 0x354#32 else 0x2a4#32) := by
    rw [hbrCond]; by_cases h1 : rem = 1 <;> simp [h1]
  dsimp only at hbr
  rw [hnextPc] at hbr
  have hts9'Rd : readWords imEB sp 9 = ts7R ++ [t7', t8''] := by
    rw [readWords_append imEB sp 7 2 (by lia)]
    have hL : readWords imEB sp 7 = ts7R := by
      rw [readWords_eq_of_agreeOutside hagEB (by lia) hsp4 (Or.inl (by lia)),
        readWords_eq_of_agreeOutside hagEA2 (by lia) hsp4 (Or.inl (by lia)),
        readWords_eq_of_agreeOutside hagEA1 (by lia) hsp4 (Or.inl (by lia)), hts7RRd]
    have hR : readWords imEB (sp + w32 (4 * 7)) 2 = [t7', t8''] := by
      change readWords imEB (sp + 28#32) 2 = [t7', t8'']
      rw [readWords_cons imEB (sp + 28#32) 1 (by rw [w32_add_nat_eq sp 28 (by lia)]; lia),
        readWords_cons imEB (sp + 28#32 + 4#32) 0 (by
          rw [w32_add_nat_eq (sp + 28#32) 4 (by rw [w32_add_nat_eq sp 28 (by lia)]; lia),
            w32_add_nat_eq sp 28 (by lia)]; lia)]
      have h32eq : sp + 28#32 + 4#32 = sp + 32#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [w32_add_nat_eq (sp + 28#32) 4 (by rw [w32_add_nat_eq sp 28 (by lia)]; lia),
          w32_add_nat_eq sp 28 (by lia), w32_add_nat_eq sp 32 (by lia)]
      rw [h32eq]
      have h7 : imEB.readWord ((sp + 28#32).extractLsb' 2 10) = t7' := by
        have hidx := w32_extract_eq_of_add sp 28 (by lia)
        rw [hagEB _ (Or.inl (by lia)), hagEA2 _ (Or.inl (by lia)),
          WordMem.readWord_writeWord_same]
      have h8 : imEB.readWord ((sp + 32#32).extractLsb' 2 10) = t8'' := by
        have hidx := w32_extract_eq_of_add sp 32 (by lia)
        rw [hagEB _ (Or.inl (by lia)), WordMem.readWord_writeWord_same]
      rw [h7, h8]; rfl
    rw [hL, hR]
  have hagAll : imemAgreeOutside imMA imEB (sp.toNat / 4) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagR (Nat.le_refl _) (by lia))
      (imemAgreeOutside_trans (imemAgreeOutside_mono hagEA1 (by lia) (by lia))
        (imemAgreeOutside_trans (imemAgreeOutside_mono hagEA2 (by lia) (by lia))
          (imemAgreeOutside_mono hagEB (by lia) (by lia))))
  have hpresMid : ∀ o : Nat, 36 ≤ o → o ≤ 48 → o % 4 = 0 →
      imEB.readWord ((sp + w32 o).extractLsb' 2 10) =
      imMA.readWord ((sp + w32 o).extractLsb' 2 10) := fun o hlo hhi h4 => by
    have hidx := w32_extract_eq_of_add sp o (by lia)
    rw [hagEB _ (Or.inl (by lia)), hagEA2 _ (Or.inr (by lia)), hagEA1 _ (Or.inr (by lia)),
      hagR _ (Or.inr (by lia))]
  have hblkEA' : CoreIoExec 3 (evalMegaBlock c3MnOutEndA cR imR []).2.2.2
      (fun c im => c = cR ∧ im = imR) (fun c im => c = rEA.1 ∧ im = imEA) :=
    hblkEA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEA ▸ h.2.1⟩)
  have hblkEB' : CoreIoExec 3 (evalMegaBlock c3MnOutEndB rEA.1 imEA []).2.2.2
      (fun c im => c = rEA.1 ∧ im = imEA) (fun c im => c = rEB.1 ∧ im = imEB) :=
    hblkEB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEB ▸ h.2.1⟩)
  have hrun := ((((hblkMB.trans (hblkMC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkEA'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hblkEB').trans hbr
  refine ⟨_, { rEB.1 with pc := if rem = 1 then 0x354#32 else 0x2a4#32 }, imEB, ts7R,
    qi, c0Red, cOutR, t7', t8'', ?_, hrun, rfl, hntEB, hnpEB, hldEB,
    by rw [getSReg_with_pc]; exact hregEB.1, hagAll,
    hpresMid 36 (by decide) (by decide) (by decide),
    hpresMid 40 (by decide) (by decide) (by decide),
    hpresMid 44 (by decide) (by decide) (by decide),
    hpresMid 48 (by decide) (by decide) (by decide),
    WordMem.readWord_writeWord_same .., hts7RL, hts9'Rd, rfl, (cios_limb0_cancel tm0).2,
    hsumR, rfl, rfl⟩
  simp only [commProj_append, show commProj (evalMegaBlock c3MnMidB cMA imMA []).2.2.2 =
    [] from rfl, show commProj (evalMegaBlock c3MnMidC rMB.1 imMA []).2.2.2 = [] from rfl,
    hcmR, show commProj (evalMegaBlock c3MnOutEndA cR imR []).2.2.2 = [] from rfl,
    show commProj (evalMegaBlock c3MnOutEndB rEA.1 imEA []).2.2.2 = [] from rfl,
    show commProj [(0x352#32, .pure)] = [] from rfl, List.nil_append]

private theorem c3_mn_outer_step_exec (c0 : CSt) (im0 : Imem) (sp aCur bPtr : W32)
    (ai : W32) (ts9 bs : L32) (rem : Nat) (hrem1 : 1 ≤ rem) (hrem8 : rem ≤ 8)
    (htsL : ts9.length = 9) (hbsL : bs.length = 8)
    (hspLo : megaImageBytes 3 ≤ sp.toNat) (hsp4 : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (htRd : readWords im0 sp 9 = ts9)
    (haCur4 : aCur.toNat % 4 = 0) (haCurHi : aCur.toNat + 4 ≤ 0x1000)
    (haCurRd : im0.readWord (aCur.extractLsb' 2 10) = ai)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 bPtr 8 = bs)
    (hbDisj : sp.toNat + 64 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp.toNat)
    (hspA : im0.readWord ((sp + 44#32).extractLsb' 2 10) = aCur)
    (hspB : im0.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr)
    (hspRem : im0.readWord ((sp + 56#32).extractLsb' 2 10) = w32 rem)
    (htBound : words32Nat ts9 < 2 * n256) (hbLt : words32Nat bs < n256)
    (hpc : c0.pc = 0x2a4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp) :
    ∃ (tr : IoTr) (c1 : CSt) (im1 : Imem) (ts9' : L32) (qi : W32),
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = (if rem = 1 then 0x354#32 else 0x2a4#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x2 = sp ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 16) ∧
      im1.readWord ((sp + 36#32).extractLsb' 2 10) = im0.readWord ((sp + 36#32).extractLsb' 2 10) ∧
      im1.readWord ((sp + 40#32).extractLsb' 2 10) = im0.readWord ((sp + 40#32).extractLsb' 2 10) ∧
      im1.readWord ((sp + 44#32).extractLsb' 2 10) = aCur + 4#32 ∧
      im1.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr ∧
      im1.readWord ((sp + 56#32).extractLsb' 2 10) = w32 (rem - 1) ∧
      ts9'.length = 9 ∧ readWords im1 sp 9 = ts9' ∧
      words32Nat ts9' * 2 ^ 32 = words32Nat ts9 + ai.toNat * words32Nat bs + qi.toNat * n256 ∧
      words32Nat ts9' < 2 * n256 := by
  obtain ⟨trM, cMA, imMA, ts8M, cOutM, t8', t1c, hcmM, hexM, hpcMA, hntMA, hnpMA, hldMA, hspMA,
      h6MA, ht8'Eq, ht1cEq, hts8ML, hts8MRd, ht8'Rd, h36M, h40M, h44M, h48M, h56M, hagM, hsumM⟩ :=
    c3_mn_outer_mul_stage c0 im0 sp aCur bPtr ai ts9 bs htsL hbsL hspLo hsp4 hspHi htRd
      haCur4 haCurHi haCurRd hb4 hbHi hbRd hbDisj hspA hspB hpc hnt hnp hld hsp
  obtain ⟨trR, c1, imEB, ts7R, qi, c0Red, cOutR, t7', t8'', hcmR, hexR, hpc1, hnt1, hnp1, hld1,
      hsp1, hagR, h36R, h40R, h44R, h48R, h56R, hts7RL, hts9'Rd, _, hcan, hsumR, ht7'Eq, ht8''Eq⟩ :=
    c3_mn_outer_red_stage cMA imMA sp t8' t1c ts8M rem hrem1 hrem8 hts8ML hspLo hsp4 hspHi
      hts8MRd ht8'Rd (h56M.trans hspRem) hpcMA hntMA hnpMA hldMA hspMA h6MA
  let ts8 := ts9.take 8
  let t8 : W32 := ts9[8]'(by lia)
  have hts9Eq : words32Nat ts9 = words32Nat ts8 + 2 ^ 256 * t8.toNat := by
    have hcons : ts9 = ts8 ++ [t8] := by
      apply List.ext_getElem (by simp [ts8, htsL])
      intro i hi _
      by_cases hi8 : i < 8
      · rw [List.getElem_append_left (by simp [ts8, htsL]; exact hi8), List.getElem_take]
      · have hi8' : i = 8 := by lia
        subst hi8'; rw [List.getElem_append_right (by simp [ts8, htsL])]; simp [ts8, htsL, t8]
    calc words32Nat ts9
      _ = words32Nat (ts8 ++ [t8]) := congrArg words32Nat hcons
      _ = words32Nat ts8 + 2 ^ 256 * t8.toNat := by
        rw [words32Nat_append, show ts8.length = 8 by simp [ts8, htsL]]
        simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
  have hts8MSplit : words32Nat ts8M = (ts8M[0]'(by lia)).toNat + 2 ^ 32 * words32Nat ts8M.tail :=
    by
    cases ts8M with | nil => simp at hts8ML | cons _ _ => rfl
  have hnSplit : n256 = (0xfc632551#32 : W32).toNat + 2 ^ 32 * words32Nat constNWords.tail := by
    rw [← words32Nat_constN]; rfl
  have hpow256 : (2 ^ 256 : Nat) = 2 ^ 224 * 2 ^ 32 := by rw [← Nat.pow_add]
  have hadd1 := bv32_add_carry t8 cOutM
  have hadd2 := bv32_add_carry t8' cOutR
  rw [← ht8'Eq] at hadd1
  rw [← ht7'Eq] at hadd2
  have hsumAll : (words32Nat ts7R + t7'.toNat * 2 ^ 224 +
      ((if t7'.ult cOutR then 1 else 0) + (if t8'.ult cOutM then 1 else 0)) * 2 ^ 256) * 2 ^ 32 =
      words32Nat ts9 + ai.toNat * words32Nat bs + qi.toNat * n256 := by
    rw [hts9Eq, hnSplit, hpow256]
    rw [hts8MSplit, hpow256] at hsumM
    exact cios_outer_step_alg hsumM hadd1 hcan hsumR hadd2
  have ht8''N : t8''.toNat = (if t7'.ult cOutR then 1 else 0) + (if t8'.ult cOutM then 1 else 0) :=
    by
    rw [ht8''Eq, ht1cEq]; cases t7'.ult cOutR <;> cases t8'.ult cOutM <;> decide
  have hts9'Val : words32Nat (ts7R ++ [t7', t8'']) =
      words32Nat ts7R + t7'.toNat * 2 ^ 224 + t8''.toNat * 2 ^ 256 := by
    rw [words32Nat_append, hts7RL, show 32 * 7 = 224 from rfl]
    simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_add, Nat.mul_comm (2 ^ 224) t7'.toNat, ← Nat.mul_assoc, ← hpow256,
      Nat.mul_comm (2 ^ 256) t8''.toNat, Nat.add_assoc]
  have hsumEq : words32Nat (ts7R ++ [t7', t8'']) * 2 ^ 32 =
      words32Nat ts9 + ai.toNat * words32Nat bs + qi.toNat * n256 := by
    rw [hts9'Val, ht8''N]; exact hsumAll
  have hlt2n : words32Nat (ts7R ++ [t7', t8'']) < 2 * n256 := by
    have haiLt := ai.isLt
    have hqiLt := qi.isLt
    have hba : ai.toNat * words32Nat bs ≤ (2 ^ 32 - 1) * (n256 - 1) :=
      Nat.mul_le_mul (by lia) (by lia)
    have hqn : qi.toNat * n256 ≤ (2 ^ 32 - 1) * n256 := Nat.mul_le_mul_right _ (by lia)
    have hbound : ∀ (N T ab qn : Nat), 0 < N → T < 2 * N → ab ≤ (2 ^ 32 - 1) * (N - 1) →
        qn ≤ (2 ^ 32 - 1) * N → T + ab + qn < (2 * N) * 2 ^ 32 := fun N T ab qn hN hT hab hq => by
      have : (2 ^ 32 - 1) * (N - 1) + (2 ^ 32 - 1) = (2 ^ 32 - 1) * N := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]; lia
      lia
    have h1 := hbound n256 (words32Nat ts9) (ai.toNat * words32Nat bs) (qi.toNat * n256)
      n256_pos htBound hba hqn
    rw [← hsumEq] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨_, c1, imEB, ts7R ++ [t7', t8''], qi, by rw [commProj_append, hcmM, hcmR]; rfl,
    hexM.trans (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, hsp1,
    imemAgreeOutside_trans (imemAgreeOutside_mono hagM (Nat.le_refl _) (by lia))
      (imemAgreeOutside_mono hagR (Nat.le_refl _) (by lia)),
    h36R.trans h36M, h40R.trans h40M, h44R.trans h44M, h48R.trans h48M, h56R,
    by simp [hts7RL], hts9'Rd, hsumEq, hlt2n⟩

private theorem c3_mn_outer_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    ∀ (c0 : CSt) (im0 : Imem) (sp aCur bPtr : W32) (ts9 asRem bs : L32),
      ts9.length = 9 → asRem.length = k → bs.length = 8 →
      megaImageBytes 3 ≤ sp.toNat → sp.toNat % 4 = 0 → sp.toNat + 64 ≤ 0x1000 →
      readWords im0 sp 9 = ts9 →
      aCur.toNat % 4 = 0 → aCur.toNat + 4 * k ≤ 0x1000 → readWords im0 aCur k = asRem →
      (sp.toNat + 64 ≤ aCur.toNat ∨ aCur.toNat + 4 * k ≤ sp.toNat) →
      bPtr.toNat % 4 = 0 → bPtr.toNat + 32 ≤ 0x1000 → readWords im0 bPtr 8 = bs →
      (sp.toNat + 64 ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp.toNat) →
      im0.readWord ((sp + 44#32).extractLsb' 2 10) = aCur →
      im0.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr →
      im0.readWord ((sp + 56#32).extractLsb' 2 10) = w32 k →
      words32Nat ts9 < 2 * n256 → words32Nat bs < n256 →
      c0.pc = 0x2a4#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 3 im0 → getSReg c0 .x2 = sp →
      ∃ (tr : IoTr) (c1 : CSt) (im1 : Imem) (ts9' : L32) (Q : Nat),
        commProj tr = [] ∧
        CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) ∧
        c1.pc = 0x354#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
        getSReg c1 .x2 = sp ∧
        imemAgreeOutside im0 im1 (sp.toNat / 4) (sp.toNat / 4 + 16) ∧
        im1.readWord ((sp + 36#32).extractLsb' 2 10) =
          im0.readWord ((sp + 36#32).extractLsb' 2 10) ∧
        im1.readWord ((sp + 40#32).extractLsb' 2 10) =
          im0.readWord ((sp + 40#32).extractLsb' 2 10) ∧
        ts9'.length = 9 ∧ readWords im1 sp 9 = ts9' ∧
        Q < 2 ^ (32 * k) ∧
        words32Nat ts9' * 2 ^ (32 * k) =
          words32Nat ts9 + words32Nat asRem * words32Nat bs + Q * n256 ∧
        words32Nat ts9' < 2 * n256 := by
  induction k with
  | zero => lia
  | succ m ih =>
    intro c0 im0 sp aCur bPtr ts9 asRem bs htsL hasL hbsL hspLo hsp4 hspHi htRd
      ha4 haHi haRd haDisj hb4 hbHi hbRd hbDisj hspA hspB hspRem htB hbLt hpc hnt hnp hld hsp
    cases asRem with | nil => simp at hasL | cons ai aTl =>
    have haiRd : im0.readWord (aCur.extractLsb' 2 10) = ai := by
      have h := readWords_getElem im0 aCur (m + 1) 0 (by lia) haHi
      simpa [haRd, BitVec.add_zero] using h.symm
    obtain ⟨tr1, c1, im1, ts1, qi, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hsp1, hag1,
        h36_1, h40_1, h44_1, h48_1, h56_1, hts1L, hts1Rd, hsum1, hlt1⟩ :=
      c3_mn_outer_step_exec c0 im0 sp aCur bPtr ai ts9 bs (m + 1) (by lia) hk8 htsL hbsL
        hspLo hsp4 hspHi htRd ha4 (by lia) haiRd hb4 hbHi hbRd hbDisj hspA hspB hspRem
        htB hbLt hpc hnt hnp hld hsp
    cases m with
    | zero =>
      cases aTl with | cons _ _ => simp at hasL | nil =>
      refine ⟨tr1, c1, im1, ts1, qi.toNat, hcm1, hex1, by simpa using hpc1, hnt1, hnp1, hld1,
        hsp1, hag1, h36_1, h40_1, hts1L, hts1Rd, qi.isLt, ?_, hlt1⟩
      simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]; exact hsum1
    | succ m' =>
      have hne1 : m' + 2 ≠ 1 := by lia
      rw [ite_eq_right hne1] at hpc1
      have ha4' : (aCur + 4#32).toNat = aCur.toNat + 4 := w32_add_nat_eq aCur 4 (by lia)
      have haTlRd : readWords im1 (aCur + 4#32) (m' + 1) = aTl := by
        rw [readWords_cons im0 aCur (m' + 1) haHi] at haRd
        rw [← (List.cons.inj haRd).2]
        exact readWords_eq_of_agreeOutside hag1 (by lia) (by lia)
          (by rcases haDisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))
      have hbRd1 : readWords im1 bPtr 8 = bs :=
        (readWords_eq_of_agreeOutside hag1 hbHi hb4
          (by rcases hbDisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans
            hbRd
      obtain ⟨tr2, c2, im2, ts2, Q2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, hag2,
          h36_2, h40_2, hts2L, hts2Rd, hQ2Lt, hsum2, hlt2⟩ :=
        ih (by lia) (by lia) c1 im1 sp (aCur + 4#32) bPtr ts1 aTl bs hts1L
          (by simp at hasL; exact hasL) hbsL hspLo hsp4 hspHi hts1Rd (by lia) (by lia)
          haTlRd (by rcases haDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
          hb4 hbHi hbRd1 hbDisj h44_1 h48_1 (by simpa using h56_1) hlt1 hbLt hpc1 hnt1 hnp1 hld1
            hsp1
      refine ⟨_, c2, im2, ts2, qi.toNat + 2 ^ 32 * Q2, by rw [commProj_append, hcm1, hcm2]; rfl,
        hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, hld2, hsp2, imemAgreeOutside_trans hag1 hag2,
        h36_2.trans h36_1, h40_2.trans h40_1, hts2L, hts2Rd, ?_, ?_, hlt2⟩
      · have hpow : 2 ^ (32 * (m' + 2)) = 2 ^ 32 * 2 ^ (32 * (m' + 1)) := by
          rw [← Nat.pow_add, show 32 + 32 * (m' + 1) = 32 * (m' + 2) by lia]
        have hq := qi.isLt
        rw [hpow]
        have : 2 ^ 32 * (Q2 + 1) ≤ 2 ^ 32 * 2 ^ (32 * (m' + 1)) := Nat.mul_le_mul_left _ (by lia)
        lia
      · have hpow : 2 ^ (32 * (m' + 2)) = 2 ^ (32 * (m' + 1)) * 2 ^ 32 := by
          rw [← Nat.pow_add, show 32 * (m' + 1) + 32 = 32 * (m' + 2) by lia]
        simp only [words32Nat_cons]
        rw [hpow]
        apply Int.ofNat.inj
        have h1I : (words32Nat ts1 : Int) * 2 ^ 32 =
            words32Nat ts9 + ai.toNat * words32Nat bs + qi.toNat * n256 := by exact_mod_cast hsum1
        have h2I : (words32Nat ts2 : Int) * 2 ^ (32 * (m' + 1)) =
            words32Nat ts1 + words32Nat aTl * words32Nat bs + Q2 * n256 := by exact_mod_cast hsum2
        push_cast
        grobner

private theorem c3_mn_epi_exec (cCp : CSt) (im1 : Imem) (sp sp0 ra : W32)
    (hloc36 : isLocalWordAddr (sp + 36#32))
    (hra1 : im1.readWord ((sp + 36#32).extractLsb' 2 10) = ra)
    (hspBack : sp + 64#32 = sp0) (hraEv : ra &&& ~~~1#32 = ra)
    (hpcCp : cCp.pc = 0x374#32) (hntCp : cCp.trapped = false) (hnpCp : cCp.pendingWb = none)
    (hld1 : MegaImemLoaded 3 im1) (hspCp : getSReg cCp .x2 = sp) :
    ∃ trE cE,
      commProj trE = [] ∧
      CoreIoExec 3 trE (fun c im => c = cCp ∧ im = im1)
        (fun c im => c = cE ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cE.pc = ra ∧ cE.trapped = false ∧ cE.pendingWb = none ∧
      getSReg cE .x1 = ra ∧ getSReg cE .x2 = sp0 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  let rE := evalMegaBlock c3MnEpiOps cCp im1 []
  have hblkE := coreIoExec_of_megaBlock 3 2 0x374 c3MnEpiOps cert_mnEpi cCp im1 []
    hpcCp hntCp hnpCp hld1 (by
      simp only [c3MnEpiOps, mpC, mp0, mpI, mpL, hspCp, i64w (36 : Int64) 36#32,
                hloc36, and_self])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x378#32 := by rw [evalMegaBlock_pc, hpcCp]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCp
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCp
  have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x2 = sp0 := by
    simp only [rE, c3MnEpiOps, evC, ev0, exI, exL, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte,
        hspCp, i64w (36 : Int64) 36#32, i64w (64 : Int64) 64#32, hra1, hspBack, and_self]
  have hrt := coreIoExec_jalr 3 0x378 .x1 cert_mnRet rE.1 im1 hpcE hntE hnpE hld1
    (by rw [hregE.1]; exact hraEv)
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, ?_,
    (hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hrt,
    hregE.1, hntE, hnpE, by rw [getSReg_with_pc]; exact hregE.1,
    by rw [getSReg_with_pc]; exact hregE.2⟩
  simp only [commProj_append, show commProj (evalMegaBlock c3MnEpiOps cCp im1 []).2.2.2 =
    [] from rfl, show commProj [(0x378#32, .pure)] = [] from rfl, List.nil_append]

theorem fe_mul_mod_n_exec (c0 : CSt) (im0 : Imem) (dstPtr aPtr bPtr sp0 ra : W32) (as bs : L32)
    (haL : as.length = 8) (hbL : bs.length = 8)
    (haLt : words32Nat as < n256) (hbLt : words32Nat bs < n256)
    (hspLo : megaImageBytes 3 + 64 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤
      0x1000)
    (hdLo : megaImageBytes 3 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdDisj : sp0.toNat ≤ dstPtr.toNat ∨ dstPtr.toNat + 32 ≤ sp0.toNat - 64)
    (ha4 : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000) (haRd : readWords im0 aPtr 8 = as)
    (haDisj : sp0.toNat ≤ aPtr.toNat ∨ aPtr.toNat + 32 ≤ sp0.toNat - 64)
    (hb4 : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000) (hbRd : readWords im0 bPtr 8 = bs)
    (hbDisj : sp0.toNat ≤ bPtr.toNat ∨ bPtr.toNat + 32 ≤ sp0.toNat - 64)
    (hpc : c0.pc = 0x288#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 3 im0) (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hraEv : ra &&& ~~~1#32 = ra) (h10 : getSReg c0 .x10 = dstPtr)
    (h11 : getSReg c0 .x11 = aPtr) (h12 : getSReg c0 .x12 = bPtr) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 3 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 3 im1 ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 ∧
      (∀ w : BitVec 10, (w.toNat < (sp0.toNat - 64) / 4 ∨ sp0.toNat / 4 ≤ w.toNat) →
        (w.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ w.toNat) →
        im1.readWord w = im0.readWord w) ∧
      readWords im1 dstPtr 8 = natToWords32 8 (ordMontMul (words32Nat as) (words32Nat bs)) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let sp := sp0 - 64#32
  have hspN : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]; simp [BitVec.toNat_ofNat]
  have hspAdd : sp0 + (-64 : Int64).toBitVec.setWidth 32 = sp := by
    have hm : (-64 : Int64).toBitVec.setWidth 32 = 0xffffffc0#32 := by decide
    rw [hm]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hspN]; lia
  have hspBack : sp + (64 : Int64).toBitVec.setWidth 32 = sp0 := by
    rw [i64w (64 : Int64) 64#32]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (64#32 : W32).toNat = 64 from rfl, hspN]; lia
  have hsp4' : sp.toNat % 4 = 0 := by lia
  have hstk : ∀ o : Nat, o % 4 = 0 → o < 64 → isMegaStackWordAddr 3 (sp + w32 o) := fun o h4 hlt =>
    addr_off_stack 3 sp o (by lia) (by lia) hsp4' h4
  have hloc : ∀ o : Nat, o % 4 = 0 → o < 64 → isLocalWordAddr (sp + w32 o) := fun o h4 hlt =>
    isMegaStackWordAddr_local (hstk o h4 hlt)
  -- 1. Prologue: sp := sp0 - 64 (0x288) + save regs & init zero loop (0x28a..0x296)
  let rProSp := evalMegaBlock c3MnProSp c0 im0 []
  have hblkProSp := coreIoExec_of_megaBlock 3 1 0x288 c3MnProSp cert_mnProSp c0 im0 []
    hpc hnt hnp hld (by simp only [c3MnProSp, mpC, mp0, mpI, and_self])
  dsimp only at hblkProSp
  have hpcSp : rProSp.1.pc = 0x28a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntSp : rProSp.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpSp : rProSp.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hrSpEq : rProSp.1 = { setSReg c0 .x2 sp with pc := c0.pc + w32 2 } := by
    change { setSReg c0 .x2 (getSReg c0 .x2 + (-64 : Int64).toBitVec.setWidth 32) with
      pc := c0.pc + w32 2 } = _
    rw [hsp, hspAdd]
  obtain ⟨cSp, hcSp⟩ : ∃ c, rProSp.1 = c := ⟨_, rfl⟩
  have hpcSp' : cSp.pc = 0x28a#32 := hcSp ▸ hpcSp
  have hntSp' : cSp.trapped = false := hcSp ▸ hntSp
  have hnpSp' : cSp.pendingWb = none := hcSp ▸ hnpSp
  have hregSp : getSReg cSp .x2 = sp ∧ getSReg cSp .x1 = ra ∧ getSReg cSp .x10 = dstPtr ∧
      getSReg cSp .x11 = aPtr ∧ getSReg cSp .x12 = bPtr := by
    rw [← hcSp, hrSpEq]
    simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte,
      hra, h10, h11, h12, and_self]
  let rPro := evalMegaBlock c3MnProBody cSp im0 []
  have hblkProB := coreIoExec_of_megaBlock 3 6 0x28a c3MnProBody cert_mnProBody cSp im0 []
    hpcSp' hntSp' hnpSp' hld (by simp only [c3MnProBody, mpC, mp0, mpB, mpI, mpS, exB, exI,
                exS, getSReg_with_pc, hregSp.1, i64w (36 : Int64) 36#32,
                i64w (40 : Int64) 40#32, i64w (44 : Int64) 44#32,
                i64w (48 : Int64) 48#32, hstk 36 (by decide) (by decide),
                hstk 40 (by decide) (by decide), hstk 44 (by decide) (by decide),
                hstk 48 (by decide) (by decide), and_self])
  dsimp only at hblkProB
  let imP1 := im0.writeWord ((sp + 36#32).extractLsb' 2 10) ra
  let imP2 := imP1.writeWord ((sp + 40#32).extractLsb' 2 10) dstPtr
  let imP3 := imP2.writeWord ((sp + 44#32).extractLsb' 2 10) aPtr
  let imP := imP3.writeWord ((sp + 48#32).extractLsb' 2 10) bPtr
  have himP : rPro.2.1 = imP := by
    simp only [rPro, c3MnProBody, evC, ev0, exB, exI, exS, getSReg_with_pc,
        hregSp.1, hregSp.2.1, hregSp.2.2.1, hregSp.2.2.2.1, hregSp.2.2.2.2,
        i64w (36 : Int64) 36#32, i64w (40 : Int64) 40#32, i64w (44 : Int64) 44#32,
        i64w (48 : Int64) 48#32, imP, imP3, imP2, imP1]
  have hldP : MegaImemLoaded 3 imP :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack hld (hstk 36 (by decide) (by decide)))
      (hstk 40 (by decide) (by decide))) (hstk 44 (by decide) (by decide)))
      (hstk 48 (by decide) (by decide))
  have hagP : imemAgreeOutside im0 imP (sp.toNat / 4 + 9) (sp.toNat / 4 + 13) :=
    imemAgreeOutside_trans (imemAgreeOutside_trans (imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (a := sp + 36#32)
        (by rw [w32_add_nat_eq sp 36 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 36 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 36 (by lia)]; lia))
      (imemAgreeOutside_writeWord_addr (a := sp + 40#32)
        (by rw [w32_add_nat_eq sp 40 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 40 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 40 (by lia)]; lia)))
      (imemAgreeOutside_writeWord_addr (a := sp + 44#32)
        (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 44 (by lia)]; lia)))
      (imemAgreeOutside_writeWord_addr (a := sp + 48#32)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia))
  have hpcPro : rPro.1.pc = 0x296#32 := by rw [evalMegaBlock_pc, hpcSp']; decide
  have hntPro : rPro.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSp'
  have hnpPro : rPro.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSp'
  have hregPro : getSReg rPro.1 .x2 = sp ∧ getSReg rPro.1 .x13 = sp ∧
      getSReg rPro.1 .x14 = w32 9 := by
    simp only [rPro, c3MnProBody, evC, ev0, exB, exI, exS, eiA, ebA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        reduceCtorEq, ↓reduceIte, c3m_getSReg_x0, BitVec.zero_add, hregSp.1,
        i64w (9 : Int64) 9#32, and_self]
  have hblkPro : CoreIoExec 3
      ((evalMegaBlock c3MnProSp c0 im0 []).2.2.2 ++ (evalMegaBlock c3MnProBody cSp im0 []).2.2.2)
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = rPro.1 ∧ im = imP) :=
    (hblkProSp.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcSp ▸ h.1, h.2.1⟩)).trans
      (hblkProB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himP ▸ h.2.1⟩))
  -- 2. Zero-fill T[0..8] (0x296..0x2a0) + init outer counter = 8 (0x2a0..0x2a4)
  obtain ⟨trZ, cZ, imZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hldZ, hagZ, hzRd, hfrZ⟩ :=
    c3_mn_zero_loop_exec 9 (by decide) (by decide) rPro.1 imP sp (by lia) hsp4' (by lia)
      hpcPro hntPro hnpPro hldP hregPro.2.1 hregPro.2.2
  have hspZ : getSReg cZ .x2 = sp := (hfrZ .x2 (by decide) (by decide)).trans hregPro.1
  let rOI := evalMegaBlock c3MnOutInitOps cZ imZ []
  have hblkOI := coreIoExec_of_megaBlock 3 2 0x2a0 c3MnOutInitOps cert_mnOutInit cZ imZ []
    hpcZ hntZ hnpZ hldZ (by simp only [c3MnOutInitOps, mpC, mp0, mpI, mpS, exI, exS,
                getSReg_with_pc, getSReg_setSReg_ite _ hw9, reduceCtorEq,
                ↓reduceIte, hspZ, i64w (56 : Int64) 56#32,
                hstk 56 (by decide) (by decide), and_self])
  dsimp only at hblkOI
  let imOI := imZ.writeWord ((sp + 56#32).extractLsb' 2 10) (w32 8)
  have himOI : rOI.2.1 = imOI := by
    simp only [rOI, c3MnOutInitOps, evC, ev0, exI, exS, eiA, getSReg_with_pc,
        getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, c3m_getSReg_x0,
        BitVec.zero_add, hspZ, i64w (8 : Int64) 8#32, i64w (56 : Int64) 56#32, imOI]
  have hldOI : MegaImemLoaded 3 imOI :=
    megaImemLoaded_writeWord_stack hldZ (hstk 56 (by decide) (by decide))
  have hagOI : imemAgreeOutside imZ imOI (sp.toNat / 4 + 14) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_writeWord_addr (a :=
      sp + 56#32) (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
  have hpcOI : rOI.1.pc = 0x2a4#32 := by rw [evalMegaBlock_pc, hpcZ]; decide
  have hntOI : rOI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
  have hnpOI : rOI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
  have hspOI : getSReg rOI.1 .x2 = sp := by
    simp only [rOI, c3MnOutInitOps, evC, ev0, exI, exS, getSReg_with_pc,
        getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hspZ]
  have hagPre : imemAgreeOutside im0 imOI (sp.toNat / 4) (sp.toNat / 4 + 16) :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagP (by lia) (by lia))
      (imemAgreeOutside_trans (imemAgreeOutside_mono hagZ (Nat.le_refl _) (by lia))
        (imemAgreeOutside_mono hagOI (by lia) (by lia)))
  have hzRdOI : readWords imOI sp 9 = List.replicate 9 0#32 := by
    rw [readWords_eq_of_agreeOutside hagOI (by lia) hsp4' (Or.inl (by lia)), hzRd]
  have haRdOI : readWords imOI aPtr 8 = as :=
    (readWords_eq_of_agreeOutside hagPre haHi ha4
      (by rcases haDisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans haRd
  have hbRdOI : readWords imOI bPtr 8 = bs :=
    (readWords_eq_of_agreeOutside hagPre hbHi hb4
      (by rcases hbDisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia))).trans hbRd
  have hrwne : ∀ (m : Imem) (i j : BitVec 10) (v : W32), j ≠ i →
      (m.writeWord i v).readWord j = m.readWord j := fun m i j v h => by
    simp only [WordMem.readWord, WordMem.writeWord, List.lookup, beq_false_of_ne h]
  have hneOff : ∀ a b : Nat, a < 64 → b < 64 → a % 4 = 0 → b % 4 = 0 → a ≠ b →
      (sp + w32 a).extractLsb' 2 10 ≠ (sp + w32 b).extractLsb' 2 10 :=
        fun a b ha hb h4a h4b hab h => by
    have h1 := congrArg BitVec.toNat h
    rw [w32_extract_eq_of_add sp a (by lia), w32_extract_eq_of_add sp b (by lia)] at h1; lia
  have hspRaOI : imOI.readWord ((sp + 36#32).extractLsb' 2 10) = ra := by
    have hidx := w32_extract_eq_of_add sp 36 (by lia)
    rw [hagOI _ (Or.inl (by lia)), hagZ _ (Or.inr (by lia))]
    rw [hrwne _ _ _ _ (hneOff 36 48 (by decide) (by decide) (by decide) (by decide) (by decide)),
      hrwne _ _ _ _ (hneOff 36 44 (by decide) (by decide) (by decide) (by decide) (by decide)),
      hrwne _ _ _ _ (hneOff 36 40 (by decide) (by decide) (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have hspDstOI : imOI.readWord ((sp + 40#32).extractLsb' 2 10) = dstPtr := by
    have hidx := w32_extract_eq_of_add sp 40 (by lia)
    rw [hagOI _ (Or.inl (by lia)), hagZ _ (Or.inr (by lia))]
    rw [hrwne _ _ _ _ (hneOff 40 48 (by decide) (by decide) (by decide) (by decide) (by decide)),
      hrwne _ _ _ _ (hneOff 40 44 (by decide) (by decide) (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have hspAOI : imOI.readWord ((sp + 44#32).extractLsb' 2 10) = aPtr := by
    have hidx := w32_extract_eq_of_add sp 44 (by lia)
    rw [hagOI _ (Or.inl (by lia)), hagZ _ (Or.inr (by lia))]
    rw [hrwne _ _ _ _ (hneOff 44 48 (by decide) (by decide) (by decide) (by decide) (by decide)),
      WordMem.readWord_writeWord_same]
  have hspBOI : imOI.readWord ((sp + 48#32).extractLsb' 2 10) = bPtr := by
    have hidx := w32_extract_eq_of_add sp 48 (by lia)
    rw [hagOI _ (Or.inl (by lia)), hagZ _ (Or.inr (by lia)), WordMem.readWord_writeWord_same]
  -- 3. Outer CIOS loop (8 iterations, 0x2a4..0x354)
  have hrep0 : words32Nat (List.replicate 9 0#32) = 0 := by decide
  obtain ⟨trO, cO, imO, ts9, Q, hcmO, hexO, hpcO, hntO, hnpO, hldO, hspO, hagO,
      h36O, h40O, hts9L, hts9Rd, hQLt, hsumO, hltO⟩ :=
    c3_mn_outer_loop_exec 8 (by decide) (by decide) rOI.1 imOI sp aPtr bPtr
      (List.replicate 9 0#32) as bs rfl haL hbL (by lia) hsp4' (by lia) hzRdOI
      ha4 haHi haRdOI (by rcases haDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by
        lia))
      hb4 hbHi hbRdOI (by rcases hbDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by
        lia))
      hspAOI hspBOI (WordMem.readWord_writeWord_same ..)
      (by rw [hrep0]; exact Nat.mul_pos (by decide) n256_pos) hbLt hpcOI hntOI hnpOI hldOI hspOI
  rw [hrep0, Nat.zero_add] at hsumO
  have hcios := ciosModN_spec haLt hbLt hQLt hsumO.symm
  -- 4. Post-loop reduction (0x354..0x36c)
  have hsp9 := readWords_append imO sp 8 1 (by lia)
  rw [hts9Rd] at hsp9
  let ts8 := ts9.take 8
  have hts8L : ts8.length = 8 := by simp [ts8, hts9L]
  have hts8Rd : readWords imO sp 8 = ts8 := by
    have h := congrArg (List.take 8) hsp9
    simpa [ts8, List.take_append_of_le_length, readWords_length] using h.symm
  let t8 : W32 := ts9[8]'(by lia)
  have ht8Rd : imO.readWord ((sp + 32#32).extractLsb' 2 10) = t8 := by
    have h := readWords_getElem imO sp 9 8 (by decide) (by lia)
    simpa [hts9Rd, t8] using h.symm
  have hts9Split : words32Nat ts9 = words32Nat ts8 + 2 ^ 256 * t8.toNat := by
    have hcons : ts9 = ts8 ++ [t8] := by
      apply List.ext_getElem (by simp [ts8, hts9L])
      intro i hi _
      by_cases hi8 : i < 8
      · rw [List.getElem_append_left (by simp [ts8, hts9L]; exact hi8), List.getElem_take]
      · have hi8' : i = 8 := by lia
        subst hi8'; rw [List.getElem_append_right (by simp [ts8, hts9L])]; simp [ts8, hts9L, t8]
    calc words32Nat ts9
      _ = words32Nat (ts8 ++ [t8]) := congrArg words32Nat hcons
      _ = words32Nat ts8 + 2 ^ 256 * t8.toNat := by
        rw [words32Nat_append, hts8L]
        simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
  have hpcN2 : (0x354#32 + 2#32 + 2#32 + ((0 : Int64).toBitVec.setWidth 32 <<< 12) +
      (1848 : Int64).toBitVec.setWidth 32) = 0x0a90#32 := by decide
  let rPo := evalMegaBlock c3MnPostOps cO imO []
  have hblkPo := coreIoExec_of_megaBlock 3 4 0x354 c3MnPostOps cert_mnPost cO imO []
    hpcO hntO hnpO hldO (by simp only [c3MnPostOps, mpC, mp0, mpB, mpI, mpL, hspO,
                i64w (32 : Int64) 32#32, hloc 32 (by decide) (by decide), and_self])
  dsimp only at hblkPo
  have hpcPo : rPo.1.pc = 0x360#32 := by rw [evalMegaBlock_pc, hpcO]; decide
  have hntPo : rPo.1.trapped = false := (evalMegaBlock_trapped ..).trans hntO
  have hnpPo : rPo.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpO
  have hregPo : getSReg rPo.1 .x2 = sp ∧ getSReg rPo.1 .x8 = sp ∧
      getSReg rPo.1 .x12 = 0x0a90#32 ∧ getSReg rPo.1 .x13 = t8 := by
    simp only [rPo, c3MnPostOps, evC, ev0, exB, exI, exL, eiA, eiU,
        ebA, getSReg_with_pc, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c3m_getSReg_x0,
        BitVec.zero_add, hpcO, hspO, hpcN2, i64w (32 : Int64) 32#32, ht8Rd, and_self]
  have hbrTop := coreIoExec_branch_tgt 3 0x360 1 .x13 .x0 6 2 0x366#32 0x362#32 cert_mnBrTop
    (by decide) (by decide) (by decide) rPo.1 imO hpcPo hntPo hnpPo hldO
  have hconstN : readWords imO 0x0a90#32 8 = constNWords := c3_rodata_const_N hldO
  have hImg3 : megaImageBytes 3 = 2788 := by decide
  have hRedDone : ∃ trR cR imR,
      commProj trR = [] ∧
      CoreIoExec 3 trR (fun c im => c = rPo.1 ∧ im = imO)
        (fun c im => c = cR ∧ im = imR ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 3 im) ∧
      cR.pc = 0x36c#32 ∧ cR.trapped = false ∧ cR.pendingWb = none ∧ MegaImemLoaded 3 imR ∧
      getSReg cR .x2 = sp ∧
      imemAgreeOutside imO imR (sp.toNat / 4) (sp.toNat / 4 + 8) ∧
      readWords imR sp 8 = natToWords32 8 (ordMontMul (words32Nat as) (words32Nat bs)) := by
    by_cases ht8z : t8 = 0#32
    · have hcF : branchCond 1 (getSReg rPo.1 .x13) (getSReg rPo.1 .x0) = false := by
        rw [hregPo.2.2.2, ht8z, c3m_getSReg_x0]; rfl
      let c62 := { rPo.1 with pc := 0x362#32 }
      have hbr' : CoreIoExec 3 [(0x360#32, .pure)] (fun c im => c = rPo.1 ∧ im = imO)
          (fun c im => c = c62 ∧ im = imO ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) := by simpa [hcF, c62] using hbrTop
      have hjR := coreIoExec_jal_tgt 3 0x362 .x1 (c3RelI64 0x264 0x362) 2 0x264#32 0x364#32
        cert_mnJRed (by decide) (by decide) (by decide) c62 imO rfl hntPo hnpPo hldO
      let cJR := { setSReg c62 .x1 0x364#32 with pc := 0x264#32 }
      obtain ⟨trR, cR, imR, hcmR, hexR, hpcR, hntR, hnpR, hldR, hagR, hrdR, hspR, _⟩ :=
        c3_red_once_exec cJR imO sp 0x0a90#32 0x364#32 ts8 constNWords hts8L (by decide)
          (by lia) hsp4' (by lia) hts8Rd (by decide) (by decide) hconstN
          (Or.inr (Or.inr (by have : (0x0a90#32 : W32).toNat = 2704 := rfl; lia)))
          rfl (by simp only [cJR, c62, setSReg_trapped, hntPo])
          (by simp only [cJR, c62, setSReg_pendingWb, hnpPo]) hldO
          (by simp only [cJR, c62, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hregPo.2.1])
          (by simp only [cJR, c62, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hregPo.2.2.1])
          (by simp only [cJR, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hspR' : getSReg cR .x2 = sp := by
        rw [hspR]; simp only [cJR, c62, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hregPo.1]
      have hjSk := coreIoExec_jal_tgt 3 0x364 .x0 8 2 0x36c#32 0x366#32 cert_mnJSkip
        (by decide) (by decide) (by decide) cR imR hpcR hntR hnpR hldR
      have hts9Eq8 : words32Nat ts9 = words32Nat ts8 := by
        rw [hts9Split, ht8z]; simp
      rw [words32Nat_constN] at hrdR
      have hrdFinal : readWords imR sp 8 =
        natToWords32 8 (ordMontMul (words32Nat as) (words32Nat bs)) := by
        rw [hrdR, ← hcios.2.1, hts9Eq8]
        by_cases hlt : words32Nat ts8 < n256
        · rw [ite_eq_left hlt, ite_eq_left hlt, ← hts8L, natToWords32_words32Nat ts8]
        · rw [ite_eq_right hlt, ite_eq_right hlt]
      refine ⟨_, { setSReg cR .x0 0x366#32 with pc := 0x36c#32 }, imR, ?_,
        (((hbr'.trans (hjR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hjSk.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))),
        rfl, by simp only [setSReg_trapped, hntR], by simp only [setSReg_pendingWb, hnpR], hldR,
        by rw [getSReg_with_pc]; exact hspR', hagR, hrdFinal⟩
      simp only [commProj_append, show commProj [(0x360#32, .pure)] = [] from rfl,
        show commProj [(0x362#32, .pure)] = [] from rfl, hcmR,
        show commProj [(0x364#32, .pure)] = [] from rfl, List.nil_append]
    · have hcT : branchCond 1 (getSReg rPo.1 .x13) (getSReg rPo.1 .x0) = true := by
        rw [hregPo.2.2.2, c3m_getSReg_x0]; exact bne_iff_ne.mpr ht8z
      let c66 := { rPo.1 with pc := 0x366#32 }
      have hbr' : CoreIoExec 3 [(0x360#32, .pure)] (fun c im => c = rPo.1 ∧ im = imO)
          (fun c im => c = c66 ∧ im = imO ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 3 im) := by simpa [hcT, c66] using hbrTop
      let rSP := evalMegaBlock c3MnSubPrep c66 imO []
      have hblkSP := coreIoExec_of_megaBlock 3 2 0x366 c3MnSubPrep cert_mnSubPrep c66 imO []
        rfl hntPo hnpPo hldO (by simp only [c3MnSubPrep, mpC, mp0, mpB, and_self])
      dsimp only at hblkSP
      have hpcSP : rSP.1.pc = 0x36a#32 := by rw [evalMegaBlock_pc]; dsimp [c66]; decide
      have hntSP : rSP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntPo
      have hnpSP : rSP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPo
      have hregSP : getSReg rSP.1 .x2 = sp ∧ getSReg rSP.1 .x10 = sp ∧ getSReg rSP.1 .x11 = sp ∧
          getSReg rSP.1 .x12 = 0x0a90#32 := by
        simp only [rSP, c3MnSubPrep, evC, ev0, exB, ebA, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, reduceCtorEq,
            ↓reduceIte, c3m_getSReg_x0, BitVec.zero_add, c66, hregPo.1, hregPo.2.2.1,
            and_self]
      have hjSb := coreIoExec_jal_tgt 3 0x36a .x1 (c3RelI64 0x238 0x36a) 2 0x238#32 0x36c#32
        cert_mnJSub (by decide) (by decide) (by decide) rSP.1 imO hpcSP hntSP hnpSP hldO
      let cJS := { setSReg rSP.1 .x1 0x36c#32 with pc := 0x238#32 }
      obtain ⟨trS, cS, imR, hcmS, hexS, hpcS, hntS, hnpS, hldR, hagR, hrdR, _, hfrS⟩ :=
        c3_sub8_exec cJS imO sp sp 0x0a90#32 0x36c#32 ts8 constNWords hts8L (by decide)
          (by lia) hsp4' (by lia) hsp4' (by lia) hts8Rd (by decide) (by decide) hconstN
          (Or.inl rfl)
          (Or.inr (Or.inr (by have : (0x0a90#32 : W32).toNat = 2704 := rfl; lia))) rfl
          (by simp only [cJS, setSReg_trapped, hntSP])
          (by simp only [cJS, setSReg_pendingWb, hnpSP]) hldO
          (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregSP.2.1])
          (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregSP.2.2.1])
          (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregSP.2.2.2])
          (by simp only [cJS, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have ht8_1 : t8.toNat = 1 := by
        have hnz : t8.toNat ≠ 0 := fun h => ht8z (BitVec.eq_of_toNat_eq h)
        have hn := n256_lt_pow256
        lia
      rw [words32Nat_constN] at hrdR
      have hrdFinal : readWords imR sp 8 =
        natToWords32 8 (ordMontMul (words32Nat as) (words32Nat bs)) := by
        rw [hrdR, ← hcios.2.1]
        have hge : ¬ (words32Nat ts9 < n256) := by
          rw [hts9Split, ht8_1]; have := n256_lt_pow256; lia
        rw [ite_eq_right hge, hts9Split, ht8_1, Nat.mul_one]
        refine congrArg (natToWords32 8) ?_
        have hlt256 : words32Nat ts8 + 2 ^ 256 - n256 < 2 ^ 256 := by
          have := n256_lt_pow256; lia
        exact Nat.mod_eq_of_lt hlt256
      refine ⟨_, cS, imR, ?_,
        (((hbr'.trans (hblkSP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hjSb.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))),
        hpcS, hntS, hnpS, hldR, by
          rw [hfrS .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)]
          simp only [cJS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            hregSP.1], hagR, hrdFinal⟩
      simp only [commProj_append, show commProj [(0x360#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock c3MnSubPrep c66 imO []).2.2.2 = [] from rfl,
        show commProj [(0x36a#32, .pure)] = [] from rfl, hcmS, List.nil_append]
  obtain ⟨trR, cR, imR, hcmR, hexR, hpcR, hntR, hnpR, hldR, hspR, hagR, hrdR⟩ := hRedDone
  -- 5. Copy sp -> dstPtr via c3_copy_w, restore ra & sp, ret (0x36c..0x378)
  have hdstRdR : imR.readWord ((sp + 40#32).extractLsb' 2 10) = dstPtr := by
    have hidx := w32_extract_eq_of_add sp 40 (by lia)
    rw [hagR _ (Or.inr (by lia)), h40O, hspDstOI]
  let rCP := evalMegaBlock c3MnCopyPrep cR imR []
  have hblkCP := coreIoExec_of_megaBlock 3 3 0x36c c3MnCopyPrep cert_mnCopyPrep cR imR []
    hpcR hntR hnpR hldR (by simp only [c3MnCopyPrep, mpC, mp0, mpB, mpI, mpL, hspR,
                i64w (40 : Int64) 40#32, hloc 40 (by decide) (by decide), and_self])
  dsimp only at hblkCP
  have hpcCP : rCP.1.pc = 0x372#32 := by rw [evalMegaBlock_pc, hpcR]; decide
  have hntCP : rCP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntR
  have hnpCP : rCP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpR
  have hregCP : getSReg rCP.1 .x2 = sp ∧ getSReg rCP.1 .x10 = dstPtr ∧
      getSReg rCP.1 .x11 = sp ∧ getSReg rCP.1 .x12 = w32 8 := by
    simp only [rCP, c3MnCopyPrep, evC, ev0, exB, exI, exL, eiA, ebA,
        getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, c3m_getSReg_x0,
        BitVec.zero_add, hspR, i64w (40 : Int64) 40#32, i64w (8 : Int64) 8#32, hdstRdR,
        and_self]
  have hjCp := coreIoExec_jal_tgt 3 0x372 .x1 (c3RelI64 0x228 0x372) 2 0x228#32 0x374#32
    cert_mnJCopy (by decide) (by decide) (by decide) rCP.1 imR hpcCP hntCP hnpCP hldR
  let cJC := { setSReg rCP.1 .x1 0x374#32 with pc := 0x228#32 }
  obtain ⟨trCp, cCp, im1, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hld1, hagCp, hrd1, hfrCp⟩ :=
    c3_copy_w_exec 8 (by decide) (by decide) cJC imR dstPtr sp 0x374#32
      (natToWords32 8 (ordMontMul (words32Nat as) (words32Nat bs))) (natToWords32_length ..)
      rfl (by simp only [cJC, setSReg_trapped, hntCP])
      (by simp only [cJC, setSReg_pendingWb, hnpCP]) hldR
      (by simp only [cJC, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJC, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregCP.2.1])
      (by simp only [cJC, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregCP.2.2.1])
      (by simp only [cJC, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregCP.2.2.2])
      hsp4' (by lia) hrdR hdLo hd4 hdHi
      (Or.inr (by rcases hdDisj with h1 | h2; exact Or.inr (by lia); exact Or.inl (by lia)))
  have hspCp : getSReg cCp .x2 = sp := by
    rw [hfrCp .x2 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJC, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hregCP.1]
  have hra1 : im1.readWord ((sp + 36#32).extractLsb' 2 10) = ra := by
    have hidx := w32_extract_eq_of_add sp 36 (by lia)
    rw [hagCp _ (by rcases hdDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia)),
      hagR _ (Or.inr (by lia)), h36O, hspRaOI]
  obtain ⟨trE, cE, hcmE, hexE, hpcE, hntE, hnpE, h1E, h2E⟩ :=
    c3_mn_epi_exec cCp im1 sp sp0 ra (hloc 36 (by decide) (by decide)) hra1 hspBack hraEv
      hpcCp hntCp hnpCp hld1 hspCp
  have hblkOI' : CoreIoExec 3 (evalMegaBlock c3MnOutInitOps cZ imZ []).2.2.2
      (fun c im => c = cZ ∧ im = imZ) (fun c im => c = rOI.1 ∧ im = imOI) :=
    hblkOI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himOI ▸ h.2.1⟩)
  have hs1 := ((hblkPro.trans hexZ).trans
    (hblkOI'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexO
  have hs2 := ((hs1.trans (hblkPo.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkCP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  have hrun := ((hs2.trans (hjCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, cE, im1, ?_, hrun, hpcE, hntE, hnpE, hld1, h1E, h2E,
    fun w hspOut hdOut => ?_, hrd1⟩
  · simp only [commProj_append, show commProj (evalMegaBlock c3MnProSp c0 im0 []).2.2.2 =
      [] from rfl, show commProj (evalMegaBlock c3MnProBody cSp im0 []).2.2.2 = [] from rfl,
      hcmZ, show commProj (evalMegaBlock c3MnOutInitOps cZ imZ []).2.2.2 = [] from rfl,
      hcmO, show commProj (evalMegaBlock c3MnPostOps cO imO []).2.2.2 = [] from rfl,
      hcmR, show commProj (evalMegaBlock c3MnCopyPrep cR imR []).2.2.2 = [] from rfl,
      show commProj [(0x372#32, .pure)] = [] from rfl, hcmCp, hcmE, List.nil_append]
  · rw [hagCp w hdOut, hagR w (by lia), hagO w (by lia), hagPre w (by lia)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
