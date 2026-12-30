/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Dbl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.WnafInvMath

/-!
# Core 1 Sparse wNAF Encoder (`P256.Verify4Bio.Core1Wnaf`)

Exact `CoreIoExec 1` verification of `c1_wnaf_enc` (`0x054c` → `ret` at `0x0606`) in
`p256_verify_mega_c1.S`, proving exact agreement with `wnafEnc w u` from `WnafInvMath.lean`
and exact halfword encoding `(bitPos <<< 7) ||| (isNeg <<< 5) ||| ((absVal >>> 1) + baseIdx)`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Halfword Record Encoding & Pure Arithmetic Helpers -/

def wnafRecHw (baseIdx : Nat) (r : WnafRec) : BitVec 16 :=
  BitVec.ofNat 16
    ((r.bitPos <<< 7) ||| (if r.isNeg then 1 <<< 5 else 0) ||| ((r.absVal >>> 1) + baseIdx))

def readWnafHws (im : Imem) (base : W32) (n : Nat) : List (BitVec 16) :=
  List.ofFn (fun i : Fin n => imemReadHalf im (base + w32 (2 * i.val)))

theorem readWnafHws_length (im : Imem) (base : W32) (n : Nat) :
    (readWnafHws im base n).length = n := by
  simp [readWnafHws]

theorem readWnafHws_getElem (im : Imem) (base : W32) (n i : Nat) (hi : i < n) :
    (readWnafHws im base n)[i]'(by rw [readWnafHws_length]; exact hi) =
      imemReadHalf im (base + w32 (2 * i)) := by
  simp [readWnafHws]

theorem readWnafHws_eq_of_agreeOutside {im0 im1 : Imem} {base : W32} {n lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hb2 : base.toNat % 2 = 0)
    (hhi : base.toNat + 2 * n ≤ 0x1000)
    (hdisj : (base.toNat + 2 * n + 3) / 4 ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWnafHws im1 base n = readWnafHws im0 base n := by
  apply List.ext_getElem (by simp [readWnafHws_length])
  intro i hi1 _
  have hin : i < n := by simpa [readWnafHws_length] using hi1
  rw [readWnafHws_getElem _ _ _ _ hin, readWnafHws_getElem _ _ _ _ hin]
  have haN : (base + w32 (2 * i)).toNat = base.toNat + 2 * i :=
    w32_add_nat_eq base (2 * i) (by omega)
  have hex : ((base + w32 (2 * i)).extractLsb' 2 10).toNat = (base.toNat + 2 * i) / 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, haN, Nat.shiftRight_eq_div_pow]
    omega
  unfold imemReadHalf
  rw [hag _ (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))]

private theorem halfAddr_ne_of_lt {a b : W32} (ha2 : a.toNat % 2 = 0) (hb2 : b.toNat % 2 = 0)
    (haHi : a.toNat < 0x1000) (hbHi : b.toNat < 0x1000) (hne : a.toNat ≠ b.toNat) :
    a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 ∨ a.getLsbD 1 ≠ b.getLsbD 1 := by
  by_cases hq : a.toNat / 4 = b.toNat / 4
  · right
    intro heq
    have h1a : a.getLsbD 1 = decide (a.toNat % 4 / 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        Nat.and_comm, Nat.and_one_is_mod]
      have hmod : a.toNat / 2 % 2 = a.toNat % 4 / 2 := by omega
      have hlt : a.toNat % 4 / 2 < 2 := by omega
      rw [hmod]
      rcases h : a.toNat % 4 / 2 with _ | _ | k
      · rfl
      · rfl
      · omega
    have h1b : b.getLsbD 1 = decide (b.toNat % 4 / 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        Nat.and_comm, Nat.and_one_is_mod]
      have hmod : b.toNat / 2 % 2 = b.toNat % 4 / 2 := by omega
      have hlt : b.toNat % 4 / 2 < 2 := by omega
      rw [hmod]
      rcases h : b.toNat % 4 / 2 with _ | _ | k
      · rfl
      · rfl
      · omega
    rw [h1a, h1b] at heq
    have hma : a.toNat % 4 = 0 ∨ a.toNat % 4 = 2 := by omega
    have hmb : b.toNat % 4 = 0 ∨ b.toNat % 4 = 2 := by omega
    rcases hma with hma | hma <;> rcases hmb with hmb | hmb <;> simp [hma, hmb] at heq <;> omega
  · left
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
    omega

private theorem or_eq_zero_iff (a b : W32) : a ||| b = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     have := congrArg (fun x => x.getLsbD i) h
                     simp [BitVec.getLsbD_or] at this
                     simp [this])
  · rintro ⟨rfl, rfl⟩; rfl

private theorem foldl_or_eq_zero_iff (acc : W32) (ws : L32) :
    ws.foldl (· ||| ·) acc = 0#32 ↔ acc = 0#32 ∧ words32Nat ws = 0 := by
  induction ws generalizing acc with
  | nil => simp [words32Nat]
  | cons w tl ih =>
    simp only [List.foldl_cons, ih, or_eq_zero_iff, words32Nat_cons]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, htl⟩; exact ⟨rfl, by simp [htl]⟩
    · rintro ⟨rfl, hsum⟩
      have hw0 : w.toNat = 0 := by omega
      exact ⟨⟨rfl, BitVec.eq_of_toNat_eq hw0⟩, by omega⟩

private theorem add_carry_step (w c : W32) :
    let s := w + c
    let c' : W32 := if s.ult c then 1#32 else 0#32
    s.toNat + c'.toNat * 2 ^ 32 = w.toNat + c.toNat := by
  dsimp only
  rw [BitVec.toNat_add]
  by_cases h : w.toNat + c.toNat < 2 ^ 32
  · have hult : ((w + c).ult c) = false := by
      simp only [BitVec.ult, BitVec.toNat_add, Nat.mod_eq_of_lt h, decide_eq_false_iff_not]; omega
    rw [hult]; simp [Nat.mod_eq_of_lt h]
  · have hle : 2 ^ 32 ≤ w.toNat + c.toNat := by omega
    have hlt2 : w.toNat + c.toNat < 2 * 2 ^ 32 := by
      have := w.isLt; have := c.isLt; omega
    have hmod : (w.toNat + c.toNat) % 2 ^ 32 = w.toNat + c.toNat - 2 ^ 32 := by omega
    have hult : ((w + c).ult c) = true := by
      simp only [BitVec.ult, BitVec.toNat_add, hmod, decide_eq_true_eq]
      have := w.isLt; omega
    rw [hult]; simp [hmod]; omega

private theorem w32_shift_merge (lo hi : W32) (sh : Nat) (hsh1 : 1 ≤ sh) (hsh31 : sh ≤ 31) :
    let w := (lo.ushiftRight sh) ||| (hi <<< (32 - sh))
    w.toNat * 2 ^ sh + lo.toNat % 2 ^ sh = lo.toNat + (hi.toNat % 2 ^ sh) * 2 ^ 32 := by
  dsimp only
  have h1 : (lo.ushiftRight sh).toNat = lo.toNat / 2 ^ sh := by
    rw [show lo.ushiftRight sh = lo >>> sh from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< (32 - sh)).toNat = (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : 2 ^ 32 = 2 ^ sh * 2 ^ (32 - sh) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  have hloLt : lo.toNat / 2 ^ sh < 2 ^ (32 - sh) := by
    have hlo := lo.isLt
    have hpow : 2 ^ 32 = 2 ^ (32 - sh) * 2 ^ sh := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hlo)
  have hor : ((lo.ushiftRight sh) ||| (hi <<< (32 - sh))).toNat =
      lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh) := by
    rw [BitVec.toNat_or, h1, h2]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    by_cases hi32 : i < 32 - sh
    · have hmul : ((hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [show ¬ (32 - sh ≤ i) by omega]
      have hadd : (lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i =
          (lo.toNat / 2 ^ sh).testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hloLt]
        simp [hi32]
      rw [hmul, Bool.or_false, hadd]
    · have hlo0 : (lo.toNat / 2 ^ sh).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hloLt (Nat.pow_le_pow_right (by decide) (by
          omega)))
      have hadd : (lo.toNat / 2 ^ sh + (hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i =
          ((hi.toNat % 2 ^ sh) * 2 ^ (32 - sh)).testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hloLt]
        have hlt : ¬ i < 32 - sh := hi32
        simp only [hlt, ↓reduceIte]
        symm
        rw [Nat.testBit_two_pow_mul]
        simp [show 32 - sh ≤ i by omega]
      rw [hlo0, Bool.false_or, hadd]
  rw [hor, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hdiv := Nat.div_add_mod lo.toNat (2 ^ sh)
  rw [Nat.mul_comm] at hdiv
  omega

private theorem wnaf_hw_pack (bitPos baseIdx absVal : Nat) (isNeg : Bool)
    (hbp : bitPos ≤ 256) (habs : absVal < 32) (hbase : baseIdx + absVal / 2 < 32) :
    let a4 : W32 := (w32 bitPos <<< 7) ||| ((if isNeg then 1#32 else 0#32) <<< 5) |||
      ((w32 absVal).ushiftRight 1 + w32 baseIdx)
    a4.extractLsb' 0 16 = wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩ := by
  dsimp only [wnafRecHw]
  apply BitVec.eq_of_toNat_eq
  have h1 : (w32 bitPos <<< 7).toNat = bitPos <<< 7 := by
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have h2 : ((if isNeg then 1#32 else 0#32) <<< 5).toNat = if isNeg then 1 <<< 5 else 0 := by
    cases isNeg <;> decide
  have h3 : ((w32 absVal).ushiftRight 1 + w32 baseIdx).toNat = (absVal >>> 1) + baseIdx := by
    simp [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hlt16 : ((bitPos <<< 7) ||| (if isNeg then 1 <<< 5 else 0) |||
      ((absVal >>> 1) + baseIdx)) < 2 ^ 16 := by
    have ha : bitPos <<< 7 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
    have hb : (if isNeg then 1 <<< 5 else 0) < 2 ^ 16 := by cases isNeg <;> decide
    have hc : (absVal >>> 1) + baseIdx < 2 ^ 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow ha hb) hc
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_or, Nat.shiftRight_zero,
    h1, h2, h3, Nat.mod_eq_of_lt hlt16]

/-! ## 2. Certified Code Blocks & 3 Inner Loops of `c1_wnaf_enc` -/

private noncomputable def wnafProOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x54c, .sw .x1 .x2 548, 4), (0x550, .bin .add .x8 .x0 .x10, 2),
   (0x552, .bin .add .x9 .x0 .x12, 2), (0x554, .bin .add .x3 .x0 .x13, 2),
   (0x556, .imm .addi .x10 .x2 64, 2)]

private noncomputable def wnafPostCopyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x55a, .sw .x0 .x2 96, 2), (0x55c, .imm .addi .x4 .x0 0, 2),
   (0x55e, .imm .addi .x7 .x0 0, 2)]

private noncomputable def wnafZeroInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x560, .imm .addi .x10 .x2 64, 2), (0x562, .imm .addi .x13 .x0 0, 2),
   (0x564, .imm .addi .x14 .x0 9, 2)]

private noncomputable def wnafZeroBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x566, .lw .x15 .x10 0, 2), (0x568, .bin .or .x13 .x13 .x15, 2),
   (0x56a, .imm .addi .x10 .x10 4, 2), (0x56c, .imm .addi .x14 .x14 (-1), 2)]

private noncomputable def wnafParityOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x572, .lw .x13 .x2 64, 2), (0x574, .imm .andi .x14 .x13 1, 4)]

private noncomputable def wnafOddPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x57e, .imm .addi .x14 .x0 1, 2), (0x580, .bin .sll .x15 .x14 .x9, 4),
   (0x584, .imm .addi .x14 .x15 (-1), 4), (0x588, .bin .and .x13 .x13 .x14, 2),
   (0x58a, .imm .srli .x14 .x15 1, 4)]

private noncomputable def wnafAddInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x592, .bin .sub .x13 .x15 .x13, 4), (0x596, .imm .addi .x5 .x0 1, 2),
   (0x598, .imm .addi .x10 .x2 64, 2), (0x59a, .bin .add .x6 .x0 .x13, 2),
   (0x59c, .imm .addi .x14 .x0 9, 2)]

private noncomputable def wnafAddBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x59e, .lw .x15 .x10 0, 2), (0x5a0, .bin .add .x15 .x15 .x6, 2),
   (0x5a2, .bin .sltu .x6 .x15 .x6, 4), (0x5a6, .sw .x15 .x10 0, 2),
   (0x5a8, .imm .addi .x10 .x10 4, 2), (0x5aa, .imm .addi .x14 .x14 (-1), 2)]

private noncomputable def wnafPosOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5b0, .lw .x15 .x2 64, 2), (0x5b2, .bin .sub .x15 .x15 .x13, 2),
   (0x5b4, .sw .x15 .x2 64, 2), (0x5b6, .imm .addi .x5 .x0 0, 2)]

private noncomputable def wnafEmitAOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5b8, .imm .slli .x14 .x4 7, 4), (0x5bc, .imm .slli .x5 .x5 5, 2),
   (0x5be, .imm .srli .x13 .x13 1, 2), (0x5c0, .bin .add .x13 .x13 .x3, 2),
   (0x5c2, .bin .or .x14 .x14 .x5, 4), (0x5c6, .bin .or .x14 .x14 .x13, 2)]

private noncomputable def wnafEmitBOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5c8, .sh .x14 .x8 0, 4), (0x5cc, .imm .addi .x8 .x8 2, 2),
   (0x5ce, .imm .addi .x7 .x7 1, 2), (0x5d0, .bin .add .x14 .x0 .x9, 2)]

private noncomputable def wnafShInitOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5d2, .bin .add .x4 .x4 .x14, 2), (0x5d4, .imm .addi .x15 .x0 32, 4),
   (0x5d8, .bin .sub .x15 .x15 .x14, 2), (0x5da, .imm .addi .x10 .x2 64, 2),
   (0x5dc, .imm .addi .x5 .x0 8, 2)]

private noncomputable def wnafShBodyOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5de, .lw .x11 .x10 0, 2), (0x5e0, .lw .x12 .x10 4, 2),
   (0x5e2, .bin .srl .x11 .x11 .x14, 4), (0x5e6, .bin .sll .x12 .x12 .x15, 4),
   (0x5ea, .bin .or .x11 .x11 .x12, 2), (0x5ec, .sw .x11 .x10 0, 2),
   (0x5ee, .imm .addi .x10 .x10 4, 2), (0x5f0, .imm .addi .x5 .x5 (-1), 2)]

private noncomputable def wnafShTailOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x5f6, .lw .x11 .x2 96, 2), (0x5f8, .bin .srl .x11 .x11 .x14, 4),
   (0x5fc, .sw .x11 .x2 96, 2)]

private noncomputable def wnafEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x600, .bin .add .x10 .x0 .x7, 2), (0x602, .lw .x1 .x2 548, 4)]

private theorem cert_wnafPro : decodeMegaBlock 1 0x54c 5 = some wnafProOps := by decide
private theorem cert_wnafCopyJ : checkJalAt 1 0x558 .x1 (0x4b8 - 0x558) 2 = true := by decide
private theorem cert_wnafPostCopy : decodeMegaBlock 1 0x55a 3 = some wnafPostCopyOps := by decide
private theorem cert_wnafZeroInit : decodeMegaBlock 1 0x560 3 = some wnafZeroInitOps := by decide
private theorem cert_wnafZeroBody : decodeMegaBlock 1 0x566 4 = some wnafZeroBodyOps := by decide
private theorem cert_wnafZeroBr : checkBranchAt 1 0x56e 1 .x14 .x0 (-8) 2 = true := by decide
private theorem cert_wnafExitBr : checkBranchAt 1 0x570 0 .x13 .x0 144 2 = true := by decide
private theorem cert_wnafParity : decodeMegaBlock 1 0x572 2 = some wnafParityOps := by decide
private theorem cert_wnafOddBr : checkBranchAt 1 0x578 1 .x14 .x0 6 2 = true := by decide
private theorem cert_wnafEvenSet :
    decodeMegaBlock 1 0x57a 1 = some [(0x57a, .imm .addi .x14 .x0 1, 2)] := by decide
private theorem cert_wnafEvenJ : checkJalAt 1 0x57c .x0 86 2 = true := by decide
private theorem cert_wnafOddPre : decodeMegaBlock 1 0x57e 5 = some wnafOddPreOps := by decide
private theorem cert_wnafPosBr : checkBranchAt 1 0x58e 4 .x13 .x14 34 4 = true := by decide
private theorem cert_wnafAddInit : decodeMegaBlock 1 0x592 5 = some wnafAddInitOps := by decide
private theorem cert_wnafAddBody : decodeMegaBlock 1 0x59e 6 = some wnafAddBodyOps := by decide
private theorem cert_wnafAddBr : checkBranchAt 1 0x5ac 1 .x14 .x0 (-14) 2 = true := by decide
private theorem cert_wnafAddJ : checkJalAt 1 0x5ae .x0 10 2 = true := by decide
private theorem cert_wnafPos : decodeMegaBlock 1 0x5b0 4 = some wnafPosOps := by decide
private theorem cert_wnafEmitA : decodeMegaBlock 1 0x5b8 6 = some wnafEmitAOps := by decide
private theorem cert_wnafEmitB : decodeMegaBlock 1 0x5c8 4 = some wnafEmitBOps := by decide
private theorem cert_wnafShInit : decodeMegaBlock 1 0x5d2 5 = some wnafShInitOps := by decide
private theorem cert_wnafShBody : decodeMegaBlock 1 0x5de 8 = some wnafShBodyOps := by decide
private theorem cert_wnafShBr : checkBranchAt 1 0x5f2 1 .x5 .x0 (-20) 4 = true := by decide
private theorem cert_wnafShTail : decodeMegaBlock 1 0x5f6 3 = some wnafShTailOps := by decide
private theorem cert_wnafLoopJ : checkJalAt 1 0x5fe .x0 (-158) 2 = true := by decide
private theorem cert_wnafEpi : decodeMegaBlock 1 0x600 2 = some wnafEpiOps := by decide
private theorem cert_wnafRet : checkJalrAt 1 0x606 .x1 = true := by decide

private theorem getSReg_x0_w (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem w32_add_neg1 (m : Nat) :
    w32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 m := by
  have h : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem wnaf_zero_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (c0 : CSt) (im0 : Imem) (ptr acc : W32) (ws : L32) (hwsL : ws.length = k)
    (hptr4 : ptr.toNat % 4 = 0) (hptrHi : ptr.toNat + 4 * k ≤ 0x1000)
    (hrd : readWords im0 ptr k = ws)
    (hpc : c0.pc = 0x566#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h10 : getSReg c0 .x10 = ptr) (h13 : getSReg c0 .x13 = acc) (h14 : getSReg c0 .x14 = w32 k) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x570#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x13 = ws.foldl (· ||| ·) acc ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 ptr acc ws with
  | zero => omega
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw13 : isWritableSReg .x13 = true := by decide
    have hw14 : isWritableSReg .x14 = true := by decide
    have hw15 : isWritableSReg .x15 = true := by decide
    have hloc : isLocalWordAddr ptr := ⟨by omega, hptr4⟩
    have hsp := readWords_cons im0 ptr m (by omega)
    rw [hrd] at hsp
    injection hsp with hwEq htlRd
    have hpre : MegaBlockPre 1 wnafZeroBodyOps c0 im0 [] := by
      simp only [wnafZeroBodyOps, MegaBlockPre, MegaMiniPre, h10,
        i64w (0 : Int64) 0#32, BitVec.add_zero]
      exact ⟨hloc, trivial, trivial, trivial, trivial⟩
    let rB := evalMegaBlock wnafZeroBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 1 4 0x566 wnafZeroBodyOps cert_wnafZeroBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    have hpcB : rB.1.pc = 0x56e#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h10B : getSReg rB.1 .x10 = ptr + 4#32 := by
      simp only [rB, wnafZeroBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h10, i64w (4 : Int64) 4#32]
    have h13B : getSReg rB.1 .x13 = acc ||| w := by
      simp only [rB, wnafZeroBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h10, h13, i64w (0 : Int64) 0#32,
        BitVec.add_zero, hwEq]
    have h14B : getSReg rB.1 .x14 = w32 m := by
      simp only [rB, wnafZeroBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h14, w32_add_neg1]
    have hfrB : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg rB.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
      simp only [rB, wnafZeroBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, h1, h2, h3, h4, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 1 0x56e 1 .x14 .x0 (-8) 2 0x566#32 0x570#32
      cert_wnafZeroBr (by decide) (by decide) (by decide) rB.1 im0 hpcB hntB hnpB hld
    have hcmB : commProj rB.2.2.2 = [] := rfl
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg rB.1 .x14) (getSReg rB.1 .x0) = false := by
          rw [h14B, show getSReg rB.1 .x0 = 0#32 from rfl]; rfl
        have hbr' : CoreIoExec 1 [(0x56e#32, .pure)] (fun c im => c = rB.1 ∧ im = im0)
            (fun c im => c = { rB.1 with pc := 0x570#32 } ∧ im = im0 ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
          simpa [hc0] using hbr
        refine ⟨_, { rB.1 with pc := 0x570#32 }, ?_,
          hblk.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          rfl, hntB, hnpB, by rw [getSReg_with_pc, h13B]; rfl,
          fun reg h1 h2 h3 h4 => (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4)⟩
        rw [commProj_append, show commProj (evalMegaBlock wnafZeroBodyOps c0 im0 []).2.2.2 =
          [] from rfl]
        rfl
    | succ m' =>
      have hc1 : branchCond 1 (getSReg rB.1 .x14) (getSReg rB.1 .x0) = true := by
        rw [h14B, show getSReg rB.1 .x0 = 0#32 from rfl]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        simpa [branchCond] using hne
      let cN := { rB.1 with pc := 0x566#32 }
      have hbr' : CoreIoExec 1 [(0x56e#32, .pure)] (fun c im => c = rB.1 ∧ im = im0)
          (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc1, cN] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by omega)
      obtain ⟨trT, cEnd, hcmT, hexT, hpcE, hntE, hnpE, h13E, hfrE⟩ :=
        ih (by omega) (by omega) cN (ptr + 4#32) (acc ||| w) tl (by simpa using hwsL)
          (by omega) (by omega) htlRd.symm rfl hntB hnpB
          (by rw [getSReg_with_pc]; exact h10B) (by rw [getSReg_with_pc]; exact h13B)
          (by rw [getSReg_with_pc]; exact h14B)
      refine ⟨_, cEnd, ?_,
        (hblk.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcE, hntE, hnpE, h13E, fun reg h1 h2 h3 h4 =>
          (hfrE reg h1 h2 h3 h4).trans ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4))⟩
      rw [commProj_append, commProj_append,
        show commProj (evalMegaBlock wnafZeroBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
      rfl

private theorem wnaf_add_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (c0 : CSt) (im0 : Imem) (ptr carry : W32) (ws : L32) (hwsL : ws.length = k)
    (hptrLo : megaImageBytes 1 ≤ ptr.toNat) (hptr4 : ptr.toNat % 4 = 0)
    (hptrHi : ptr.toNat + 4 * k ≤ 0x1000) (hrd : readWords im0 ptr k = ws)
    (hpc : c0.pc = 0x59e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h10 : getSReg c0 .x10 = ptr) (h6 : getSReg c0 .x6 = carry) (h14 : getSReg c0 .x14 = w32 k) :
    ∃ tr c1 im1 ws1, ∃ cOut : W32,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x5ae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      ws1.length = k ∧ readWords im1 ptr k = ws1 ∧
      imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + k) ∧
      words32Nat ws1 + cOut.toNat * 2 ^ (32 * k) = words32Nat ws + carry.toNat ∧
      ∀ reg, reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 im0 ptr carry ws with
  | zero => omega
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hw6 : isWritableSReg .x6 = true := by decide
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw14 : isWritableSReg .x14 = true := by decide
    have hw15 : isWritableSReg .x15 = true := by decide
    have hstk : isMegaStackWordAddr 1 ptr := ⟨hptrLo, by omega, hptr4⟩
    have hsp := readWords_cons im0 ptr m (by omega)
    rw [hrd] at hsp
    injection hsp with hwEq htlRd
    have hpre : MegaBlockPre 1 wnafAddBodyOps c0 im0 [] := by
      simp only [wnafAddBodyOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        h10, i64w (0 : Int64) 0#32, BitVec.add_zero]
      exact ⟨isMegaStackWordAddr_local hstk, trivial, trivial, hstk, trivial, trivial, trivial⟩
    let rB := evalMegaBlock wnafAddBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 1 6 0x59e wnafAddBodyOps cert_wnafAddBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    let w' := w + carry
    let c' : W32 := if w'.ult carry then 1#32 else 0#32
    let imB := im0.writeWord (ptr.extractLsb' 2 10) w'
    have himB : rB.2.1 = imB := by
      simp only [rB, wnafAddBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        h10, h6, i64w (0 : Int64) 0#32, BitVec.add_zero, hwEq, w', imB]
    have hldB : MegaImemLoaded 1 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hpcB : rB.1.pc = 0x5ac#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h6B : getSReg rB.1 .x6 = c' := by
      simp only [rB, wnafAddBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h10, h6, i64w (0 : Int64) 0#32,
        BitVec.add_zero, hwEq, w', c']
    have h10B : getSReg rB.1 .x10 = ptr + 4#32 := by
      simp only [rB, wnafAddBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h10, i64w (4 : Int64) 4#32]
    have h14B : getSReg rB.1 .x14 = w32 m := by
      simp only [rB, wnafAddBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h14, w32_add_neg1]
    have hfrB : ∀ reg, reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg rB.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
      simp only [rB, wnafAddBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw14,
        getSReg_setSReg_ite _ hw15, h1, h2, h3, h4, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 1 0x5ac 1 .x14 .x0 (-14) 2 0x59e#32 0x5ae#32
      cert_wnafAddBr (by decide) (by decide) (by decide) rB.1 imB hpcB hntB hnpB hldB
    have hcmB : commProj rB.2.2.2 = [] := rfl
    have hstepA := add_carry_step w carry
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg rB.1 .x14) (getSReg rB.1 .x0) = false := by
          rw [h14B, show getSReg rB.1 .x0 = 0#32 from rfl]; rfl
        have hbr' : CoreIoExec 1 [(0x5ac#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
            (fun c im => c = { rB.1 with pc := 0x5ae#32 } ∧ im = imB ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
          simpa [hc0] using hbr
        have hblk' : CoreIoExec 1 (evalMegaBlock wnafAddBodyOps c0 im0 []).2.2.2
            (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = imB) :=
          hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himB ▸ h.2.1⟩)
        refine ⟨_, { rB.1 with pc := 0x5ae#32 }, imB, [w'], c', ?_,
          hblk'.trans hbr',
          rfl, hntB, hnpB, hldB, rfl, ?_, hagB, ?_,
          fun reg h1 h2 h3 h4 => (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4)⟩
        · rw [commProj_append, show commProj (evalMegaBlock wnafAddBodyOps c0 im0 []).2.2.2 =
            [] from rfl]
          rfl
        · rw [readWords_cons imB ptr 0 (by omega)]; simp [readWords, imB,
            WordMem.readWord_writeWord_same]
        · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
          exact hstepA
    | succ m' =>
      have hc1 : branchCond 1 (getSReg rB.1 .x14) (getSReg rB.1 .x0) = true := by
        rw [h14B, show getSReg rB.1 .x0 = 0#32 from rfl]
        have hne : w32 (m' + 1) ≠ 0#32 := by
          intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        simpa [branchCond] using hne
      let cN := { rB.1 with pc := 0x59e#32 }
      have hbr' : CoreIoExec 1 [(0x5ac#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
          (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hc1, cN] using hbr
      have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by omega)
      have htlRdB : readWords imB (ptr + 4#32) (m' + 1) = tl := by
        rw [htlRd]
        exact readWords_eq_of_agreeOutside hagB (by rw [hp4N]; omega) (by rw [hp4N]; omega)
          (Or.inr (by rw [hp4N]; omega))
      obtain ⟨trT, cEnd, imEnd, wsT, cOut, hcmT, hexT, hpcE, hntE, hnpE, hldE, hwsTL, hrdT,
          hagT, hmathT, hfrE⟩ :=
        ih (by omega) (by omega) cN imB (ptr + 4#32) c' tl (by simpa using hwsL)
          (by omega) (by omega) (by omega) htlRdB rfl hntB hnpB hldB
          (by rw [getSReg_with_pc]; exact h10B) (by rw [getSReg_with_pc]; exact h6B)
          (by rw [getSReg_with_pc]; exact h14B)
      have hagAll : imemAgreeOutside im0 imEnd (ptr.toNat / 4) (ptr.toNat / 4 + (m' + 2)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hagB (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hagT (by omega) (by omega))
      have hrdAll : readWords imEnd ptr (m' + 2) = w' :: wsT := by
        rw [readWords_cons imEnd ptr (m' + 1) (by omega), hrdT,
          hagT _ (Or.inl (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow, hp4N]; omega))]
        simp [imB, WordMem.readWord_writeWord_same]
      have hblk' : CoreIoExec 1 (evalMegaBlock wnafAddBodyOps c0 im0 []).2.2.2
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = imB) :=
        hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himB ▸ h.2.1⟩)
      refine ⟨_, cEnd, imEnd, w' :: wsT, cOut, ?_,
        (hblk'.trans hbr').trans
          (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcE, hntE, hnpE, hldE, by simp [hwsTL], hrdAll, hagAll, ?_,
        fun reg h1 h2 h3 h4 =>
          (hfrE reg h1 h2 h3 h4).trans ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4))⟩
      · rw [commProj_append, commProj_append,
          show commProj (evalMegaBlock wnafAddBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
        rfl
      · rw [words32Nat_cons, words32Nat_cons,
          show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
        have hmul := congrArg (2 ^ 32 * ·) hmathT
        rw [Nat.mul_add (2 ^ 32), Nat.mul_add (2 ^ 32)] at hmul
        have hassoc : cOut.toNat * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
            2 ^ 32 * (cOut.toNat * 2 ^ (32 * (m' + 1))) := Nat.mul_left_comm ..
        have hcarry : 2 ^ 32 * c'.toNat = c'.toNat * 2 ^ 32 := Nat.mul_comm ..
        rw [hassoc, Nat.add_assoc (w'.toNat), hmul, hcarry]
        dsimp only [w', c'] at hstepA ⊢
        omega

private theorem wnaf_sh_loop_exec (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (sh : Nat)
    (hsh1 : 1 ≤ sh) (hsh31 : sh ≤ 31)
    (c0 : CSt) (im0 : Imem) (ptr : W32) (ws : L32) (wNext : W32) (hwsL : ws.length = k)
    (hptrLo : megaImageBytes 1 ≤ ptr.toNat) (hptr4 : ptr.toNat % 4 = 0)
    (hptrHi : ptr.toNat + 4 * (k + 1) ≤ 0x1000)
    (hrd : readWords im0 ptr (k + 1) = ws ++ [wNext])
    (hpc : c0.pc = 0x5de#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0)
    (h5 : getSReg c0 .x5 = w32 k) (h10 : getSReg c0 .x10 = ptr)
    (h14 : getSReg c0 .x14 = w32 sh) (h15 : getSReg c0 .x15 = w32 (32 - sh)) :
    ∃ tr c1 im1 ws1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x5f6#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      ws1.length = k ∧ readWords im1 ptr k = ws1 ∧
      imemAgreeOutside im0 im1 (ptr.toNat / 4) (ptr.toNat / 4 + k) ∧
      words32Nat ws1 * 2 ^ sh + (words32Nat ws) % 2 ^ sh =
        words32Nat ws + (wNext.toNat % 2 ^ sh) * 2 ^ (32 * k) ∧
      ∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        getSReg c1 reg = getSReg c0 reg := by
  induction k generalizing c0 im0 ptr ws with
  | zero => omega
  | succ m ih =>
    rcases ws with _ | ⟨w, tl⟩
    · simp at hwsL
    have hw5 : isWritableSReg .x5 = true := by decide
    have hw10 : isWritableSReg .x10 = true := by decide
    have hw11 : isWritableSReg .x11 = true := by decide
    have hw12 : isWritableSReg .x12 = true := by decide
    have hstk : isMegaStackWordAddr 1 ptr := ⟨hptrLo, by omega, hptr4⟩
    have hloc4 : isLocalWordAddr (ptr + 4#32) := addr_off_local ptr 4 (by omega) hptr4 (by decide)
    have hsp1 := readWords_cons im0 ptr (m + 1) (by omega)
    rw [hrd] at hsp1
    simp only [List.cons_append] at hsp1
    injection hsp1 with hw0Eq htlAll
    have hsp2 := readWords_cons im0 (ptr + 4#32) m (by rw [w32_add_nat_eq ptr 4 (by omega)]; omega)
    rw [← htlAll] at hsp2
    let w1 : W32 := match tl with | [] => wNext | u :: _ => u
    have hw1Eq : im0.readWord ((ptr + 4#32).extractLsb' 2 10) = w1 := by
      cases tl with
      | nil => simp only [List.nil_append] at hsp2; injection hsp2 with h _; exact h.symm
      | cons u _ => simp only [List.cons_append] at hsp2; injection hsp2 with h _; exact h.symm
    have hpre : MegaBlockPre 1 wnafShBodyOps c0 im0 [] := by
      simp only [wnafShBodyOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        h10, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.add_zero]
      exact ⟨isMegaStackWordAddr_local hstk, hloc4, trivial, trivial, trivial, hstk, trivial,
        trivial, trivial⟩
    let rB := evalMegaBlock wnafShBodyOps c0 im0 []
    have hblk := coreIoExec_of_megaBlock 1 8 0x5de wnafShBodyOps cert_wnafShBody
      c0 im0 [] hpc hnt hnp hld hpre
    dsimp only at hblk
    let w' : W32 := (w.ushiftRight sh) ||| (w1 <<< (32 - sh))
    let imB := im0.writeWord (ptr.extractLsb' 2 10) w'
    have hshMod : (w32 sh).toNat % 32 = sh := by simp [BitVec.toNat_ofNat]; omega
    have h32mMod : (w32 (32 - sh)).toNat % 32 = 32 - sh := by simp [BitVec.toNat_ofNat]; omega
    have himB : rB.2.1 = imB := by
      simp only [rB, wnafShBodyOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        h10, h14, h15, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.add_zero,
        hw0Eq, hw1Eq, hshMod, h32mMod, w', imB]
    have hldB : MegaImemLoaded 1 imB := megaImemLoaded_writeWord_stack hld hstk
    have hagB : imemAgreeOutside im0 imB (ptr.toNat / 4) (ptr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    have hpcB : rB.1.pc = 0x5f2#32 := by rw [evalMegaBlock_pc, hpc]; decide
    have hntB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have h5B : getSReg rB.1 .x5 = w32 m := by
      simp only [rB, wnafShBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, h5, w32_add_neg1]
    have h10B : getSReg rB.1 .x10 = ptr + 4#32 := by
      simp only [rB, wnafShBodyOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, h10, i64w (4 : Int64) 4#32]
    have hfrB : ∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
        getSReg rB.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
      simp only [rB, wnafShBodyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, h1, h2, h3, h4, ↓reduceIte]
    have hbr := coreIoExec_branch_tgt 1 0x5f2 1 .x5 .x0 (-20) 4 0x5de#32 0x5f6#32
      cert_wnafShBr (by decide) (by decide) (by decide) rB.1 imB hpcB hntB hnpB hldB
    have hcmB : commProj rB.2.2.2 = [] := rfl
    have hmg := w32_shift_merge w w1 sh hsh1 hsh31
    dsimp only at hmg
    cases m with
    | zero =>
      cases tl with
      | cons _ _ => simp at hwsL
      | nil =>
        have hc0 : branchCond 1 (getSReg rB.1 .x5) (getSReg rB.1 .x0) = false := by
          rw [h5B, show getSReg rB.1 .x0 = 0#32 from rfl]; rfl
        have hbr' : CoreIoExec 1 [(0x5f2#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
            (fun c im => c = { rB.1 with pc := 0x5f6#32 } ∧ im = imB ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
          simpa [hc0] using hbr
        have hblk' : CoreIoExec 1 (evalMegaBlock wnafShBodyOps c0 im0 []).2.2.2
            (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = imB) :=
          hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himB ▸ h.2.1⟩)
        refine ⟨_, { rB.1 with pc := 0x5f6#32 }, imB, [w'], ?_,
          hblk'.trans hbr',
          rfl, hntB, hnpB, hldB, rfl, ?_, hagB, ?_,
          fun reg h1 h2 h3 h4 => (getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4)⟩
        · rw [commProj_append, show commProj (evalMegaBlock wnafShBodyOps c0 im0 []).2.2.2 =
            [] from rfl]
          rfl
        · rw [readWords_cons imB ptr 0 (by omega)]; simp [readWords, imB,
            WordMem.readWord_writeWord_same]
        · simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
          exact hmg
    | succ m' =>
      cases tl with
      | nil => simp at hwsL
      | cons u tl' =>
        have hc1 : branchCond 1 (getSReg rB.1 .x5) (getSReg rB.1 .x0) = true := by
          rw [h5B, show getSReg rB.1 .x0 = 0#32 from rfl]
          have hne : w32 (m' + 1) ≠ 0#32 := by
            intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
          simpa [branchCond] using hne
        let cN := { rB.1 with pc := 0x5de#32 }
        have hbr' : CoreIoExec 1 [(0x5f2#32, .pure)] (fun c im => c = rB.1 ∧ im = imB)
            (fun c im => c = cN ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hc1, cN] using hbr
        have hp4N : (ptr + 4#32).toNat = ptr.toNat + 4 := w32_add_nat_eq ptr 4 (by omega)
        have htlRdB : readWords imB (ptr + 4#32) (m' + 2) = (u :: tl') ++ [wNext] := by
          rw [← htlAll.symm]
          exact readWords_eq_of_agreeOutside hagB (by rw [hp4N]; omega) (by rw [hp4N]; omega)
            (Or.inr (by rw [hp4N]; omega))
        obtain ⟨trT, cEnd, imEnd, wsT, hcmT, hexT, hpcE, hntE, hnpE, hldE, hwsTL, hrdT,
            hagT, hmathT, hfrE⟩ :=
          ih (by omega) (by omega) cN imB (ptr + 4#32) (u :: tl') (by simpa using hwsL)
            (by omega) (by omega) (by omega) htlRdB rfl hntB hnpB hldB
            (by rw [getSReg_with_pc]; exact h5B) (by rw [getSReg_with_pc]; exact h10B)
            (by rw [getSReg_with_pc,
              hfrB .x14 (by decide) (by decide) (by decide) (by decide)]; exact h14)
            (by rw [getSReg_with_pc,
              hfrB .x15 (by decide) (by decide) (by decide) (by decide)]; exact h15)
        have hagAll : imemAgreeOutside im0 imEnd (ptr.toNat / 4) (ptr.toNat / 4 + (m' + 2)) :=
          imemAgreeOutside_trans
            (imemAgreeOutside_mono hagB (Nat.le_refl _) (by omega))
            (imemAgreeOutside_mono hagT (by omega) (by omega))
        have hrdAll : readWords imEnd ptr (m' + 2) = w' :: wsT := by
          rw [readWords_cons imEnd ptr (m' + 1) (by omega), hrdT,
            hagT _ (Or.inl (by simp only [BitVec.extractLsb', BitVec.toNat_ofNat,
              Nat.shiftRight_eq_div_pow, hp4N]; omega))]
          simp [imB, WordMem.readWord_writeWord_same]
        have hmod32 : ∀ (a b : Nat), (a + 2 ^ 32 * b) % 2 ^ sh = a % 2 ^ sh := fun a b => by
          have hpow : 2 ^ 32 = 2 ^ (32 - sh) * 2 ^ sh := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, Nat.mul_right_comm, Nat.add_mul_mod_self_right]
        have hblk' : CoreIoExec 1 (evalMegaBlock wnafShBodyOps c0 im0 []).2.2.2
            (fun c im => c = c0 ∧ im = im0) (fun c im => c = rB.1 ∧ im = imB) :=
          hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himB ▸ h.2.1⟩)
        refine ⟨_, cEnd, imEnd, w' :: wsT, ?_,
          (hblk'.trans hbr').trans
            (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
          hpcE, hntE, hnpE, hldE, by simp [hwsTL], hrdAll, hagAll, ?_,
          fun reg h1 h2 h3 h4 =>
            (hfrE reg h1 h2 h3 h4).trans ((getSReg_with_pc ..).trans (hfrB reg h1 h2 h3 h4))⟩
        · rw [commProj_append, commProj_append,
            show commProj (evalMegaBlock wnafShBodyOps c0 im0 []).2.2.2 = [] from rfl, hcmT]
          rfl
        · rw [words32Nat_cons, words32Nat_cons, hmod32,
            show 32 * (m' + 1 + 1) = 32 + 32 * (m' + 1) by omega, Nat.pow_add]
          rw [show words32Nat (u :: tl') % 2 ^ sh = u.toNat % 2 ^ sh by
            rw [words32Nat_cons, hmod32]] at hmathT
          have hmul := congrArg (· * 2 ^ 32) hmathT
          have h1 : (w'.toNat + 2 ^ 32 * words32Nat wsT) * 2 ^ sh =
              w'.toNat * 2 ^ sh + words32Nat wsT * 2 ^ sh * 2 ^ 32 := by
            rw [Nat.add_mul, Nat.mul_comm (2 ^ 32), Nat.mul_right_comm]
          have h2 : (wNext.toNat % 2 ^ sh) * (2 ^ 32 * 2 ^ (32 * (m' + 1))) =
              (wNext.toNat % 2 ^ sh) * 2 ^ (32 * (m' + 1)) * 2 ^ 32 := by
            rw [Nat.mul_comm (2 ^ 32), ← Nat.mul_assoc]
          have h3 : (2 ^ 32 * words32Nat (u :: tl')) = words32Nat (u :: tl') * 2 ^ 32 :=
            Nat.mul_comm ..
          have hmg' : w'.toNat * 2 ^ sh + w.toNat % 2 ^ sh =
              w.toNat + u.toNat % 2 ^ sh * 2 ^ 32 := hmg
          rw [Nat.add_mul, Nat.add_mul] at hmul
          rw [h1, h2, h3]
          omega

/-! ## 3. Main `c1_wnaf_enc` Loop & Entrypoint Theorem (`0x054c` → `0x0606`) -/

private theorem wnaf_shift9_exec (sh : Nat) (hsh1 : 1 ≤ sh) (hsh31 : sh ≤ 31)
    (c0 : CSt) (im0 : Imem) (ws9 : L32) (bitPos : Nat) (hwsL : ws9.length = 9)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x5d2#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h4 : getSReg c0 .x4 = w32 bitPos) (h14 : getSReg c0 .x14 = w32 sh) :
    ∃ tr c1 im1 ws9',
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x560#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      ws9'.length = 9 ∧ readWords im1 (c1Slot 2) 9 = ws9' ∧
      words32Nat ws9' = words32Nat ws9 / 2 ^ sh ∧
      imemAgreeOutside im0 im1 896 905 ∧
      getSReg c1 .x4 = w32 (bitPos + sh) ∧
      ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x15 →
        getSReg c1 reg = getSReg c0 reg := by
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let rI := evalMegaBlock wnafShInitOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 1 5 0x5d2 wnafShInitOps cert_wnafShInit c0 im0 []
    hpc hnt hnp hld (by simp only [wnafShInitOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x5de#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h4I : getSReg rI.1 .x4 = w32 (bitPos + sh) := by
    have hadd : w32 bitPos + w32 sh = w32 (bitPos + sh) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    simp only [rI, wnafShInitOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h4, h14, hadd]
  have h5I : getSReg rI.1 .x5 = w32 8 := by
    simp only [rI, wnafShInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, ↓reduceIte, getSReg_x0_w]
    decide
  have h10I : getSReg rI.1 .x10 = c1Slot 2 := by
    simp only [rI, wnafShInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw4,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hsp]
    decide
  have h14I : getSReg rI.1 .x14 = w32 sh := by
    simp only [rI, wnafShInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h14]
  have h15I : getSReg rI.1 .x15 = w32 (32 - sh) := by
    have hsub : 32#32 - w32 sh = w32 (32 - sh) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat]; omega
    simp only [rI, wnafShInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h14,
      getSReg_x0_w, i64w (32 : Int64) 32#32, BitVec.zero_add, hsub]
  have hfrI : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x15 →
      getSReg rI.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
    simp only [rI, wnafShInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw15, h1, h2, h3, h4, ↓reduceIte]
  have hsp8 : ws9 = ws9.take 8 ++ [ws9[8]'(by omega)] := by
    apply List.ext_getElem (by simp [hwsL])
    intro i hi1 hi2
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (by simp [hwsL]; omega), List.getElem_take]
    · have hi8 : i = 8 := by omega
      subst hi8
      rw [List.getElem_append_right (by simp [hwsL])]
      simp [hwsL]
  let w8 := ws9[8]'(by omega)
  have hrdSplit : readWords im0 (c1Slot 2) 9 = ws9.take 8 ++ [w8] := hrd.trans hsp8
  obtain ⟨trL, cL, imL, ws8', hcmL, hexL, hpcL, hntL, hnpL, hldL, hws8L, hrd8L, hagL, hmathL,
    hfrL⟩ :=
    wnaf_sh_loop_exec 8 (by decide) (by decide) sh hsh1 hsh31 rI.1 im0 (c1Slot 2) (ws9.take 8) w8
      (by simp [hwsL]) (by decide) (by decide) (by decide) hrdSplit hpcI hntI hnpI hld
      h5I h10I h14I h15I
  have hspL : getSReg cL .x2 = c1Sp := by
    rw [hfrL .x2 (by decide) (by decide) (by decide) (by decide),
      hfrI .x2 (by decide) (by decide) (by decide) (by decide), hsp]
  have h14L : getSReg cL .x14 = w32 sh := by
    rw [hfrL .x14 (by decide) (by decide) (by decide) (by decide), h14I]
  have h96S : isMegaStackWordAddr 1 (c1Sp + 96#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hw8L : imL.readWord ((c1Sp + 96#32).extractLsb' 2 10) = w8 := by
    have h904 : ((c1Sp + 96#32).extractLsb' 2 10).toNat = 904 := by decide
    rw [hagL _ (Or.inr (by simp [c1Slot]; decide))]
    have h8g := readWords_getElem im0 (c1Slot 2) 9 8 (by decide) (by decide)
    have haddr : c1Slot 2 + w32 (4 * 8) = c1Sp + 96#32 := by decide
    rw [haddr] at h8g
    simpa [hrd] using h8g.symm
  let rT := evalMegaBlock wnafShTailOps cL imL []
  have hblkT := coreIoExec_of_megaBlock 1 3 0x5f6 wnafShTailOps cert_wnafShTail cL imL []
    hpcL hntL hnpL hldL
    (by simp only [wnafShTailOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspL, i64w (96 : Int64) 96#32]
        exact ⟨isMegaStackWordAddr_local h96S, trivial, h96S, trivial⟩)
  dsimp only at hblkT
  let w8' := w8.ushiftRight sh
  let imT := imL.writeWord ((c1Sp + 96#32).extractLsb' 2 10) w8'
  have hshMod : (w32 sh).toNat % 32 = sh := by simp [BitVec.toNat_ofNat]; omega
  have himT : rT.2.1 = imT := by
    simp only [rT, wnafShTailOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspL, h14L,
      i64w (96 : Int64) 96#32, hw8L, hshMod, w8', imT]
  have hldT : MegaImemLoaded 1 imT := megaImemLoaded_writeWord_stack hldL h96S
  have hpcT : rT.1.pc = 0x5fe#32 := by rw [evalMegaBlock_pc, hpcL]; decide
  have hntT : rT.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
  have hnpT : rT.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
  have hjmp := coreIoExec_jal_tgt 1 0x5fe .x0 (-158) 2 0x560#32 0x600#32 cert_wnafLoopJ
    (by decide) (by decide) (by decide) rT.1 imT hpcT hntT hnpT hldT
  have hagT : imemAgreeOutside imL imT 904 905 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 96#32) (by decide) (by decide) (by decide)
  have hagAll : imemAgreeOutside im0 imT 896 905 :=
    imemAgreeOutside_trans (imemAgreeOutside_mono hagL (by decide) (by decide))
      (imemAgreeOutside_mono hagT (by decide) (by decide))
  have hrdAll : readWords imT (c1Slot 2) 9 = ws8' ++ [w8'] := by
    rw [readWords_append imT (c1Slot 2) 8 1 (by decide)]
    have h8eq : readWords imT (c1Slot 2) 8 = ws8' := by
      rw [← hrd8L]
      exact readWords_eq_of_agreeOutside hagT (by decide) (by decide) (Or.inl (by decide))
    have h1eq : readWords imT (c1Slot 2 + 32#32) 1 = [w8'] := by
      rw [readWords_cons imT (c1Slot 2 + 32#32) 0 (by decide)]
      have haddr : c1Slot 2 + 32#32 = c1Sp + 96#32 := by decide
      simp [readWords, haddr, imT, WordMem.readWord_writeWord_same]
    rw [h8eq, h1eq]
  have hdivEq : words32Nat (ws8' ++ [w8']) = words32Nat ws9 / 2 ^ sh := by
    have h256 : 32 * 8 = 256 := rfl
    have hw8Sh : w8'.toNat * 2 ^ sh + w8.toNat % 2 ^ sh = w8.toNat := by
      dsimp only [w8']
      rw [show w8.ushiftRight sh = w8 >>> sh from rfl, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm]
      exact Nat.div_add_mod w8.toNat (2 ^ sh)
    have htot : words32Nat (ws8' ++ [w8']) * 2 ^ sh + words32Nat (ws9.take 8) % 2 ^ sh =
        words32Nat ws9 := by
      have hsp8W : words32Nat ws9 = words32Nat (ws9.take 8 ++ [w8]) := congrArg words32Nat hsp8
      rw [hsp8W, words32Nat_append, words32Nat_append, hws8L,
        show (ws9.take 8).length = 8 by simp [hwsL], h256]
      simp only [words32Nat_cons, words32Nat_nil, Nat.mul_zero, Nat.add_zero]
      rw [h256] at hmathL
      have h1 : (words32Nat ws8' + 2 ^ 256 * w8'.toNat) * 2 ^ sh =
          words32Nat ws8' * 2 ^ sh + (w8'.toNat * 2 ^ sh) * 2 ^ 256 := by
        rw [Nat.add_mul, Nat.mul_comm (2 ^ 256), Nat.mul_right_comm]
      have h2 := congrArg (· * 2 ^ 256) hw8Sh
      rw [Nat.add_mul] at h2
      omega
    have hltMod : words32Nat (ws9.take 8) % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos sh)
    have hq := congrArg (· / 2 ^ sh) htot
    rw [Nat.mul_comm _ (2 ^ sh), Nat.mul_add_div (Nat.two_pow_pos sh),
      Nat.div_eq_of_lt hltMod, Nat.add_zero] at hq
    exact hq
  have hblkT' : CoreIoExec 1 (evalMegaBlock wnafShTailOps cL imL []).2.2.2
      (fun c im => c = cL ∧ im = imL) (fun c im => c = rT.1 ∧ im = imT) :=
    hblkT.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himT ▸ h.2.1⟩)
  have hrun := ((hblkI.trans (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkT'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hjmp
  refine ⟨_, { setSReg rT.1 .x0 0x600#32 with pc := 0x560#32 }, imT, ws8' ++ [w8'], ?_,
    hrun, rfl, hntT, hnpT, hldT, by simp [hws8L], hrdAll, hdivEq, hagAll, ?_, ?_⟩
  · rw [commProj_append, commProj_append, commProj_append,
      show commProj (evalMegaBlock wnafShInitOps c0 im0 []).2.2.2 = [] from rfl, hcmL,
      show commProj (evalMegaBlock wnafShTailOps cL imL []).2.2.2 = [] from rfl]
    rfl
  · simp only [setSReg, getSReg_with_pc]
    have h4T : getSReg rT.1 .x4 = getSReg cL .x4 := by
      simp only [rT, wnafShTailOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte]
    rw [h4T, hfrL .x4 (by decide) (by decide) (by decide) (by decide), h4I]
  · intro reg hr4 hr5 hr10 hr11 hr12 hr15
    simp only [setSReg, getSReg_with_pc]
    have hregT : getSReg rT.1 reg = getSReg cL reg := by
      simp only [rT, wnafShTailOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw11, hr11, ↓reduceIte]
    rw [hregT, hfrL reg hr5 hr10 hr11 hr12, hfrI reg hr4 hr5 hr10 hr15]

private theorem wnaf_zero_exit_exec (c0 : CSt) (im0 : Imem) (ws9 : L32)
    (hwsL : ws9.length = 9) (hu0 : words32Nat ws9 = 0)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x560#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x600#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg c1 reg = getSReg c0 reg := by
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let rZI := evalMegaBlock wnafZeroInitOps c0 im0 []
  have hblkZI := coreIoExec_of_megaBlock 1 3 0x560 wnafZeroInitOps cert_wnafZeroInit
    c0 im0 [] hpc hnt hnp hld (by simp only [wnafZeroInitOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkZI
  have hpcZI : rZI.1.pc = 0x566#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntZI : rZI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpZI : rZI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h10ZI : getSReg rZI.1 .x10 = c1Slot 2 := by
    simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      reduceCtorEq, ↓reduceIte, hsp]; decide
  have h13ZI : getSReg rZI.1 .x13 = 0#32 := by
    simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      getSReg_x0_w]
    decide
  have h14ZI : getSReg rZI.1 .x14 = w32 9 := by
    simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, ↓reduceIte, getSReg_x0_w]
    decide
  have hfrZI : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 →
      getSReg rZI.1 reg = getSReg c0 reg := fun reg h1 h2 h3 => by
    simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      h1, h2, h3, ↓reduceIte]
  obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, h13Z, hfrZ⟩ :=
    wnaf_zero_loop_exec 9 (by decide) (by decide) rZI.1 im0 (c1Slot 2) 0#32 ws9 hwsL
      (by decide) (by decide) hrd hpcZI hntZI hnpZI hld h10ZI h13ZI h14ZI
  have h13Z0 : getSReg cZ .x13 = 0#32 := by
    rw [h13Z, foldl_or_eq_zero_iff]; exact ⟨rfl, hu0⟩
  have hbrExit := coreIoExec_branch_tgt 1 0x570 0 .x13 .x0 144 2 0x600#32 0x572#32
    cert_wnafExitBr (by decide) (by decide) (by decide) cZ im0 hpcZ hntZ hnpZ hld
  have hcE : branchCond 0 (getSReg cZ .x13) (getSReg cZ .x0) = true := by
    rw [h13Z0, show getSReg cZ .x0 = 0#32 from rfl]; rfl
  have hbrE' : CoreIoExec 1 [(0x570#32, .pure)] (fun c im => c = cZ ∧ im = im0)
      (fun c im => c = { cZ with pc := 0x600#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
    simpa [hcE] using hbrExit
  refine ⟨_, { cZ with pc := 0x600#32 }, ?_,
    (hblkZI.trans (hexZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hbrE'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    rfl, hntZ, hnpZ, fun reg h1 h2 h3 h4 =>
      (getSReg_with_pc ..).trans ((hfrZ reg h1 h2 h3 h4).trans (hfrZI reg h1 h2 h3))⟩
  rw [commProj_append, commProj_append,
    show commProj (evalMegaBlock wnafZeroInitOps c0 im0 []).2.2.2 = [] from rfl, hcmZ]
  rfl

private theorem readWnafHws_cons (im : Imem) (base : W32) (n : Nat)
    (_hhi : base.toNat + 2 * (n + 1) ≤ 0x1000) :
    readWnafHws im base (n + 1) =
      imemReadHalf im base :: readWnafHws im (base + 2#32) n := by
  apply List.ext_getElem
  · simp [readWnafHws_length]
  · intro i hi1 _
    have hin : i < n + 1 := by simpa [readWnafHws_length] using hi1
    rw [readWnafHws_getElem _ _ _ _ hin]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.getElem_cons_zero]
      have h0 : base + w32 0 = base := BitVec.add_zero base
      rw [h0]
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [readWnafHws_getElem _ _ _ _ (by omega)]
      have hadd : base + w32 (2 * (j + 1)) = base + 2#32 + w32 (2 * j) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hadd]

private theorem imemReadHalf_of_agreeOutside {im0 im1 : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) {a : W32}
    (haHi : a.toNat < 0x1000) (hdisj : a.toNat / 4 < lo ∨ hi ≤ a.toNat / 4) :
    imemReadHalf im1 a = imemReadHalf im0 a := by
  unfold imemReadHalf
  have hex : (a.extractLsb' 2 10).toNat = a.toNat / 4 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [hag _ (by omega)]

private theorem wnaf_emit_shift_exec (w baseIdx : Nat) (hw : w = 4 ∨ w = 6)
    (hbase : (w = 6 ∧ baseIdx = 0) ∨ (w = 4 ∧ baseIdx = 16))
    (bitPos cnt absVal : Nat) (isNeg : Bool)
    (cB : CSt) (imB : Imem) (outPtr : W32) (wsB : L32)
    (hbp : bitPos ≤ 256) (habsLt : absVal < 2 ^ (w - 1)) (_hcnt : cnt + 1 < 2 ^ 32)
    (houtLo : megaImageBytes 1 ≤ outPtr.toNat) (hout2 : outPtr.toNat % 2 = 0)
    (houtHi : outPtr.toNat + 2 ≤ 0x0fe0) (houtDisj : 905 * 4 ≤ outPtr.toNat)
    (hwsBL : wsB.length = 9) (hrdB : readWords imB (c1Slot 2) 9 = wsB)
    (hpcB : cB.pc = 0x5b8#32) (hntB : cB.trapped = false) (hnpB : cB.pendingWb = none)
    (hldB : MegaImemLoaded 1 imB) (hspB : getSReg cB .x2 = c1Sp)
    (h3B : getSReg cB .x3 = w32 baseIdx) (h4B : getSReg cB .x4 = w32 bitPos)
    (h5B : getSReg cB .x5 = if isNeg then 1#32 else 0#32)
    (h7B : getSReg cB .x7 = w32 cnt) (h8B : getSReg cB .x8 = outPtr)
    (h9B : getSReg cB .x9 = w32 w) (h13B : getSReg cB .x13 = w32 absVal) :
    ∃ tr cSh imSh ws9',
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = cB ∧ im = imB)
        (fun c im => c = cSh ∧ im = imSh ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cSh.pc = 0x560#32 ∧ cSh.trapped = false ∧ cSh.pendingWb = none ∧ MegaImemLoaded 1 imSh ∧
      ws9'.length = 9 ∧ readWords imSh (c1Slot 2) 9 = ws9' ∧
      words32Nat ws9' = words32Nat wsB / 2 ^ w ∧
      imemReadHalf imSh outPtr = wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩ ∧
      getSReg cSh .x2 = c1Sp ∧ getSReg cSh .x3 = w32 baseIdx ∧
      getSReg cSh .x4 = w32 (bitPos + w) ∧ getSReg cSh .x7 = w32 (cnt + 1) ∧
      getSReg cSh .x8 = outPtr + 2#32 ∧ getSReg cSh .x9 = w32 w ∧
      (∀ a : W32, a.toNat % 2 = 0 → a.toNat < 0x1000 →
        ¬ (896 ≤ a.toNat / 4 ∧ a.toNat / 4 < 905) → a.toNat ≠ outPtr.toNat →
        imemReadHalf imSh a = imemReadHalf imB a) ∧
      (∀ wIdx : BitVec 10, ¬ (896 ≤ wIdx.toNat ∧ wIdx.toNat < 905) →
        wIdx.toNat ≠ outPtr.toNat / 4 → imSh.readWord wIdx = imB.readWord wIdx) := by
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  let rEA := evalMegaBlock wnafEmitAOps cB imB []
  have hblkEA := coreIoExec_of_megaBlock 1 6 0x5b8 wnafEmitAOps cert_wnafEmitA
    cB imB [] hpcB hntB hnpB hldB (by simp only [wnafEmitAOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkEA
  have hpcEA : rEA.1.pc = 0x5c8#32 := by rw [evalMegaBlock_pc, hpcB]; decide
  have hntEA : rEA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntB
  have hnpEA : rEA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpB
  have h14EA : (getSReg rEA.1 .x14).extractLsb' 0 16 =
      wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩ := by
    have hval : getSReg rEA.1 .x14 =
        (w32 bitPos <<< 7) ||| ((if isNeg then 1#32 else 0#32) <<< 5) |||
        ((w32 absVal).ushiftRight 1 + w32 baseIdx) := by
      simp only [rEA, wnafEmitAOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        evalMegaBinOp, getSReg_with_pc, getSReg_setSReg_ite _ hw5,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        h3B, h4B, h5B, h13B, i64n (7 : Int64) 7, i64n (5 : Int64) 5, i64n (1 : Int64) 1]
    rw [hval]
    exact wnaf_hw_pack bitPos baseIdx absVal isNeg (by omega)
      (by rcases hw with rfl | rfl <;> omega)
      (by rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  have hfrEA : ∀ reg, reg ≠ .x5 → reg ≠ .x13 → reg ≠ .x14 →
      getSReg rEA.1 reg = getSReg cB reg := fun reg h1 h2 h3 => by
    simp only [rEA, wnafEmitAOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      h1, h2, h3, ↓reduceIte]
  have hshHalf : isMegaStackHalfAddr 1 outPtr := ⟨houtLo, by omega, hout2⟩
  let rEB := evalMegaBlock wnafEmitBOps rEA.1 imB []
  have hblkEB := coreIoExec_of_megaBlock 1 4 0x5c8 wnafEmitBOps cert_wnafEmitB
    rEA.1 imB [] hpcEA hntEA hnpEA hldB
    (by simp only [wnafEmitBOps, MegaBlockPre, MegaMiniPre,
      hfrEA .x8 (by decide) (by decide) (by decide), h8B,
      i64w (0 : Int64) 0#32, BitVec.add_zero]
        exact ⟨hshHalf, trivial, trivial, trivial, trivial⟩)
  dsimp only at hblkEB
  let hw0 := wnafRecHw baseIdx ⟨bitPos, isNeg, absVal⟩
  let imEB := imemWriteHalf imB outPtr hw0
  have hset16 : (getSReg rEA.1 .x14).setWidth 16 = hw0 := by
    dsimp only [hw0]
    rw [← h14EA]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have himEB : rEB.2.1 = imEB := by
    simp only [rEB, wnafEmitBOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      hfrEA .x8 (by decide) (by decide) (by decide), h8B,
      i64w (0 : Int64) 0#32, BitVec.add_zero, hset16, imEB]
  have hldEB : MegaImemLoaded 1 imEB := megaImemLoaded_writeHalf_stack hldB hshHalf
  have hagEB : imemAgreeOutside imB imEB (outPtr.toNat / 4) (outPtr.toNat / 4 + 1) :=
    imemAgreeOutside_writeHalf_addr (by omega) (by omega) (by omega)
  have hpcEB : rEB.1.pc = 0x5d2#32 := by rw [evalMegaBlock_pc, hpcEA]; decide
  have hntEB : rEB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntEA
  have hnpEB : rEB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpEA
  have h14EB : getSReg rEB.1 .x14 = w32 w := by
    simp only [rEB, wnafEmitBOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      show getSReg rEA.1 .x0 = 0#32 from rfl, BitVec.zero_add,
      hfrEA .x9 (by decide) (by decide) (by decide), h9B]
  have h8EB : getSReg rEB.1 .x8 = outPtr + 2#32 := by
    simp only [rEB, wnafEmitBOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      hfrEA .x8 (by decide) (by decide) (by decide), h8B, i64w (2 : Int64) 2#32]
  have h7EB : getSReg rEB.1 .x7 = w32 (cnt + 1) := by
    have h1 : w32 cnt + 1#32 = w32 (cnt + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    simp only [rEB, wnafEmitBOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw8,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
      hfrEA .x7 (by decide) (by decide) (by decide), h7B, i64w (1 : Int64) 1#32, h1]
  have hfrEB : ∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 →
      getSReg rEB.1 reg = getSReg cB reg := fun reg h1 h2 h3 h4 h5 => by
    have hstep : getSReg rEB.1 reg = getSReg rEA.1 reg := by
      simp only [rEB, wnafEmitBOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw8,
        getSReg_setSReg_ite _ hw14, h2, h3, h5, ↓reduceIte]
    exact hstep.trans (hfrEA reg h1 h4 h5)
  have hrdEB : readWords imEB (c1Slot 2) 9 = wsB := by
    rw [← hrdB]
    exact readWords_eq_of_agreeOutside hagEB (by decide) (by decide)
      (Or.inl (by simp only [c1Slot, BitVec.toNat_ofNat]; omega))
  obtain ⟨trSh, cSh, imSh, ws9', hcmSh, hexSh, hpcSh, hntSh, hnpSh, hldSh, hws9'L,
      hrdSh, hdivSh, hagSh, h4Sh, hfrSh⟩ :=
    wnaf_shift9_exec w (by omega) (by omega) rEB.1 imEB wsB bitPos hwsBL hrdEB hpcEB
      hntEB hnpEB hldEB
      (by rw [hfrEB .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hspB])
      (by rw [hfrEB .x4 (by decide) (by decide) (by decide) (by decide) (by decide), h4B]) h14EB
  have hblkEB' : CoreIoExec 1 (evalMegaBlock wnafEmitBOps rEA.1 imB []).2.2.2
      (fun c im => c = rEA.1 ∧ im = imB) (fun c im => c = rEB.1 ∧ im = imEB) :=
    hblkEB.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himEB ▸ h.2.1⟩)
  have hrun := (hblkEA.trans (hblkEB'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    hexSh
  refine ⟨_, cSh, imSh, ws9', ?_,
    hrun, hpcSh, hntSh, hnpSh, hldSh, hws9'L, hrdSh, hdivSh, ?_, ?_, ?_, h4Sh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [commProj_append, commProj_append,
      show commProj (evalMegaBlock wnafEmitAOps cB imB []).2.2.2 = [] from rfl,
      show commProj (evalMegaBlock wnafEmitBOps rEA.1 imB []).2.2.2 = [] from rfl, hcmSh]
    rfl
  · rw [imemReadHalf_of_agreeOutside hagSh (by omega) (Or.inr (by omega))]
    exact imemReadHalf_writeHalf_same imB outPtr hw0
  · rw [hfrSh .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfrEB .x2 (by decide) (by decide) (by decide) (by decide) (by decide), hspB]
  · rw [hfrSh .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfrEB .x3 (by decide) (by decide) (by decide) (by decide) (by decide), h3B]
  · rw [hfrSh .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7EB]
  · rw [hfrSh .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8EB]
  · rw [hfrSh .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfrEB .x9 (by decide) (by decide) (by decide) (by decide) (by decide), h9B]
  · intro a ha2 haHi haNotBuf haNe
    rw [imemReadHalf_of_agreeOutside hagSh haHi (by omega)]
    exact imemReadHalf_writeHalf_ne imB hw0 (halfAddr_ne_of_lt hout2 ha2 (by omega) haHi haNe.symm)
  · intro wIdx hNotBuf hNe
    rw [hagSh wIdx (by omega), hagEB wIdx (by omega)]

private theorem wnaf_odd_prep_exec (w n : Nat) (hw : w = 4 ∨ w = 6) (hn : n ≤ 256)
    (c0 : CSt) (im0 : Imem) (ws9 : L32) (w0 : W32) (wsTl : L32)
    (hwsCons : ws9 = w0 :: wsTl) (hwsL : ws9.length = 9)
    (huLe : words32Nat ws9 ≤ 2 ^ n) (hodd : words32Nat ws9 % 2 = 1)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x57e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h9 : getSReg c0 .x9 = w32 w) (h13 : getSReg c0 .x13 = w0) :
    let raw := words32Nat ws9 % 2 ^ w
    let isNeg := decide (¬ raw < 2 ^ (w - 1))
    let absVal := if raw < 2 ^ (w - 1) then raw else 2 ^ w - raw
    let uNew := if raw < 2 ^ (w - 1) then words32Nat ws9 - raw else words32Nat ws9 + (2 ^ w - raw)
    ∃ tr cB imB wsB,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cB ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cB.pc = 0x5b8#32 ∧ cB.trapped = false ∧ cB.pendingWb = none ∧ MegaImemLoaded 1 imB ∧
      wsB.length = 9 ∧ readWords imB (c1Slot 2) 9 = wsB ∧
      words32Nat wsB = uNew ∧
      imemAgreeOutside im0 imB 896 905 ∧
      absVal < 2 ^ (w - 1) ∧
      getSReg cB .x5 = (if isNeg then 1#32 else 0#32) ∧
      getSReg cB .x13 = w32 absVal ∧
      (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg cB reg = getSReg c0 reg) := by
  dsimp only
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  let rOP := evalMegaBlock wnafOddPreOps c0 im0 []
  have hblkOP := coreIoExec_of_megaBlock 1 5 0x57e wnafOddPreOps cert_wnafOddPre
    c0 im0 [] hpc hnt hnp hld (by simp only [wnafOddPreOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkOP
  have hpcOP : rOP.1.pc = 0x58e#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntOP : rOP.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpOP : rOP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h2w : (1#32 : W32) <<< ((w32 w).toNat % 32) = w32 (2 ^ w) := by
    rcases hw with rfl | rfl <;> decide
  have h2wm1 : w32 (2 ^ w) + (-1 : Int64).toBitVec.setWidth 32 = w32 (2 ^ w - 1) := by
    rcases hw with rfl | rfl <;> decide
  have hhalfW : (w32 (2 ^ w)).ushiftRight 1 = w32 (2 ^ (w - 1)) := by
    rcases hw with rfl | rfl <;> decide
  have hmodW : words32Nat ws9 % 2 ^ w = w0.toNat % 2 ^ w := by
    rw [hwsCons, words32Nat_cons]
    have hpow : 2 ^ 32 = 2 ^ (32 - w) * 2 ^ w := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, Nat.mul_right_comm, Nat.add_mul_mod_self_right]
  have hrawMod : (w0 &&& w32 (2 ^ w - 1)) = w32 (words32Nat ws9 % 2 ^ w) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,
      show (w32 (2 ^ w - 1)).toNat = 2 ^ w - 1 by rcases hw with rfl | rfl <;> decide,
      Nat.and_two_pow_sub_one_eq_mod, hmodW]
    have hlt : w0.toNat % 2 ^ w < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos w))
      (by rcases hw with rfl | rfl <;> decide)
    simp [Nat.mod_eq_of_lt hlt]
  have h13OP : getSReg rOP.1 .x13 = w32 (words32Nat ws9 % 2 ^ w) := by
    simp only [rOP, wnafOddPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, h13, h9,
      i64w (1 : Int64) 1#32, BitVec.zero_add, h2w, h2wm1, hrawMod]
  have h14OP : getSReg rOP.1 .x14 = w32 (2 ^ (w - 1)) := by
    simp only [rOP, wnafOddPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, h9,
      i64w (1 : Int64) 1#32, i64n (1 : Int64) 1, BitVec.zero_add, h2w, hhalfW]
  have h15OP : getSReg rOP.1 .x15 = w32 (2 ^ w) := by
    simp only [rOP, wnafOddPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, h9, i64w (1 : Int64) 1#32, BitVec.zero_add, h2w]
  have hfrOP : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      getSReg rOP.1 reg = getSReg c0 reg := fun reg h1 h2 h3 => by
    simp only [rOP, wnafOddPreOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      h1, h2, h3, ↓reduceIte]
  have hbrPos := coreIoExec_branch_tgt 1 0x58e 4 .x13 .x14 34 4 0x5b0#32 0x592#32
    cert_wnafPosBr (by decide) (by decide) (by decide) rOP.1 im0 hpcOP hntOP hnpOP hld
  have hrawLt2w : words32Nat ws9 % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have h2wLt32 : 2 ^ w < 2 ^ 32 := by rcases hw with rfl | rfl <;> decide
  have hrawToNat : (w32 (words32Nat ws9 % 2 ^ w)).toNat = words32Nat ws9 % 2 ^ w := by
    simp [Nat.mod_eq_of_lt (Nat.lt_trans hrawLt2w h2wLt32)]
  have hhalfToNat : (w32 (2 ^ (w - 1))).toNat = 2 ^ (w - 1) := by
    rcases hw with rfl | rfl <;> decide
  have hcondPos : branchCond 4 (getSReg rOP.1 .x13) (getSReg rOP.1 .x14) =
      decide (words32Nat ws9 % 2 ^ w < 2 ^ (w - 1)) := by
    rw [h13OP, h14OP]
    simp [branchCond, BitVec.ult, hrawToNat, hhalfToNat]
  by_cases hpos : words32Nat ws9 % 2 ^ w < 2 ^ (w - 1)
  · simp only [hpos, not_true_eq_false, decide_false, ↓reduceIte]
    have hcPos : branchCond 4 (getSReg rOP.1 .x13) (getSReg rOP.1 .x14) = true := by
      rw [hcondPos, decide_eq_true hpos]
    let cPos0 := { rOP.1 with pc := 0x5b0#32 }
    have hbrP' : CoreIoExec 1 [(0x58e#32, .pure)] (fun c im => c = rOP.1 ∧ im = im0)
        (fun c im => c = cPos0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcPos, cPos0] using hbrPos
    have hloc64 : isLocalWordAddr (c1Sp + 64#32) := by refine ⟨?_, ?_⟩ <;> decide
    have hstk64 : isMegaStackWordAddr 1 (c1Sp + 64#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
    have hspP0 : getSReg cPos0 .x2 = c1Sp := by
      rw [getSReg_with_pc, hfrOP .x2 (by decide) (by decide) (by decide), hsp]
    have hw0Rd : im0.readWord ((c1Sp + 64#32).extractLsb' 2 10) = w0 := by
      have h0 := readWords_getElem im0 (c1Slot 2) 9 0 (by decide) (by decide)
      have ha : c1Slot 2 + w32 (4 * 0) = c1Sp + 64#32 := by decide
      rw [ha] at h0
      simpa [hrd, hwsCons] using h0.symm
    let rPos := evalMegaBlock wnafPosOps cPos0 im0 []
    have hblkPos := coreIoExec_of_megaBlock 1 4 0x5b0 wnafPosOps cert_wnafPos cPos0 im0 []
      rfl hntOP hnpOP hld
      (by simp only [wnafPosOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hspP0,
        i64w (64 : Int64) 64#32]
          exact ⟨hloc64, trivial, hstk64, trivial, trivial⟩)
    dsimp only at hblkPos
    let w0' := w0 - w32 (words32Nat ws9 % 2 ^ w)
    let imB := im0.writeWord ((c1Sp + 64#32).extractLsb' 2 10) w0'
    have himB : rPos.2.1 = imB := by
      simp only [rPos, wnafPosOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, hspP0,
        show getSReg cPos0 .x13 = w32 (words32Nat ws9 % 2 ^ w) from (getSReg_with_pc ..).trans
          h13OP,
        i64w (64 : Int64) 64#32, hw0Rd, w0', imB]
    have hldB : MegaImemLoaded 1 imB := megaImemLoaded_writeWord_stack hld hstk64
    have hagB : imemAgreeOutside im0 imB 896 905 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 64#32) (by decide) (by decide) (by decide)
    have hpcB : rPos.1.pc = 0x5b8#32 := by rw [evalMegaBlock_pc]; dsimp [cPos0]; decide
    have hntB : rPos.1.trapped = false := (evalMegaBlock_trapped ..).trans hntOP
    have hnpB : rPos.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpOP
    have hrdB : readWords imB (c1Slot 2) 9 = w0' :: wsTl := by
      have hsp9 := readWords_cons imB (c1Slot 2) 8 (by decide)
      rw [hsp9]
      have hhd : imB.readWord ((c1Slot 2).extractLsb' 2 10) = w0' := by
        rw [show c1Slot 2 = c1Sp + 64#32 by decide]
        exact WordMem.readWord_writeWord_same _ _ _
      have htl : readWords imB (c1Slot 2 + 4#32) 8 = wsTl := by
        have hsp0 := readWords_cons im0 (c1Slot 2) 8 (by decide)
        rw [hrd, hwsCons] at hsp0
        injection hsp0 with _ htl0
        rw [htl0]
        have hag1 : imemAgreeOutside im0 imB 896 897 :=
          imemAgreeOutside_writeWord_addr (a := c1Sp + 64#32) (by decide) (by decide) (by decide)
        exact readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (Or.inr (by decide))
      rw [hhd, htl]
    have hnatB : words32Nat (w0' :: wsTl) = words32Nat ws9 - words32Nat ws9 % 2 ^ w := by
      have hle : words32Nat ws9 % 2 ^ w ≤ w0.toNat := by
        rw [hmodW]
        exact Nat.mod_le _ _
      have hw0'N : w0'.toNat = w0.toNat - words32Nat ws9 % 2 ^ w := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hrawToNat]; omega), hrawToNat]
      have hwsN : words32Nat ws9 = w0.toNat + 2 ^ 32 * words32Nat wsTl := by
        rw [hwsCons, words32Nat_cons]
      rw [words32Nat_cons, hw0'N]
      omega
    have hrun : CoreIoExec 1
        ((evalMegaBlock wnafOddPreOps c0 im0 []).2.2.2 ++ [(0x58e#32, .pure)] ++
          (evalMegaBlock wnafPosOps cPos0 im0 []).2.2.2)
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = rPos.1 ∧ im = imB ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) :=
      (hblkOP.trans (hbrP'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hblkPos.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun c im h => ⟨h.1, himB ▸ h.2.1, h.2.2⟩))
    refine ⟨_, rPos.1, imB, w0' :: wsTl, ?_,
      hrun, hpcB, hntB, hnpB, hldB, by rw [hwsCons] at hwsL; simpa using hwsL, hrdB, hnatB,
      hagB, trivial, ?_, ?_, ?_⟩
    · rw [commProj_append, commProj_append,
        show commProj (evalMegaBlock wnafOddPreOps c0 im0 []).2.2.2 = [] from rfl,
        show commProj [(0x58e#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock wnafPosOps cPos0 im0 []).2.2.2 = [] from rfl]
      rfl
    · simp only [rPos, wnafPosOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, reduceCtorEq, ↓reduceIte,
        getSReg_x0_w, i64w (0 : Int64) 0#32, BitVec.zero_add]
    · simp only [rPos, wnafPosOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        cPos0, h13OP]
    · intro reg h5 h6 h10 h13' h14 h15
      have : getSReg rPos.1 reg = getSReg cPos0 reg := by
        simp only [rPos, wnafPosOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw15, h5, h15, ↓reduceIte]
      exact this.trans ((getSReg_with_pc ..).trans (hfrOP reg h13' h14 h15))
  · simp only [hpos, not_false_eq_true, decide_true, ↓reduceIte]
    have hcPos : branchCond 4 (getSReg rOP.1 .x13) (getSReg rOP.1 .x14) = false := by
      rw [hcondPos, decide_eq_false hpos]
    let cNeg0 := { rOP.1 with pc := 0x592#32 }
    have hbrP' : CoreIoExec 1 [(0x58e#32, .pure)] (fun c im => c = rOP.1 ∧ im = im0)
        (fun c im => c = cNeg0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcPos, cNeg0] using hbrPos
    let rAI := evalMegaBlock wnafAddInitOps cNeg0 im0 []
    have hblkAI := coreIoExec_of_megaBlock 1 5 0x592 wnafAddInitOps cert_wnafAddInit
      cNeg0 im0 [] rfl hntOP hnpOP hld (by simp only [wnafAddInitOps, MegaBlockPre, MegaMiniPre,
        and_self])
    dsimp only at hblkAI
    have hpcAI : rAI.1.pc = 0x59e#32 := by rw [evalMegaBlock_pc]; dsimp [cNeg0]; decide
    have hntAI : rAI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntOP
    have hnpAI : rAI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpOP
    have hdSub : w32 (2 ^ w) - w32 (words32Nat ws9 % 2 ^ w) =
        w32 (2 ^ w - words32Nat ws9 % 2 ^ w) := by
      have h2wN : (w32 (2 ^ w)).toNat = 2 ^ w := by rcases hw with rfl | rfl <;> decide
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, h2wN, hrawToNat]; omega),
        h2wN, hrawToNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) h2wLt32)]
    have h13AI : getSReg rAI.1 .x13 = w32 (2 ^ w - words32Nat ws9 % 2 ^ w) := by
      simp only [rAI, wnafAddInitOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        cNeg0, h15OP, h13OP, hdSub]
    have h5AI : getSReg rAI.1 .x5 = 1#32 := by
      simp only [rAI, wnafAddInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        getSReg_x0_w, i64w (1 : Int64) 1#32, BitVec.zero_add]
    have h6AI : getSReg rAI.1 .x6 = w32 (2 ^ w - words32Nat ws9 % 2 ^ w) := by
      simp only [rAI, wnafAddInitOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        cNeg0, getSReg_x0_w, BitVec.zero_add, h15OP, h13OP, hdSub]
    have h10AI : getSReg rAI.1 .x10 = c1Slot 2 := by
      simp only [rAI, wnafAddInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
        cNeg0, hfrOP .x2 (by decide) (by decide) (by decide), hsp]
      decide
    have h14AI : getSReg rAI.1 .x14 = w32 9 := by
      simp only [rAI, wnafAddInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw14, ↓reduceIte, getSReg_x0_w]
      decide
    have hfrAI : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        getSReg rAI.1 reg = getSReg c0 reg := fun reg h5 h6 h10 h13' h14 h15 => by
      have : getSReg rAI.1 reg = getSReg cNeg0 reg := by
        simp only [rAI, wnafAddInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, h5, h6, h10, h13', h14,
            ↓reduceIte]
      exact this.trans ((getSReg_with_pc ..).trans (hfrOP reg h13' h14 h15))
    obtain ⟨trAdd, cAdd, imB, wsB, cOut, hcmAdd, hexAdd, hpcAdd, hntAdd, hnpAdd, hldB,
        hwsBL, hrdB, hagB, hsumAdd, hfrAdd⟩ :=
      wnaf_add_loop_exec 9 (by decide) (by decide) rAI.1 im0 (c1Slot 2)
        (w32 (2 ^ w - words32Nat ws9 % 2 ^ w)) ws9 hwsL (by decide) (by decide) (by decide) hrd
        hpcAI hntAI hnpAI hld h10AI h6AI h14AI
    have hjAdd := coreIoExec_jal_tgt 1 0x5ae .x0 10 2 0x5b8#32 0x5b0#32 cert_wnafAddJ
      (by decide) (by decide) (by decide) cAdd imB hpcAdd hntAdd hnpAdd hldB
    let cB := { setSReg cAdd .x0 0x5b0#32 with pc := 0x5b8#32 }
    have hdLtHalf : 2 ^ w - words32Nat ws9 % 2 ^ w < 2 ^ (w - 1) := by
      have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rcases hw with rfl | rfl <;> decide
      have hneHalf : words32Nat ws9 % 2 ^ w ≠ 2 ^ (w - 1) := by
        intro heq
        have hpar : (words32Nat ws9 % 2 ^ w) % 2 = words32Nat ws9 % 2 := by
          have hdvd : 2 ∣ 2 ^ w := by rcases hw with rfl | rfl <;> decide
          exact Nat.mod_mod_of_dvd _ hdvd
        rw [heq] at hpar
        have hev : 2 ^ (w - 1) % 2 = 0 := by rcases hw with rfl | rfl <;> decide
        omega
      omega
    have hnatB : words32Nat wsB = words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w) := by
      have h256 : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hn
      have hlt288 : words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w) < 2 ^ (32 * 9) := by
        have hgap : 2 ^ 256 + 64 < 2 ^ (32 * 9) := by decide
        have hd64 : 2 ^ w - words32Nat ws9 % 2 ^ w ≤ 64 := by rcases hw with rfl | rfl <;> omega
        omega
      have hc0 : cOut.toNat = 0 := by
        have hwN : (w32 (2 ^ w - words32Nat ws9 % 2 ^ w)).toNat =
            2 ^ w - words32Nat ws9 % 2 ^ w := by
          simp [Nat.mod_eq_of_lt (by omega : 2 ^ w - words32Nat ws9 % 2 ^ w < 2 ^ 32)]
        rw [hwN] at hsumAdd
        by_cases hne : cOut.toNat = 0
        · exact hne
        · have hge : 2 ^ (32 * 9) ≤ cOut.toNat * 2 ^ (32 * 9) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
      have hwN : (w32 (2 ^ w - words32Nat ws9 % 2 ^ w)).toNat =
          2 ^ w - words32Nat ws9 % 2 ^ w := by
        simp [Nat.mod_eq_of_lt (by omega : 2 ^ w - words32Nat ws9 % 2 ^ w < 2 ^ 32)]
      rw [hc0, hwN, Nat.zero_mul, Nat.add_zero] at hsumAdd
      exact hsumAdd
    have hrun := ((hblkOP.trans (hbrP'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkAI.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      ((hexAdd.trans (hjAdd.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
        (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, cB, imB, wsB, ?_,
      hrun, rfl, hntAdd, hnpAdd, hldB, hwsBL, hrdB, hnatB,
      by have h896 : (c1Slot 2).toNat / 4 = 896 := by decide
         rw [h896] at hagB; exact hagB, hdLtHalf, ?_, ?_, ?_⟩
    · rw [commProj_append, commProj_append, commProj_append, commProj_append,
        show commProj (evalMegaBlock wnafOddPreOps c0 im0 []).2.2.2 = [] from rfl,
        show commProj [(0x58e#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock wnafAddInitOps cNeg0 im0 []).2.2.2 = [] from rfl, hcmAdd,
        show commProj [(0x5ae#32, .pure)] = [] from rfl]
      rfl
    · simp only [cB, setSReg, getSReg_with_pc]
      rw [hfrAdd .x5 (by decide) (by decide) (by decide) (by decide), h5AI]
    · simp only [cB, setSReg, getSReg_with_pc]
      rw [hfrAdd .x13 (by decide) (by decide) (by decide) (by decide), h13AI]
    · intro reg h5 h6 h10 h13' h14 h15
      simp only [cB, setSReg, getSReg_with_pc]
      rw [hfrAdd reg h6 h10 h14 h15, hfrAI reg h5 h6 h10 h13' h14 h15]

set_option maxHeartbeats 400000 in
private theorem wnaf_loop_exec (w baseIdx : Nat) (hw : w = 4 ∨ w = 6)
    (hbase : (w = 6 ∧ baseIdx = 0) ∨ (w = 4 ∧ baseIdx = 16))
    (n : Nat) (hn : n ≤ 256) (fuel : Nat) (hfuel : n + 1 ≤ fuel)
    (c0 : CSt) (im0 : Imem) (outPtr : W32) (ws9 : L32) (bitPos cnt : Nat)
    (hwsL : ws9.length = 9) (huLe : words32Nat ws9 ≤ 2 ^ n)
    (hbp : bitPos + n ≤ 256) (hcnt : cnt + (256 - bitPos) / w + 1 < 2 ^ 32)
    (houtLo : megaImageBytes 1 ≤ outPtr.toNat) (hout2 : outPtr.toNat % 2 = 0)
    (houtHi : outPtr.toNat + 2 * ((256 - bitPos) / w + 1) ≤ 0x0fe0)
    (houtDisj : 905 * 4 ≤ outPtr.toNat)
    (hrd : readWords im0 (c1Slot 2) 9 = ws9)
    (hpc : c0.pc = 0x560#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h3 : getSReg c0 .x3 = w32 baseIdx) (h4 : getSReg c0 .x4 = w32 bitPos)
    (h7 : getSReg c0 .x7 = w32 cnt) (h8 : getSReg c0 .x8 = outPtr)
    (h9 : getSReg c0 .x9 = w32 w) :
    let recs := wnafEncAux w fuel (words32Nat ws9) bitPos
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x600#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x7 = w32 (cnt + recs.length) ∧
      recs.length ≤ (256 - bitPos) / w + 1 ∧
      readWnafHws im1 outPtr recs.length = recs.map (wnafRecHw baseIdx) ∧
      (∀ a : W32, a.toNat % 2 = 0 → a.toNat < 0x1000 →
        ¬ (896 ≤ a.toNat / 4 ∧ a.toNat / 4 < 905) →
        ¬ (outPtr.toNat ≤ a.toNat ∧ a.toNat < outPtr.toNat + 2 * recs.length) →
        imemReadHalf im1 a = imemReadHalf im0 a) ∧
      (∀ wIdx : BitVec 10, ¬ (896 ≤ wIdx.toNat ∧ wIdx.toNat < 905) →
        ¬ (outPtr.toNat / 4 ≤ wIdx.toNat ∧
          wIdx.toNat < (outPtr.toNat + 2 * recs.length + 3) / 4) →
        im1.readWord wIdx = im0.readWord wIdx) := by
  induction n using Nat.strongRecOn generalizing fuel c0 im0 outPtr ws9 bitPos cnt with
  | ind n ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hw10 : isWritableSReg .x10 = true := by decide
      have hw13 : isWritableSReg .x13 = true := by decide
      have hw14 : isWritableSReg .x14 = true := by decide
      dsimp only [wnafEncAux]
      by_cases hu0 : words32Nat ws9 = 0
      · rw [ite_eq_left hu0]
        obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hfrZ⟩ :=
          wnaf_zero_exit_exec c0 im0 ws9 hwsL hu0 hrd hpc hnt hnp hld hsp
        refine ⟨trZ, cZ, im0, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hld,
          by rw [hfrZ .x2 (by decide) (by decide) (by decide) (by decide), hsp],
          by rw [hfrZ .x7 (by decide) (by decide) (by decide) (by decide), h7]; simp,
          by simp, by simp [readWnafHws], fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      · rw [ite_eq_right hu0]
        let rZI := evalMegaBlock wnafZeroInitOps c0 im0 []
        have hblkZI := coreIoExec_of_megaBlock 1 3 0x560 wnafZeroInitOps cert_wnafZeroInit
          c0 im0 [] hpc hnt hnp hld (by simp only [wnafZeroInitOps, MegaBlockPre, MegaMiniPre,
            and_self])
        dsimp only at hblkZI
        have hpcZI : rZI.1.pc = 0x566#32 := by rw [evalMegaBlock_pc, hpc]; decide
        have hntZI : rZI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
        have hnpZI : rZI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
        have h10ZI : getSReg rZI.1 .x10 = c1Slot 2 := by
          simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
            getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
          decide
        have h13ZI : getSReg rZI.1 .x13 = 0#32 := by
          simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
            reduceCtorEq, ↓reduceIte, getSReg_x0_w]
          decide
        have h14ZI : getSReg rZI.1 .x14 = w32 9 := by
          simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw14, ↓reduceIte, getSReg_x0_w]
          decide
        have hfrZI : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 →
            getSReg rZI.1 reg = getSReg c0 reg := fun reg h1 h2 h3 => by
          simp only [rZI, wnafZeroInitOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14,
            h1, h2, h3, ↓reduceIte]
        obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, h13Z, hfrZ⟩ :=
          wnaf_zero_loop_exec 9 (by decide) (by decide) rZI.1 im0 (c1Slot 2) 0#32 ws9 hwsL
            (by decide) (by decide) hrd hpcZI hntZI hnpZI hld h10ZI h13ZI h14ZI
        have hregZ : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
            getSReg cZ reg = getSReg c0 reg := fun reg h1 h2 h3 h4 =>
          (hfrZ reg h1 h2 h3 h4).trans (hfrZI reg h1 h2 h3)
        have hbrExit := coreIoExec_branch_tgt 1 0x570 0 .x13 .x0 144 2 0x600#32 0x572#32
          cert_wnafExitBr (by decide) (by decide) (by decide) cZ im0 hpcZ hntZ hnpZ hld
        have h13Zne : getSReg cZ .x13 ≠ 0#32 := by
          intro h0
          rw [h13Z, foldl_or_eq_zero_iff] at h0
          exact hu0 h0.2
        have hcE : branchCond 0 (getSReg cZ .x13) (getSReg cZ .x0) = false := by
          rw [show getSReg cZ .x0 = 0#32 from rfl]
          simp [branchCond, h13Zne]
        let cP0 := { cZ with pc := 0x572#32 }
        have hbrE' : CoreIoExec 1 [(0x570#32, .pure)] (fun c im => c = cZ ∧ im = im0)
            (fun c im => c = cP0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 1 im) := by simpa [hcE, cP0] using hbrExit
        have hregP0 : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
            getSReg cP0 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 =>
          (getSReg_with_pc ..).trans (hregZ reg h1 h2 h3 h4)
        rcases hwsCons : ws9 with _ | ⟨w0, wsTl⟩
        · simp [hwsCons] at hwsL
        have hw0Rd : im0.readWord ((c1Sp + 64#32).extractLsb' 2 10) = w0 := by
          have h0 := readWords_getElem im0 (c1Slot 2) 9 0 (by decide) (by decide)
          have ha : c1Slot 2 + w32 (4 * 0) = c1Sp + 64#32 := by decide
          rw [ha] at h0
          simpa [hrd, hwsCons] using h0.symm
        have hloc64 : isLocalWordAddr (c1Sp + 64#32) := by refine ⟨?_, ?_⟩ <;> decide
        let rP := evalMegaBlock wnafParityOps cP0 im0 []
        have hblkP := coreIoExec_of_megaBlock 1 2 0x572 wnafParityOps cert_wnafParity cP0 im0 []
          rfl hntZ hnpZ hld
          (by simp only [wnafParityOps, MegaBlockPre, MegaMiniPre,
            hregP0 .x2 (by decide) (by decide) (by decide) (by decide), hsp,
            i64w (64 : Int64) 64#32]
              exact ⟨hloc64, trivial, trivial⟩)
        dsimp only at hblkP
        have hpcP : rP.1.pc = 0x578#32 := by rw [evalMegaBlock_pc]; dsimp [cP0]; decide
        have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
        have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
        have h13P : getSReg rP.1 .x13 = w0 := by
          simp only [rP, wnafParityOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
            hregP0 .x2 (by decide) (by decide) (by decide) (by decide), hsp,
            i64w (64 : Int64) 64#32, hw0Rd]
        have h14P : getSReg rP.1 .x14 = w0 &&& 1#32 := by
          simp only [rP, wnafParityOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, ↓reduceIte,
            hregP0 .x2 (by decide) (by decide) (by decide) (by decide), hsp,
            i64w (64 : Int64) 64#32, hw0Rd, i64w (1 : Int64) 1#32]
        have hfrP : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
            getSReg rP.1 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
          have : getSReg rP.1 reg = getSReg cP0 reg := by
            simp only [rP, wnafParityOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
              getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, h2, h3, ↓reduceIte]
          exact this.trans (hregP0 reg h1 h2 h3 h4)
        have hbrOdd := coreIoExec_branch_tgt 1 0x578 1 .x14 .x0 6 2 0x57e#32 0x57a#32
          cert_wnafOddBr (by decide) (by decide) (by decide) rP.1 im0 hpcP hntP hnpP hld
        have hmod2Eq : words32Nat ws9 % 2 = w0.toNat % 2 := by
          rw [hwsCons, words32Nat_cons, show (2 ^ 32 : Nat) = 2 ^ 31 * 2 from by decide,
            Nat.mul_right_comm, Nat.add_mul_mod_self_right]
        have hw0And1 : (w0 &&& 1#32).toNat = w0.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#32 : W32).toNat = 1 from rfl, Nat.and_one_is_mod]
        have hpreP := ((hblkZI.trans
          (hexZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hbrE'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hblkP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
        by_cases heven : words32Nat ws9 % 2 = 0
        · rw [ite_eq_left (hwsCons ▸ heven)]
          have h14P0 : getSReg rP.1 .x14 = 0#32 := by
            rw [h14P]
            apply BitVec.eq_of_toNat_eq
            rw [hw0And1, show (0#32 : W32).toNat = 0 from rfl]
            omega
          have hcOdd : branchCond 1 (getSReg rP.1 .x14) (getSReg rP.1 .x0) = false := by
            rw [h14P0, show getSReg rP.1 .x0 = 0#32 from rfl]
            rfl
          let cEv0 := { rP.1 with pc := 0x57a#32 }
          have hbrO' : CoreIoExec 1 [(0x578#32, .pure)] (fun c im => c = rP.1 ∧ im = im0)
              (fun c im => c = cEv0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 1 im) := by simpa [hcOdd, cEv0] using hbrOdd
          let rEv := evalMegaBlock [(0x57a, .imm .addi .x14 .x0 1, 2)] cEv0 im0 []
          have hblkEv := coreIoExec_of_megaBlock 1 1 0x57a [(0x57a, .imm .addi .x14 .x0 1, 2)]
            cert_wnafEvenSet cEv0 im0 [] rfl hntP hnpP hld
              (by simp only [MegaBlockPre, MegaMiniPre, and_self])
          dsimp only at hblkEv
          have hpcEv : rEv.1.pc = 0x57c#32 := by rw [evalMegaBlock_pc]; dsimp [cEv0]; decide
          have hntEv : rEv.1.trapped = false := (evalMegaBlock_trapped ..).trans hntP
          have hnpEv : rEv.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpP
          have hjEv := coreIoExec_jal_tgt 1 0x57c .x0 86 2 0x5d2#32 0x57e#32 cert_wnafEvenJ
            (by decide) (by decide) (by decide) rEv.1 im0 hpcEv hntEv hnpEv hld
          let cSh0 := { setSReg rEv.1 .x0 0x57e#32 with pc := 0x5d2#32 }
          have hcSh0 : cSh0 = { rEv.1 with pc := 0x5d2#32 } := rfl
          have h14Sh0 : getSReg cSh0 .x14 = w32 1 := by
            rw [hcSh0, getSReg_with_pc]
            simp only [rEv, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
              getSReg_setSReg_same _ hw14, getSReg_x0_w]
            decide
          have hfrSh0 : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
              getSReg cSh0 reg = getSReg c0 reg := fun reg h1 h2 h3 h4 => by
            have : getSReg cSh0 reg = getSReg cEv0 reg := by
              rw [hcSh0, getSReg_with_pc]
              simp only [rEv, evalMegaBlock, execMegaMini, getSReg_with_pc,
                getSReg_setSReg_ite _ hw14, h3, ↓reduceIte]
            exact this.trans ((getSReg_with_pc ..).trans (hfrP reg h1 h2 h3 h4))
          obtain ⟨trSh, cSh, imSh, ws9', hcmSh, hexSh, hpcSh, hntSh, hnpSh, hldSh, hws9'L,
              hrdSh, hdivSh, hagSh, h4Sh, hfrSh⟩ :=
            wnaf_shift9_exec 1 (by decide) (by decide) cSh0 im0 ws9 bitPos hwsL hrd rfl hntEv
              hnpEv hld (by rw [hfrSh0 .x2 (by decide) (by decide) (by decide) (by decide), hsp])
              (by rw [hfrSh0 .x4 (by decide) (by decide) (by decide) (by decide), h4]) h14Sh0
          have hn1 : 1 ≤ n := by
            by_cases hn0 : n = 0
            · subst hn0
              simp only [Nat.pow_zero] at huLe
              omega
            · omega
          have huLe' : words32Nat ws9' ≤ 2 ^ (n - 1) := by
            rw [hdivSh, Nat.pow_one]
            have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
              cases n with
              | zero => omega
              | succ m => simp [Nat.pow_succ, Nat.mul_comm]
            rw [hpow] at huLe
            omega
          have hdivMono : (256 - (bitPos + 1)) / w ≤ (256 - bitPos) / w :=
            Nat.div_le_div_right (by omega)
          obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, h7E, hlenR,
              hhwsR, hhalfR, hpresR⟩ :=
            ih (n - 1) (by omega) (by omega) fuel' (by omega) cSh imSh outPtr ws9' (bitPos + 1) cnt
              hws9'L huLe' (by omega) (by omega) houtLo hout2 (by omega) houtDisj hrdSh hpcSh hntSh
                hnpSh
              hldSh
              (by rw [hfrSh .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                hfrSh0 .x2 (by decide) (by decide) (by decide) (by decide), hsp])
              (by rw [hfrSh .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                hfrSh0 .x3 (by decide) (by decide) (by decide) (by decide), h3])
              h4Sh
              (by rw [hfrSh .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                hfrSh0 .x7 (by decide) (by decide) (by decide) (by decide), h7])
              (by rw [hfrSh .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                hfrSh0 .x8 (by decide) (by decide) (by decide) (by decide), h8])
              (by rw [hfrSh .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                hfrSh0 .x9 (by decide) (by decide) (by decide) (by decide), h9])
          rw [hdivSh, Nat.pow_one] at h7E hlenR hhwsR hhalfR hpresR
          have hrun := (((hpreP.trans
            (hbrO'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hblkEv.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hjEv.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            ((hexSh.trans (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
              (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
          rw [← hwsCons]
          refine ⟨_, cEnd, imEnd, ?_,
            hrun, hpcE, hntE, hnpE, hldE, hspE, h7E, by omega, hhwsR, ?_, ?_⟩
          · simp only [commProj_append,
              show commProj (evalMegaBlock wnafZeroInitOps c0 im0 []).2.2.2 = [] from rfl, hcmZ,
              show commProj (evalMegaBlock wnafParityOps cP0 im0 []).2.2.2 = [] from rfl,
              show commProj (evalMegaBlock [(0x57a, .imm .addi .x14 .x0 1, 2)] cEv0 im0 []).2.2.2 =
                [] from rfl,
              hcmSh, hcmR, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
              List.append_nil]
          · intro a ha2 haHi haNotBuf haNotOut
            rw [hhalfR a ha2 haHi haNotBuf haNotOut]
            exact imemReadHalf_of_agreeOutside hagSh haHi (by omega)
          · intro wIdx hNotBuf hNotOut
            rw [hpresR wIdx hNotBuf hNotOut]
            exact hagSh wIdx (by omega)
        · rw [ite_eq_right (hwsCons ▸ heven)]
          have hodd : words32Nat ws9 % 2 = 1 := by omega
          have h14P1 : getSReg rP.1 .x14 = 1#32 := by
            rw [h14P]
            apply BitVec.eq_of_toNat_eq
            rw [hw0And1, show (1#32 : W32).toNat = 1 from rfl]
            omega
          have hcOdd : branchCond 1 (getSReg rP.1 .x14) (getSReg rP.1 .x0) = true := by
            rw [h14P1, show getSReg rP.1 .x0 = 0#32 from rfl]
            rfl
          let cOdd0 := { rP.1 with pc := 0x57e#32 }
          have hbrO' : CoreIoExec 1 [(0x578#32, .pure)] (fun c im => c = rP.1 ∧ im = im0)
              (fun c im => c = cOdd0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
                MegaImemLoaded 1 im) := by simpa [hcOdd, cOdd0] using hbrOdd
          obtain ⟨trOdd, cB, imB, wsB, hcmOdd, hexOdd, hpcB, hntB, hnpB, hldB, hwsBL, hrdB,
              hnatB, hagB, habsLt, h5B, h13B, hfrOdd⟩ :=
            wnaf_odd_prep_exec w n hw hn cOdd0 im0 ws9 w0 wsTl hwsCons hwsL huLe hodd hrd
              rfl hntP hnpP hld
              (by rw [getSReg_with_pc, hfrP .x2 (by decide) (by decide) (by decide) (by decide),
                hsp])
              (by rw [getSReg_with_pc, hfrP .x9 (by decide) (by decide) (by decide) (by decide),
                h9])
              (by rw [getSReg_with_pc, h13P])
          let raw := words32Nat ws9 % 2 ^ w
          let isNeg := decide (¬ raw < 2 ^ (w - 1))
          let absVal := if raw < 2 ^ (w - 1) then raw else 2 ^ w - raw
          have hdiv0 : 0 ≤ (256 - bitPos) / w := Nat.zero_le _
          obtain ⟨trES, cSh, imSh, ws9', hcmES, hexES, hpcSh, hntSh, hnpSh, hldSh, hws9'L,
              hrdSh, hdivSh, hhwOut, hspSh, h3Sh, h4Sh, h7Sh, h8Sh, h9Sh, hhalfES, hwordES⟩ :=
            wnaf_emit_shift_exec w baseIdx hw hbase bitPos cnt absVal isNeg cB imB outPtr wsB
              (by omega) habsLt (by omega) houtLo hout2 (by omega) houtDisj hwsBL hrdB
              hpcB hntB hnpB hldB
              (by rw [hfrOdd .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                getSReg_with_pc, hfrP .x2 (by decide) (by decide) (by decide) (by decide), hsp])
              (by rw [hfrOdd .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                getSReg_with_pc, hfrP .x3 (by decide) (by decide) (by decide) (by decide), h3])
              (by rw [hfrOdd .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                getSReg_with_pc, hfrP .x4 (by decide) (by decide) (by decide) (by decide), h4])
              h5B
              (by rw [hfrOdd .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                getSReg_with_pc, hfrP .x7 (by decide) (by decide) (by decide) (by decide), h7])
              (by rw [hfrOdd .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                getSReg_with_pc, hfrP .x8 (by decide) (by decide) (by decide) (by decide), h8])
              (by rw [hfrOdd .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by
                decide),
                getSReg_with_pc, hfrP .x9 (by decide) (by decide) (by decide) (by decide), h9])
              h13B
          have hpreSh := ((hpreP.trans
            (hbrO'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexOdd.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
            (hexES.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
          have hrecEq :
              (if words32Nat ws9 % 2 ^ w < 2 ^ (w - 1) then
                ⟨bitPos, false, words32Nat ws9 % 2 ^ w⟩ ::
                  wnafEncAux w fuel' ((words32Nat ws9 - words32Nat ws9 % 2 ^ w) / 2 ^ w) (bitPos +
                    w)
              else
                ⟨bitPos, true, 2 ^ w - words32Nat ws9 % 2 ^ w⟩ ::
                  wnafEncAux w fuel' ((words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w)) / 2 ^ w)
                    (bitPos + w)) =
              ⟨bitPos, isNeg, absVal⟩ :: wnafEncAux w fuel' (words32Nat ws9') (bitPos + w) := by
            rw [hdivSh, hnatB]
            by_cases hlt : words32Nat ws9 % 2 ^ w < 2 ^ (w - 1) <;>
              simp [raw, isNeg, absVal, hlt]
          rw [← hwsCons]
          rw [hrecEq]
          by_cases hwn : w ≤ n
          · have huLe' : words32Nat ws9' ≤ 2 ^ (n - w) := by
              rw [hdivSh, hnatB]
              have hpow : 2 ^ n = 2 ^ (n - w) * 2 ^ w := by
                rw [← Nat.pow_add, Nat.sub_add_cancel hwn]
              by_cases hlt : words32Nat ws9 % 2 ^ w < 2 ^ (w - 1)
              · rw [ite_eq_left hlt]
                have hle : words32Nat ws9 - words32Nat ws9 % 2 ^ w ≤ 2 ^ (n - w) * 2 ^ w := by omega
                exact Nat.le_trans (Nat.div_le_div_right hle)
                  (by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos w)]; exact Nat.le_refl _)
              · rw [ite_eq_right hlt]
                have hnePow : words32Nat ws9 ≠ 2 ^ n := by
                  intro heq
                  have hev : 2 ^ n % 2 = 0 := by
                    rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
                  omega
                have hltN : words32Nat ws9 < 2 ^ (n - w) * 2 ^ w := by omega
                have hdivLt : words32Nat ws9 / 2 ^ w < 2 ^ (n - w) :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hltN)
                have haddEq : words32Nat ws9 + (2 ^ w - words32Nat ws9 % 2 ^ w) =
                    (words32Nat ws9 / 2 ^ w + 1) * 2 ^ w := by
                  have hdm := Nat.div_add_mod (words32Nat ws9) (2 ^ w)
                  have hmlt := Nat.mod_lt (words32Nat ws9) (Nat.two_pow_pos w)
                  have hmul : (words32Nat ws9 / 2 ^ w + 1) * 2 ^ w =
                      2 ^ w * (words32Nat ws9 / 2 ^ w) + 2 ^ w := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                  omega
                rw [haddEq, Nat.mul_div_cancel _ (Nat.two_pow_pos w)]
                omega
            have hout2N : (outPtr + 2#32).toNat = outPtr.toNat + 2 :=
              w32_add_nat_eq outPtr 2 (by omega)
            have hdivStep : (256 - (bitPos + w)) / w + 1 = (256 - bitPos) / w := by
              have hsub : 256 - bitPos = (256 - (bitPos + w)) + w := by omega
              rw [hsub, Nat.add_div_right _ (by omega)]
            obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, h7E, hlenR,
                hhwsR, hhalfR, hpresR⟩ :=
              ih (n - w) (by omega) (by omega) fuel' (by omega) cSh imSh (outPtr + 2#32) ws9'
                (bitPos + w) (cnt + 1) hws9'L huLe' (by omega) (by omega)
                (by rw [hout2N]; omega) (by rw [hout2N]; omega)
                (by rw [hout2N, hdivStep]; omega) (by rw [hout2N]; omega) hrdSh hpcSh hntSh hnpSh
                  hldSh
                hspSh h3Sh h4Sh h7Sh h8Sh h9Sh
            have hrun := hpreSh.trans (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
            refine ⟨_, cEnd, imEnd, ?_,
              hrun, hpcE, hntE, hnpE, hldE, hspE,
              by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using h7E,
              by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
            · simp only [commProj_append,
                show commProj (evalMegaBlock wnafZeroInitOps c0 im0 []).2.2.2 = [] from rfl, hcmZ,
                show commProj (evalMegaBlock wnafParityOps cP0 im0 []).2.2.2 = [] from rfl,
                hcmOdd, hcmES, hcmR, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
                List.append_nil]
            · simp only [List.length_cons, List.map_cons]
              rw [readWnafHws_cons _ _ _ (by omega), hhwsR]
              congr 1
              rw [hhalfR outPtr hout2 (by omega) (by omega) (by omega), hhwOut]
            · intro a ha2 haHi haNotBuf haNotOut
              rw [hhalfR a ha2 haHi haNotBuf (by simp only [List.length_cons] at haNotOut; omega)]
              rw [hhalfES a ha2 haHi haNotBuf (by simp only [List.length_cons] at haNotOut; omega)]
              exact imemReadHalf_of_agreeOutside hagB haHi (by omega)
            · intro wIdx hNotBuf hNotOut
              rw [hpresR wIdx hNotBuf (by simp only [List.length_cons] at hNotOut; omega)]
              rw [hwordES wIdx hNotBuf (by simp only [List.length_cons] at hNotOut; omega)]
              exact hagB wIdx (by omega)
          · have hltHalf : words32Nat ws9 < 2 ^ (w - 1) := by
              have hle1 : n ≤ w - 1 := by omega
              have hpowLe : 2 ^ n ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) hle1
              have hevHalf : 2 ^ (w - 1) % 2 = 0 := by rcases hw with rfl | rfl <;> decide
              omega
            have hrawEq : words32Nat ws9 % 2 ^ w = words32Nat ws9 := by
              have hltW : words32Nat ws9 < 2 ^ w :=
                Nat.lt_of_lt_of_le hltHalf (Nat.pow_le_pow_right (by decide) (by omega))
              exact Nat.mod_eq_of_lt hltW
            have hws9'Zero : words32Nat ws9' = 0 := by
              rw [hdivSh, hnatB, ite_eq_left (by rw [hrawEq]; exact hltHalf), hrawEq, Nat.sub_self,
                Nat.zero_div]
            have htailNil : wnafEncAux w fuel' (words32Nat ws9') (bitPos + w) = [] := by
              rw [hws9'Zero]
              cases fuel' <;> simp [wnafEncAux]
            rw [htailNil]
            obtain ⟨trZ, cEnd, hcmZ2, hexZ2, hpcE, hntE, hnpE, hfrZ2⟩ :=
              wnaf_zero_exit_exec cSh imSh ws9' hws9'L hws9'Zero hrdSh hpcSh hntSh hnpSh hldSh hspSh
            have hrun := hpreSh.trans (hexZ2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
            refine ⟨_, cEnd, imSh, ?_,
              hrun, hpcE, hntE, hnpE, hldSh,
              by rw [hfrZ2 .x2 (by decide) (by decide) (by decide) (by decide), hspSh],
              by rw [hfrZ2 .x7 (by decide) (by decide) (by decide) (by decide), h7Sh]; rfl,
              by simp, ?_, ?_, ?_⟩
            · simp only [commProj_append,
                show commProj (evalMegaBlock wnafZeroInitOps c0 im0 []).2.2.2 = [] from rfl, hcmZ,
                show commProj (evalMegaBlock wnafParityOps cP0 im0 []).2.2.2 = [] from rfl,
                hcmOdd, hcmES, hcmZ2, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
                List.append_nil]
            · simp only [List.length_singleton, List.map_singleton]
              rw [readWnafHws_cons _ _ _ (by omega), hhwOut]
              rfl
            · intro a ha2 haHi haNotBuf haNotOut
              simp only [List.length_singleton] at haNotOut
              rw [hhalfES a ha2 haHi haNotBuf (by omega)]
              exact imemReadHalf_of_agreeOutside hagB haHi (by omega)
            · intro wIdx hNotBuf hNotOut
              simp only [List.length_singleton] at hNotOut
              rw [hwordES wIdx hNotBuf (by omega)]
              exact hagB wIdx (by omega)

/-- Exact `CoreIoExec 1` specification of `c1_wnaf_enc` (`0x054c` → `ret` at `0x0606`):
encodes the 8-word scalar `ws` at `srcPtr` into sparse wNAF halfwords at `outPtr` matching
`wnafEnc w (words32Nat ws)` and returns `a0 = (wnafEnc w (words32Nat ws)).length`. -/
theorem c1_wnaf_enc_exec (w baseIdx : Nat) (hw : w = 4 ∨ w = 6)
    (hbase : (w = 6 ∧ baseIdx = 0) ∨ (w = 4 ∧ baseIdx = 16))
    (c0 : CSt) (im0 : Imem) (outPtr srcPtr ra : W32) (ws : L32)
    (hwsL : ws.length = 8)
    (houtLo : megaImageBytes 1 ≤ outPtr.toNat) (hout2 : outPtr.toNat % 2 = 0)
    (houtHi : outPtr.toNat + 2 * (256 / w + 1) ≤ 0x0fe0) (houtDisj : 905 * 4 ≤ outPtr.toNat)
    (hsrc4 : srcPtr.toNat % 4 = 0) (hsrcHi : srcPtr.toNat + 32 ≤ 0x1000)
    (hsrcDisj : srcPtr.toNat + 32 ≤ (c1Slot 2).toNat ∨ (c1Slot 2).toNat + 32 ≤ srcPtr.toNat)
    (hsrcRd : readWords im0 srcPtr 8 = ws)
    (hsrcNotRa : srcPtr.toNat + 32 ≤ (c1Sp + 548#32).toNat ∨
      (c1Sp + 548#32).toNat + 4 ≤ srcPtr.toNat)
    (hpc : c0.pc = 0x54c#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = outPtr) (h11 : getSReg c0 .x11 = srcPtr)
    (h12 : getSReg c0 .x12 = w32 w) (h13 : getSReg c0 .x13 = w32 baseIdx) :
    let recs := wnafEnc w (words32Nat ws)
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ getSReg c1 .x10 = w32 recs.length ∧
      recs.length ≤ 256 / w + 1 ∧
      readWnafHws im1 outPtr recs.length = recs.map (wnafRecHw baseIdx) ∧
      (∀ wIdx : BitVec 10, ¬ (896 ≤ wIdx.toNat ∧ wIdx.toNat < 905) →
        wIdx.toNat ≠ 1017 →
        ¬ (outPtr.toNat / 4 ≤ wIdx.toNat ∧
          wIdx.toNat < (outPtr.toNat + 2 * recs.length + 3) / 4) →
        im1.readWord wIdx = im0.readWord wIdx) := by
  dsimp only
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw8 : isWritableSReg .x8 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have h548S : isMegaStackWordAddr 1 (c1Sp + 548#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h548L : isLocalWordAddr (c1Sp + 548#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h96S : isMegaStackWordAddr 1 (c1Sp + 96#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  -- 1. Prologue
  let rPro := evalMegaBlock wnafProOps c0 im0 []
  have hblkPro := coreIoExec_of_megaBlock 1 5 0x54c wnafProOps cert_wnafPro c0 im0 []
    hpc hnt hnp hld (by simp only [wnafProOps, MegaBlockPre, MegaMiniPre, hsp,
      i64w (548 : Int64) 548#32]; exact ⟨h548S, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only at hblkPro
  let imPro := im0.writeWord ((c1Sp + 548#32).extractLsb' 2 10) ra
  have himPro : rPro.2.1 = imPro := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      hsp, hra, i64w (548 : Int64) 548#32, imPro]
  have hldPro : MegaImemLoaded 1 imPro := megaImemLoaded_writeWord_stack hld h548S
  have hagPro : imemAgreeOutside im0 imPro 1017 1018 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 548#32) (by decide) (by decide) (by decide)
  have hpcPro : rPro.1.pc = 0x558#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntPro : rPro.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpPro : rPro.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hspPro : getSReg rPro.1 .x2 = c1Sp := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
  have h3Pro : getSReg rPro.1 .x3 = w32 baseIdx := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, h13]
  have h8Pro : getSReg rPro.1 .x8 = outPtr := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, h10]
  have h9Pro : getSReg rPro.1 .x9 = w32 w := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add, h12]
  have h10Pro : getSReg rPro.1 .x10 = c1Slot 2 := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
    decide
  have h11Pro : getSReg rPro.1 .x11 = srcPtr := by
    simp only [rPro, wnafProOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw8, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, h11]
  -- 2. jal c1_copy8 (copy 8 words from srcPtr to c1Slot 2)
  have hjCp := coreIoExec_jal_tgt 1 0x558 .x1 (0x4b8 - 0x558) 2 0x4b8#32 0x55a#32 cert_wnafCopyJ
    (by decide) (by decide) (by decide) rPro.1 imPro hpcPro hntPro hnpPro hldPro
  let cJCp := { setSReg rPro.1 .x1 0x55a#32 with pc := 0x4b8#32 }
  have hsrcRdPro : readWords imPro srcPtr 8 = ws := by
    rw [← hsrcRd]
    exact readWords_eq_of_agreeOutside hagPro hsrcHi hsrc4
      (by rcases hsrcNotRa with h1 | h2
          · exact Or.inl (by simp [c1Sp] at h1; omega)
          · exact Or.inr (by simp [c1Sp] at h2; omega))
  obtain ⟨trCp, cCp, imCp, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hldCp, hagCp, hrdCp, hfrCp⟩ :=
    c1_copy8_exec cJCp imPro (c1Slot 2) srcPtr 0x55a#32 ws hwsL rfl
      (by simp only [cJCp, setSReg_trapped, hntPro])
      (by simp only [cJCp, setSReg_pendingWb, hnpPro]) hldPro
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h10Pro])
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h11Pro])
      hsrc4 hsrcHi hsrcRdPro (by decide) (by decide) (by decide)
      (Or.inr (by rcases hsrcDisj with h1 | h2; exact Or.inr h1; exact Or.inl h2))
  have hspCp : getSReg cCp .x2 = c1Sp := by
    rw [hfrCp .x2 (by decide) (by decide) (by decide) (by decide)]
    simp [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, hspPro]
  have h3Cp : getSReg cCp .x3 = w32 baseIdx := by
    rw [hfrCp .x3 (by decide) (by decide) (by decide) (by decide)]
    simp [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, h3Pro]
  have h8Cp : getSReg cCp .x8 = outPtr := by
    rw [hfrCp .x8 (by decide) (by decide) (by decide) (by decide)]
    simp [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, h8Pro]
  have h9Cp : getSReg cCp .x9 = w32 w := by
    rw [hfrCp .x9 (by decide) (by decide) (by decide) (by decide)]
    simp [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, h9Pro]
  -- 3. Post-copy init (sw x0, 96(sp); x4 := 0; x7 := 0)
  let rPC := evalMegaBlock wnafPostCopyOps cCp imCp []
  have hblkPC := coreIoExec_of_megaBlock 1 3 0x55a wnafPostCopyOps cert_wnafPostCopy cCp imCp []
    hpcCp hntCp hnpCp hldCp (by simp only [wnafPostCopyOps, MegaBlockPre, MegaMiniPre, hspCp,
      i64w (96 : Int64) 96#32]; exact ⟨h96S, trivial, trivial, trivial⟩)
  dsimp only at hblkPC
  let imPC := imCp.writeWord ((c1Sp + 96#32).extractLsb' 2 10) 0#32
  have himPC : rPC.2.1 = imPC := by
    simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      hspCp, show getSReg cCp .x0 = 0#32 from rfl, i64w (96 : Int64) 96#32, imPC]
  have hldPC : MegaImemLoaded 1 imPC := megaImemLoaded_writeWord_stack hldCp h96S
  have hagPC : imemAgreeOutside imCp imPC 904 905 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 96#32) (by decide) (by decide) (by decide)
  have hpcPC : rPC.1.pc = 0x560#32 := by rw [evalMegaBlock_pc, hpcCp]; decide
  have hntPC : rPC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCp
  have hnpPC : rPC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCp
  have hrd9 : readWords imPC (c1Slot 2) 9 = ws ++ [0#32] := by
    have hsp9 := readWords_append imPC (c1Slot 2) 8 1 (by decide)
    rw [hsp9]
    have h8eq : readWords imPC (c1Slot 2) 8 = ws := by
      rw [readWords_eq_of_agreeOutside hagPC (by decide) (by decide) (Or.inl (by decide)), hrdCp]
    have h1eq : readWords imPC (c1Slot 2 + 32#32) 1 = [0#32] := by
      rw [readWords_cons imPC (c1Slot 2 + 32#32) 0 (by decide),
        show c1Slot 2 + 32#32 = c1Sp + 96#32 by decide]
      exact congrArg (· :: []) (WordMem.readWord_writeWord_same _ _ _)
    rw [h8eq, h1eq]
  have hnat9 : words32Nat (ws ++ [0#32]) = words32Nat ws := by
    rw [words32Nat_append]
    simp [words32Nat]
  -- 4. Main wNAF loop
  obtain ⟨trLp, cLp, imLp, hcmLp, hexLp, hpcLp, hntLp, hnpLp, hldLp, hspLp, h7Lp, hlenLp,
      hhwsLp, _, hpresLp⟩ :=
    wnaf_loop_exec w baseIdx hw hbase 256 (Nat.le_refl _) 260 (by decide) rPC.1 imPC outPtr
      (ws ++ [0#32]) 0 0 (by simp [hwsL])
        (by rw [hnat9]; exact Nat.le_of_lt (by simpa [hwsL] using words32Nat_lt ws))
      (by decide) (by rcases hw with rfl | rfl <;> decide) houtLo hout2 (by simpa using houtHi)
        houtDisj hrd9 hpcPC hntPC hnpPC hldPC
      (by simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte, hspCp])
      (by simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte, h3Cp])
      (by simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw7,
        reduceCtorEq, ↓reduceIte, getSReg_x0_w]; decide)
      (by simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw7, ↓reduceIte, getSReg_x0_w]; decide)
      (by simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte, h8Cp])
      (by simp only [rPC, wnafPostCopyOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw7, reduceCtorEq, ↓reduceIte, h9Cp])
  rw [hnat9] at h7Lp hlenLp hhwsLp hpresLp
  -- 5. Epilogue + ret
  have hraLp : imLp.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra := by
    have hi : ((c1Sp + 548#32).extractLsb' 2 10).toNat = 1017 := by decide
    have houtLt : (outPtr.toNat + 2 * (wnafEnc w (words32Nat ws)).length + 3) / 4 ≤ 1016 := by
      have : (wnafEnc w (words32Nat ws)).length ≤ 256 / w + 1 := by simpa [wnafEnc] using hlenLp
      omega
    rw [hpresLp _ (by rw [hi]; omega)
      (by rw [hi]; simpa [wnafEnc] using show ¬ (outPtr.toNat / 4 ≤ 1017 ∧
        1017 < (outPtr.toNat + 2 * (wnafEnc w (words32Nat ws)).length + 3) / 4) by omega)]
    rw [hagPC _ (Or.inr (by rw [hi]; omega)), hagCp _ (Or.inr (by rw [hi]; decide))]
    exact WordMem.readWord_writeWord_same _ _ _
  let rEpi := evalMegaBlock wnafEpiOps cLp imLp []
  have hblkEpi := coreIoExec_of_megaBlock 1 2 0x600 wnafEpiOps cert_wnafEpi cLp imLp []
    hpcLp hntLp hnpLp hldLp
    (by simp only [wnafEpiOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspLp, i64w (548 : Int64) 548#32]
        exact ⟨trivial, h548L, trivial⟩)
  dsimp only at hblkEpi
  have hpcEpi : rEpi.1.pc = 0x606#32 := by rw [evalMegaBlock_pc, hpcLp]; decide
  have hntEpi : rEpi.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLp
  have hnpEpi : rEpi.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLp
  have h1Epi : getSReg rEpi.1 .x1 = ra := by
    simp only [rEpi, wnafEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
      hspLp, i64w (548 : Int64) 548#32, hraLp]
  have h2Epi : getSReg rEpi.1 .x2 = c1Sp := by
    simp only [rEpi, wnafEpiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hspLp]
  have h10Epi : getSReg rEpi.1 .x10 = w32 (wnafEnc w (words32Nat ws)).length := by
    simp only [rEpi, wnafEpiOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte,
      show getSReg cLp .x0 = 0#32 from rfl, BitVec.zero_add, h7Lp, Nat.zero_add]
    rfl
  have hret := coreIoExec_jalr 1 0x606 .x1 cert_wnafRet rEpi.1 imLp hpcEpi hntEpi hnpEpi hldLp
    (by rw [h1Epi]; exact hraEv)
  have hblkPro' : CoreIoExec 1 (evalMegaBlock wnafProOps c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = rPro.1 ∧ im = imPro) :=
    hblkPro.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himPro ▸ h.2.1⟩)
  have hblkPC' : CoreIoExec 1 (evalMegaBlock wnafPostCopyOps cCp imCp []).2.2.2
      (fun c im => c = cCp ∧ im = imCp) (fun c im => c = rPC.1 ∧ im = imPC) :=
    hblkPC.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himPC ▸ h.2.1⟩)
  have hrun := (((((hblkPro'.trans hjCp).trans
    (hexCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkPC'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    hexLp).trans
    ((hblkEpi.trans (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
  refine ⟨_, { rEpi.1 with pc := getSReg rEpi.1 .x1 }, imLp, ?_,
    hrun, h1Epi, hntEpi, hnpEpi, hldLp,
    by rw [getSReg_with_pc]; exact h2Epi,
    by rw [getSReg_with_pc]; exact h10Epi,
    by simpa [wnafEnc] using hlenLp,
    by simpa [wnafEnc] using hhwsLp, ?_⟩
  · simp only [commProj_append,
      show commProj (evalMegaBlock wnafProOps c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x558#32, .pure)] = [] from rfl, hcmCp,
      show commProj (evalMegaBlock wnafPostCopyOps cCp imCp []).2.2.2 = [] from rfl, hcmLp,
      show commProj (evalMegaBlock wnafEpiOps cLp imLp []).2.2.2 = [] from rfl,
      show commProj [(0x606#32, .pure)] = [] from rfl, List.nil_append]
  · intro wIdx hNotBuf hNotRa hNotOut
    have h896 : (c1Slot 2).toNat / 4 = 896 := by decide
    rw [h896] at hagCp
    rw [hpresLp wIdx hNotBuf (by simpa [wnafEnc] using hNotOut),
      hagPC wIdx (by omega), hagCp wIdx (by omega), hagPro wIdx (by omega)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
