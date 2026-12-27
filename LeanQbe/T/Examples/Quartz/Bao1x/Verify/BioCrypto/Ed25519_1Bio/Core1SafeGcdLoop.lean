/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcd

/-!
# Assembly-Level `sg_update_de` and Full 20-Round SafeGCD Loop (`Ed25519_1Bio.Core1SafeGcdLoop`)

Completes the assembly-level verification of the SafeGCD inversion engine in `ed25519_1core.bin`:
1. `core1_sg_update_de_spec` (`0x7a6..0x814`): 8-limb modular linear combination
   `u * d + v * e (mod p25519)` with fold into `(0, 7 * 2^253)`.
2. `sg_loop_round` (`0x658..0x6ae`): single round of `.Lsg_loop` (rounds `0..18` full update +
   round `19` exit to `.Lsg_done`).
3. `sg_done_spec` (`0x6b0..0x6ca`): final `fe_freeze`, `p - d_new` conditional negation via
   `f_new[2]` sign word, and stack restore (`addi sp, sp, 48`).
4. `core1_safegcd_spec` (`0x658..0x6ca`): full 20-round (590-step) SafeGCD inversion producing
   `feInvChain z` in slot `1016`, parameterized solely by `SafeGcd590Assumptions`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519 (feInvChain)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Spec divstep2MatStep divstep2Iter DivstepMat safeGcdSteps590 inv2_590
   safeGcdInv590 safeGcdInvGen safeGcdInv590_eq_feInvChain SafeGcd590Assumptions modP)

@[expose] public section

/-! ## 1. PC Trace Definitions -/

def sgDeMacIterPcs : List (BitVec 32) :=
  [0x000007b2#32] ++ sgMacStepPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x7b4 3) ++ [0x000007bc#32]

def sgDeAddmIterPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x7f4 11) ++ [0x00000810#32]

def sgUpdateDePcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x7a6 6) ++
  ((List.range 8).flatMap fun _ => sgDeMacIterPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x7c0 11) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x7e0 7) ++
  ((List.range 8).flatMap fun _ => sgDeAddmIterPcs) ++
  [0x00000812#32, 0x00000814#32]

def sgRoundPcs (i : Nat) : List (BitVec 32) :=
  let s10' := 19 - i
  let lim := min (s10' / 2 + 2) 8
  let n := if i < 19 then 30 else 20
  let pHead :=
    fastBlockPcs (decodeRangeTree core1Tree 0x658 2) ++ [0x0000065c#32] ++
    (if i < 19 then [] else [0x00000660#32]) ++
    fastBlockPcs (decodeRangeTree core1Tree 0x662 3) ++ [0x00000668#32] ++
    divstepsNPcs n ++
    fastBlockPcs (decodeRangeTree core1Tree 0x66a 4) ++ [0x00000674#32] ++
    (if s10' / 2 + 2 < 8 then [] else [0x00000678#32]) ++
    fastBlockPcs (decodeRangeTree core1Tree 0x67a 5) ++ [0x00000684#32] ++
    sgUpdateFgPcs lim ++
    [0x00000686#32, 0x00000688#32] ++ sgUpdateDePcs ++
    fastBlockPcs (decodeRangeTree core1Tree 0x68a 3) ++ [0x00000690#32]
  if i < 19 then
    pHead ++ fastBlockPcs (decodeRangeTree core1Tree 0x694 2) ++ [0x00000698#32] ++
    sgUpdateFgPcs lim ++
    [0x0000069a#32, 0x0000069c#32] ++ sgUpdateDePcs ++
    fastBlockPcs (decodeRangeTree core1Tree 0x69e 4) ++ [0x000006a6#32] ++
    copyWPcs (lim + 1) ++
    fastBlockPcs (decodeRangeTree core1Tree 0x6a8 2) ++ [0x000006ac#32] ++
    copyW8Pcs ++ [0x000006ae#32]
  else pHead

def sgDonePcs : List (BitVec 32) :=
  [0x000006b0#32, 0x000006b2#32] ++ feFreezePcs ++
  [0x000006b4#32, 0x000006b6#32] ++ initPPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x6b8 3) ++ [0x000006be#32] ++ feSubPcs ++
  [0x000006c0#32] ++ push8Pcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x6c2 3) ++ [0x000006c8#32] ++ frzCmovPcs ++
  [0x000006ca#32]

def safeGcdPcs : List (BitVec 32) :=
  ((List.range 20).flatMap sgRoundPcs) ++ sgDonePcs

/-! ## 2. `sg_update_de` Verification (`0x7a6..0x814`) -/

private theorem memVal8_eq_memUnsignedVal (fs : FastState) (baseW : Nat) :
    (memVal8 fs baseW : Int) = memUnsignedVal fs baseW 8 := by
  simp only [memVal8, memSlice8, limbs32Val, memUnsignedVal, Int.natCast_add, Int.natCast_mul,
    Int.natCast_pow, Int.natCast_zero, Int.mul_zero, Int.add_zero]
  grind

private theorem memUnsignedVal_bounds (fs : FastState) (baseW : Nat) :
    ∀ k : Nat, 0 ≤ memUnsignedVal fs baseW k ∧ memUnsignedVal fs baseW k < 2 ^ (32 * k)
  | 0 => by simp [memUnsignedVal]
  | k + 1 => by
    have ⟨h0, h1⟩ := memUnsignedVal_bounds fs (baseW + 1) k
    have hw := (fs.mem (BitVec.ofNat 10 baseW)).isLt
    rw [memUnsignedVal]
    have hp : (2 : Int) ^ (32 * (k + 1)) = 2 ^ 32 * 2 ^ (32 * k) := by
      rw [← Int.pow_add]
      congr 1
      omega
    have hmul : (2 : Int) ^ 32 * memUnsignedVal fs (baseW + 1) k ≤
        2 ^ 32 * (2 ^ (32 * k) - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    have hnn : 0 ≤ (2 : Int) ^ 32 * memUnsignedVal fs (baseW + 1) k :=
      Int.mul_nonneg (by decide) h0
    omega

private theorem bv32_shl1_or_1 (t0 : BitVec 32) : (t0 <<< 1) ||| 1#32 = (t0 <<< 1) + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  have hlt : t0.toNat * 2 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hev : (t0.toNat * 2 % 2 ^ 32) % 2 = 0 := by omega
  have hlor : (t0.toNat * 2 % 2 ^ 32) ||| 1 = (t0.toNat * 2 % 2 ^ 32) + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
    cases i with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one, hev]
      have h1 : (t0.toNat * 2 % 2 ^ 32 + 1) % 2 = 1 := by omega
      simp [h1]
    | succ k =>
      have hdiv : (t0.toNat * 2 % 2 ^ 32 + 1) / 2 ^ (k + 1) =
          (t0.toNat * 2 % 2 ^ 32) / 2 ^ (k + 1) := by
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      have h1 : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k + 1)
        omega)
      simp [hdiv, h1]
  rw [hlor]
  omega

private theorem bv32_lt31_or_msb (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    (x ||| 0x80000000#32).toNat = x.toNat + 2 ^ 31 := by
  rw [BitVec.toNat_or]
  have hmsb : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := by decide
  rw [hmsb]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 31
  · have hdvd : 2 ^ i ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨q, hq⟩
    have hqEv : q % 2 = 0 := by
      have h31 : 2 ^ 31 = 2 ^ i * (2 * 2 ^ (30 - i)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1
        omega
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have : q = 2 * 2 ^ (30 - i) := Nat.eq_of_mul_eq_mul_left hpos (hq.symm.trans h31)
      omega
    have hdiv : (x.toNat + 2 ^ 31) / 2 ^ i = x.toNat / 2 ^ i + q := by
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
    have hne : decide (31 = i) = false := decide_eq_false (Nat.ne_of_gt hi)
    rw [hne, Bool.or_false, hdiv]
    simp only [decide_eq_decide]
    omega
  · by_cases heq : i = 31
    · subst heq
      simp only [decide_true, Bool.or_true]
      symm
      rw [decide_eq_true_eq]
      omega
    · have hgt : 31 < i := by omega
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : x.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (x.toNat + 2 ^ 31) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have hne : decide (31 = i) = false := decide_eq_false (Nat.ne_of_lt hgt)
      rw [hne, Bool.or_false, h1, h2]

private theorem sg_de_mac_step (cid : CoreId) (fs s : FastState)
    (dstW : Nat) (u v : Int) (j : Nat)
    (hdst : dstW = 1008 ∨ dstW = 1016) (hj : j < 8) (huv : iabs u + iabs v ≤ 2 ^ 30)
    (hpc : s.pc = 0x000007b2#32)
    (hx8 : s.getR .x8 = BitVec.ofInt 32 u) (hx9 : s.getR .x9 = BitVec.ofInt 32 v)
    (hx11 : s.getR .x11 = BitVec.ofNat 32 (4 * (1000 + j)))
    (hx12 : s.getR .x12 = BitVec.ofNat 32 (4 * (1008 + j)))
    (hx7 : s.getR .x7 = BitVec.ofNat 32 (4 * (dstW + j)))
    (hx6 : s.getR .x6 = BitVec.ofNat 32 (8 - j))
    (hc : iabs (s.getR .x5).toInt ≤ 2 ^ 30)
    (hFm : ∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = fs.mem a)
    (hSum : memUnsignedVal s dstW j + 2 ^ (32 * j) * (s.getR .x5).toInt =
      u * memUnsignedVal fs 1000 j + v * memUnsignedVal fs 1008 j) :
    ∃ s', Core1Pure cid sgDeMacIterPcs s s' ∧
      s'.pc = (if j + 1 < 8 then 0x000007b2#32 else 0x000007c0#32) ∧
      s'.getR .x15 = s'.mem (BitVec.ofNat 10 (dstW + j)) ∧
      s'.getR .x11 = BitVec.ofNat 32 (4 * (1000 + (j + 1))) ∧
      s'.getR .x12 = BitVec.ofNat 32 (4 * (1008 + (j + 1))) ∧
      s'.getR .x7 = BitVec.ofNat 32 (4 * (dstW + (j + 1))) ∧
      s'.getR .x6 = BitVec.ofNat 32 (8 - (j + 1)) ∧
      iabs (s'.getR .x5).toInt ≤ 2 ^ 30 ∧
      (∀ r : SReg, r ≠ .x1 → r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → r ≠ .x12 → r ≠ .x14 →
        r ≠ .x5 → r ≠ .x3 → r ≠ .x4 → r ≠ .x7 → r ≠ .x6 → s'.getR r = s.getR r) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + (j + 1) ≤ a.toNat → s'.mem a = fs.mem a) ∧
      memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * (s'.getR .x5).toInt =
        u * memUnsignedVal fs 1000 (j + 1) + v * memUnsignedVal fs 1008 (j + 1) ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  have hJ := sg_ctrl_step cid 1 (by decide) 0x7b2 (.jal .x1 0xffffffc2#32) 2 s rfl rfl hpc trivial
  obtain ⟨sJ, hsJeq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xffffffc2#32) 2 s := ⟨_, rfl⟩
  replace hJ := hsJeq ▸ hJ
  have hsJpc : sJ.pc = 0x00000774#32 := by
    rw [hsJeq]
    dsimp only [execFastOp]
    rw [hpc]
    decide
  have hsJ1 : sJ.getR .x1 = 0x000007b4#32 := by
    rw [hsJeq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hpc]
    decide
  have hsJR : ∀ r, r ≠ .x1 → sJ.getR r = s.getR r := fun r hr => by
    rw [hsJeq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hr)]
  have hsJm : sJ.mem = s.mem := by
    rw [hsJeq]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR]
  have ⟨sM, hM, hMpc, hMv, hMc, hM11, hM12, hMfr, hMm, hMf0, hMf1, hMf2, hMf3⟩ :=
    core1_sg_mac_step_spec cid sJ (1000 + j) (1008 + j) u v 0x000007b4#32
      (by omega) (by omega) huv (by rw [hsJR .x5 (by decide)]; exact hc) (by decide)
      hsJpc hsJ1 (by rw [hsJR .x8 (by decide), hx8]) (by rw [hsJR .x9 (by decide), hx9])
      (by rw [hsJR .x11 (by decide), hx11]) (by rw [hsJR .x12 (by decide), hx12])
  have hM7 : sM.getR .x7 = BitVec.ofNat 32 (4 * (dstW + j)) := by
    rw [hMfr .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hsJR .x7 (by decide), hx7]
  have hM6 : sM.getR .x6 = BitVec.ofNat 32 (8 - j) := by
    rw [hMfr .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), hsJR .x6 (by decide), hx6]
  have hC3 := cert_sg_blk 3 (by decide) _ _ _ _ rfl
  have hsw : ed25519_1core.imageBytes ≤ (sM.getR .x7 + 0#32).toNat ∧
      (sM.getR .x7 + 0#32).toNat < 0x1000 ∧ (sM.getR .x7 + 0#32).extractLsb' 0 2 = 0#2 := by
    rw [hM7]
    exact bv32_sw_ready (dstW + j) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hB3 := Core1Pure.of_straight cid _ 0x7b4 0x7bc _ sM hC3.1 hC3.2.1 hC3.2.2 hMpc
    (by simp only [opsReady, fastOpReady]; exact ⟨hsw, trivial, trivial, trivial⟩)
  obtain ⟨s3a, hs3aeq⟩ : ∃ x, x = execOpsPure [.sw .x15 .x7 0#32, .addi .x7 .x7 4#32,
      .addi .x6 .x6 0xffffffff#32] sM := ⟨_, rfl⟩
  obtain ⟨s3, hs3eq⟩ : ∃ x, x = { s3a with pc := 0x000007bc#32 } := ⟨_, rfl⟩
  replace hB3 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x7b4 3)) sM s3 := by
    rw [hs3eq, hs3aeq]
    exact hB3
  have hIdx : (sM.getR .x7 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + j) := by
    rw [hM7]
    simpa using extractWordIdx_add (dstW + j) 0 (by omega)
  have hs3R : ∀ r, r ≠ .x7 → r ≠ .x6 → s3.getR r = sM.getR r := fun r ha hb => by
    rw [hs3eq, getR_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha), getR_writeMem]
  have hs3_7 : s3.getR .x7 = BitVec.ofNat 32 (4 * (dstW + (j + 1))) := by
    rw [hs3eq, getR_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), getR_writeMem, hM7]
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + j) 1 (by omega)
  have hs3_6 : s3.getR .x6 = BitVec.ofNat 32 (8 - (j + 1)) := by
    rw [hs3eq, getR_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_writeMem, hM6]
    have hdec := bv32_dec_ofNat (8 - j) 0 (by omega) (by omega)
    simpa [show 8 - j - 1 = 8 - (j + 1) by omega] using hdec
  have hs3m : s3.mem = (s.writeMem (BitVec.ofNat 10 (dstW + j)) (sM.getR .x15)).mem := by
    rw [hs3eq, mem_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR, hIdx]
    funext a
    rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, hMm, hsJm]
  have hBr := sg_ctrl_step cid 2 (by decide) 0x7bc (.bne .x6 .x0 0xfffffff6#32) 4 s3 rfl rfl
    (by rw [hs3eq]) trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.bne .x6 .x0 0xfffffff6#32) 4 s3 := ⟨_, rfl⟩
  replace hBr := hs'eq ▸ hBr
  have hs'pc : s'.pc = (if j + 1 < 8 then 0x000007b2#32 else 0x000007c0#32) := by
    rw [hs'eq]
    dsimp only [execFastOp]
    rw [hs3_6, core1_getR_x0, hs3eq]
    by_cases hlt : j + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (j + 1)) != 0#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 - (j + 1) < 2 ^ 32)] at this
        omega
      simp only [hlt, hne, ↓reduceIte]
      decide
    · have heq : (BitVec.ofNat 32 (8 - (j + 1)) != 0#32) = false := by
        rw [show 8 - (j + 1) = 0 by omega]
        rfl
      simp only [hlt, heq, ↓reduceIte]
      decide
  have hs'R : ∀ r, s'.getR r = s3.getR r := fun r => by
    rw [hs'eq]
    dsimp only [execFastOp]
    rfl
  have hs'm : s'.mem = s3.mem := by
    rw [hs'eq]
    dsimp only [execFastOp]
  have hMem1 : sJ.mem (BitVec.ofNat 10 (1000 + j)) = fs.mem (BitVec.ofNat 10 (1000 + j)) := by
    rw [hsJm]
    apply hFm
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1000 + j < 1024)]
    omega
  have hMem2 : sJ.mem (BitVec.ofNat 10 (1008 + j)) = fs.mem (BitVec.ofNat 10 (1008 + j)) := by
    rw [hsJm]
    apply hFm
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1008 + j < 1024)]
    omega
  have hPreEq : memUnsignedVal s' dstW j = memUnsignedVal s dstW j :=
    memUnsignedVal_congr j fun k hk => by
      rw [hs'm, hs3m, core1_mem_writeMem_ite]
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + j) := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + j < 1024)] at this
        omega
      simp only [hne, ↓reduceIte]
  have hAtJ : s'.mem (BitVec.ofNat 10 (dstW + j)) = sM.getR .x15 := by
    rw [hs'm, hs3m, core1_mem_writeMem_ite]
    simp only [↓reduceIte]
  have hSum' : memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * (s'.getR .x5).toInt =
      u * memUnsignedVal fs 1000 (j + 1) + v * memUnsignedVal fs 1008 (j + 1) := by
    rw [memUnsignedVal_snoc, memUnsignedVal_snoc, memUnsignedVal_snoc, hPreEq, hAtJ,
      hs'R .x5, hs3R .x5 (by decide) (by decide)]
    rw [hMem1, hMem2, hsJR .x5 (by decide)] at hMv
    have hpow : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    have hmul : 2 ^ (32 * j) * ((sM.getR .x15).toNat : Int) +
        2 ^ (32 * (j + 1)) * (sM.getR .x5).toInt =
        2 ^ (32 * j) * (u * (fs.mem (BitVec.ofNat 10 (1000 + j))).toNat +
          v * (fs.mem (BitVec.ofNat 10 (1008 + j))).toNat + (s.getR .x5).toInt) := by
      rw [hpow, ← hMv]
      grind
    grind
  refine ⟨s', ((hJ.trans hM).trans hB3).trans hBr, hs'pc,
    by rw [hAtJ, hs'R .x15, hs3R .x15 (by decide) (by decide)],
    by rw [hs'R .x11, hs3R .x11 (by decide) (by decide), hM11, Nat.add_assoc],
    by rw [hs'R .x12, hs3R .x12 (by decide) (by decide), hM12, Nat.add_assoc],
    by rw [hs'R .x7, hs3_7], by rw [hs'R .x6, hs3_6],
    by rw [hs'R .x5, hs3R .x5 (by decide) (by decide)]; exact hMc,
    fun r h1 h15 h11 h13 h12 h14 h5 h3 h4 h7 h6 =>
      (hs'R r).trans ((hs3R r h7 h6).trans
        ((hMfr r h15 h11 h13 h12 h14 h5 h3 h4).trans (hsJR r h1))),
    fun a ha => by
      rw [hs'm, hs3m, core1_mem_writeMem_ite]
      have hne : a ≠ BitVec.ofNat 10 (dstW + j) := by
        intro heq
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFm a (by omega),
    hSum', ?_, ?_, ?_, ?_⟩
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f0_with_pc, hs3eq, f0_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setR, f0_writeMem, hMf0, hsJeq]
    dsimp only [execFastOp]
    rw [f0_with_pc, f0_setR]
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f1_with_pc, hs3eq, f1_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setR, f1_writeMem, hMf1, hsJeq]
    dsimp only [execFastOp]
    rw [f1_with_pc, f1_setR]
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f2_with_pc, hs3eq, f2_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [f2_setR, f2_setR, f2_writeMem, hMf2, hsJeq]
    dsimp only [execFastOp]
    rw [f2_with_pc, f2_setR]
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f3_with_pc, hs3eq, f3_with_pc, hs3aeq]
    dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setR, f3_writeMem, hMf3, hsJeq]
    dsimp only [execFastOp]
    rw [f3_with_pc, f3_setR]

private theorem sg_de_fold_arith (w7 t0 : BitVec 32) (rem7 d e u v : Int)
    (hrem7Lo : 0 ≤ rem7) (hrem7Hi : rem7 < 2 ^ 224)
    (hdLo : 0 ≤ d) (hdHi : d < 7 * 2 ^ 253) (heLo : 0 ≤ e) (heHi : e < 7 * 2 ^ 253)
    (huv : iabs u + iabs v ≤ 2 ^ 30)
    (hEq : rem7 + 2 ^ 224 * (w7.toNat : Int) + 2 ^ 256 * t0.toInt = u * d + v * e) :
    let b31 := w7 >>> 31
    let w7a := w7 <<< 1
    let q := (t0 <<< 1) ||| b31
    let a3 := (w7a >>> 31) ^^^ 1#32
    let t0' := q - a3
    let w7' := (w7a >>> 1) ||| (a3 <<< 31)
    let rem' := rem7 + 2 ^ 224 * (w7'.toNat : Int)
    rem' + 2 ^ 255 * t0'.toInt = u * d + v * e ∧
    0 < rem' + 19 * t0'.toInt ∧
    rem' + 19 * t0'.toInt < 7 * 2 ^ 253 ∧
    (rem' + 19 * t0'.toInt) % p25519 = (u * d + v * e) % p25519 := by
  intro b31 w7a q a3 t0' w7' rem'
  have hw7Lt := w7.isLt
  have ht0B : iabs t0.toInt ≤ 7 * 2 ^ 27 := by
    have hProd : iabs (u * d + v * e) ≤ (iabs u + iabs v) * (7 * 2 ^ 253) := by
      have h1 : iabs (u * d) ≤ iabs u * (7 * 2 ^ 253) := by
        unfold iabs
        by_cases hu : u < 0
        · have hnp : u * d ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hdLo
          by_cases h0 : u * d < 0
          · simp only [hu, h0, ↓reduceIte]
            have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hdHi) (by omega : 0 ≤ -u)
            rw [Int.neg_mul] at this
            omega
          · simp only [hu, h0, ↓reduceIte]
            have := Int.mul_nonneg (by omega : 0 ≤ -u) (by decide : (0 : Int) ≤ 7 * 2 ^ 253)
            omega
        · have hnn : 0 ≤ u * d := Int.mul_nonneg (by omega) hdLo
          simp only [hu, show ¬ u * d < 0 by omega, ↓reduceIte]
          exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hdHi) (by omega)
      have h2 : iabs (v * e) ≤ iabs v * (7 * 2 ^ 253) := by
        unfold iabs
        by_cases hv : v < 0
        · have hnp : v * e ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) heLo
          by_cases h0 : v * e < 0
          · simp only [hv, h0, ↓reduceIte]
            have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt heHi) (by omega : 0 ≤ -v)
            rw [Int.neg_mul] at this
            omega
          · simp only [hv, h0, ↓reduceIte]
            have := Int.mul_nonneg (by omega : 0 ≤ -v) (by decide : (0 : Int) ≤ 7 * 2 ^ 253)
            omega
        · have hnn : 0 ≤ v * e := Int.mul_nonneg (by omega) heLo
          simp only [hv, show ¬ v * e < 0 by omega, ↓reduceIte]
          exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt heHi) (by omega)
      unfold iabs at h1 h2 ⊢
      grind
    have hProd2 : iabs (u * d + v * e) ≤ 2 ^ 256 * (7 * 2 ^ 27) := by
      have := Int.mul_le_mul_of_nonneg_right huv (by decide : (0 : Int) ≤ 7 * 2 ^ 253)
      have hp : (2 : Int) ^ 30 * (7 * 2 ^ 253) = 2 ^ 256 * (7 * 2 ^ 27) := by
        have h1 : (2 : Int) ^ 30 * (7 * 2 ^ 253) = 7 * (2 ^ 30 * 2 ^ 253) := by grind
        have h2 : (2 : Int) ^ 256 * (7 * 2 ^ 27) = 7 * (2 ^ 256 * 2 ^ 27) := by grind
        rw [h1, h2, ← Int.pow_add, ← Int.pow_add]
      omega
    have hremB : 0 ≤ rem7 + 2 ^ 224 * (w7.toNat : Int) ∧
        rem7 + 2 ^ 224 * (w7.toNat : Int) < 2 ^ 256 := by
      have hp : (2 : Int) ^ 224 * 2 ^ 32 = 2 ^ 256 := by decide
      have hmul : (2 : Int) ^ 224 * (w7.toNat : Int) ≤ 2 ^ 224 * (2 ^ 32 - 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
      omega
    unfold iabs at hProd2 ⊢
    omega
  have hb31 : b31.toNat = w7.toNat / 2 ^ 31 := by
    simp [b31, Nat.shiftRight_eq_div_pow]
  have hw7a : w7a.toNat = (w7.toNat * 2) % 2 ^ 32 := by
    simp [w7a, Nat.shiftLeft_eq]
  have hb30 : (w7a >>> 31).toNat = (w7.toNat / 2 ^ 30) % 2 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw7a]
    omega
  have ha3 : a3.toNat = 1 - (w7.toNat / 2 ^ 30) % 2 := by
    dsimp only [a3]
    have hlt2 : (w7a >>> 31).toNat < 2 := by rw [hb30]; omega
    have hcases : (w7a >>> 31) = 0#32 ∨ (w7a >>> 31) = 1#32 := by
      rcases (by omega : (w7a >>> 31).toNat = 0 ∨ (w7a >>> 31).toNat = 1) with h0 | h1
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h1
    rcases hcases with h0 | h1
    · rw [h0] at hb30 ⊢
      have : (w7.toNat / 2 ^ 30) % 2 = 0 := by simpa using hb30.symm
      rw [this]
      decide
    · rw [h1] at hb30 ⊢
      have : (w7.toNat / 2 ^ 30) % 2 = 1 := by simpa using hb30.symm
      rw [this]
      decide
  have hqInt : q.toInt = 2 * t0.toInt + (b31.toNat : Int) := by
    have ht0sh : t0 <<< 1 = BitVec.ofInt 32 (2 * t0.toInt) := by
      have h : t0 <<< 1 = t0 + t0 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
        congr 1
        omega
      have ht0I : t0 = BitVec.ofInt 32 t0.toInt := (@BitVec.ofInt_toInt 32 t0).symm
      calc t0 <<< 1 = t0 + t0 := h
        _ = BitVec.ofInt 32 t0.toInt + BitVec.ofInt 32 t0.toInt := by rw [← ht0I]
        _ = BitVec.ofInt 32 (2 * t0.toInt) := by rw [← BitVec.ofInt_add]; congr 1; omega
    have hb31v : b31 = 0#32 ∨ b31 = 1#32 := by
      rcases (by omega : b31.toNat = 0 ∨ b31.toNat = 1) with h0 | h1
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h1
    have hqAdd : q = (t0 <<< 1) + b31 := by
      dsimp only [q]
      rcases hb31v with h0 | h1
      · rw [h0, BitVec.or_zero, BitVec.add_zero]
      · rw [h1]
        exact bv32_shl1_or_1 t0
    have hqEq : q = BitVec.ofInt 32 (2 * t0.toInt + (b31.toNat : Int)) := by
      have hb31I : b31 = BitVec.ofInt 32 (b31.toNat : Int) := by
        apply BitVec.eq_of_toNat_eq
        have hlt := b31.isLt
        rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        rfl
      calc q = (t0 <<< 1) + b31 := hqAdd
        _ = BitVec.ofInt 32 (2 * t0.toInt) + BitVec.ofInt 32 (b31.toNat : Int) := by
          rw [← ht0sh, ← hb31I]
        _ = BitVec.ofInt 32 (2 * t0.toInt + (b31.toNat : Int)) := by rw [← BitVec.ofInt_add]
    rw [hqEq]
    apply bv32_ofInt_toInt_exact
    · unfold iabs at ht0B; omega
    · unfold iabs at ht0B; omega
  have ht0'Int : t0'.toInt = 2 * t0.toInt + (b31.toNat : Int) - (a3.toNat : Int) := by
    have h1 : t0' = BitVec.ofInt 32 (2 * t0.toInt + (b31.toNat : Int) - (a3.toNat : Int)) := by
      have hqI : q = BitVec.ofInt 32 (2 * t0.toInt + (b31.toNat : Int)) := by
        rw [← hqInt]
        exact (@BitVec.ofInt_toInt 32 q).symm
      have ha3I : a3 = BitVec.ofInt 32 (a3.toNat : Int) := by
        apply BitVec.eq_of_toNat_eq
        have hlt := a3.isLt
        rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        rfl
      calc t0' = q - a3 := rfl
        _ = BitVec.ofInt 32 (2 * t0.toInt + (b31.toNat : Int)) - BitVec.ofInt 32 (a3.toNat : Int) :=
          by
          rw [← hqI, ← ha3I]
        _ = BitVec.ofInt 32 (2 * t0.toInt + (b31.toNat : Int) - (a3.toNat : Int)) := by
          rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
          congr 1
    rw [h1]
    apply bv32_ofInt_toInt_exact
    · unfold iabs at ht0B; omega
    · unfold iabs at ht0B; omega
  have hw7'Nat : w7'.toNat = w7.toNat % 2 ^ 31 + a3.toNat * 2 ^ 31 := by
    have hlo : (w7a >>> 1).toNat = w7.toNat % 2 ^ 31 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw7a]
      omega
    have ha3v : a3 = 0#32 ∨ a3 = 1#32 := by
      rcases (by omega : a3.toNat = 0 ∨ a3.toNat = 1) with h0 | h1
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h1
    dsimp only [w7']
    rcases ha3v with h0 | h1
    · rw [h0]
      simp only [BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.toNat_ofNat]
      simpa using hlo
    · rw [h1]
      have h31 : (1#32 : BitVec 32) <<< 31 = 0x80000000#32 := by decide
      rw [h31, bv32_lt31_or_msb (w7a >>> 1) (by rw [hlo]; exact Nat.mod_lt _ (by decide)), hlo]
      simp only [BitVec.toNat_ofNat]
  have hMain : rem' + 2 ^ 255 * t0'.toInt = u * d + v * e := by
    dsimp only [rem']
    rw [hw7'Nat, ht0'Int, hb31]
    have hwSplit : (w7.toNat : Int) =
      (w7.toNat % 2 ^ 31 : Nat) + 2 ^ 31 * (w7.toNat / 2 ^ 31 : Nat) := by
      omega
    have hp1 : (2 : Int) ^ 224 * 2 ^ 31 = 2 ^ 255 := by decide
    have hp2 : (2 : Int) ^ 256 = 2 ^ 255 * 2 := by decide
    rw [hwSplit, hp2] at hEq
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  have hrem'B : 2 ^ 254 ≤ rem' ∧ rem' < 3 * 2 ^ 254 := by
    dsimp only [rem']
    have hw7'B : 2 ^ 30 ≤ w7'.toNat ∧ w7'.toNat < 3 * 2 ^ 30 := by
      rw [hw7'Nat, ha3]
      omega
    have hp1 : (2 : Int) ^ 224 * 2 ^ 30 = 2 ^ 254 := by decide
    have hp2 : (2 : Int) ^ 224 * (3 * 2 ^ 30 - 1) = 3 * 2 ^ 254 - 2 ^ 224 := by decide
    have hlo :=
      Int.mul_le_mul_of_nonneg_left (by omega : (2 ^ 30 : Int) ≤ w7'.toNat) (by decide : (0 : Int) ≤
      2 ^ 224)
    have hhi :=
      Int.mul_le_mul_of_nonneg_left (by omega : (w7'.toNat : Int) ≤
      3 * 2 ^ 30 - 1) (by decide : (0 : Int) ≤ 2 ^ 224)
    omega
  have h19B : iabs (19 * t0'.toInt) < 2 ^ 36 := by
    rw [ht0'Int]
    unfold iabs at ht0B ⊢
    omega
  have hPos : 0 < rem' + 19 * t0'.toInt := by
    have h254 : (2 : Int) ^ 36 < 2 ^ 254 := by decide
    unfold iabs at h19B
    omega
  have hHi : rem' + 19 * t0'.toInt < 7 * 2 ^ 253 := by
    have h254 : (3 : Int) * 2 ^ 254 + 2 ^ 36 < 7 * 2 ^ 253 := by decide
    unfold iabs at h19B
    omega
  have hMod : (rem' + 19 * t0'.toInt) % p25519 = (u * d + v * e) % p25519 := by
    rw [← hMain]
    have hp : (2 : Int) ^ 255 = (p25519 : Int) + 19 := by decide
    have hdiff : (rem' + 2 ^ 255 * t0'.toInt) =
      (rem' + 19 * t0'.toInt) + (p25519 : Int) * t0'.toInt := by
      rw [hp]
      grind
    rw [hdiff, Int.add_mul_emod_self_left]
  exact ⟨hMain, hPos, hHi, hMod⟩

private theorem sg_de_fold_exec (cid : CoreId) (s : FastState) (dstW : Nat)
    (hdst : dstW = 1008 ∨ dstW = 1016) (hpc : s.pc = 0x000007c0#32)
    (hx10 : s.getR .x10 = BitVec.ofNat 32 (4 * dstW)) :
    let w7 := s.getR .x15
    let t0 := s.getR .x5
    let q := (t0 <<< 1) ||| (w7 >>> 31)
    let a3 := ((w7 <<< 1) >>> 31) ^^^ 1#32
    let t0' := q - a3
    let w7' := ((w7 <<< 1) >>> 1) ||| (a3 <<< 31)
    let lo19 := t0' * 19#32
    let hi19 := rvMulh t0' 19#32
    let sgn19 := hi19.sshiftRight 31
    ∃ s', Core1Pure cid
        (fastBlockPcs (decodeRangeTree core1Tree 0x7c0 11) ++
         fastBlockPcs (decodeRangeTree core1Tree 0x7e0 7)) s s' ∧
      s'.pc = 0x000007f4#32 ∧
      s'.getR .x11 = BitVec.ofNat 32 (4 * dstW) ∧
      s'.getR .x14 = lo19 ∧ s'.getR .x15 = hi19 ∧ s'.getR .x3 = sgn19 ∧
      s'.getR .x5 = 0#32 ∧ s'.getR .x12 = 8#32 ∧
      (∀ r : SReg, r ≠ .x13 → r ≠ .x15 → r ≠ .x5 → r ≠ .x11 → r ≠ .x14 →
        r ≠ .x3 → r ≠ .x12 → s'.getR r = s.getR r) ∧
      s'.mem = (s.writeMem (BitVec.ofNat 10 (dstW + 7)) w7').mem ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  intro w7 t0 q a3 t0' w7' lo19 hi19 sgn19
  have hC4 := cert_sg_blk 4 (by decide) _ _ _ _ rfl
  have hC5 := cert_sg_blk 5 (by decide) _ _ _ _ rfl
  obtain ⟨f1, hf1eq⟩ : ∃ x, x = execOpsPure [.srli .x13 .x15 31, .slli .x15 .x15 1,
      .slli .x5 .x5 1] s := ⟨_, rfl⟩
  obtain ⟨f2, hf2eq⟩ : ∃ x, x = execOpsPure [.or_ .x5 .x5 .x13, .srli .x13 .x15 31,
      .xori .x13 .x13 1#32] f1 := ⟨_, rfl⟩
  obtain ⟨f3, hf3eq⟩ : ∃ x, x = execOpsPure [.sub .x5 .x5 .x13, .srli .x15 .x15 1,
      .slli .x13 .x13 31] f2 := ⟨_, rfl⟩
  obtain ⟨f4, hf4eq⟩ : ∃ x, x = execOpsPure [.or_ .x15 .x15 .x13, .sw .x15 .x10 0x1c#32] f3 :=
    ⟨_, rfl⟩
  have hf1 : f1.getR .x13 = w7 >>> 31 ∧ f1.getR .x15 = w7 <<< 1 ∧ f1.getR .x5 = t0 <<< 1 ∧
      (∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ .x5 → f1.getR r = s.getR r) ∧
      f1.mem = s.mem ∧ f1.f0 = s.f0 ∧ f1.f1 = s.f1 ∧ f1.f2 = s.f2 ∧ f1.f3 = s.f3 := by
    rw [hf1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r ha hb hc => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb),
          getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR, mem_setR], by rw [f0_setR, f0_setR, f0_setR],
      by rw [f1_setR, f1_setR, f1_setR], by rw [f2_setR, f2_setR, f2_setR],
      by rw [f3_setR, f3_setR, f3_setR]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide)]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide)]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide)]
  have hf2 : f2.getR .x5 = q ∧ f2.getR .x13 = a3 ∧ f2.getR .x15 = w7 <<< 1 ∧
      (∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ .x5 → f2.getR r = s.getR r) ∧
      f2.mem = s.mem ∧ f2.f0 = s.f0 ∧ f2.f1 = s.f1 ∧ f2.f2 = s.f2 ∧ f2.f3 = s.f3 := by
    rw [hf2eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r ha hb hc => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm ha), getR_setR_ne _ _ _ _ (Ne.symm ha),
          getR_setR_ne _ _ _ _ (Ne.symm hc), hf1.2.2.2.1 r ha hb hc],
      by rw [mem_setR, mem_setR, mem_setR, hf1.2.2.2.2.1],
      by rw [f0_setR, f0_setR, f0_setR, hf1.2.2.2.2.2.1],
      by rw [f1_setR, f1_setR, f1_setR, hf1.2.2.2.2.2.2.1],
      by rw [f2_setR, f2_setR, f2_setR, hf1.2.2.2.2.2.2.2.1],
      by rw [f3_setR, f3_setR, f3_setR, hf1.2.2.2.2.2.2.2.2]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide), hf1.2.2.1, hf1.1]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hf1.2.1]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hf1.2.1]
  have hf3 : f3.getR .x5 = t0' ∧ f3.getR .x15 = (w7 <<< 1) >>> 1 ∧ f3.getR .x13 = a3 <<< 31 ∧
      (∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ .x5 → f3.getR r = s.getR r) ∧
      f3.mem = s.mem ∧ f3.f0 = s.f0 ∧ f3.f1 = s.f1 ∧ f3.f2 = s.f2 ∧ f3.f3 = s.f3 := by
    rw [hf3eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r ha hb hc => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm ha), getR_setR_ne _ _ _ _ (Ne.symm hb),
          getR_setR_ne _ _ _ _ (Ne.symm hc), hf2.2.2.2.1 r ha hb hc],
      by rw [mem_setR, mem_setR, mem_setR, hf2.2.2.2.2.1],
      by rw [f0_setR, f0_setR, f0_setR, hf2.2.2.2.2.2.1],
      by rw [f1_setR, f1_setR, f1_setR, hf2.2.2.2.2.2.2.1],
      by rw [f2_setR, f2_setR, f2_setR, hf2.2.2.2.2.2.2.2.1],
      by rw [f3_setR, f3_setR, f3_setR, hf2.2.2.2.2.2.2.2.2]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide), hf2.1, hf2.2.1]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hf2.2.2.1]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hf2.2.1]
  have hOps4Split : ([.srli .x13 .x15 31, .slli .x15 .x15 1, .slli .x5 .x5 1,
      .or_ .x5 .x5 .x13, .srli .x13 .x15 31, .xori .x13 .x13 1#32, .sub .x5 .x5 .x13,
      .srli .x15 .x15 1, .slli .x13 .x13 31, .or_ .x15 .x15 .x13, .sw .x15 .x10 0x1c#32] :
      List FastOp) =
      ([.srli .x13 .x15 31, .slli .x15 .x15 1, .slli .x5 .x5 1] ++
       ([.or_ .x5 .x5 .x13, .srli .x13 .x15 31, .xori .x13 .x13 1#32] ++
        ([.sub .x5 .x5 .x13, .srli .x15 .x15 1, .slli .x13 .x13 31] ++
         [.or_ .x15 .x15 .x13, .sw .x15 .x10 0x1c#32]))) := rfl
  have hReady4 : opsReady ed25519_1core.imageBytes
      [.srli .x13 .x15 31, .slli .x15 .x15 1, .slli .x5 .x5 1,
       .or_ .x5 .x5 .x13, .srli .x13 .x15 31, .xori .x13 .x13 1#32, .sub .x5 .x5 .x13,
       .srli .x15 .x15 1, .slli .x13 .x13 31, .or_ .x15 .x15 .x13, .sw .x15 .x10 0x1c#32] s := by
    rw [hOps4Split, opsReady_append, ← hf1eq, opsReady_append, ← hf2eq, opsReady_append, ← hf3eq]
    refine ⟨opsReady_of_alu _ _ _ rfl, opsReady_of_alu _ _ _ rfl, opsReady_of_alu _ _ _ rfl, ?_⟩
    dsimp only [opsReady, execOpPure, fastOpReady]
    refine ⟨trivial, ?_, trivial⟩
    rw [getR_setR_ne _ _ _ _ (by decide), hf3.2.2.2.1 .x10 (by decide) (by decide) (by decide),
      hx10]
    exact bv32_sw_ready dstW 28 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hB4 := Core1Pure.of_straight cid _ 0x7c0 0x7e0 _ s hC4.1 hC4.2.1 hC4.2.2 hpc hReady4
  obtain ⟨s4, hs4eq⟩ : ∃ x, x = { f4 with pc := 0x000007e0#32 } := ⟨_, rfl⟩
  have hsp4 : execOpsPure [.srli .x13 .x15 31, .slli .x15 .x15 1, .slli .x5 .x5 1,
      .or_ .x5 .x5 .x13, .srli .x13 .x15 31, .xori .x13 .x13 1#32, .sub .x5 .x5 .x13,
      .srli .x15 .x15 1, .slli .x13 .x13 31, .or_ .x15 .x15 .x13, .sw .x15 .x10 0x1c#32] s = f4 :=
        by
    rw [hOps4Split, execOpsPure_append, ← hf1eq, execOpsPure_append, ← hf2eq,
      execOpsPure_append, ← hf3eq, ← hf4eq]
  replace hB4 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x7c0 11)) s s4 := by
    rw [hs4eq, ← hsp4]
    exact hB4
  have hIdx7 : (f3.getR .x10 + 0x1c#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + 7) := by
    rw [hf3.2.2.2.1 .x10 (by decide) (by decide) (by decide), hx10]
    exact extractWordIdx_add dstW 7 (by omega)
  have hs4 : s4.pc = 0x000007e0#32 ∧ s4.getR .x5 = t0' ∧
      (∀ r, r ≠ .x13 → r ≠ .x15 → r ≠ .x5 → s4.getR r = s.getR r) ∧
      s4.mem = (s.writeMem (BitVec.ofNat 10 (dstW + 7)) w7').mem ∧
      s4.f0 = s.f0 ∧ s4.f1 = s.f1 ∧ s4.f2 = s.f2 ∧ s4.f3 = s.f3 := by
    refine ⟨by rw [hs4eq],
      by rw [hs4eq, getR_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
         rw [getR_writeMem, getR_setR_ne _ _ _ _ (by decide), hf3.1],
      fun r ha hb hc => by
        rw [hs4eq, getR_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
        rw [getR_writeMem, getR_setR_ne _ _ _ _ (Ne.symm hb), hf3.2.2.2.1 r ha hb hc],
      by rw [hs4eq, mem_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
         rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), hIdx7,
           hf3.2.1, hf3.2.2.1]
         funext a; rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, mem_setR, hf3.2.2.2.2.1],
      by rw [hs4eq, f0_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
         rw [f0_writeMem, f0_setR, hf3.2.2.2.2.2.1],
      by rw [hs4eq, f1_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
         rw [f1_writeMem, f1_setR, hf3.2.2.2.2.2.2.1],
      by rw [hs4eq, f2_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
         rw [f2_writeMem, f2_setR, hf3.2.2.2.2.2.2.2.1],
      by rw [hs4eq, f3_with_pc, hf4eq]; dsimp only [execOpsPure, execOpPure]
         rw [f3_writeMem, f3_setR, hf3.2.2.2.2.2.2.2.2]⟩
  have hB5 := Core1Pure.of_straight cid _ 0x7e0 0x7f4 _ s4 hC5.1 hC5.2.1 hC5.2.2 hs4.1
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨g1, hg1eq⟩ : ∃ x, x = execOpsPure [.add .x11 .x0 .x10, .addi .x13 .x0 19#32,
      .mul .x14 .x5 .x13] s4 := ⟨_, rfl⟩
  obtain ⟨g2, hg2eq⟩ : ∃ x, x = execOpsPure [.mulh .x15 .x5 .x13, .srai .x3 .x15 31] g1 := ⟨_, rfl⟩
  obtain ⟨g3, hg3eq⟩ : ∃ x, x = execOpsPure [.addi .x5 .x0 0#32, .addi .x12 .x0 8#32] g2 := ⟨_, rfl⟩
  obtain ⟨s', hs'eq⟩ : ∃ x, x = { g3 with pc := 0x000007f4#32 } := ⟨_, rfl⟩
  have hsp5 : execOpsPure [.add .x11 .x0 .x10, .addi .x13 .x0 19#32, .mul .x14 .x5 .x13,
      .mulh .x15 .x5 .x13, .srai .x3 .x15 31, .addi .x5 .x0 0#32, .addi .x12 .x0 8#32] s4 = g3 := by
    rw [show ([.add .x11 .x0 .x10, .addi .x13 .x0 19#32, .mul .x14 .x5 .x13,
        .mulh .x15 .x5 .x13, .srai .x3 .x15 31, .addi .x5 .x0 0#32, .addi .x12 .x0 8#32] :
        List FastOp) =
      [.add .x11 .x0 .x10, .addi .x13 .x0 19#32, .mul .x14 .x5 .x13] ++
      ([.mulh .x15 .x5 .x13, .srai .x3 .x15 31] ++ [.addi .x5 .x0 0#32, .addi .x12 .x0 8#32])
      from rfl, execOpsPure_append, ← hg1eq, execOpsPure_append, ← hg2eq, ← hg3eq]
  replace hB5 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x7e0 7)) s4 s' := by
    rw [hs'eq, ← hsp5]
    exact hB5
  have hg1 : g1.getR .x11 = BitVec.ofNat 32 (4 * dstW) ∧ g1.getR .x13 = 19#32 ∧
      g1.getR .x14 = lo19 ∧ g1.getR .x5 = t0' ∧
      (∀ r, r ≠ .x11 → r ≠ .x13 → r ≠ .x14 → g1.getR r = s4.getR r) ∧
      g1.mem = s4.mem ∧ g1.f0 = s.f0 ∧ g1.f1 = s.f1 ∧ g1.f2 = s.f2 ∧ g1.f3 = s.f3 := by
    rw [hg1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, ?_, fun r ha hb hc => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb),
          getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR, mem_setR],
      by rw [f0_setR, f0_setR, f0_setR, hs4.2.2.2.2.1],
      by rw [f1_setR, f1_setR, f1_setR, hs4.2.2.2.2.2.1],
      by rw [f2_setR, f2_setR, f2_setR, hs4.2.2.2.2.2.2.1],
      by rw [f3_setR, f3_setR, f3_setR, hs4.2.2.2.2.2.2.2]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add,
        hs4.2.2.1 .x10 (by decide) (by decide) (by decide), hx10]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        core1_getR_x0, BitVec.zero_add]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        core1_getR_x0, BitVec.zero_add, hs4.2.1]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hs4.2.1]
  have hg2 : g2.getR .x15 = hi19 ∧ g2.getR .x3 = sgn19 ∧
      (∀ r, r ≠ .x15 → r ≠ .x3 → g2.getR r = g1.getR r) ∧
      g2.mem = s4.mem ∧ g2.f0 = s.f0 ∧ g2.f1 = s.f1 ∧ g2.f2 = s.f2 ∧ g2.f3 = s.f3 := by
    rw [hg2eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR, hg1.2.2.2.2.2.1],
      by rw [f0_setR, f0_setR, hg1.2.2.2.2.2.2.1],
      by rw [f1_setR, f1_setR, hg1.2.2.2.2.2.2.2.1],
      by rw [f2_setR, f2_setR, hg1.2.2.2.2.2.2.2.2.1],
      by rw [f3_setR, f3_setR, hg1.2.2.2.2.2.2.2.2.2]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), hg1.2.2.2.1, hg1.2.1]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_same _ _ _ (by decide), hg1.2.2.2.1, hg1.2.1]
  have hs'R : ∀ r, r ≠ .x5 → r ≠ .x12 → s'.getR r = g2.getR r := fun r ha hb => by
    rw [hs'eq, getR_with_pc, hg3eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)]
  refine ⟨s', hB4.trans hB5, by rw [hs'eq],
    (hs'R .x11 (by decide)
      (by decide)).trans ((hg2.2.2.1 .x11 (by decide) (by decide)).trans hg1.1),
    (hs'R .x14 (by decide)
      (by decide)).trans ((hg2.2.2.1 .x14 (by decide) (by decide)).trans hg1.2.2.1),
    (hs'R .x15 (by decide) (by decide)).trans hg2.1,
    (hs'R .x3 (by decide) (by decide)).trans hg2.2.1,
    by rw [hs'eq, getR_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), core1_getR_x0,
         BitVec.zero_add],
    by rw [hs'eq, getR_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add],
    fun r h13 h15 h5 h11 h14 h3 h12 =>
      (hs'R r h5 h12).trans ((hg2.2.2.1 r h15 h3).trans
        ((hg1.2.2.2.2.1 r h11 h13 h14).trans (hs4.2.2.1 r h13 h15 h5))),
    by rw [hs'eq, mem_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [mem_setR, mem_setR, hg2.2.2.2.1, hs4.2.2.2.1],
    by rw [hs'eq, f0_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [f0_setR, f0_setR, hg2.2.2.2.2.1],
    by rw [hs'eq, f1_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [f1_setR, f1_setR, hg2.2.2.2.2.2.1],
    by rw [hs'eq, f2_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [f2_setR, f2_setR, hg2.2.2.2.2.2.2.1],
    by rw [hs'eq, f3_with_pc, hg3eq]; dsimp only [execOpsPure, execOpPure]
       rw [f3_setR, f3_setR, hg2.2.2.2.2.2.2.2]⟩

private def addmWord (lo hi sgn : BitVec 32) : Nat → BitVec 32
  | 0 => lo
  | 1 => hi
  | _ => sgn

private theorem sg_de_addm_step (cid : CoreId) (sBase s : FastState)
    (dstW j : Nat) (lo hi sgn : BitVec 32)
    (hdst : dstW = 1008 ∨ dstW = 1016) (hj : j < 8)
    (hpc : s.pc = 0x000007f4#32)
    (hx11 : s.getR .x11 = BitVec.ofNat 32 (4 * (dstW + j)))
    (hx12 : s.getR .x12 = BitVec.ofNat 32 (8 - j))
    (hx14 : s.getR .x14 = addmWord lo hi sgn j)
    (hx15 : s.getR .x15 = addmWord lo hi sgn (j + 1))
    (hx3 : s.getR .x3 = sgn)
    (hc : (s.getR .x5).toNat ≤ 1)
    (hFm : ∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = sBase.mem a)
    (hSum : memUnsignedVal s dstW j + 2 ^ (32 * j) * ((s.getR .x5).toNat : Int) =
      memUnsignedVal sBase dstW j +
        ((List.range j).map fun k => (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum) :
    ∃ s', Core1Pure cid sgDeAddmIterPcs s s' ∧
      s'.pc = (if j + 1 < 8 then 0x000007f4#32 else 0x00000812#32) ∧
      s'.getR .x11 = BitVec.ofNat 32 (4 * (dstW + (j + 1))) ∧
      s'.getR .x12 = BitVec.ofNat 32 (8 - (j + 1)) ∧
      s'.getR .x14 = addmWord lo hi sgn (j + 1) ∧
      s'.getR .x15 = addmWord lo hi sgn (j + 2) ∧
      s'.getR .x3 = sgn ∧
      (s'.getR .x5).toNat ≤ 1 ∧
      (∀ r : SReg, r ≠ .x13 → r ≠ .x4 → r ≠ .x6 → r ≠ .x5 → r ≠ .x14 →
        r ≠ .x15 → r ≠ .x11 → r ≠ .x12 → s'.getR r = s.getR r) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + (j + 1) ≤ a.toNat → s'.mem a = sBase.mem a) ∧
      memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * ((s'.getR .x5).toNat : Int) =
        memUnsignedVal sBase dstW (j + 1) +
          ((List.range (j + 1)).map fun k =>
            (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 := by
  have hC6 := cert_sg_blk 6 (by decide) _ _ _ _ rfl
  obtain ⟨a1, ha1eq⟩ : ∃ x, x = execOpsPure [.lw .x13 .x11 0#32, .add .x13 .x13 .x14,
      .sltu .x4 .x13 .x14] s := ⟨_, rfl⟩
  obtain ⟨a2, ha2eq⟩ : ∃ x, x = execOpsPure [.add .x13 .x13 .x5, .sw .x13 .x11 0#32,
      .sltu .x6 .x13 .x5] a1 := ⟨_, rfl⟩
  obtain ⟨a3, ha3eq⟩ : ∃ x, x = execOpsPure [.add .x5 .x4 .x6, .add .x14 .x0 .x15,
      .add .x15 .x0 .x3] a2 := ⟨_, rfl⟩
  obtain ⟨a4, ha4eq⟩ : ∃ x, x = execOpsPure [.addi .x11 .x11 4#32,
      .addi .x12 .x12 0xffffffff#32] a3 := ⟨_, rfl⟩
  have hIdx : (s.getR .x11 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + j) := by
    rw [hx11]
    simpa using extractWordIdx_add (dstW + j) 0 (by omega)
  let x := s.mem (BitVec.ofNat 10 (dstW + j))
  let y := addmWord lo hi sgn j
  let cin := s.getR .x5
  let s1 := x + y
  let c1 : BitVec 32 := if s1 < y then 1#32 else 0#32
  let s2 := s1 + cin
  let c2 : BitVec 32 := if s2 < cin then 1#32 else 0#32
  have ha1 : a1.getR .x13 = s1 ∧ a1.getR .x4 = c1 ∧
      (∀ r, r ≠ .x13 → r ≠ .x4 → a1.getR r = s.getR r) ∧
      a1.mem = s.mem ∧ a1.f0 = s.f0 ∧ a1.f1 = s.f1 ∧ a1.f2 = s.f2 ∧ a1.f3 = s.f3 := by
    rw [ha1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha),
          getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR, mem_setR], by rw [f0_setR, f0_setR, f0_setR],
      by rw [f1_setR, f1_setR, f1_setR], by rw [f2_setR, f2_setR, f2_setR],
      by rw [f3_setR, f3_setR, f3_setR]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hIdx, hx14]
      rfl
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hIdx, hx14]
      rfl
  have hOps6Split : ([.lw .x13 .x11 0#32, .add .x13 .x13 .x14, .sltu .x4 .x13 .x14,
      .add .x13 .x13 .x5, .sw .x13 .x11 0#32, .sltu .x6 .x13 .x5, .add .x5 .x4 .x6,
      .add .x14 .x0 .x15, .add .x15 .x0 .x3, .addi .x11 .x11 4#32,
      .addi .x12 .x12 0xffffffff#32] : List FastOp) =
      ([.lw .x13 .x11 0#32, .add .x13 .x13 .x14, .sltu .x4 .x13 .x14] ++
       ([.add .x13 .x13 .x5, .sw .x13 .x11 0#32, .sltu .x6 .x13 .x5] ++
        ([.add .x5 .x4 .x6, .add .x14 .x0 .x15, .add .x15 .x0 .x3] ++
         [.addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32]))) := rfl
  have hReady6 : opsReady ed25519_1core.imageBytes
      [.lw .x13 .x11 0#32, .add .x13 .x13 .x14, .sltu .x4 .x13 .x14,
       .add .x13 .x13 .x5, .sw .x13 .x11 0#32, .sltu .x6 .x13 .x5, .add .x5 .x4 .x6,
       .add .x14 .x0 .x15, .add .x15 .x0 .x3, .addi .x11 .x11 4#32,
       .addi .x12 .x12 0xffffffff#32] s := by
    rw [hOps6Split, opsReady_append, ← ha1eq, opsReady_append, ← ha2eq, opsReady_append, ← ha3eq]
    refine ⟨?_, ?_, opsReady_of_alu _ _ _ rfl, opsReady_of_alu _ _ _ rfl⟩
    · dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨?_, trivial, trivial, trivial⟩
      rw [hx11]
      exact bv32_lw_ready (dstW + j) 0 (by omega) rfl
    · dsimp only [opsReady, execOpPure, fastOpReady]
      refine ⟨trivial, ?_, trivial, trivial⟩
      rw [getR_setR_ne _ _ _ _ (by decide), ha1.2.2.1 .x11 (by decide) (by decide), hx11]
      exact bv32_sw_ready (dstW + j) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hB6 := Core1Pure.of_straight cid _ 0x7f4 0x810 _ s hC6.1 hC6.2.1 hC6.2.2 hpc hReady6
  obtain ⟨s6, hs6eq⟩ : ∃ x, x = { a4 with pc := 0x00000810#32 } := ⟨_, rfl⟩
  have hsp6 : execOpsPure [.lw .x13 .x11 0#32, .add .x13 .x13 .x14, .sltu .x4 .x13 .x14,
      .add .x13 .x13 .x5, .sw .x13 .x11 0#32, .sltu .x6 .x13 .x5, .add .x5 .x4 .x6,
      .add .x14 .x0 .x15, .add .x15 .x0 .x3, .addi .x11 .x11 4#32,
      .addi .x12 .x12 0xffffffff#32] s = a4 := by
    rw [hOps6Split, execOpsPure_append, ← ha1eq, execOpsPure_append, ← ha2eq,
      execOpsPure_append, ← ha3eq, ← ha4eq]
  replace hB6 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x7f4 11)) s s6 := by
    rw [hs6eq, ← hsp6]
    exact hB6
  have ha1_11 : a1.getR .x11 = BitVec.ofNat 32 (4 * (dstW + j)) :=
    (ha1.2.2.1 .x11 (by decide) (by decide)).trans hx11
  have ha1_5 : a1.getR .x5 = cin := ha1.2.2.1 .x5 (by decide) (by decide)
  have hIdxA1 : (a1.getR .x11 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + j) := by
    rw [ha1_11]
    simpa using extractWordIdx_add (dstW + j) 0 (by omega)
  have ha2 : a2.getR .x6 = c2 ∧ a2.getR .x4 = c1 ∧
      (∀ r, r ≠ .x13 → r ≠ .x4 → r ≠ .x6 → a2.getR r = s.getR r) ∧
      a2.mem = (s.writeMem (BitVec.ofNat 10 (dstW + j)) s2).mem ∧
      a2.f0 = s.f0 ∧ a2.f1 = s.f1 ∧ a2.f2 = s.f2 ∧ a2.f3 = s.f3 := by
    rw [ha2eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb hc => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_writeMem, getR_setR_ne _ _ _ _ (Ne.symm ha),
          ha1.2.2.1 r ha hb],
      ?_, by rw [f0_setR, f0_writeMem, f0_setR, ha1.2.2.2.2.1],
      by rw [f1_setR, f1_writeMem, f1_setR, ha1.2.2.2.2.2.1],
      by rw [f2_setR, f2_writeMem, f2_setR, ha1.2.2.2.2.2.2.1],
      by rw [f3_setR, f3_writeMem, f3_setR, ha1.2.2.2.2.2.2.2]⟩
    · simp only [getR_writeMem, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, ha1.1, ha1_5]
      rfl
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_writeMem, getR_setR_ne _ _ _ _ (by decide),
        ha1.2.1]
    · rw [mem_setR]
      simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hIdxA1, ha1.1, ha1_5]
      funext a
      rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, mem_setR, ha1.2.2.2.1]
  have hAddmNext : addmWord lo hi sgn (j + 2) = sgn := rfl
  have ha3 : a3.getR .x5 = c1 + c2 ∧ a3.getR .x14 = addmWord lo hi sgn (j + 1) ∧
      a3.getR .x15 = addmWord lo hi sgn (j + 2) ∧
      (∀ r, r ≠ .x13 → r ≠ .x4 → r ≠ .x6 → r ≠ .x5 → r ≠ .x14 → r ≠ .x15 →
        a3.getR r = s.getR r) ∧
      a3.mem = a2.mem ∧ a3.f0 = s.f0 ∧ a3.f1 = s.f1 ∧ a3.f2 = s.f2 ∧ a3.f3 = s.f3 := by
    rw [ha3eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r h13 h4 h6 h5 h14 h15 => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm h15), getR_setR_ne _ _ _ _ (Ne.symm h14),
          getR_setR_ne _ _ _ _ (Ne.symm h5), ha2.2.2.1 r h13 h4 h6],
      by rw [mem_setR, mem_setR, mem_setR],
      by rw [f0_setR, f0_setR, f0_setR, ha2.2.2.2.2.1],
      by rw [f1_setR, f1_setR, f1_setR, ha2.2.2.2.2.2.1],
      by rw [f2_setR, f2_setR, f2_setR, ha2.2.2.2.2.2.2.1],
      by rw [f3_setR, f3_setR, f3_setR, ha2.2.2.2.2.2.2.2]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide), ha2.2.1, ha2.1]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), core1_getR_x0,
        BitVec.zero_add, ha2.2.2.1 .x15 (by decide) (by decide) (by decide), hx15]
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), core1_getR_x0, BitVec.zero_add,
        ha2.2.2.1 .x3 (by decide) (by decide) (by decide), hx3, hAddmNext]
  have hs6_11 : s6.getR .x11 = BitVec.ofNat 32 (4 * (dstW + (j + 1))) := by
    rw [hs6eq, getR_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
      ha3.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hx11]
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + j) 1 (by omega)
  have hs6_12 : s6.getR .x12 = BitVec.ofNat 32 (8 - (j + 1)) := by
    rw [hs6eq, getR_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      ha3.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hx12]
    have hdec := bv32_dec_ofNat (8 - j) 0 (by omega) (by omega)
    simpa [show 8 - j - 1 = 8 - (j + 1) by omega] using hdec
  have hs6R : ∀ r, r ≠ .x11 → r ≠ .x12 → s6.getR r = a3.getR r := fun r ha hb => by
    rw [hs6eq, getR_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)]
  have hs6m : s6.mem = (s.writeMem (BitVec.ofNat 10 (dstW + j)) s2).mem := by
    rw [hs6eq, mem_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR, ha3.2.2.2.2.1, ha2.2.2.2.1]
  have hBr := sg_ctrl_step cid 3 (by decide) 0x810 (.bne .x12 .x0 0xffffffe4#32) 2 s6 rfl rfl
    (by rw [hs6eq]) trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.bne .x12 .x0 0xffffffe4#32) 2 s6 := ⟨_, rfl⟩
  replace hBr := hs'eq ▸ hBr
  have hs'pc : s'.pc = (if j + 1 < 8 then 0x000007f4#32 else 0x00000812#32) := by
    rw [hs'eq]
    dsimp only [execFastOp]
    rw [hs6_12, core1_getR_x0, hs6eq]
    by_cases hlt : j + 1 < 8
    · have hne : (BitVec.ofNat 32 (8 - (j + 1)) != 0#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 - (j + 1) < 2 ^ 32)] at this
        omega
      simp only [hlt, hne, ↓reduceIte]
      decide
    · have heq : (BitVec.ofNat 32 (8 - (j + 1)) != 0#32) = false := by
        rw [show 8 - (j + 1) = 0 by omega]
        rfl
      simp only [hlt, heq, ↓reduceIte]
      decide
  have hs'R : ∀ r, s'.getR r = s6.getR r := fun r => by
    rw [hs'eq]
    dsimp only [execFastOp]
    rfl
  have hs'm : s'.mem = s6.mem := by
    rw [hs'eq]
    dsimp only [execFastOp]
  have hCarry : (c1 + c2).toNat ≤ 1 ∧
      (s2.toNat : Int) + 2 ^ 32 * ((c1 + c2).toNat : Int) =
        (x.toNat : Int) + (y.toNat : Int) + (cin.toNat : Int) := by
    have hxLt := x.isLt
    have hyLt := y.isLt
    have hc1 : x.toNat + y.toNat = s1.toNat + 2 ^ 32 * c1.toNat := by
      dsimp only [s1, c1]
      by_cases hlt : x + y < y
      · have hlt' : (x.toNat + y.toNat) % 2 ^ 32 < y.toNat := by simpa [BitVec.lt_def] using hlt
        simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · have hge' : ¬ (x.toNat + y.toNat) % 2 ^ 32 < y.toNat := by simpa [BitVec.lt_def] using hlt
        simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have hc2 : s1.toNat + cin.toNat = s2.toNat + 2 ^ 32 * c2.toNat := by
      dsimp only [s2, c2]
      have hs1Lt := s1.isLt
      by_cases hlt : s1 + cin < cin
      · have hlt' : (s1.toNat + cin.toNat) % 2 ^ 32 < cin.toNat := by
          simpa [BitVec.lt_def] using hlt
        simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · have hge' : ¬ (s1.toNat + cin.toNat) % 2 ^ 32 < cin.toNat := by
          simpa [BitVec.lt_def] using hlt
        simp only [hlt, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have hc12 : c1.toNat + c2.toNat ≤ 1 := by
      have hs2Lt := s2.isLt
      have hcinB : cin.toNat ≤ 1 := hc
      have hc1B : c1.toNat ≤ 1 := by dsimp only [c1]; split <;> decide
      have hc2B : c2.toNat ≤ 1 := by dsimp only [c2]; split <;> decide
      omega
    have hsumC : (c1 + c2).toNat = c1.toNat + c2.toNat := by
      rw [BitVec.toNat_add]
      omega
    rw [hsumC]
    exact ⟨hc12, by omega⟩
  have hPreEq : memUnsignedVal s' dstW j = memUnsignedVal s dstW j :=
    memUnsignedVal_congr j fun k hk => by
      rw [hs'm, hs6m, core1_mem_writeMem_ite]
      have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + j) := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
          Nat.mod_eq_of_lt (by omega : dstW + j < 1024)] at this
        omega
      simp only [hne, ↓reduceIte]
  have hAtJ : s'.mem (BitVec.ofNat 10 (dstW + j)) = s2 := by
    rw [hs'm, hs6m, core1_mem_writeMem_ite]
    simp only [↓reduceIte]
  have hxEq : x = sBase.mem (BitVec.ofNat 10 (dstW + j)) := by
    dsimp only [x]
    apply hFm
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + j < 1024)]
    omega
  have hSum' : memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * ((s'.getR .x5).toNat : Int) =
      memUnsignedVal sBase dstW (j + 1) +
        ((List.range (j + 1)).map fun k =>
          (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum := by
    rw [memUnsignedVal_snoc, memUnsignedVal_snoc, hPreEq, hAtJ,
      hs'R .x5, hs6R .x5 (by decide) (by decide), ha3.1,
      List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Int.add_zero]
    have hpow : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    have hmul : 2 ^ (32 * j) * (s2.toNat : Int) + 2 ^ (32 * (j + 1)) * ((c1 + c2).toNat : Int) =
        2 ^ (32 * j) * ((x.toNat : Int) + (y.toNat : Int) + (cin.toNat : Int)) := by
      rw [hpow, ← hCarry.2]
      grind
    rw [hxEq] at hmul
    dsimp only [y, cin] at hmul
    grind
  refine ⟨s', hB6.trans hBr, hs'pc, by rw [hs'R .x11, hs6_11], by rw [hs'R .x12, hs6_12],
    by rw [hs'R .x14, hs6R .x14 (by decide) (by decide), ha3.2.1],
    by rw [hs'R .x15, hs6R .x15 (by decide) (by decide), ha3.2.2.1],
    by rw [hs'R .x3, hs6R .x3 (by decide) (by decide),
      ha3.2.2.2.1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3],
    by rw [hs'R .x5, hs6R .x5 (by decide) (by decide), ha3.1]; exact hCarry.1,
    fun r h13 h4 h6 h5 h14 h15 h11 h12 =>
      (hs'R r).trans ((hs6R r h11 h12).trans (ha3.2.2.2.1 r h13 h4 h6 h5 h14 h15)),
    fun a ha => by
      rw [hs'm, hs6m, core1_mem_writeMem_ite]
      have hne : a ≠ BitVec.ofNat 10 (dstW + j) := by
        intro heq
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFm a (by omega),
    hSum', ?_, ?_, ?_, ?_⟩
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f0_with_pc, hs6eq, f0_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setR, ha3.2.2.2.2.2.1]
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f1_with_pc, hs6eq, f1_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setR, ha3.2.2.2.2.2.2.1]
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f2_with_pc, hs6eq, f2_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f2_setR, f2_setR, ha3.2.2.2.2.2.2.2.1]
  · rw [hs'eq]
    dsimp only [execFastOp]
    rw [f3_with_pc, hs6eq, f3_with_pc, ha4eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setR, ha3.2.2.2.2.2.2.2.2]

private theorem addm_sum8_mod (t0' : BitVec 32) :
    let lo := t0' * 19#32
    let hi := rvMulh t0' 19#32
    let sgn := hi.sshiftRight 31
    (2 : Int) ^ 256 ∣
      (((List.range 8).map fun k => (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum -
        19 * t0'.toInt) := by
  intro lo hi sgn
  have hmul := bv32_mul_mulh_exact t0' 19#32
  have h19 : (19#32 : BitVec 32).toInt = 19 := by decide
  rw [h19] at hmul
  have hsgn : sgn = if hi.toInt < 0 then 0xffffffff#32 else 0#32 := bv32_mask_sign hi
  have hsum : ((List.range 8).map fun k =>
    (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum =
      (lo.toNat : Int) + 2 ^ 32 * (hi.toNat : Int) +
        (2 ^ 64 + 2 ^ 96 + 2 ^ 128 + 2 ^ 160 + 2 ^ 192 + 2 ^ 224) * (sgn.toNat : Int) := by
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, addmWord]
    grind
  rw [hsum]
  have hhiLt := hi.isLt
  by_cases hneg : hi.toInt < 0
  · have hs1 : sgn.toNat = 2 ^ 32 - 1 := by
      rw [hsgn, ite_eq_left_of_eq_true _ _ (eq_true hneg)]; decide
    have hhiEq : (hi.toNat : Int) = hi.toInt + 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      split at hneg <;> omega
    refine ⟨1, ?_⟩
    rw [hs1, hhiEq]
    have hc : (2 : Int) ^ 32 * 2 ^ 32 +
        (2 ^ 64 + 2 ^ 96 + 2 ^ 128 + 2 ^ 160 + 2 ^ 192 + 2 ^ 224) * (2 ^ 32 - 1 : Nat) =
        2 ^ 256 := by decide
    grind
  · have hs0 : sgn.toNat = 0 := by rw [hsgn, ite_eq_right_of_eq_false _ _ (eq_false hneg)]; decide
    have hhiEq : (hi.toNat : Int) = hi.toInt := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      split at hneg <;> omega
    refine ⟨0, ?_⟩
    rw [hs0, hhiEq]
    grind

/-- **Complete `sg_update_de` Specification (`0x7a6..0x814`):**
Computes `dstW ← (u * d + v * e) mod p25519` into `dstW ∈ {1008, 1016}` with output bounded by
`memVal8 fs' dstW < 7 * 2^253`, preserving all other memory words and FIFOs. -/
theorem core1_sg_update_de_spec (cid : CoreId) (fs : FastState)
    (dstW : Nat) (u v : Int) (retPc : BitVec 32)
    (hdst : dstW = 1008 ∨ dstW = 1016)
    (huv : iabs u + iabs v ≤ 2 ^ 30)
    (hdB : memVal8 fs 1000 < 7 * 2 ^ 253) (heB : memVal8 fs 1008 < 7 * 2 ^ 253)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hpc : fs.pc = 0x000007a6#32) (hra : fs.getR .x1 = retPc)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 u) (hx9 : fs.getR .x9 = BitVec.ofInt 32 v) :
    ∃ fs', Core1Pure cid sgUpdateDePcs fs fs' ∧
      fs'.pc = retPc ∧
      (memVal8 fs' dstW : Int) % p25519 =
        (u * (memVal8 fs 1000 : Int) + v * (memVal8 fs 1008 : Int)) % p25519 ∧
      memVal8 fs' dstW < 7 * 2 ^ 253 ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      fs'.getR .x8 = BitVec.ofInt 32 u ∧ fs'.getR .x9 = BitVec.ofInt 32 v ∧
      fs'.getR .x26 = fs.getR .x26 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC2 := cert_sg_blk 2 (by decide) _ _ _ _ rfl
  have hPro := Core1Pure.of_straight cid _ 0x7a6 0x7b2 _ fs hC2.1 hC2.2.1 hC2.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨p1, hp1eq⟩ : ∃ x, x = execOpsPure [.add .x27 .x0 .x1, .addi .x11 .x2 0x70#32,
      .addi .x12 .x2 0x90#32] fs := ⟨_, rfl⟩
  obtain ⟨p2, hp2eq⟩ : ∃ x, x = execOpsPure [.addi .x5 .x0 0#32, .addi .x6 .x0 8#32,
      .add .x7 .x0 .x10] p1 := ⟨_, rfl⟩
  obtain ⟨s0, hs0eq⟩ : ∃ x, x = { p2 with pc := 0x000007b2#32 } := ⟨_, rfl⟩
  have hspPro : execOpsPure [.add .x27 .x0 .x1, .addi .x11 .x2 0x70#32, .addi .x12 .x2 0x90#32,
      .addi .x5 .x0 0#32, .addi .x6 .x0 8#32, .add .x7 .x0 .x10] fs = p2 := by
    rw [show ([.add .x27 .x0 .x1, .addi .x11 .x2 0x70#32, .addi .x12 .x2 0x90#32,
        .addi .x5 .x0 0#32, .addi .x6 .x0 8#32, .add .x7 .x0 .x10] : List FastOp) =
      [.add .x27 .x0 .x1, .addi .x11 .x2 0x70#32, .addi .x12 .x2 0x90#32] ++
      [.addi .x5 .x0 0#32, .addi .x6 .x0 8#32, .add .x7 .x0 .x10] from rfl,
      execOpsPure_append, ← hp1eq, ← hp2eq]
  replace hPro : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x7a6 6)) fs s0 := by
    rw [hs0eq, ← hspPro]
    exact hPro
  have hp1 : p1.getR .x27 = retPc ∧ p1.getR .x11 = BitVec.ofNat 32 (4 * 1000) ∧
      p1.getR .x12 = BitVec.ofNat 32 (4 * 1008) ∧
      (∀ r, r ≠ .x27 → r ≠ .x11 → r ≠ .x12 → p1.getR r = fs.getR r) ∧
      p1.mem = fs.mem ∧ p1.f0 = fs.f0 ∧ p1.f1 = fs.f1 ∧ p1.f2 = fs.f2 ∧ p1.f3 = fs.f3 := by
    rw [hp1eq]
    dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r ha hb hc => by
        rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb),
          getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR, mem_setR], by rw [f0_setR, f0_setR, f0_setR],
      by rw [f1_setR, f1_setR, f1_setR], by rw [f2_setR, f2_setR, f2_setR],
      by rw [f3_setR, f3_setR, f3_setR]⟩
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add, hra]
    · rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hsp]
      exact bv32_ptr_add 972 28 (by decide)
    · rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        getR_setR_ne _ _ _ _ (by decide), hsp]
      exact bv32_ptr_add 972 36 (by decide)
  have hs0R : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s0.getR r = p1.getR r := fun r ha hb hc => by
    rw [hs0eq, getR_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb),
      getR_setR_ne _ _ _ _ (Ne.symm ha)]
  have hs0_5 : s0.getR .x5 = 0#32 := by
    rw [hs0eq, getR_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add]
  have hs0_6 : s0.getR .x6 = 8#32 := by
    rw [hs0eq, getR_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), core1_getR_x0,
      BitVec.zero_add]
  have hs0_7 : s0.getR .x7 = BitVec.ofNat 32 (4 * dstW) := by
    rw [hs0eq, getR_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, core1_getR_x0, reduceCtorEq, ↓reduceIte, BitVec.zero_add,
      hp1.2.2.2.1 .x10 (by decide) (by decide) (by decide), hx10]
  have hs0m : s0.mem = fs.mem := by
    rw [hs0eq, mem_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR, mem_setR, hp1.2.2.2.2.1]
  have hs0f0 : s0.f0 = fs.f0 := by
    rw [hs0eq, f0_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f0_setR, f0_setR, f0_setR, hp1.2.2.2.2.2.1]
  have hs0f1 : s0.f1 = fs.f1 := by
    rw [hs0eq, f1_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f1_setR, f1_setR, f1_setR, hp1.2.2.2.2.2.2.1]
  have hs0f2 : s0.f2 = fs.f2 := by
    rw [hs0eq, f2_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f2_setR, f2_setR, f2_setR, hp1.2.2.2.2.2.2.2.1]
  have hs0f3 : s0.f3 = fs.f3 := by
    rw [hs0eq, f3_with_pc, hp2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [f3_setR, f3_setR, f3_setR, hp1.2.2.2.2.2.2.2.2]
  -- 8-step MAC loop
  let InvMac : Nat → FastState → Prop := fun j s =>
    s.pc = (if j < 8 then 0x000007b2#32 else 0x000007c0#32) ∧
    (0 < j → s.getR .x15 = s.mem (BitVec.ofNat 10 (dstW + (j - 1)))) ∧
    s.getR .x11 = BitVec.ofNat 32 (4 * (1000 + j)) ∧
    s.getR .x12 = BitVec.ofNat 32 (4 * (1008 + j)) ∧
    s.getR .x7 = BitVec.ofNat 32 (4 * (dstW + j)) ∧
    s.getR .x6 = BitVec.ofNat 32 (8 - j) ∧
    iabs (s.getR .x5).toInt ≤ 2 ^ 30 ∧
    s.getR .x27 = retPc ∧ s.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
    s.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
    s.getR .x8 = BitVec.ofInt 32 u ∧ s.getR .x9 = BitVec.ofInt 32 v ∧
    s.getR .x26 = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = fs.mem a) ∧
    memUnsignedVal s dstW j + 2 ^ (32 * j) * (s.getR .x5).toInt =
      u * memUnsignedVal fs 1000 j + v * memUnsignedVal fs 1008 j ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hMacLoop : ∀ j, j ≤ 8 →
      ∃ s', Core1Pure cid ((List.range j).flatMap fun _ => sgDeMacIterPcs) s0 s' ∧ InvMac j s' := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨s0, Core1Pure.refl cid s0, by rw [hs0eq]; rfl, fun h => absurd h (Nat.lt_irrefl 0),
        (hs0R .x11 (by decide) (by decide) (by decide)).trans hp1.2.1,
        (hs0R .x12 (by decide) (by decide) (by decide)).trans hp1.2.2.1,
        hs0_7, hs0_6, by rw [hs0_5, BitVec.toInt_zero]; unfold iabs; omega,
        (hs0R .x27 (by decide) (by decide) (by decide)).trans hp1.1,
        (hs0R .x2 (by decide) (by decide) (by decide)).trans
          ((hp1.2.2.2.1 .x2 (by decide) (by decide) (by decide)).trans hsp),
        (hs0R .x10 (by decide) (by decide) (by decide)).trans
          ((hp1.2.2.2.1 .x10 (by decide) (by decide) (by decide)).trans hx10),
        (hs0R .x8 (by decide) (by decide) (by decide)).trans
          ((hp1.2.2.2.1 .x8 (by decide) (by decide) (by decide)).trans hx8),
        (hs0R .x9 (by decide) (by decide) (by decide)).trans
          ((hp1.2.2.2.1 .x9 (by decide) (by decide) (by decide)).trans hx9),
        (hs0R .x26 (by decide) (by decide) (by decide)).trans
          (hp1.2.2.2.1 .x26 (by decide) (by decide) (by decide)),
        fun a _ => congrFun hs0m a, by simp [memUnsignedVal, hs0_5], hs0f0, hs0f1, hs0f2, hs0f3⟩
    | succ j ih =>
      intro hj
      have ⟨s1, hex1, hI1⟩ := ih (by omega)
      rcases hI1 with ⟨hpc1, _, hx11_1, hx12_1, hx7_1, hx6_1, hc1, hx27_1, hx2_1, hx10_1,
        hx8_1, hx9_1, hx26_1, hFm1, hSum1, hf0_1, hf1_1, hf2_1, hf3_1⟩
      have ⟨s2, hex2, hpc2, hx15_2, hx11_2, hx12_2, hx7_2, hx6_2, hc2, hfr2, hFm2, hSum2,
        hf0_2, hf1_2, hf2_2, hf3_2⟩ :=
        sg_de_mac_step cid fs s1 dstW u v j hdst (by omega) huv
          (by simpa [show j < 8 by omega] using hpc1) hx8_1 hx9_1 hx11_1 hx12_1 hx7_1 hx6_1 hc1
          hFm1 hSum1
      refine ⟨s2, ?_, hpc2, fun _ => hx15_2, hx11_2, hx12_2, hx7_2, hx6_2, hc2,
        (hfr2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27_1,
        (hfr2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2_1,
        (hfr2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10_1,
        (hfr2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8_1,
        (hfr2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9_1,
        (hfr2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26_1,
        hFm2, hSum2, hf0_2.trans hf0_1, hf1_2.trans hf1_1, hf2_2.trans hf2_1, hf3_2.trans hf3_1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hex1.trans hex2
  have ⟨sM, hMac, hIM⟩ := hMacLoop 8 (Nat.le_refl 8)
  rcases hIM with ⟨hpcM, hx15M, _, _, _, _, _, hx27M, hx2M, hx10M, hx8M, hx9M, hx26M,
    hFmM, hSumM, hf0M, hf1M, hf2M, hf3M⟩
  have hpc7c0 : sM.pc = 0x000007c0#32 := by simpa using hpcM
  have hw7Eq : sM.getR .x15 = sM.mem (BitVec.ofNat 10 (dstW + 7)) := hx15M (by decide)
  -- Fold + 19*t0' setup
  have ⟨sF, hFold, hpcF, hx11F, hx14F, hx15F, hx3F, hx5F, hx12F, hfrF, hmF, hf0F, hf1F, hf2F,
    hf3F⟩ :=
    sg_de_fold_exec cid sM dstW hdst hpc7c0 hx10M
  let w7 := sM.getR .x15
  let t0 := sM.getR .x5
  let t0' := ((t0 <<< 1) ||| (w7 >>> 31)) - (((w7 <<< 1) >>> 31) ^^^ 1#32)
  let w7' := ((w7 <<< 1) >>> 1) ||| ((((w7 <<< 1) >>> 31) ^^^ 1#32) <<< 31)
  let lo19 := t0' * 19#32
  let hi19 := rvMulh t0' 19#32
  let sgn19 := hi19.sshiftRight 31
  have hrem7B : 0 ≤ memUnsignedVal sM dstW 7 ∧ memUnsignedVal sM dstW 7 < 2 ^ 224 :=
    memUnsignedVal_bounds sM dstW 7
  have hSumMSplit : memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7.toNat : Int) + 2 ^ 256 * t0.toInt =
      u * (memVal8 fs 1000 : Int) + v * (memVal8 fs 1008 : Int) := by
    rw [show (32 * 8 : Nat) = 256 from rfl] at hSumM
    rw [memVal8_eq_memUnsignedVal, memVal8_eq_memUnsignedVal, ← hSumM,
      memUnsignedVal_snoc sM dstW 7]
    dsimp only [w7, t0]
    rw [hw7Eq]
  have ⟨_, hPos, hHi, hMod⟩ :=
    sg_de_fold_arith w7 t0 (memUnsignedVal sM dstW 7) (memVal8 fs 1000) (memVal8 fs 1008) u v
      hrem7B.1 hrem7B.2 (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hdB)
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr heB) huv hSumMSplit
  change 0 < memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt at hPos
  change memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt <
    7 * 2 ^ 253 at hHi
  change (memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt) % p25519 =
    (u * (memVal8 fs 1000 : Int) + v * (memVal8 fs 1008 : Int)) % p25519 at hMod
  have hsFVal : memUnsignedVal sF dstW 8 = memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) :=
    by
    rw [memUnsignedVal_snoc sF dstW 7]
    have hpre : memUnsignedVal sF dstW 7 = memUnsignedVal sM dstW 7 :=
      memUnsignedVal_congr 7 fun k hk => by
        rw [hmF, core1_mem_writeMem_ite]
        have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + 7) := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
            Nat.mod_eq_of_lt (by omega : dstW + 7 < 1024)] at this
          omega
        simp only [hne, ↓reduceIte]
    have htop : sF.mem (BitVec.ofNat 10 (dstW + 7)) = w7' := by
      rw [hmF, core1_mem_writeMem_ite]
      simp only [↓reduceIte]
      rfl
    rw [hpre, htop]
  -- 8-step `.Lde_addm` loop
  let InvAdd : Nat → FastState → Prop := fun j s =>
    s.pc = (if j < 8 then 0x000007f4#32 else 0x00000812#32) ∧
    s.getR .x11 = BitVec.ofNat 32 (4 * (dstW + j)) ∧
    s.getR .x12 = BitVec.ofNat 32 (8 - j) ∧
    s.getR .x14 = addmWord lo19 hi19 sgn19 j ∧
    s.getR .x15 = addmWord lo19 hi19 sgn19 (j + 1) ∧
    s.getR .x3 = sgn19 ∧
    (s.getR .x5).toNat ≤ 1 ∧
    s.getR .x27 = retPc ∧ s.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
    s.getR .x8 = BitVec.ofInt 32 u ∧ s.getR .x9 = BitVec.ofInt 32 v ∧
    s.getR .x26 = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = sF.mem a) ∧
    memUnsignedVal s dstW j + 2 ^ (32 * j) * ((s.getR .x5).toNat : Int) =
      memUnsignedVal sF dstW j +
        ((List.range j).map fun k =>
          (2 : Int) ^ (32 * k) * (addmWord lo19 hi19 sgn19 k).toNat).sum ∧
    s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3
  have hAddLoop : ∀ j, j ≤ 8 →
      ∃ s', Core1Pure cid ((List.range j).flatMap fun _ => sgDeAddmIterPcs) sF s' ∧ InvAdd j s' :=
        by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨sF, Core1Pure.refl cid sF, hpcF, hx11F, hx12F, hx14F, hx15F, hx3F,
        by rw [hx5F]; decide,
        (hfrF .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hx27M,
        (hfrF .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hx2M,
        (hfrF .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hx8M,
        (hfrF .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hx9M,
        (hfrF .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hx26M,
        fun _ _ => rfl, by simp [memUnsignedVal, hx5F],
        hf0F.trans hf0M, hf1F.trans hf1M, hf2F.trans hf2M, hf3F.trans hf3M⟩
    | succ j ih =>
      intro hj
      have ⟨s1, hex1, hI1⟩ := ih (by omega)
      rcases hI1 with ⟨hpc1, hx11_1, hx12_1, hx14_1, hx15_1, hx3_1, hc1, hx27_1, hx2_1,
        hx8_1, hx9_1, hx26_1, hFm1, hSum1, hf0_1, hf1_1, hf2_1, hf3_1⟩
      have ⟨s2, hex2, hpc2, hx11_2, hx12_2, hx14_2, hx15_2, hx3_2, hc2, hfr2, hFm2, hSum2,
        hf0_2, hf1_2, hf2_2, hf3_2⟩ :=
        sg_de_addm_step cid sF s1 dstW j lo19 hi19 sgn19 hdst (by omega)
          (by simpa [show j < 8 by omega] using hpc1) hx11_1 hx12_1 hx14_1 hx15_1 hx3_1 hc1
          hFm1 hSum1
      refine ⟨s2, ?_, hpc2, hx11_2, hx12_2, hx14_2, hx15_2, hx3_2, hc2,
        (hfr2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hx27_1,
        (hfr2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hx2_1,
        (hfr2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hx8_1,
        (hfr2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hx9_1,
        (hfr2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hx26_1,
        hFm2, hSum2, hf0_2.trans hf0_1, hf1_2.trans hf1_1, hf2_2.trans hf2_1, hf3_2.trans hf3_1⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hex1.trans hex2
  have ⟨sA, hAdd, hIA⟩ := hAddLoop 8 (Nat.le_refl 8)
  rcases hIA with ⟨hpcA, _, _, _, _, _, _, hx27A, hx2A, hx8A, hx9A, hx26A,
    hFmA, hSumA, hf0A, hf1A, hf2A, hf3A⟩
  have hpc812 : sA.pc = 0x00000812#32 := by simpa using hpcA
  -- Restore `ra` (`0x812`) + `ret` (`0x814`)
  have hRa := sg_ctrl_step cid 4 (by decide) 0x812 (.add .x1 .x0 .x27) 2 sA rfl rfl hpc812 trivial
  obtain ⟨sR, hsReq⟩ : ∃ x, x = execFastOp cid {} (.add .x1 .x0 .x27) 2 sA := ⟨_, rfl⟩
  replace hRa := hsReq ▸ hRa
  have hsRpc : sR.pc = 0x00000814#32 := by
    rw [hsReq]
    dsimp only [execFastOp]
    rw [hpc812]
    decide
  have hsR1 : sR.getR .x1 = retPc := by
    rw [hsReq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add, hx27A]
  have hsRR : ∀ r, r ≠ .x1 → sR.getR r = sA.getR r := fun r hr => by
    rw [hsReq]
    dsimp only [execFastOp]
    rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hr)]
  have hRet := sg_ctrl_step cid 5 (by decide) 0x814 (.jalr .x0 .x1 0#32) 2 sR rfl rfl hsRpc trivial
  obtain ⟨fs', hfs'eq⟩ : ∃ x, x = execFastOp cid {} (.jalr .x0 .x1 0#32) 2 sR := ⟨_, rfl⟩
  replace hRet := hfs'eq ▸ hRet
  have hfs'pc : fs'.pc = retPc := by
    rw [hfs'eq]
    dsimp only [execFastOp]
    rw [hsR1, BitVec.add_zero, hretAl]
  have hfs'R : ∀ r, r ≠ .x1 → fs'.getR r = sA.getR r := fun r hr => by
    rw [hfs'eq]
    dsimp only [execFastOp]
    rw [getR_with_pc, core1_getR_setR_ite]
    by_cases h0 : r = .x0
    · subst h0
      rfl
    · simp only [h0, ↓reduceIte]
      exact hsRR r hr
  have hfs'm : fs'.mem = sA.mem := by
    rw [hfs'eq]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR, hsReq]
    dsimp only [execFastOp]
    rw [mem_with_pc, mem_setR]
  have hExact : (memVal8 fs' dstW : Int) = memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) +
      19 * t0'.toInt := by
    have hEqA : (memVal8 fs' dstW : Int) = memUnsignedVal sA dstW 8 := by
      rw [memVal8_eq_memUnsignedVal]
      exact memUnsignedVal_congr 8 fun k _ => congrFun hfs'm _
    have hValLt : (memVal8 fs' dstW : Int) < 2 ^ 256 := by
      rw [memVal8_eq_memUnsignedVal]
      exact (memUnsignedVal_bounds fs' dstW 8).2
    have hValGe : 0 ≤ (memVal8 fs' dstW : Int) := Int.natCast_nonneg _
    have hTargetLt : memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt <
        2 ^ 256 := by
      have : (7 : Int) * 2 ^ 253 < 2 ^ 256 := by decide
      omega
    have hDiv := addm_sum8_mod t0'
    rcases hDiv with ⟨q, hq⟩
    have hDiff : (memVal8 fs' dstW : Int) -
        (memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt) =
        2 ^ 256 * (q - ((sA.getR .x5).toNat : Int)) := by
      rw [hEqA]
      rw [hsFVal] at hSumA
      have h32 : (32 * 8 : Nat) = 256 := rfl
      rw [h32] at hSumA
      grind
    have hqZero : q - ((sA.getR .x5).toNat : Int) = 0 := by
      by_cases hp : 1 ≤ q - ((sA.getR .x5).toNat : Int)
      · have := Int.mul_le_mul_of_nonneg_left hp (by decide : (0 : Int) ≤ 2 ^ 256)
        omega
      · by_cases hn : q - ((sA.getR .x5).toNat : Int) ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hn (by decide : (0 : Int) ≤ 2 ^ 256)
          omega
        · omega
    rw [hqZero, Int.mul_zero] at hDiff
    omega
  have hPcsEq :
      ((((fastBlockPcs (decodeRangeTree core1Tree 0x7a6 6) ++
          ((List.range 8).flatMap fun _ => sgDeMacIterPcs)) ++
         (fastBlockPcs (decodeRangeTree core1Tree 0x7c0 11) ++
          fastBlockPcs (decodeRangeTree core1Tree 0x7e0 7))) ++
        ((List.range 8).flatMap fun _ => sgDeAddmIterPcs)) ++ [0x00000812#32]) ++
       [0x00000814#32] = sgUpdateDePcs := by
    dsimp only [sgUpdateDePcs]
    simp only [List.append_assoc, List.singleton_append]
  refine ⟨fs', hPcsEq ▸ (((((hPro.trans hMac).trans hFold).trans hAdd).trans hRa).trans hRet),
    hfs'pc, by rw [hExact]; exact hMod,
    by have : (memVal8 fs' dstW : Int) < 7 * 2 ^ 253 := by rw [hExact]; exact hHi
       omega,
    fun a ha => by
      rw [hfs'm, hFmA a (by omega), hmF, core1_mem_writeMem_ite]
      have hne : a ≠ BitVec.ofNat 10 (dstW + 7) := by
        intro heq
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFmM a (by omega),
    (hfs'R .x2 (by decide)).trans hx2A,
    (hfs'R .x8 (by decide)).trans hx8A,
    (hfs'R .x9 (by decide)).trans hx9A,
    (hfs'R .x26 (by decide)).trans hx26A,
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hsReq]
       dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hf0A],
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hsReq]
       dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hf1A],
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hsReq]
       dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hf2A],
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hsReq]
       dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hf3A]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
