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

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, getR_writeMem, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR, f0_writeMem, f1_writeMem, f2_writeMem, f3_writeMem,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

private theorem sgl_blk (cid : CoreId) (k : Nat) (hk : k < sgBlkSpecs.length)
    (off len endOff : Nat) (ops : List FastOp) (s : FastState)
    (hget : sgBlkSpecs[k]'hk = (off, len, endOff, ops))
    (hpc : s.pc = BitVec.ofNat 32 off) (hr : opsReady ed25519_1core.imageBytes ops s) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off len)) s s' ∧
      s'.pc = BitVec.ofNat 32 endOff ∧ (∀ r, s'.getR r = (execOpsPure ops s).getR r) ∧
      s'.mem = (execOpsPure ops s).mem ∧ FifosEq s' (execOpsPure ops s) := by
  have hC := cert_sg_blk k hk off len endOff ops hget
  exact ⟨_, Core1Pure.of_straight cid _ off endOff ops s hC.1 hC.2.1 hC.2.2 hpc hr,
    rfl, fun _ => rfl, rfl, FifosEq.refl _⟩

private theorem sgl_step (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (s : FastState)
    (hget : sgCtrlSpecs[k]'hk = (off, op, sz))
    (hcf : op.isClockFree = true) (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op s) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧ s' = execFastOp cid {} op sz s :=
  ⟨_, sg_ctrl_step cid k hk off op sz s hget hcf hpc hr, rfl⟩

private theorem sgl_jal (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
    (off : Nat) (joff tgt ret : BitVec 32) (s : FastState)
    (hget : sgCtrlSpecs[k]'hk = (off, .jal .x1 joff, 2)) (hpc : s.pc = BitVec.ofNat 32 off)
    (htgt : (BitVec.ofNat 32 off + joff) &&& ~~~1#32 = tgt)
    (hret : (BitVec.ofNat 32 off + BitVec.ofNat 32 2) &&& ~~~1#32 = ret) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧
      s'.pc = tgt ∧ s'.getR .x1 = ret ∧ RegsFrame [.x1] s' s ∧ s'.mem = s.mem ∧ FifosEq s' s :=
  ⟨_, sg_ctrl_step cid k hk off (.jal .x1 joff) 2 s hget rfl hpc trivial,
    by
      dsimp only [execFastOp]
      rw [hpc, htgt],
    by
      fstep
      rw [hpc, hret],
    fun r hr => execFastOp_getR_of_ne _ _ _ _ _ r (by
        simp [FastOp.dstReg?] at hr ⊢
        exact Ne.symm hr),
    by fstep, ⟨by fstep, by fstep, by fstep, by fstep⟩⟩

private theorem bv32_shl1_or_1 (t0 : BitVec 32) : (t0 <<< 1) ||| 1#32 = (t0 <<< 1) + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  have hlt : t0.toNat * 2 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hm : t0.toNat * 2 % 2 ^ 32 = 2 * (t0.toNat % 2 ^ 31) := by omega
  have hlor : (2 * (t0.toNat % 2 ^ 31)) ||| 1 = 2 * (t0.toNat % 2 ^ 31) + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * (t0.toNat % 2 ^ 31) + 1) / 2 = t0.toNat % 2 ^ 31 by omega]
  rw [hm, hlor]
  omega

private theorem bv32_lt31_or_msb (x : BitVec 32) (hx : x.toNat < 2 ^ 31) :
    (x ||| 0x80000000#32).toNat = x.toNat + 2 ^ 31 := by
  rw [BitVec.toNat_or, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 31
  · have h31 : 2 ^ 31 = (2 * 2 ^ (30 - i)) * 2 ^ i := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
      congr 1
      omega
    rw [decide_eq_false (Nat.ne_of_gt hi), Bool.or_false, h31,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    simp only [decide_eq_decide]
    omega
  · by_cases heq : i = 31
    · subst heq
      simp only [decide_true, Bool.or_true]
      symm
      rw [decide_eq_true_eq]
      omega
    · have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [decide_eq_false (by omega : 31 ≠ i), Bool.or_false, Nat.div_eq_of_lt (by omega),
        Nat.div_eq_of_lt (by omega)]

private theorem sg_de_mac_step (cid : CoreId) (fs s : FastState)
    (dstW : Nat) (u v : Int) (j : Nat)
    (hdst : dstW = 1008 ∨ dstW = 1016) (hj : j < 8) (huv : iabs u + iabs v ≤ 2 ^ 30)
    (hpc : s.pc = 0x000007b2#32)
    (hx8 : s.getR .x8 = BitVec.ofInt 32 u) (hx9 : s.getR .x9 = BitVec.ofInt 32 v)
    (hx11 : s.getR .x11 = w32 (1000 + j)) (hx12 : s.getR .x12 = w32 (1008 + j))
    (hx7 : s.getR .x7 = w32 (dstW + j)) (hx6 : s.getR .x6 = BitVec.ofNat 32 (8 - j))
    (hc : iabs (s.getR .x5).toInt ≤ 2 ^ 30)
    (hFm : ∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = fs.mem a)
    (hSum : memUnsignedVal s dstW j + 2 ^ (32 * j) * (s.getR .x5).toInt =
      u * memUnsignedVal fs 1000 j + v * memUnsignedVal fs 1008 j) :
    ∃ s', Core1Pure cid sgDeMacIterPcs s s' ∧
      s'.pc = (if j + 1 < 8 then 0x000007b2#32 else 0x000007c0#32) ∧
      s'.getR .x15 = s'.mem (a10 (dstW + j)) ∧
      s'.getR .x11 = w32 (1000 + (j + 1)) ∧ s'.getR .x12 = w32 (1008 + (j + 1)) ∧
      s'.getR .x7 = w32 (dstW + (j + 1)) ∧ s'.getR .x6 = BitVec.ofNat 32 (8 - (j + 1)) ∧
      iabs (s'.getR .x5).toInt ≤ 2 ^ 30 ∧
      RegsFrame [.x1, .x15, .x11, .x13, .x12, .x14, .x5, .x3, .x4, .x7, .x6] s' s ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + (j + 1) ≤ a.toNat → s'.mem a = fs.mem a) ∧
      memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * (s'.getR .x5).toInt =
        u * memUnsignedVal fs 1000 (j + 1) + v * memUnsignedVal fs 1008 (j + 1) ∧
      FifosEq s' s := by
  have ⟨sJ, hJ, hsJpc, hsJra, hsJR, hsJm, hsJf⟩ :=
    sgl_jal cid 1 (by decide) 0x7b2 0xffffffc2#32 0x00000774#32 0x000007b4#32 s rfl hpc
      (by decide) (by decide)
  have ⟨sM, hM, hMpc, hMv, hMc, hM11, hM12, hMfr, hMm, hMf0, hMf1, hMf2, hMf3⟩ :=
    core1_sg_mac_step_spec cid sJ (1000 + j) (1008 + j) u v 0x000007b4#32
      (by omega) (by omega) huv (by
          rw [hsJR .x5 (by decide)]
          exact hc) (by decide)
      hsJpc hsJra ((hsJR .x8 (by decide)).trans hx8) ((hsJR .x9 (by decide)).trans hx9)
      ((hsJR .x11 (by decide)).trans hx11) ((hsJR .x12 (by decide)).trans hx12)
  have hM7 : sM.getR .x7 = w32 (dstW + j) :=
    (hMfr .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans ((hsJR .x7 (by decide)).trans hx7)
  have hM6 : sM.getR .x6 = BitVec.ofNat 32 (8 - j) :=
    (hMfr .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans ((hsJR .x6 (by decide)).trans hx6)
  have ⟨s3, hB3, hs3pc, hs3R, hs3m0, hs3f0⟩ := sgl_blk cid 3 (by decide) 0x7b4 3 0x7bc _ sM rfl hMpc
    (by simp only [opsReady, fastOpReady, hM7]
        exact ⟨bv32_sw_ready (dstW + j) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl,
          trivial, trivial, trivial⟩)
  have hs3_7 : s3.getR .x7 = w32 (dstW + (j + 1)) := by
    rw [hs3R]
    fstep
    rw [hM7]
    simpa [Nat.add_assoc] using bv32_ptr_add (dstW + j) 1 (by omega)
  have hs3_6 : s3.getR .x6 = BitVec.ofNat 32 (8 - (j + 1)) := by
    rw [hs3R]
    fstep
    rw [hM6]
    simpa [show 8 - j - 1 = 8 - (j + 1) by omega] using bv32_dec_ofNat (8 - j) 0 (by omega)
      (by omega)
  have hs3m : ∀ a, s3.mem a = if a = a10 (dstW + j) then sM.getR .x15 else s.mem a := fun a => by
    rw [hs3m0]
    fstep
    rw [hM7, show (w32 (dstW + j) + 0#32).extractLsb' 2 10 = a10 (dstW + j) by
      simpa using extractWordIdx_add (dstW + j) 0 (by omega), core1_mem_writeMem_ite, hMm, hsJm]
  have ⟨s', hBr, hs'⟩ :=
    sgl_step cid 2 (by decide) 0x7bc (.bne .x6 .x0 0xfffffff6#32) 4 s3 rfl rfl hs3pc trivial
  have hs'R : ∀ r, s'.getR r = s3.getR r := fun r => by
    rw [hs']
    rfl
  have hs'm : s'.mem = s3.mem := by
    rw [hs']
    rfl
  have hMem1 : sJ.mem (a10 (1000 + j)) = fs.mem (a10 (1000 + j)) := by
    rw [hsJm]
    exact hFm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1000 + j < 1024)]
        omega)
  have hMem2 : sJ.mem (a10 (1008 + j)) = fs.mem (a10 (1008 + j)) := by
    rw [hsJm]
    exact hFm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1008 + j < 1024)]
        omega)
  have hAtJ : s'.mem (a10 (dstW + j)) = sM.getR .x15 := by
    rw [hs'm, hs3m]
    simp only [↓reduceIte]
  have hPreEq : memUnsignedVal s' dstW j = memUnsignedVal s dstW j :=
    memUnsignedVal_congr j fun k hk => by
      rw [hs'm, hs3m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
  have hSum' : memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * (s'.getR .x5).toInt =
      u * memUnsignedVal fs 1000 (j + 1) + v * memUnsignedVal fs 1008 (j + 1) := by
    rw [memUnsignedVal_snoc, memUnsignedVal_snoc, memUnsignedVal_snoc, hPreEq, hAtJ,
      hs'R .x5, hs3R, execOpsPure_getR_of_noWrite _ sM _ rfl]
    rw [hMem1, hMem2, hsJR .x5 (by decide)] at hMv
    have hpow : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    grind
  refine ⟨s', ((hJ.trans hM).trans hB3).trans hBr, ?_,
    by rw [hAtJ, hs'R .x15, hs3R, execOpsPure_getR_of_noWrite _ sM _ rfl],
    by rw [hs'R .x11, hs3R, execOpsPure_getR_of_noWrite _ sM _ rfl, hM11, Nat.add_assoc],
    by rw [hs'R .x12, hs3R, execOpsPure_getR_of_noWrite _ sM _ rfl, hM12, Nat.add_assoc],
    by rw [hs'R .x7, hs3_7], by rw [hs'R .x6, hs3_6],
    by
      rw [hs'R .x5, hs3R, execOpsPure_getR_of_noWrite _ sM _ rfl]
      exact hMc,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h15, h11, h13, h12, h14, h5, h3, h4, h7, h6⟩ := hr
      rw [hs'R r, hs3R, execOpsPure_getR_frame _ sM [.x7, .x6] rfl r (by simp [h7, h6]),
        hMfr r h15 h11 h13 h12 h14 h5 h3 h4, hsJR r (by simp [h1])],
    fun a ha => by
      rw [hs'm, hs3m]
      have hne : a ≠ a10 (dstW + j) := fun heq => by
        rw [heq, a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFm a (by omega),
    hSum',
    (hs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 4 s3 rfl).trans
      ((hs3f0.trans (execOpsPure_fifos_of_noFifo _ sM rfl)).trans
        (FifosEq.trans ⟨hMf0, hMf1, hMf2, hMf3⟩ hsJf))⟩
  rw [hs']
  dsimp only [execFastOp]
  rw [hs3_6, core1_getR_x0, hs3pc]
  by_cases hlt : j + 1 < 8
  · have hne : (BitVec.ofNat 32 (8 - (j + 1)) != 0#32) = true :=
      bne_iff_ne.mpr (bv32_ofNat_ne_zero (8 - (j + 1)) (by omega) (by omega))
    simp only [hlt, hne, ↓reduceIte]
    decide
  · rw [show 8 - (j + 1) = 0 by omega]
    simp only [hlt, ↓reduceIte]
    decide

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
      have hMulB : ∀ a b : Int, 0 ≤ b → b < 7 * 2 ^ 253 → iabs (a * b) ≤ iabs a * (7 * 2 ^ 253) :=
        fun a b hb0 hbH => by
        unfold iabs
        by_cases ha : a < 0
        · have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hbH) (by omega : 0 ≤ -a)
          rw [Int.neg_mul] at h1
          have h2 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt ha) hb0
          have h3 := Int.mul_nonneg (by omega : 0 ≤ -a) (by decide : (0 : Int) ≤ 7 * 2 ^ 253)
          simp only [ha, ↓reduceIte]
          split <;> omega
        · have h1 := Int.mul_nonneg (by omega : 0 ≤ a) hb0
          simp only [ha, show ¬ a * b < 0 by omega, ↓reduceIte]
          exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hbH) (by omega)
      have h1 := hMulB u d hdLo hdHi
      have h2 := hMulB v e heLo heHi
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
    have hlt2 : (w7a >>> 31).toNat < 2 := by
      rw [hb30]
      omega
    have hcases : (w7a >>> 31) = 0#32 ∨ (w7a >>> 31) = 1#32 := by
      rcases (by omega : (w7a >>> 31).toNat = 0 ∨ (w7a >>> 31).toNat = 1) with h0 | h1
      · left
        exact BitVec.eq_of_toNat_eq h0
      · right
        exact BitVec.eq_of_toNat_eq h1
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
        _ = BitVec.ofInt 32 (2 * t0.toInt) := by
          rw [← BitVec.ofInt_add]
          congr 1
          omega
    have hb31v : b31 = 0#32 ∨ b31 = 1#32 := by
      rcases (by omega : b31.toNat = 0 ∨ b31.toNat = 1) with h0 | h1
      · left
        exact BitVec.eq_of_toNat_eq h0
      · right
        exact BitVec.eq_of_toNat_eq h1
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
    · unfold iabs at ht0B
      omega
    · unfold iabs at ht0B
      omega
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
    · unfold iabs at ht0B
      omega
    · unfold iabs at ht0B
      omega
  have hw7'Nat : w7'.toNat = w7.toNat % 2 ^ 31 + a3.toNat * 2 ^ 31 := by
    have hlo : (w7a >>> 1).toNat = w7.toNat % 2 ^ 31 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hw7a]
      omega
    have ha3v : a3 = 0#32 ∨ a3 = 1#32 := by
      rcases (by omega : a3.toNat = 0 ∨ a3.toNat = 1) with h0 | h1
      · left
        exact BitVec.eq_of_toNat_eq h0
      · right
        exact BitVec.eq_of_toNat_eq h1
    dsimp only [w7']
    rcases ha3v with h0 | h1
    · rw [h0]
      simp only [BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.toNat_ofNat]
      simpa using hlo
    · rw [h1]
      have h31 : (1#32 : BitVec 32) <<< 31 = 0x80000000#32 := by decide
      rw [h31, bv32_lt31_or_msb (w7a >>> 1) (by
        rw [hlo]
        exact Nat.mod_lt _ (by decide)), hlo]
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
    (hx10 : s.getR .x10 = w32 dstW) :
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
      s'.pc = 0x000007f4#32 ∧ s'.getR .x11 = w32 dstW ∧
      s'.getR .x14 = lo19 ∧ s'.getR .x15 = hi19 ∧ s'.getR .x3 = sgn19 ∧
      s'.getR .x5 = 0#32 ∧ s'.getR .x12 = 8#32 ∧
      RegsFrame [.x13, .x15, .x5, .x11, .x14, .x3, .x12] s' s ∧
      s'.mem = (s.writeMem (a10 (dstW + 7)) w7').mem ∧ FifosEq s' s := by
  intro w7 t0 q a3 t0' w7' lo19 hi19 sgn19
  have ⟨s4, hB4, hs4pc, hs4R, hs4m0, hs4f0⟩ :=
    sgl_blk cid 4 (by decide) 0x7c0 11 0x7e0 _ s rfl hpc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hx10]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      bv32_sw_ready dstW 28 (core1_imageBytes_eq ▸ by omega) (by omega) rfl, trivial⟩)
  have hs4_5 : s4.getR .x5 = t0' := by
    rw [hs4R]
    fstep
    rfl
  have hs4_10 : s4.getR .x10 = w32 dstW := by rw [hs4R, execOpsPure_getR_of_noWrite _ s _ rfl, hx10]
  have hs4m : s4.mem = (s.writeMem (a10 (dstW + 7)) w7').mem := by
    rw [hs4m0]
    fstep
    rw [hx10, extractWordIdx_add dstW 7 (by omega)]
    funext a
    rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite]
    simp only [mem_setR]
    rfl
  have ⟨s', hB5, hs'pc, hs'R, hs'm0, hs'f0⟩ :=
    sgl_blk cid 5 (by decide) 0x7e0 7 0x7f4 _ s4 rfl hs4pc
    (opsReady_of_alu _ _ _ rfl)
  refine ⟨s', hB4.trans hB5, hs'pc,
    by
      rw [hs'R]
      fstep
      exact hs4_10,
    by
      rw [hs'R]
      fstep
      rw [hs4_5],
    by
      rw [hs'R]
      fstep
      rw [hs4_5],
    by
      rw [hs'R]
      fstep
      rw [hs4_5],
    by
      rw [hs'R]
      fstep,
    by
      rw [hs'R]
      fstep,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h13, h15, h5, h11, h14, h3, h12⟩ := hr
      rw [hs'R, execOpsPure_getR_frame _ s4 [.x11, .x13, .x14, .x15, .x3, .x5, .x12] rfl r
        (by simp [h11, h13, h14, h15, h3, h5, h12]),
        hs4R, execOpsPure_getR_frame _ s [.x13, .x15, .x5] rfl r (by simp [h13, h15, h5])],
    hs'm0.trans ((execOpsPure_mem_of_noMem _ s4 rfl).trans hs4m),
    (hs'f0.trans (execOpsPure_fifos_of_noFifo _ s4 rfl)).trans
      (hs4f0.trans (execOpsPure_fifos_of_noFifo _ s rfl))⟩

private def addmWord (lo hi sgn : BitVec 32) : Nat → BitVec 32
  | 0 => lo
  | 1 => hi
  | _ => sgn

private theorem sg_de_addm_step (cid : CoreId) (sBase s : FastState)
    (dstW j : Nat) (lo hi sgn : BitVec 32)
    (hdst : dstW = 1008 ∨ dstW = 1016) (hj : j < 8)
    (hpc : s.pc = 0x000007f4#32)
    (hx11 : s.getR .x11 = w32 (dstW + j)) (hx12 : s.getR .x12 = BitVec.ofNat 32 (8 - j))
    (hx14 : s.getR .x14 = addmWord lo hi sgn j) (hx15 : s.getR .x15 = addmWord lo hi sgn (j + 1))
    (hx3 : s.getR .x3 = sgn) (hc : (s.getR .x5).toNat ≤ 1)
    (hFm : ∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = sBase.mem a)
    (hSum : memUnsignedVal s dstW j + 2 ^ (32 * j) * ((s.getR .x5).toNat : Int) =
      memUnsignedVal sBase dstW j +
        ((List.range j).map fun k => (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum) :
    ∃ s', Core1Pure cid sgDeAddmIterPcs s s' ∧
      s'.pc = (if j + 1 < 8 then 0x000007f4#32 else 0x00000812#32) ∧
      s'.getR .x11 = w32 (dstW + (j + 1)) ∧ s'.getR .x12 = BitVec.ofNat 32 (8 - (j + 1)) ∧
      s'.getR .x14 = addmWord lo hi sgn (j + 1) ∧ s'.getR .x15 = addmWord lo hi sgn (j + 2) ∧
      s'.getR .x3 = sgn ∧ (s'.getR .x5).toNat ≤ 1 ∧
      RegsFrame [.x13, .x4, .x6, .x5, .x14, .x15, .x11, .x12] s' s ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + (j + 1) ≤ a.toNat → s'.mem a = sBase.mem a) ∧
      memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * ((s'.getR .x5).toNat : Int) =
        memUnsignedVal sBase dstW (j + 1) +
          ((List.range (j + 1)).map fun k =>
            (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum ∧
      FifosEq s' s := by
  have hIdx : (w32 (dstW + j) + 0#32).extractLsb' 2 10 = a10 (dstW + j) := by
    simpa using extractWordIdx_add (dstW + j) 0 (by omega)
  let x := s.mem (a10 (dstW + j))
  let y := addmWord lo hi sgn j
  let cin := s.getR .x5
  let s1 := x + y
  let c1 : BitVec 32 := if s1 < y then 1#32 else 0#32
  let s2 := s1 + cin
  let c2 : BitVec 32 := if s2 < cin then 1#32 else 0#32
  have ⟨s6, hB6, hs6pc, hs6R, hs6m0, hs6f0⟩ :=
    sgl_blk cid 6 (by decide) 0x7f4 11 0x810 _ s rfl hpc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hx11]
    exact ⟨bv32_lw_ready (dstW + j) 0 (by omega) rfl, trivial, trivial, trivial,
      bv32_sw_ready (dstW + j) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  have hs6_12 : s6.getR .x12 = BitVec.ofNat 32 (8 - (j + 1)) := by
    rw [hs6R]
    fstep
    rw [hx12]
    simpa [show 8 - j - 1 = 8 - (j + 1) by omega] using bv32_dec_ofNat (8 - j) 0 (by omega)
      (by omega)
  have hs6_5 : s6.getR .x5 = c1 + c2 := by
    rw [hs6R]
    fstep
    rw [hx11, hIdx, hx14]
  have hs6m : ∀ a, s6.mem a = if a = a10 (dstW + j) then s2 else s.mem a := fun a => by
    rw [hs6m0]
    fstep
    rw [hx11, hIdx, hx14, core1_mem_writeMem_ite]
    simp only [mem_setR]
    rfl
  have ⟨s', hBr, hs'⟩ :=
    sgl_step cid 3 (by decide) 0x810 (.bne .x12 .x0 0xffffffe4#32) 2 s6 rfl rfl hs6pc trivial
  have hs'R : ∀ r, s'.getR r = s6.getR r := fun r => by
    rw [hs']
    rfl
  have hs'm : s'.mem = s6.mem := by
    rw [hs']
    rfl
  have hCarry : (c1 + c2).toNat ≤ 1 ∧
      (s2.toNat : Int) + 2 ^ 32 * ((c1 + c2).toNat : Int) =
        (x.toNat : Int) + (y.toNat : Int) + (cin.toNat : Int) := by
    have haux (a b c : BitVec 32) (hc0 : c.toNat ≤ 1) :
        let r1 := a + b
        let k1 : BitVec 32 := if r1 < b then 1#32 else 0#32
        let r2 := r1 + c
        let k2 : BitVec 32 := if r2 < c then 1#32 else 0#32
        (k1 + k2).toNat ≤ 1 ∧ r2.toNat + 2 ^ 32 * (k1 + k2).toNat =
          a.toNat + b.toNat + c.toNat := by
      have ha := a.isLt
      have hb := b.isLt
      simp only [BitVec.lt_def, BitVec.toNat_add]
      split <;> split <;> simp only [BitVec.toNat_ofNat] <;> omega
    have ⟨h1, h2⟩ := haux x y cin hc
    exact ⟨h1, by exact_mod_cast h2⟩
  have hPreEq : memUnsignedVal s' dstW j = memUnsignedVal s dstW j :=
    memUnsignedVal_congr j fun k hk => by
      rw [hs'm, hs6m,
        ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
  have hAtJ : s'.mem (a10 (dstW + j)) = s2 := by
    rw [hs'm, hs6m]
    simp only [↓reduceIte]
  have hxEq : x = sBase.mem (a10 (dstW + j)) :=
    hFm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + j < 1024)]
        omega)
  have hSum' : memUnsignedVal s' dstW (j + 1) + 2 ^ (32 * (j + 1)) * ((s'.getR .x5).toNat : Int) =
      memUnsignedVal sBase dstW (j + 1) +
        ((List.range (j + 1)).map fun k =>
          (2 : Int) ^ (32 * k) * (addmWord lo hi sgn k).toNat).sum := by
    rw [memUnsignedVal_snoc, memUnsignedVal_snoc, hPreEq, hAtJ, hs'R .x5, hs6_5,
      List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Int.add_zero]
    have hpow : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    have hC2 := hCarry.2
    rw [hxEq] at hC2
    dsimp only [y, cin] at hC2
    grind
  refine ⟨s', hB6.trans hBr, ?_,
    by
      rw [hs'R, hs6R]
      fstep
      rw [hx11]
      simpa [Nat.add_assoc] using bv32_ptr_add (dstW + j) 1 (by omega),
    by rw [hs'R, hs6_12],
    by
      rw [hs'R, hs6R]
      fstep
      exact hx15,
    by
      rw [hs'R, hs6R]
      fstep
      exact hx3,
    by rw [hs'R, hs6R, execOpsPure_getR_of_noWrite _ s _ rfl, hx3],
    by
      rw [hs'R, hs6_5]
      exact hCarry.1,
    fun r hr => by
      rw [hs'R, hs6R]
      exact execOpsPure_getR_frame _ s _ rfl r hr,
    fun a ha => by
      rw [hs'm, hs6m]
      have hne : a ≠ a10 (dstW + j) := fun heq => by
        rw [heq, a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFm a (by omega),
    hSum',
    (hs'.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s6 rfl).trans
      (hs6f0.trans (execOpsPure_fifos_of_noFifo _ s rfl))⟩
  rw [hs']
  dsimp only [execFastOp]
  rw [hs6_12, core1_getR_x0, hs6pc]
  by_cases hlt : j + 1 < 8
  · have hne : (BitVec.ofNat 32 (8 - (j + 1)) != 0#32) = true :=
      bne_iff_ne.mpr (bv32_ofNat_ne_zero (8 - (j + 1)) (by omega) (by omega))
    simp only [hlt, hne, ↓reduceIte]
    decide
  · rw [show 8 - (j + 1) = 0 by omega]
    simp only [hlt, ↓reduceIte]
    decide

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
      rw [hsgn, ite_eq_left_of_eq_true _ _ (eq_true hneg)]
      decide
    have hhiEq : (hi.toNat : Int) = hi.toInt + 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
      split at hneg <;> omega
    refine ⟨1, ?_⟩
    rw [hs1, hhiEq]
    have hc : (2 : Int) ^ 32 * 2 ^ 32 +
        (2 ^ 64 + 2 ^ 96 + 2 ^ 128 + 2 ^ 160 + 2 ^ 192 + 2 ^ 224) * (2 ^ 32 - 1 : Nat) =
        2 ^ 256 := by decide
    grind
  · have hs0 : sgn.toNat = 0 := by
      rw [hsgn, ite_eq_right_of_eq_false _ _ (eq_false hneg)]
      decide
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
  have ⟨s0, hPro, hs0pc, hs0R, hs0m0, hs0f0⟩ := sgl_blk cid 2 (by decide) 0x7a6 6 0x7b2 _ fs rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  have hs0m : s0.mem = fs.mem := hs0m0.trans (execOpsPure_mem_of_noMem _ fs rfl)
  have hs0f : FifosEq s0 fs := hs0f0.trans (execOpsPure_fifos_of_noFifo _ fs rfl)
  have hs0_5 : s0.getR .x5 = 0#32 := by
    rw [hs0R]
    fstep
  -- 8-step MAC loop
  let InvMac : Nat → FastState → Prop := fun j s =>
    s.pc = (if j < 8 then 0x000007b2#32 else 0x000007c0#32) ∧
    (0 < j → s.getR .x15 = s.mem (a10 (dstW + (j - 1)))) ∧
    s.getR .x11 = w32 (1000 + j) ∧ s.getR .x12 = w32 (1008 + j) ∧
    s.getR .x7 = w32 (dstW + j) ∧ s.getR .x6 = BitVec.ofNat 32 (8 - j) ∧
    iabs (s.getR .x5).toInt ≤ 2 ^ 30 ∧
    s.getR .x27 = retPc ∧ s.getR .x2 = w32 972 ∧ s.getR .x10 = w32 dstW ∧
    s.getR .x8 = BitVec.ofInt 32 u ∧ s.getR .x9 = BitVec.ofInt 32 v ∧ s.getR .x26 = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = fs.mem a) ∧
    memUnsignedVal s dstW j + 2 ^ (32 * j) * (s.getR .x5).toInt =
      u * memUnsignedVal fs 1000 j + v * memUnsignedVal fs 1008 j ∧ FifosEq s fs
  have ⟨sM, hMac, hIM⟩ := core1_range_loop cid sgDeMacIterPcs InvMac 8 s0
    ⟨hs0pc, fun h => absurd h (Nat.lt_irrefl 0),
     by
       rw [hs0R]
       fstep
       rw [hsp]
       exact bv32_ptr_add 972 28 (by decide),
     by
       rw [hs0R]
       fstep
       rw [hsp]
       exact bv32_ptr_add 972 36 (by decide),
     by
       rw [hs0R]
       fstep
       exact hx10,
     by
       rw [hs0R]
       fstep,
     by
       rw [hs0_5, BitVec.toInt_zero]
       unfold iabs
       omega,
     by
       rw [hs0R]
       fstep
       exact hra,
     by rw [hs0R, execOpsPure_getR_of_noWrite _ fs _ rfl, hsp],
     by rw [hs0R, execOpsPure_getR_of_noWrite _ fs _ rfl, hx10],
     by rw [hs0R, execOpsPure_getR_of_noWrite _ fs _ rfl, hx8],
     by rw [hs0R, execOpsPure_getR_of_noWrite _ fs _ rfl, hx9],
     by rw [hs0R, execOpsPure_getR_of_noWrite _ fs _ rfl],
     fun a _ => congrFun hs0m a, by simp [memUnsignedVal, hs0_5], hs0f⟩
    (fun j s1 hj ⟨hpc1, _, hx11_1, hx12_1, hx7_1, hx6_1, hc1, hx27_1, hx2_1, hx10_1,
        hx8_1, hx9_1, hx26_1, hFm1, hSum1, hf1⟩ => by
      have ⟨s2, hex2, hpc2, hx15_2, hx11_2, hx12_2, hx7_2, hx6_2, hc2, hfr2, hFm2, hSum2, hf2⟩ :=
        sg_de_mac_step cid fs s1 dstW u v j hdst hj huv (by simpa [hj] using hpc1)
          hx8_1 hx9_1 hx11_1 hx12_1 hx7_1 hx6_1 hc1 hFm1 hSum1
      exact ⟨s2, hex2, hpc2, fun _ => hx15_2, hx11_2, hx12_2, hx7_2, hx6_2, hc2,
        (hfr2 .x27 (by decide)).trans hx27_1, (hfr2 .x2 (by decide)).trans hx2_1,
        (hfr2 .x10 (by decide)).trans hx10_1, (hfr2 .x8 (by decide)).trans hx8_1,
        (hfr2 .x9 (by decide)).trans hx9_1, (hfr2 .x26 (by decide)).trans hx26_1,
        hFm2, hSum2, hf2.trans hf1⟩)
  rcases hIM with ⟨hpcM, hx15M, _, _, _, _, _, hx27M, hx2M, hx10M, hx8M, hx9M, hx26M, hFmM, hSumM,
    hfM⟩
  -- Fold + 19*t0' setup
  have ⟨sF, hFold, hpcF, hx11F, hx14F, hx15F, hx3F, hx5F, hx12F, hfrF, hmF, hfF⟩ :=
    sg_de_fold_exec cid sM dstW hdst (by simpa using hpcM) hx10M
  let w7 := sM.getR .x15
  let t0 := sM.getR .x5
  let t0' := ((t0 <<< 1) ||| (w7 >>> 31)) - (((w7 <<< 1) >>> 31) ^^^ 1#32)
  let w7' := ((w7 <<< 1) >>> 1) ||| ((((w7 <<< 1) >>> 31) ^^^ 1#32) <<< 31)
  let lo19 := t0' * 19#32
  let hi19 := rvMulh t0' 19#32
  let sgn19 := hi19.sshiftRight 31
  have hrem7B := memUnsignedVal_bounds sM dstW 7
  have hSumMSplit : memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7.toNat : Int) + 2 ^ 256 * t0.toInt =
      u * (memVal8 fs 1000 : Int) + v * (memVal8 fs 1008 : Int) := by
    rw [show (32 * 8 : Nat) = 256 from rfl] at hSumM
    rw [memVal8_eq_memUnsignedVal, memVal8_eq_memUnsignedVal, ← hSumM,
      memUnsignedVal_snoc sM dstW 7]
    dsimp only [w7, t0]
    rw [hx15M (by decide)]
  have ⟨_, hPos, hHi, hMod⟩ :=
    sg_de_fold_arith w7 t0 (memUnsignedVal sM dstW 7) (memVal8 fs 1000) (memVal8 fs 1008) u v
      hrem7B.1 hrem7B.2 (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hdB)
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr heB) huv hSumMSplit
  change 0 < memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt at hPos
  change memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt < 7 *
    2 ^ 253 at hHi
  change (memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt) % p25519 =
    (u * (memVal8 fs 1000 : Int) + v * (memVal8 fs 1008 : Int)) % p25519 at hMod
  have hsFVal : memUnsignedVal sF dstW 8 =
    memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) := by
    have hpre : memUnsignedVal sF dstW 7 = memUnsignedVal sM dstW 7 :=
      memUnsignedVal_congr 7 fun k hk => by
        rw [hmF, core1_mem_writeMem_ite,
          ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
    rw [memUnsignedVal_snoc sF dstW 7, hpre, hmF, core1_mem_writeMem_ite]
    simp only [↓reduceIte]
    rfl
  -- 8-step `.Lde_addm` loop
  let InvAdd : Nat → FastState → Prop := fun j s =>
    s.pc = (if j < 8 then 0x000007f4#32 else 0x00000812#32) ∧
    s.getR .x11 = w32 (dstW + j) ∧ s.getR .x12 = BitVec.ofNat 32 (8 - j) ∧
    s.getR .x14 = addmWord lo19 hi19 sgn19 j ∧ s.getR .x15 = addmWord lo19 hi19 sgn19 (j + 1) ∧
    s.getR .x3 = sgn19 ∧ (s.getR .x5).toNat ≤ 1 ∧
    s.getR .x27 = retPc ∧ s.getR .x2 = w32 972 ∧
    s.getR .x8 = BitVec.ofInt 32 u ∧ s.getR .x9 = BitVec.ofInt 32 v ∧ s.getR .x26 = fs.getR .x26 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = sF.mem a) ∧
    memUnsignedVal s dstW j + 2 ^ (32 * j) * ((s.getR .x5).toNat : Int) =
      memUnsignedVal sF dstW j +
        ((List.range j).map fun k => (2 : Int) ^ (32 * k) * (addmWord lo19 hi19 sgn19 k).toNat).sum
          ∧
    FifosEq s fs
  have ⟨sA, hAdd, hIA⟩ := core1_range_loop cid sgDeAddmIterPcs InvAdd 8 sF
    ⟨hpcF, hx11F, hx12F, hx14F, hx15F, hx3F, by
        rw [hx5F]
        decide,
     (hfrF .x27 (by decide)).trans hx27M, (hfrF .x2 (by decide)).trans hx2M,
     (hfrF .x8 (by decide)).trans hx8M, (hfrF .x9 (by decide)).trans hx9M,
     (hfrF .x26 (by decide)).trans hx26M, fun _ _ => rfl, by
       simp [memUnsignedVal, hx5F], hfF.trans hfM⟩
    (fun j s1 hj ⟨hpc1, hx11_1, hx12_1, hx14_1, hx15_1, hx3_1, hc1, hx27_1, hx2_1,
        hx8_1, hx9_1, hx26_1, hFm1, hSum1, hf1⟩ => by
      have ⟨s2, hex2, hpc2, hx11_2, hx12_2, hx14_2, hx15_2, hx3_2, hc2, hfr2, hFm2, hSum2, hf2⟩ :=
        sg_de_addm_step cid sF s1 dstW j lo19 hi19 sgn19 hdst hj (by simpa [hj] using hpc1)
          hx11_1 hx12_1 hx14_1 hx15_1 hx3_1 hc1 hFm1 hSum1
      exact ⟨s2, hex2, hpc2, hx11_2, hx12_2, hx14_2, hx15_2, hx3_2, hc2,
        (hfr2 .x27 (by decide)).trans hx27_1, (hfr2 .x2 (by decide)).trans hx2_1,
        (hfr2 .x8 (by decide)).trans hx8_1, (hfr2 .x9 (by decide)).trans hx9_1,
        (hfr2 .x26 (by decide)).trans hx26_1, hFm2, hSum2, hf2.trans hf1⟩)
  rcases hIA with ⟨hpcA, _, _, _, _, _, _, hx27A, hx2A, hx8A, hx9A, hx26A, hFmA, hSumA, hfA⟩
  have hpc812 : sA.pc = 0x00000812#32 := by simpa using hpcA
  -- Restore `ra` (`0x812`) + `ret` (`0x814`)
  have ⟨sR, hRa, hsReq⟩ :=
    sgl_step cid 4 (by decide) 0x812 (.add .x1 .x0 .x27) 2 sA rfl rfl hpc812 trivial
  have hsRpc : sR.pc = 0x00000814#32 := by
    rw [hsReq]
    dsimp only [execFastOp]
    rw [hpc812]
    decide
  have ⟨fs', hRet, hfs'eq⟩ :=
    sgl_step cid 5 (by decide) 0x814 (.jalr .x0 .x1 0#32) 2 sR rfl rfl hsRpc trivial
  have hfs'm : fs'.mem = sA.mem := by
    rw [hfs'eq, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hsReq, execFastOp_mem_of_noMem _ _ _ _ _ rfl]
  have hExact : (memVal8 fs' dstW : Int) = memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) +
      19 * t0'.toInt := by
    have hEqA : (memVal8 fs' dstW : Int) = memUnsignedVal sA dstW 8 := by
      rw [memVal8_eq_memUnsignedVal]
      exact memUnsignedVal_congr 8 fun _ _ => congrFun hfs'm _
    have hValLt : (memVal8 fs' dstW : Int) < 2 ^ 256 :=
      memVal8_eq_memUnsignedVal fs' dstW ▸ (memUnsignedVal_bounds fs' dstW 8).2
    have hTargetLt : memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 *
      t0'.toInt < 2 ^ 256 := by
      have : (7 : Int) * 2 ^ 253 < 2 ^ 256 := by decide
      omega
    rcases addm_sum8_mod t0' with ⟨q, hq⟩
    have hDiff : (memVal8 fs' dstW : Int) -
        (memUnsignedVal sM dstW 7 + 2 ^ 224 * (w7'.toNat : Int) + 19 * t0'.toInt) =
        2 ^ 256 * (q - ((sA.getR .x5).toNat : Int)) := by
      rw [hEqA]
      rw [hsFVal, show (32 * 8 : Nat) = 256 from rfl] at hSumA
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
  have hfs'R (r : SReg) (hr : r ≠ .x1) (hr0 : r ≠ .x0) : fs'.getR r = sA.getR r := by
    rw [hfs'eq, execFastOp_getR_of_ne _ _ _ _ _ r (by simp [FastOp.dstReg?, Ne.symm hr0]),
      hsReq, execFastOp_getR_of_ne _ _ _ _ _ r (by simp [FastOp.dstReg?, Ne.symm hr])]
  have hfs'f : FifosEq fs' fs :=
    (hfs'eq.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 sR rfl).trans
      ((hsReq.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 sA rfl).trans hfA)
  refine ⟨fs', by simpa only [sgUpdateDePcs, List.append_assoc, List.singleton_append] using
      (((((hPro.trans hMac).trans hFold).trans hAdd).trans hRa).trans hRet),
    by
      rw [hfs'eq]
      dsimp only [execFastOp]
      rw [show sR.getR .x1 = retPc by
          rw [hsReq]
          fstep
          exact hx27A,
         BitVec.add_zero, hretAl],
    hExact.symm ▸ hMod,
    by
      have : (memVal8 fs' dstW : Int) < 7 * 2 ^ 253 := hExact.symm ▸ hHi
      omega,
    fun a ha => by
      rw [hfs'm, hFmA a (by omega), hmF, core1_mem_writeMem_ite]
      have hne : a ≠ a10 (dstW + 7) := fun heq => by
        rw [heq, a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFmM a (by omega),
    (hfs'R .x2 (by decide) (by decide)).trans hx2A,
    (hfs'R .x8 (by decide) (by decide)).trans hx8A,
    (hfs'R .x9 (by decide) (by decide)).trans hx9A,
    (hfs'R .x26 (by decide) (by decide)).trans hx26A,
    hfs'f.1, hfs'f.2.1, hfs'f.2.2.1, hfs'f.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
