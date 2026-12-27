/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcdA

/-!
# Assembly-Level 20-Round 590-Step SafeGCD Verification (`Ed25519_1Bio.Core1SafeGcd`)

Certifies and verifies every instruction of the SafeGCD modular inversion engine in
`ed25519_1core.bin` (`0x658..0x6ca`, `0x774..0x814`, `0x83c..0x8f6`), parameterized solely by
`SafeGcd590Assumptions`:
1. `core1_divsteps_n_spec` (`0x83c..0x8a4`): constant-time `n`-step `divstep2` transition matrix.
2. `core1_sg_update_fg_spec` (`0x8a6..0x8f6`): signed `(lim+1)`-limb `(u*f + v*g) >> 30` (both
   out-of-place `f_new` and in-place `g_new`).
3. `core1_sg_update_de_spec` (`0x7a6..0x814`): 8-limb `u*d + v*e (mod p25519)` with bounded
   representation `< 7 * 2^253` (both out-of-place `d_new` and in-place `e_new`).
4. `core1_safegcd_spec` (`0x658..0x6ca`): full 20-round (`19 × 30 + 20 = 590` divsteps) loop plus
   final `fe_freeze` and conditional negation (`f_590 < 0`), computing `safeGcdInv590 z = feInvChain
   z`
   in slot `1016` (`128(sp)` after restoring `sp = 4 * 984`) with a closed secret-independent PC
   trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519 (feInvChain)
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Spec divstep2MatStep divstep2Iter DivstepMat safeGcdSteps590 inv2_590
   safeGcdInv590 safeGcdInvGen safeGcdInv590_eq_feInvChain SafeGcd590Assumptions modP)

@[expose] public section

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

private theorem sg_blk (cid : CoreId) (k : Nat) (hk : k < sgBlkSpecs.length)
    (off len endOff : Nat) (ops : List FastOp) (s : FastState)
    (hget : sgBlkSpecs[k]'hk = (off, len, endOff, ops))
    (hpc : s.pc = BitVec.ofNat 32 off) (hr : opsReady ed25519_1core.imageBytes ops s) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off len)) s s' ∧
      s'.pc = BitVec.ofNat 32 endOff ∧ (∀ r, s'.getR r = (execOpsPure ops s).getR r) ∧
      s'.mem = (execOpsPure ops s).mem ∧ FifosEq s' (execOpsPure ops s) := by
  have hC := cert_sg_blk k hk off len endOff ops hget
  exact ⟨_, Core1Pure.of_straight cid _ off endOff ops s hC.1 hC.2.1 hC.2.2 hpc hr,
    rfl, fun _ => rfl, rfl, FifosEq.refl _⟩

private theorem sg_step (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (s : FastState)
    (hget : sgCtrlSpecs[k]'hk = (off, op, sz))
    (hcf : op.isClockFree = true) (hpc : s.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op s) :
    ∃ s', Core1Pure cid [BitVec.ofNat 32 off] s s' ∧ s' = execFastOp cid {} op sz s :=
  ⟨_, sg_ctrl_step cid k hk off op sz s hget hcf hpc hr, rfl⟩

private theorem sg_jal (cid : CoreId) (k : Nat) (hk : k < sgCtrlSpecs.length)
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

def sgMacAccPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x788 11) ++ [0x000007a4#32]

def sgMacStepPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x774 6) ++ sgMacAccPcs

/-- `.Lsg_mac_acc` (`0x788..0x7a4`): accumulates `(x15, x3) + (x13, x4) + x5` into `(x15, x5)`
and advances `x11 += 4`, `x12 += 4`, then returns via `jalr x0, x1, 0`. -/
theorem core1_sg_mac_acc_spec (cid : CoreId) (fs : FastState) (w1 w2 : Nat) (retPc : BitVec 32)
    (hw1 : w1 + 1 ≤ 1024) (hw2 : w2 + 1 ≤ 1024)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hbnd : iabs (fs.getR .x3).toInt + iabs (fs.getR .x4).toInt + 4 < 2 ^ 31)
    (hpc : fs.pc = 0x00000788#32) (hra : fs.getR .x1 = retPc)
    (hx11 : fs.getR .x11 = BitVec.ofNat 32 (4 * w1))
    (hx12 : fs.getR .x12 = BitVec.ofNat 32 (4 * w2)) :
    ∃ fs', Core1Pure cid sgMacAccPcs fs fs' ∧
      fs'.pc = retPc ∧
      ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
        ((fs.getR .x15).toNat : Int) + 2 ^ 32 * (fs.getR .x3).toInt +
        ((fs.getR .x13).toNat : Int) + 2 ^ 32 * (fs.getR .x4).toInt + (fs.getR .x5).toInt ∧
      fs'.getR .x11 = BitVec.ofNat 32 (4 * (w1 + 1)) ∧
      fs'.getR .x12 = BitVec.ofNat 32 (4 * (w2 + 1)) ∧
      (∀ r : SReg, r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → r ≠ .x12 → r ≠ .x14 →
        r ≠ .x5 → r ≠ .x3 → fs'.getR r = fs.getR r) ∧
      fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have ⟨t, hB, htpc, htR, htm, htf⟩ := sg_blk cid 1 (by decide) 0x788 11 0x7a4 _ fs rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  have ht1 : t.getR .x1 = retPc := by rw [htR, execOpsPure_getR_of_noWrite _ fs _ rfl, hra]
  have hRet := sg_ctrl_step cid 0 (by decide) 0x7a4 (.jalr .x0 .x1 0#32) 2 t rfl rfl htpc trivial
  rw [execFastOp_jalr_ret cid 2 t retPc ht1 hretAl] at hRet
  have hfAll : FifosEq t fs := htf.trans (execOpsPure_fifos_of_noFifo _ fs rfl)
  refine ⟨{ t with pc := retPc }, hB.trans hRet, rfl, ?_,
    by
      rw [getR_with_pc, htR]
      fstep
      rw [hx11]
      exact bv32_ptr_add w1 1 hw1,
    by
      rw [getR_with_pc, htR]
      fstep
      rw [hx12]
      exact bv32_ptr_add w2 1 hw2,
    fun r h15 h11 h13 h12 h14 h5 h3 => by
      rw [getR_with_pc, htR]
      exact execOpsPure_getR_frame _ fs [.x15, .x11, .x13, .x12, .x14, .x5, .x3] rfl r
        (by simp [h15, h11, h13, h12, h14, h5, h3]),
    htm.trans (execOpsPure_mem_of_noMem _ fs rfl), hfAll.1, hfAll.2.1, hfAll.2.2.1, hfAll.2.2.2⟩
  simp only [getR_with_pc, htR]
  fstep
  have ha :=
    sg_mac_acc_arith (fs.getR .x15) (fs.getR .x3) (fs.getR .x13) (fs.getR .x4) (fs.getR .x5) hbnd
  omega

/-- `.Lsg_mac_step` (`0x774..0x7a4`): unsigned-limb signed-matrix MAC step. -/
theorem core1_sg_mac_step_spec (cid : CoreId) (fs : FastState) (w1 w2 : Nat) (u v : Int)
    (retPc : BitVec 32)
    (hw1 : w1 + 1 ≤ 1024) (hw2 : w2 + 1 ≤ 1024)
    (huv : iabs u + iabs v ≤ 2 ^ 30) (_hc : iabs (fs.getR .x5).toInt ≤ 2 ^ 30)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hpc : fs.pc = 0x00000774#32) (hra : fs.getR .x1 = retPc)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 u) (hx9 : fs.getR .x9 = BitVec.ofInt 32 v)
    (hx11 : fs.getR .x11 = BitVec.ofNat 32 (4 * w1))
    (hx12 : fs.getR .x12 = BitVec.ofNat 32 (4 * w2)) :
    ∃ fs', Core1Pure cid sgMacStepPcs fs fs' ∧
      fs'.pc = retPc ∧
      ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
        u * (fs.mem (BitVec.ofNat 10 w1)).toNat + v * (fs.mem (BitVec.ofNat 10 w2)).toNat +
        (fs.getR .x5).toInt ∧
      iabs (fs'.getR .x5).toInt ≤ 2 ^ 30 ∧
      fs'.getR .x11 = BitVec.ofNat 32 (4 * (w1 + 1)) ∧
      fs'.getR .x12 = BitVec.ofNat 32 (4 * (w2 + 1)) ∧
      (∀ r : SReg, r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → r ≠ .x12 → r ≠ .x14 →
        r ≠ .x5 → r ≠ .x3 → r ≠ .x4 → fs'.getR r = fs.getR r) ∧
      fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hw1e : (w32 w1 + 0#32).extractLsb' 2 10 = a10 w1 := by
    simpa using extractWordIdx_add w1 0 (by omega)
  have hw2e : (w32 w2 + 0#32).extractLsb' 2 10 = a10 w2 := by
    simpa using extractWordIdx_add w2 0 (by omega)
  have ⟨t, hPre, htpc, htR, htm0, htf0⟩ := sg_blk cid 0 (by decide) 0x774 6 0x788 _ fs rfl hpc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hx11, hx12]
    exact ⟨bv32_lw_ready w1 0 (by omega) rfl, bv32_lw_ready w2 0 (by omega) rfl,
      trivial, trivial, trivial, trivial, trivial⟩)
  let a3 := fs.mem (a10 w1)
  let a4 := fs.mem (a10 w2)
  have huInt : (fs.getR .x8).toInt = u := by
    rw [hx8]
    unfold iabs at huv
    exact bv32_ofInt_toInt_exact (by omega) (by omega)
  have hvInt : (fs.getR .x9).toInt = v := by
    rw [hx9]
    unfold iabs at huv
    exact bv32_ofInt_toInt_exact (by omega) (by omega)
  have hm1 := bv32_mul_mulhsu_exact (fs.getR .x8) a3
  rw [huInt] at hm1
  have hm2 := bv32_mul_mulhsu_exact (fs.getR .x9) a4
  rw [hvInt] at hm2
  have hmulU (c : Int) (x : BitVec 32) : iabs (c * x.toNat) ≤ iabs c * (2 ^ 32 - 1) := by
    have hx := x.isLt
    have h1 := iabs_mul_nonneg (by omega : (0 : Int) ≤ x.toNat) c
    rw [Int.mul_comm] at h1
    have h2 :=
      Int.mul_le_mul_of_nonneg_left (by omega : (x.toNat : Int) ≤ 2 ^ 32 - 1) (iabs_nonneg c)
    grind
  have hu1 := hmulU u a3
  have hv1 := hmulU v a4
  have hbnd : iabs (rvMulhsu (fs.getR .x8) a3).toInt + iabs (rvMulhsu (fs.getR .x9) a4).toInt +
    4 < 2 ^ 31 := by
    have := (fs.getR .x8 * a3).isLt
    have := (fs.getR .x9 * a4).isLt
    unfold iabs at huv hu1 hv1 ⊢
    omega
  have ht15 : t.getR .x15 = fs.getR .x8 * a3 := by
    rw [htR]
    fstep
    rw [hx11, hw1e]
  have ht3 : t.getR .x3 = rvMulhsu (fs.getR .x8) a3 := by
    rw [htR]
    fstep
    rw [hx11, hw1e]
  have ht13 : t.getR .x13 = fs.getR .x9 * a4 := by
    rw [htR]
    fstep
    rw [hx12, hw2e]
  have ht4 : t.getR .x4 = rvMulhsu (fs.getR .x9) a4 := by
    rw [htR]
    fstep
    rw [hx12, hw2e]
  have ht5 : t.getR .x5 = fs.getR .x5 := by rw [htR, execOpsPure_getR_of_noWrite _ fs _ rfl]
  have ⟨fs', hAcc, hpc', hval', hw1', hw2', hfr', hm', hf0', hf1', hf2', hf3'⟩ :=
    core1_sg_mac_acc_spec cid t w1 w2 retPc hw1 hw2 hretAl (by
        rw [ht3, ht4]
        exact hbnd) htpc
      (by rw [htR, execOpsPure_getR_of_noWrite _ fs _ rfl, hra])
      (by rw [htR, execOpsPure_getR_of_noWrite _ fs _ rfl, hx11])
      (by rw [htR, execOpsPure_getR_of_noWrite _ fs _ rfl, hx12])
  have hEqVal : ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
      u * a3.toNat + v * a4.toNat + (fs.getR .x5).toInt := by
    rw [ht15, ht3, ht13, ht4, ht5] at hval'
    omega
  have hc' : iabs (fs'.getR .x5).toInt ≤ 2 ^ 30 := by
    have := (fs'.getR .x15).isLt
    have h1 := iabs_add_le (u * a3.toNat + v * a4.toNat) (fs.getR .x5).toInt
    have h2 := iabs_add_le (u * a3.toNat) (v * a4.toNat)
    have h3 : (iabs u + iabs v) * (2 ^ 32 - 1) ≤ 2 ^ 30 * (2 ^ 32 - 1) :=
      Int.mul_le_mul_of_nonneg_right huv (by decide)
    have htot : iabs (u * a3.toNat + v * a4.toNat + (fs.getR .x5).toInt) ≤ 2 ^ 30 * 2 ^ 32 := by
      grind
    unfold iabs at htot ⊢
    omega
  have htf : FifosEq fs' fs :=
    (FifosEq.trans ⟨hf0', hf1', hf2', hf3'⟩ (htf0.trans (execOpsPure_fifos_of_noFifo _ fs rfl)))
  refine ⟨fs', hPre.trans hAcc, hpc', hEqVal, hc', hw1', hw2',
    fun r h15 h11 h13 h12 h14 h5 h3 h4 =>
      (hfr' r h15 h11 h13 h12 h14 h5 h3).trans (by
        rw [htR]
        exact execOpsPure_getR_frame _ fs [.x13, .x14, .x15, .x3, .x4] rfl r
          (by simp [h13, h14, h15, h3, h4])),
    hm'.trans (htm0.trans (execOpsPure_mem_of_noMem _ fs rfl)), htf.1, htf.2.1, htf.2.2.1,
      htf.2.2.2⟩

/-! ## 4. `sg_update_fg` Verification (`0x8a6..0x8f6`) -/

def sgUpdateFgIterPcs (isTop : Bool) : List (BitVec 32) :=
  [0x000008b4#32] ++
  (if isTop then fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6) ++ [0x000008d0#32] ++ sgMacAccPcs
   else [0x000008b8#32] ++ sgMacStepPcs ++ [0x000008ba#32]) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x8d2 7) ++ [0x000008e4#32]

def sgUpdateFgPcs (lim : Nat) : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x8a6 4) ++ [0x000008ae#32] ++ sgMacStepPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x8b0 2) ++
  ((List.range lim).flatMap fun j => sgUpdateFgIterPcs (j == lim - 1)) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x8e8 5) ++ [0x000008f6#32]

private theorem bv32_pack_sr30_sl2 (lo hi : BitVec 32) :
    ((lo >>> 30) ||| (hi <<< 2)).toNat = lo.toNat / 2 ^ 30 + 4 * (hi.toNat % 2 ^ 30) := by
  have h1 : (lo >>> 30).toNat = lo.toNat / 2 ^ 30 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (hi <<< 2).toNat = 4 * (hi.toNat % 2 ^ 30) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := hi.isLt
    omega
  have hlo : lo.toNat / 2 ^ 30 < 4 := by
    have := lo.isLt
    omega
  rw [BitVec.toNat_or, h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi2 : i < 2
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp only [show (4 * (hi.toNat % 2 ^ 30)) / 2 ^ 0 % 2 = 0 by omega,
        show (lo.toNat / 2 ^ 30 + 4 * (hi.toNat % 2 ^ 30)) / 2 ^ 0 % 2 =
          (lo.toNat / 2 ^ 30) / 2 ^ 0 % 2 by omega]
      simp
    · simp only [show (4 * (hi.toNat % 2 ^ 30)) / 2 ^ 1 % 2 = 0 by omega,
        show (lo.toNat / 2 ^ 30 + 4 * (hi.toNat % 2 ^ 30)) / 2 ^ 1 % 2 =
          (lo.toNat / 2 ^ 30) / 2 ^ 1 % 2 by omega]
      simp
  · have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      congr 1
      omega
    have h4le : 4 ≤ 2 ^ i := by
      rw [hpow]
      exact Nat.le_mul_of_pos_right 4 (Nat.pow_pos (by decide))
    have hlt : lo.toNat / 2 ^ 30 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    rw [hlt, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.mul_div_right _ (by decide)]
    simp

/-- Signed top-limb MAC step (`0x8bc..0x8d0` + `jal .Lsg_mac_acc`). -/
private theorem sg_fg_top_mac (cid : CoreId) (fs : FastState) (w1 w2 : Nat) (u v : Int)
    (hw1 : w1 + 1 ≤ 1024) (hw2 : w2 + 1 ≤ 1024)
    (huv : iabs u + iabs v ≤ 2 ^ 30) (_hc : iabs (fs.getR .x5).toInt ≤ 2 ^ 30)
    (hpc : fs.pc = 0x000008bc#32)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 u) (hx9 : fs.getR .x9 = BitVec.ofInt 32 v)
    (hx11 : fs.getR .x11 = w32 w1) (hx12 : fs.getR .x12 = w32 w2) :
    ∃ fs', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6) ++
        [0x000008d0#32] ++ sgMacAccPcs) fs fs' ∧
      fs'.pc = 0x000008d2#32 ∧
      ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
        u * (fs.mem (a10 w1)).toInt + v * (fs.mem (a10 w2)).toInt + (fs.getR .x5).toInt ∧
      RegsFrame [.x1, .x15, .x11, .x13, .x12, .x14, .x5, .x3, .x4] fs' fs ∧
      fs'.mem = fs.mem ∧ FifosEq fs' fs := by
  have hw1e : (w32 w1 + 0#32).extractLsb' 2 10 = a10 w1 := by
    simpa using extractWordIdx_add w1 0 (by omega)
  have hw2e : (w32 w2 + 0#32).extractLsb' 2 10 = a10 w2 := by
    simpa using extractWordIdx_add w2 0 (by omega)
  have ⟨t, hPre, htpc, htR, htm0, htf0⟩ := sg_blk cid 14 (by decide) 0x8bc 6 0x8d0 _ fs rfl hpc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hx11, hx12]
    exact ⟨bv32_lw_ready w1 0 (by omega) rfl, bv32_lw_ready w2 0 (by omega) rfl,
      trivial, trivial, trivial, trivial, trivial⟩)
  let a3 := fs.mem (a10 w1)
  let a4 := fs.mem (a10 w2)
  have huInt : (fs.getR .x8).toInt = u := by
    rw [hx8]
    unfold iabs at huv
    exact bv32_ofInt_toInt_exact (by omega) (by omega)
  have hvInt : (fs.getR .x9).toInt = v := by
    rw [hx9]
    unfold iabs at huv
    exact bv32_ofInt_toInt_exact (by omega) (by omega)
  have hm1 := bv32_mul_mulh_exact (fs.getR .x8) a3
  rw [huInt] at hm1
  have hm2 := bv32_mul_mulh_exact (fs.getR .x9) a4
  rw [hvInt] at hm2
  have hbnd : iabs (rvMulh (fs.getR .x8) a3).toInt + iabs (rvMulh (fs.getR .x9) a4).toInt +
    4 < 2 ^ 31 := by
    have := (fs.getR .x8 * a3).isLt
    have := (fs.getR .x9 * a4).isLt
    have ha3 : iabs a3.toInt ≤ 2 ^ 31 := by
      have := a3.le_toInt
      have := a3.toInt_lt
      simp at *
      unfold iabs
      omega
    have ha4 : iabs a4.toInt ≤ 2 ^ 31 := by
      have := a4.le_toInt
      have := a4.toInt_lt
      simp at *
      unfold iabs
      omega
    have hmulAbs (a b : Int) : iabs (a * b) = iabs a * iabs b := by
      unfold iabs
      by_cases h1 : a < 0 <;> by_cases h2 : b < 0
      · have : 0 < a * b := Int.mul_pos_of_neg_of_neg h1 h2
        simp [h1, h2, show ¬ a * b < 0 by omega, Int.neg_mul_neg]
      · have : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        by_cases h0 : a * b < 0
        · simp [h1, h2, h0, Int.neg_mul]
        · have hb0 : b = 0 := by
            rcases Int.mul_eq_zero.mp (by omega : a * b = 0) with h | h <;> omega
          simp [h1, hb0]
      · have : a * b ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        by_cases h0 : a * b < 0
        · simp [h1, h2, h0, Int.mul_neg]
        · have ha0 : a = 0 := by
            rcases Int.mul_eq_zero.mp (by omega : a * b = 0) with h | h <;> omega
          simp [h2, ha0]
      · have : 0 ≤ a * b := Int.mul_nonneg (by omega) (by omega)
        simp [h1, h2, show ¬ a * b < 0 by omega]
    have hu1 : iabs (u * a3.toInt) ≤ iabs u * 2 ^ 31 :=
      hmulAbs u a3.toInt ▸ Int.mul_le_mul_of_nonneg_left ha3 (iabs_nonneg u)
    have hv1 : iabs (v * a4.toInt) ≤ iabs v * 2 ^ 31 :=
      hmulAbs v a4.toInt ▸ Int.mul_le_mul_of_nonneg_left ha4 (iabs_nonneg v)
    unfold iabs at huv hu1 hv1 ⊢
    omega
  have ⟨tJ, hJal, htJpc, htJra, htJR, htJm, htJf⟩ :=
    sg_jal cid 12 (by decide) 0x8d0 0xfffffeb8#32 0x00000788#32 0x000008d2#32 t rfl htpc
      (by decide) (by decide)
  have htJ15 : tJ.getR .x15 = fs.getR .x8 * a3 := by
    rw [htJR .x15 (by decide), htR]
    fstep
    rw [hx11, hw1e]
  have htJ3 : tJ.getR .x3 = rvMulh (fs.getR .x8) a3 := by
    rw [htJR .x3 (by decide), htR]
    fstep
    rw [hx11, hw1e]
  have htJ13 : tJ.getR .x13 = fs.getR .x9 * a4 := by
    rw [htJR .x13 (by decide), htR]
    fstep
    rw [hx12, hw2e]
  have htJ4 : tJ.getR .x4 = rvMulh (fs.getR .x9) a4 := by
    rw [htJR .x4 (by decide), htR]
    fstep
    rw [hx12, hw2e]
  have htJ5 : tJ.getR .x5 = fs.getR .x5 := by
    rw [htJR .x5 (by decide), htR, execOpsPure_getR_of_noWrite _ fs _ rfl]
  have ⟨fs', hAcc, hpc', hval', _, _, hfr', hm', hf0', hf1', hf2', hf3'⟩ :=
    core1_sg_mac_acc_spec cid tJ w1 w2 0x000008d2#32 hw1 hw2 (by decide)
      (by
        rw [htJ3, htJ4]
        exact hbnd) htJpc htJra
      (by rw [htJR .x11 (by decide), htR, execOpsPure_getR_of_noWrite _ fs _ rfl, hx11])
      (by rw [htJR .x12 (by decide), htR, execOpsPure_getR_of_noWrite _ fs _ rfl, hx12])
  refine ⟨fs', (hPre.trans hJal).trans hAcc, hpc',
    by
      rw [htJ15, htJ3, htJ13, htJ4, htJ5] at hval'
      dsimp only [a3, a4] at hm1 hm2 hval'
      omega,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h15, h11, h13, h12, h14, h5, h3, h4⟩ := hr
      rw [hfr' r h15 h11 h13 h12 h14 h5 h3, htJR r (by simp [h1]), htR]
      exact execOpsPure_getR_frame _ fs [.x13, .x14, .x15, .x3, .x4] rfl r
        (by simp [h13, h14, h15, h3, h4]),
    hm'.trans (htJm.trans (htm0.trans (execOpsPure_mem_of_noMem _ fs rfl))),
    (FifosEq.trans ⟨hf0', hf1', hf2',
      hf3'⟩ (htJf.trans (htf0.trans (execOpsPure_fifos_of_noFifo _ fs rfl))))⟩

/-- Shift-store block (`0x8d2..0x8e4`, 7 ops) of `sg_update_fg`. -/
private theorem sg_fg_shift_store (cid : CoreId) (fs : FastState) (wDst : Nat) (cnt : BitVec 32)
    (hDstLo : 966 ≤ wDst) (hDstHi : wDst + 1 ≤ 1024)
    (hpc : fs.pc = 0x000008d2#32) (hx10 : fs.getR .x10 = w32 wDst) (hx6 : fs.getR .x6 = cnt) :
    let packed := (fs.getR .x7 >>> 30) ||| (fs.getR .x15 <<< 2)
    ∃ fs', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8d2 7)) fs fs' ∧
      fs'.pc = 0x000008e4#32 ∧ fs'.getR .x6 = cnt + 0xffffffff#32 ∧
      fs'.getR .x7 = fs.getR .x15 ∧ fs'.getR .x10 = w32 (wDst + 1) ∧
      RegsFrame [.x6, .x13, .x14, .x7, .x10] fs' fs ∧
      fs'.mem = (fs.writeMem (a10 wDst) packed).mem ∧ FifosEq fs' fs := by
  have ⟨fs', hB, hpc', hR', hm', hf'⟩ := sg_blk cid 15 (by decide) 0x8d2 7 0x8e4 _ fs rfl hpc (by
    simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
      hx10]
    exact ⟨trivial, trivial, trivial, trivial,
      bv32_sw_ready wDst 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl, trivial, trivial,
        trivial⟩)
  refine ⟨fs', hB, hpc', by
      rw [hR']
      fstep
      rw [hx6], by
        rw [hR']
        fstep,
    by
      rw [hR']
      fstep
      rw [hx10]
      exact bv32_ptr_add wDst 1 hDstHi,
    fun r hr => by
      rw [hR']
      exact execOpsPure_getR_frame _ fs _ rfl r hr,
    by
      rw [hm']
      fstep
      rw [hx10, show (w32 wDst + 0#32).extractLsb' 2 10 = a10 wDst by
        simpa using extractWordIdx_add wDst 0 (by omega)]
      funext a
      rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite]
      simp only [mem_setR],
    hf'.trans (execOpsPure_fifos_of_noFifo _ fs rfl)⟩

private def SgFgInv (fs : FastState) (dstW lim : Nat) (u v low30 : Int) (retPc : BitVec 32)
    (j : Nat) (s : FastState) : Prop :=
  j ≤ lim ∧
  s.pc = (if j < lim then 0x000008b4#32 else 0x000008e8#32) ∧
  s.getR .x27 = retPc ∧ s.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
  s.getR .x8 = BitVec.ofInt 32 u ∧ s.getR .x9 = BitVec.ofInt 32 v ∧
  s.getR .x26 = fs.getR .x26 ∧
  s.getR .x10 = BitVec.ofNat 32 (4 * (dstW + j)) ∧
  (j < lim → s.getR .x6 = BitVec.ofNat 32 (lim - 1 - j) ∧
    s.getR .x11 = BitVec.ofNat 32 (4 * (990 + (j + 1))) ∧
    s.getR .x12 = BitVec.ofNat 32 (4 * (972 + (j + 1))) ∧
    iabs (s.getR .x5).toInt ≤ 2 ^ 30) ∧
  (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + j ≤ a.toNat → s.mem a = fs.mem a) ∧
  low30 + 2 ^ 30 * memUnsignedVal s dstW j +
    2 ^ (32 * j + 30) * ((s.getR .x7).toNat / 2 ^ 30 : Nat) +
    2 ^ (32 * (j + 1)) * (s.getR .x5).toInt =
    (if j < lim then u * memUnsignedVal fs 990 (j + 1) + v * memUnsignedVal fs 972 (j + 1)
     else u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) ∧
  s.f0 = fs.f0 ∧ s.f1 = fs.f1 ∧ s.f2 = fs.f2 ∧ s.f3 = fs.f3

private theorem sg_fg_loop_step (cid : CoreId) (fs : FastState)
    (dstW lim : Nat) (u v low30 : Int) (retPc : BitVec 32)
    (hdst : dstW = 972 ∨ dstW = 981) (hlimHi : lim ≤ 8) (huv : iabs u + iabs v ≤ 2 ^ 30)
    (j : Nat) (s : FastState) (hjl : j < lim) (hI : SgFgInv fs dstW lim u v low30 retPc j s) :
    ∃ s', Core1Pure cid (sgUpdateFgIterPcs (j == lim - 1)) s s' ∧
      SgFgInv fs dstW lim u v low30 retPc (j + 1) s' := by
  rcases hI with ⟨_, hpcj, hx27', hx2', hx8', hx9', hx26', hx10', hPreJ, hFm, hSum, hf0', hf1',
    hf2', hf3'⟩
  have hpc8b4 : s.pc = 0x000008b4#32 := by simpa [hjl] using hpcj
  have ⟨hx6', hx11', hx12', hc'⟩ := hPreJ hjl
  have ⟨sB, hBeq, hsBeq⟩ :=
    sg_step cid 9 (by decide) 0x8b4 (.beq .x6 .x0 8#32) 4 s rfl rfl hpc8b4 trivial
  have hsBR : ∀ r, sB.getR r = s.getR r := fun _ => by
    rw [hsBeq]
    rfl
  have hsBm : sB.mem = s.mem := by
    rw [hsBeq]
    rfl
  have hsBf : FifosEq sB fs :=
    (hsBeq.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 4 s rfl).trans ⟨hf0', hf1', hf2', hf3'⟩
  have hfUnmod : s.mem (a10 (990 + (j + 1))) = fs.mem (a10 (990 + (j + 1))) :=
    hFm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 990 + (j + 1) < 1024)]
        omega)
  have hgUnmod : s.mem (a10 (972 + (j + 1))) = fs.mem (a10 (972 + (j + 1))) :=
    hFm _ (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 972 + (j + 1) < 1024)]
        omega)
  have hMac : ∃ sM : FastState,
      Core1Pure cid (if (j == lim - 1) then fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6) ++
        [0x000008d0#32] ++ sgMacAccPcs
        else [0x000008b8#32] ++ sgMacStepPcs ++ [0x000008ba#32]) sB sM ∧
      sM.pc = 0x000008d2#32 ∧
      ((sM.getR .x15).toNat : Int) + 2 ^ 32 * (sM.getR .x5).toInt =
        (if j + 1 < lim then u * (fs.mem (a10 (990 + (j + 1)))).toNat + v *
          (fs.mem (a10 (972 + (j + 1)))).toNat
         else u * (fs.mem (a10 (990 + (j + 1)))).toInt + v * (fs.mem (a10 (972 + (j + 1)))).toInt) +
        (s.getR .x5).toInt ∧
      (j + 1 < lim → iabs (sM.getR .x5).toInt ≤ 2 ^ 30 ∧
        sM.getR .x11 = w32 (990 + (j + 2)) ∧ sM.getR .x12 = w32 (972 + (j + 2))) ∧
      RegsFrame [.x1, .x15, .x11, .x13, .x12, .x14, .x5, .x3, .x4] sM s ∧
      sM.mem = s.mem ∧ FifosEq sM fs := by
    by_cases htop : j = lim - 1
    · have hbe : (j == lim - 1) = true := beq_iff_eq.mpr htop
      have hnotlt : ¬ j + 1 < lim := by omega
      have hpcB : sB.pc = 0x000008bc#32 := by
        rw [hsBeq]
        dsimp only [execFastOp]
        rw [hx6', hpc8b4, core1_getR_x0, show lim - 1 - j = 0 by omega]
        decide
      have ⟨sM, hExM, hMpc, hMv, hMfr, hMm, hMf⟩ :=
        sg_fg_top_mac cid sB (990 + (j + 1)) (972 + (j + 1)) u v (by omega) (by omega) huv
          (hsBR .x5 ▸ hc') hpcB (hsBR .x8 ▸ hx8') (hsBR .x9 ▸ hx9') (hsBR .x11 ▸ hx11')
            (hsBR .x12 ▸ hx12')
      rw [hsBm, hfUnmod, hgUnmod, hsBR] at hMv
      exact ⟨sM, by
          simp only [hbe, ↓reduceIte]
          exact hExM, hMpc, by
            simp only [hnotlt, ↓reduceIte]
            exact hMv,
        fun hc => False.elim (hnotlt hc), fun r hr =>
          (hMfr r hr).trans (hsBR r), hMm.trans hsBm, hMf.trans hsBf⟩
    · have hbe : (j == lim - 1) = false := beq_false_of_ne htop
      have hlt : j + 1 < lim := by omega
      have hne : BitVec.ofNat 32 (lim - 1 - j) ≠ 0#32 := bv32_ofNat_ne_zero _ (by omega) (by omega)
      have hpcB : sB.pc = 0x000008b8#32 := by
        rw [hsBeq]
        dsimp only [execFastOp]
        rw [hx6', hpc8b4, core1_getR_x0]
        simp [hne]
      have ⟨sJ, hJm, hsJpc, hsJra, hsJR, hsJm, hsJf⟩ :=
        sg_jal cid 10 (by decide) 0x8b8 0xfffffebc#32 0x00000774#32 0x000008ba#32 sB rfl hpcB
          (by decide) (by decide)
      have ⟨sM1, hExM, hMpc, hMv, hMc, hM11, hM12, hMfr, hMm, hMf0, hMf1, hMf2, hMf3⟩ :=
        core1_sg_mac_step_spec cid sJ (990 + (j + 1)) (972 + (j + 1)) u v 0x000008ba#32
          (by omega) (by omega) huv (by
              rw [hsJR .x5 (by decide), hsBR]
              exact hc') (by decide)
          hsJpc hsJra (by
              rw [hsJR .x8 (by decide), hsBR]
              exact hx8')
          (by
            rw [hsJR .x9 (by decide), hsBR]
            exact hx9')
          (by
            rw [hsJR .x11 (by decide), hsBR]
            exact hx11')
          (by
            rw [hsJR .x12 (by decide), hsBR]
            exact hx12')
      rw [hsJm, hsBm, hfUnmod, hgUnmod, hsJR .x5 (by decide), hsBR] at hMv
      have ⟨sM, hSkip, hsMeq⟩ :=
        sg_step cid 11 (by decide) 0x8ba (.jal .x0 0x18#32) 2 sM1 rfl rfl hMpc trivial
      have hsMR : ∀ r, sM.getR r = sM1.getR r := fun r => by
        rw [hsMeq]
        dsimp only [execFastOp]
        rw [getR_with_pc, core1_getR_setR_ite]
        by_cases h0 : r = .x0
        · subst h0
          rfl
        · simp only [h0, ↓reduceIte]
      refine ⟨sM, by
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          exact (hJm.trans hExM).trans hSkip,
        by
          rw [hsMeq]
          dsimp only [execFastOp]
          rw [hMpc]
          decide,
        by
          simp only [hlt, ↓reduceIte, hsMR]
          exact hMv,
        fun _ => ⟨(hsMR .x5).symm ▸ hMc,
          by rw [hsMR, hM11, show 990 + (j + 1) + 1 = 990 + (j + 2) by omega],
          by rw [hsMR, hM12, show 972 + (j + 1) + 1 = 972 + (j + 2) by omega]⟩,
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          obtain ⟨h1, h15, h11, h13, h12, h14, h5, h3, h4⟩ := hr
          rw [hsMR r, hMfr r h15 h11 h13 h12 h14 h5 h3 h4, hsJR r (by simp [h1]), hsBR],
        by rw [hsMeq, execFastOp_mem_of_noMem _ _ _ _ _ rfl, hMm, hsJm, hsBm],
        (hsMeq.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 2 sM1 rfl).trans
          ((FifosEq.trans ⟨hMf0, hMf1, hMf2, hMf3⟩ hsJf).trans hsBf)⟩
  rcases hMac with ⟨sM, hExM, hMpc, hMv, hMnext, hMfr, hMm, hMf⟩
  have ⟨sS, hExS, hSpc, hS6, hS7, hS10, hSfr, hSm, hSf⟩ :=
    sg_fg_shift_store cid sM (dstW + j) (BitVec.ofNat 32 (lim - 1 - j)) (by omega) (by omega) hMpc
      ((hMfr .x10 (by decide)).trans hx10') ((hMfr .x6 (by decide)).trans hx6')
  have ⟨s', hBge, hs'eq⟩ :=
    sg_step cid 13 (by decide) 0x8e4 (.bge .x6 .x0 0xffffffd0#32) 4 sS rfl rfl hSpc trivial
  have hs'R : ∀ r, s'.getR r = sS.getR r := fun _ => by
    rw [hs'eq]
    rfl
  have hs'm : s'.mem = sS.mem := by
    rw [hs'eq]
    rfl
  have hs'f : FifosEq s' fs :=
    (hs'eq.symm ▸ execFastOp_fifos_of_noFifo cid {} _ 4 sS rfl).trans (hSf.trans hMf)
  have hs'pc : s'.pc = if j + 1 < lim then 0x000008b4#32 else 0x000008e8#32 := by
    rw [hs'eq]
    dsimp only [execFastOp]
    rw [hS6, hSpc, core1_getR_x0]
    by_cases hlt : j + 1 < lim
    · have hdec : BitVec.ofNat 32 (lim - 1 - j) + 0xffffffff#32 =
        BitVec.ofNat 32 (lim - 1 - (j + 1)) := by
        simpa [show lim - 1 - j - 1 = lim - 1 - (j + 1) by omega] using bv32_dec_ofNat
          (lim - 1 - j) 0 (by omega) (by omega)
      have hnslt : (BitVec.ofNat 32 (lim - 1 - (j + 1))).slt 0#32 = false := by
        unfold BitVec.slt
        exact decide_eq_false (by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.toInt_zero]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          omega)
      rw [hdec, hnslt]
      simp [hlt]
    · rw [show lim - 1 - j = 0 by omega]
      simp [hlt]
  have hSum' : low30 + 2 ^ 30 * memUnsignedVal s' dstW (j + 1) +
      2 ^ (32 * (j + 1) + 30) * ((s'.getR .x7).toNat / 2 ^ 30 : Nat) +
      2 ^ (32 * (j + 1 + 1)) * (s'.getR .x5).toInt =
      (if j + 1 < lim then u * memUnsignedVal fs 990 (j + 1 + 1) + v *
        memUnsignedVal fs 972 (j + 1 + 1)
       else u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) := by
    rw [memUnsignedVal_snoc]
    have hpre : memUnsignedVal s' dstW j = memUnsignedVal s dstW j :=
      memUnsignedVal_congr j fun k hk => by
        rw [hs'm, hSm, core1_mem_writeMem_ite,
          ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega))), hMm]
    have hwr : s'.mem (a10 (dstW + j)) = (s.getR .x7 >>> 30) ||| (sM.getR .x15 <<< 2) := by
      rw [hs'm, hSm, core1_mem_writeMem_ite]
      simp only [↓reduceIte, hMfr .x7 (by decide)]
    rw [hpre, hwr, (hs'R .x7).trans hS7, (hs'R .x5).trans (hSfr .x5 (by decide))]
    have hpack := bv32_pack_sr30_sl2 (s.getR .x7) (sM.getR .x15)
    have h15sp : ((sM.getR .x15).toNat : Int) = ((sM.getR .x15).toNat % 2 ^ 30 : Nat) +
        2 ^ 30 * ((sM.getR .x15).toNat / 2 ^ 30 : Nat) := by omega
    have hpowA : (2 : Int) ^ (32 * j + 30) = 2 ^ 30 * 2 ^ (32 * j) := by
      rw [Int.pow_add]
      grind
    have hpowB : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j + 30) * 4 := by
      rw [show (4 : Int) = 2 ^ 2 by decide, ← Int.pow_add]
      congr 1
    have hpowC : (2 : Int) ^ (32 * (j + 1) + 30) = 2 ^ (32 * (j + 1)) * 2 ^ 30 := Int.pow_add ..
    have hpowD : (2 : Int) ^ (32 * (j + 1 + 1)) = 2 ^ (32 * (j + 1)) * 2 ^ 32 := by
      rw [← Int.pow_add]
      congr 1
    have hcomb : 2 ^ 30 *
      (2 ^ (32 * j) * (((s.getR .x7 >>> 30) ||| (sM.getR .x15 <<< 2)).toNat : Int)) +
        2 ^ (32 * (j + 1) + 30) * ((sM.getR .x15).toNat / 2 ^ 30 : Nat) =
        2 ^ (32 * j + 30) * ((s.getR .x7).toNat / 2 ^ 30 : Nat) + 2 ^ (32 * (j + 1)) *
          (sM.getR .x15).toNat := by
      rw [hpack, hpowC, h15sp]
      have hcast :
        (((s.getR .x7).toNat / 2 ^ 30 + 4 * ((sM.getR .x15).toNat % 2 ^ 30) : Nat) : Int) =
          ((s.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * ((sM.getR .x15).toNat % 2 ^ 30 : Nat) := by
            omega
      rw [hcast, hpowB, hpowA]
      grind
    simp only [hjl, ↓reduceIte] at hSum
    by_cases hlt : j + 1 < lim
    · simp only [hlt, ↓reduceIte] at hMv ⊢
      rw [memUnsignedVal_snoc fs 990 (j + 1), memUnsignedVal_snoc fs 972 (j + 1)]
      have hstepM : 2 ^ (32 * (j + 1)) * ((sM.getR .x15).toNat : Int) +
          2 ^ (32 * (j + 1 + 1)) * (sM.getR .x5).toInt =
          2 ^ (32 * (j + 1)) * (u * (fs.mem (a10 (990 + (j + 1)))).toNat +
            v * (fs.mem (a10 (972 + (j + 1)))).toNat + (s.getR .x5).toInt) := by
        rw [hpowD, ← hMv]
        grind
      grind
    · have hjeq : j + 1 = lim := by omega
      simp only [hlt, ↓reduceIte] at hMv ⊢
      rw [memSignedVal_eq_prefix fs 990 lim, memSignedVal_eq_prefix fs 972 lim, ← hjeq]
      have hstepM : 2 ^ (32 * (j + 1)) * ((sM.getR .x15).toNat : Int) +
          2 ^ (32 * (j + 1 + 1)) * (sM.getR .x5).toInt =
          2 ^ (32 * (j + 1)) * (u * (fs.mem (a10 (990 + (j + 1)))).toInt +
            v * (fs.mem (a10 (972 + (j + 1)))).toInt + (s.getR .x5).toInt) := by
        rw [hpowD, ← hMv]
        grind
      grind
  refine ⟨s', (((hBeq.trans hExM).trans hExS).trans hBge), by omega, hs'pc,
    (hs'R .x27).trans ((hSfr .x27 (by decide)).trans ((hMfr .x27 (by decide)).trans hx27')),
    (hs'R .x2).trans ((hSfr .x2 (by decide)).trans ((hMfr .x2 (by decide)).trans hx2')),
    (hs'R .x8).trans ((hSfr .x8 (by decide)).trans ((hMfr .x8 (by decide)).trans hx8')),
    (hs'R .x9).trans ((hSfr .x9 (by decide)).trans ((hMfr .x9 (by decide)).trans hx9')),
    (hs'R .x26).trans ((hSfr .x26 (by decide)).trans ((hMfr .x26 (by decide)).trans hx26')),
    by rw [hs'R, hS10, show dstW + j + 1 = dstW + (j + 1) by omega],
    fun hlt => ⟨by rw [hs'R, hS6]
                   simpa [show lim - 1 - j - 1 = lim - 1 - (j + 1) by omega] using
                     bv32_dec_ofNat (lim - 1 - j) 0 (by omega) (by omega),
      (hs'R .x11).trans ((hSfr .x11 (by decide)).trans (hMnext hlt).2.1),
      (hs'R .x12).trans ((hSfr .x12 (by decide)).trans (hMnext hlt).2.2),
      by
        rw [hs'R, hSfr .x5 (by decide)]
        exact (hMnext hlt).1⟩,
    fun a ha => by
      rw [hs'm, hSm, core1_mem_writeMem_ite]
      have hne : a ≠ a10 (dstW + j) := fun heq => by
        rw [heq, a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte, hMm]
      exact hFm a (by omega),
    hSum', hs'f.1, hs'f.2.1, hs'f.2.2.1, hs'f.2.2.2⟩

private theorem sg_fg_prologue (cid : CoreId) (fs : FastState)
    (dstW lim : Nat) (u v : Int) (retPc : BitVec 32)
    (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8) (huv : iabs u + iabs v ≤ 2 ^ 30)
    (hpc : fs.pc = 0x000008a6#32) (hra : fs.getR .x1 = retPc)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 lim)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 u) (hx9 : fs.getR .x9 = BitVec.ofInt 32 v) :
    ∃ (s0 : FastState) (low30 : Int),
      Core1Pure cid (((fastBlockPcs (decodeRangeTree core1Tree 0x8a6 4) ++ [0x000008ae#32]) ++
        sgMacStepPcs) ++ fastBlockPcs (decodeRangeTree core1Tree 0x8b0 2)) fs s0 ∧
      0 ≤ low30 ∧ low30 < 2 ^ 30 ∧ SgFgInv fs dstW lim u v low30 retPc 0 s0 := by
  have ⟨sP, hPro, hsPpc, hsPR, hsPm0, hsPf0⟩ := sg_blk cid 12 (by decide) 0x8a6 4 0x8ae _ fs rfl hpc
    (opsReady_of_alu _ _ _ rfl)
  have hsPm : sP.mem = fs.mem := hsPm0.trans (execOpsPure_mem_of_noMem _ fs rfl)
  have hsPf : FifosEq sP fs := hsPf0.trans (execOpsPure_fifos_of_noFifo _ fs rfl)
  have ⟨sJ0, hJ0, hsJ0pc, hsJ0ra, hsJ0R, hsJ0m0, hsJ0f0⟩ :=
    sg_jal cid 8 (by decide) 0x8ae 0xfffffec6#32 0x00000774#32 0x000008b0#32 sP rfl hsPpc
      (by decide) (by decide)
  have hsJ0m : sJ0.mem = fs.mem := hsJ0m0.trans hsPm
  have hsJ0f : FifosEq sJ0 fs := hsJ0f0.trans hsPf
  have hsJ0_5 : sJ0.getR .x5 = 0#32 := by
    rw [hsJ0R .x5 (by decide), hsPR]
    fstep
  have ⟨sM0, hM0, hM0pc, hM0v, hM0c, hM0_11, hM0_12, hM0fr, hM0m, hM0f0, hM0f1, hM0f2, hM0f3⟩ :=
    core1_sg_mac_step_spec cid sJ0 990 972 u v 0x000008b0#32 (by decide) (by decide) huv
      (by
        rw [hsJ0_5, BitVec.toInt_zero]
        unfold iabs
        omega) (by decide) hsJ0pc hsJ0ra
      (by rw [hsJ0R .x8 (by decide), hsPR, execOpsPure_getR_of_noWrite _ fs _ rfl, hx8])
      (by rw [hsJ0R .x9 (by decide), hsPR, execOpsPure_getR_of_noWrite _ fs _ rfl, hx9])
      (by
        rw [hsJ0R .x11 (by decide), hsPR]
        fstep
        rw [hsp]
        exact bv32_ptr_add 972 18 (by decide))
      (by
        rw [hsJ0R .x12 (by decide), hsPR]
        fstep
        exact hsp)
  rw [hsJ0_5, hsJ0m, BitVec.toInt_zero, Int.add_zero] at hM0v
  have ⟨s0, hA0, hs0pc, hs0R, hs0m0, hs0f0⟩ := sg_blk cid 13 (by decide) 0x8b0 2 0x8b4 _ sM0 rfl
    hM0pc (opsReady_of_alu _ _ _ rfl)
  let low30 : Int := ((sM0.getR .x15).toNat % 2 ^ 30 : Nat)
  have hsM0keep (r : SReg) (h1 : r ≠ .x1) (h15 : r ≠ .x15) (h11 : r ≠ .x11) (h13 : r ≠ .x13)
      (h12 : r ≠ .x12) (h14 : r ≠ .x14) (h5 : r ≠ .x5) (h3 : r ≠ .x3) (h4 : r ≠ .x4)
        (h27 : r ≠ .x27) :
      sM0.getR r = fs.getR r := by
    rw [hM0fr r h15 h11 h13 h12 h14 h5 h3 h4, hsJ0R r (by simp [h1]), hsPR]
    exact execOpsPure_getR_frame _ fs [.x27, .x11, .x12, .x5] rfl r (by simp [h27, h11, h12, h5])
  have hs0m : s0.mem = fs.mem :=
    hs0m0.trans ((execOpsPure_mem_of_noMem _ sM0 rfl).trans (hM0m.trans hsJ0m))
  have hs0f : FifosEq s0 fs :=
    (hs0f0.trans (execOpsPure_fifos_of_noFifo _ sM0 rfl)).trans
      (FifosEq.trans ⟨hM0f0, hM0f1, hM0f2, hM0f3⟩ hsJ0f)
  have hlt0 : 0 < lim := by omega
  refine ⟨s0, low30, ((hPro.trans hJ0).trans hM0).trans hA0,
    Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide : 0 < 2 ^ 30)),
    Nat.zero_le lim, by rw [hs0pc, ite_eq_left_of_eq_true _ _ (eq_true hlt0)],
    by
      rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl,
        hM0fr .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide),
        hsJ0R .x27 (by decide), hsPR]
      fstep
      exact hra,
    by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl,
         hsM0keep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide), hsp],
    by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl,
         hsM0keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide), hx8],
    by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl,
         hsM0keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide), hx9],
    by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl,
         hsM0keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide)],
    by rw [Nat.add_zero, hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl,
         hsM0keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (by decide) (by decide) (by decide) (by decide), hx10],
    fun _ => ⟨by
        rw [hs0R]
        fstep
        rw [hsM0keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide), hx6]
        exact bv32_dec_ofNat lim 0 hlt0 (by omega),
      by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl, hM0_11],
      by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl, hM0_12],
      by
        rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl]
        exact hM0c⟩,
    fun a _ => congrFun hs0m a, ?_, hs0f.1, hs0f.2.1, hs0f.2.2.1, hs0f.2.2.2⟩
  rw [show s0.getR .x7 = sM0.getR .x15 by
      rw [hs0R]
      fstep,
    show s0.getR .x5 = sM0.getR .x5 by rw [hs0R, execOpsPure_getR_of_noWrite _ sM0 _ rfl],
    ite_eq_left_of_eq_true _ _ (eq_true hlt0)]
  simp only [memUnsignedVal, Int.mul_zero, Int.add_zero]
  have hsp15 : ((sM0.getR .x15).toNat : Int) =
    low30 + 2 ^ 30 * ((sM0.getR .x15).toNat / 2 ^ 30 : Nat) := by
    dsimp only [low30]
    omega
  rw [show (32 * 0 + 30 : Nat) = 30 from rfl, show (32 * (0 + 1) : Nat) = 32 from rfl, ← hsp15]
  exact hM0v

private theorem sg_fg_epilogue (cid : CoreId) (fs sL : FastState)
    (dstW lim : Nat) (u v low30 : Int) (retPc : BitVec 32)
    (hdst : dstW = 972 ∨ dstW = 981) (hlimHi : lim ≤ 8)
    (hlow30 : 0 ≤ low30 ∧ low30 < 2 ^ 30)
    (houtB : iabs ((u * memSignedVal fs 990 (lim + 1) +
      v * memSignedVal fs 972 (lim + 1)) / 2 ^ 30) <
      2 ^ (32 * (lim + 1) - 1))
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hInvL : SgFgInv fs dstW lim u v low30 retPc lim sL) :
    ∃ fs',
      Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8e8 5) ++ [0x000008f6#32]) sL fs' ∧
      fs'.pc = retPc ∧
      memSignedVal fs' dstW (lim + 1) =
        (u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) / 2 ^ 30 ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + lim + 1 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      fs'.getR .x8 = BitVec.ofInt 32 u ∧ fs'.getR .x9 = BitVec.ofInt 32 v ∧
      fs'.getR .x26 = fs.getR .x26 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  rcases hInvL with ⟨_, hpcL, hx27L, hx2L, hx8L, hx9L, hx26L, hx10L, _, hFmL, hSumL, hf0L, hf1L,
    hf2L, hf3L⟩
  have ⟨sE, hEpi, hsEpc, hsER, hsEm0, hsEf0⟩ := sg_blk cid 16 (by decide) 0x8e8 5 0x8f6 _ sL rfl
    (by simpa using hpcL) (by
      simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte,
        hx10L]
      exact ⟨trivial, trivial, trivial,
        bv32_sw_ready (dstW + lim) 0 (core1_imageBytes_eq ▸ by omega) (by omega) rfl, trivial,
          trivial⟩)
  let topW := (sL.getR .x7 >>> 30) ||| (sL.getR .x5 <<< 2)
  have hRet := sg_ctrl_step cid 14 (by decide) 0x8f6 (.jalr .x0 .x1 0#32) 2 sE rfl rfl hsEpc trivial
  rw [execFastOp_jalr_ret cid 2 sE retPc (by
      rw [hsER]
      fstep
      exact hx27L) hretAl] at hRet
  have hEm : sE.mem = (sL.writeMem (a10 (dstW + lim)) topW).mem := by
    rw [hsEm0]
    fstep
    rw [hx10L, show (w32 (dstW + lim) + 0#32).extractLsb' 2 10 = a10 (dstW + lim) by
      simpa using extractWordIdx_add (dstW + lim) 0 (by omega)]
    funext a
    rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite]
    simp only [mem_setR]
    rfl
  have hFinalVal : memSignedVal { sE with pc := retPc } dstW (lim + 1) =
      (u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) / 2 ^ 30 := by
    let S := u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hSumL
    have hSdiv : S / 2 ^ 30 = memUnsignedVal sL dstW lim +
        2 ^ (32 * lim) * (((sL.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * (sL.getR .x5).toInt) := by
      have hpowA : (2 : Int) ^ (32 * lim + 30) = 2 ^ 30 * 2 ^ (32 * lim) := by
        rw [Int.pow_add]
        grind
      have hpowB : (2 : Int) ^ (32 * (lim + 1)) = 2 ^ 30 * (2 ^ (32 * lim) * 4) := by
        rw [show (4 : Int) = 2 ^ 2 by decide, ← Int.pow_add, ← Int.pow_add]
        congr 1
        omega
      have hSeq : S = low30 + 2 ^ 30 * (memUnsignedVal sL dstW lim +
          2 ^ (32 * lim) * (((sL.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * (sL.getR .x5).toInt)) := by
        dsimp only [S]
        rw [← hSumL, hpowA, hpowB]
        grind
      rw [hSeq, Int.add_mul_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt hlow30.1 hlow30.2,
        Int.zero_add]
    have hpreEq : memUnsignedVal { sE with pc := retPc } dstW lim = memUnsignedVal sL dstW lim :=
      memUnsignedVal_congr lim fun k hk => by
        rw [mem_with_pc, hEm, core1_mem_writeMem_ite,
          ite_eq_right_of_eq_false _ _ (eq_false (bv10_ne (by omega) (by omega) (by omega)))]
    have htopEq : ({ sE with pc := retPc } : FastState).mem (a10 (dstW + lim)) = topW := by
      rw [mem_with_pc, hEm, core1_mem_writeMem_ite]
      simp only [↓reduceIte]
    have htopMod : (2 : Int) ^ 32 ∣ (topW.toInt - (((sL.getR .x7).toNat / 2 ^ 30 : Nat) +
        4 * (sL.getR .x5).toInt)) := by
      have hp := bv32_pack_sr30_sl2 (sL.getR .x7) (sL.getR .x5)
      have ht1 : (2 : Int) ^ 32 ∣ (topW.toInt - (topW.toNat : Int)) := by
        rw [BitVec.toInt_eq_toNat_cond]
        split
        · exact ⟨0, by omega⟩
        · exact ⟨-1, by omega⟩
      have ht2 : (2 : Int) ^ 32 ∣ (((sL.getR .x5).toNat : Int) - (sL.getR .x5).toInt) := by
        rw [BitVec.toInt_eq_toNat_cond]
        split
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
      have h1 : (topW.toNat : Int) =
        ((sL.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * ((sL.getR .x5).toNat % 2 ^ 30 : Nat) := by
        dsimp only [topW]
        rw [hp]
        omega
      rcases ht1 with ⟨q1, hq1⟩
      rcases ht2 with ⟨q2, hq2⟩
      exact ⟨q1 + 4 * q2 - ((sL.getR .x5).toNat / 2 ^ 30 : Nat), by omega⟩
    have hModAll : (2 : Int) ^ (32 * (lim + 1)) ∣
      (memSignedVal { sE with pc := retPc } dstW (lim + 1) - S / 2 ^ 30) := by
      rw [memSignedVal_eq_prefix, hpreEq, htopEq, hSdiv]
      rcases htopMod with ⟨q, hq⟩
      have hpow : (2 : Int) ^ (32 * (lim + 1)) = 2 ^ (32 * lim) * 2 ^ 32 := by
        rw [← Int.pow_add]
        congr 1
      exact ⟨q, by
          rw [hpow]
          grind⟩
    have hrng := memSignedVal_range { sE with pc := retPc } dstW lim
    rcases hModAll with ⟨q, hq⟩
    have hpow : (2 : Int) ^ (32 * (lim + 1)) = 2 * 2 ^ (32 * (lim + 1) - 1) := by
      rw [show 32 * (lim + 1) = (32 * (lim + 1) - 1) + 1 by omega, Int.pow_succ]
      grind
    have hdiff : iabs (memSignedVal { sE with pc := retPc } dstW (lim + 1) - S / 2 ^ 30) < 2 ^
      (32 * (lim + 1)) := by
      rw [hpow]
      unfold iabs at houtB ⊢
      omega
    have hq0 : q = 0 := by
      rw [hq] at hdiff
      by_cases hqp : 1 ≤ q
      · have :=
          Int.mul_le_mul_of_nonneg_left hqp
            (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) (32 * (lim + 1))))
        unfold iabs at hdiff
        omega
      · by_cases hqn : q ≤ -1
        · have :=
            Int.mul_le_mul_of_nonneg_left hqn
              (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) < 2) (32 * (lim + 1))))
          unfold iabs at hdiff
          omega
        · omega
    rw [hq0, Int.mul_zero] at hq
    omega
  have hfAll : FifosEq { sE with pc := retPc } fs :=
    ((FifosEq.of_with_pc ..).trans (hsEf0.trans (execOpsPure_fifos_of_noFifo _ sL rfl))).trans
      ⟨hf0L, hf1L, hf2L, hf3L⟩
  refine ⟨{ sE with pc := retPc }, hEpi.trans hRet, rfl, hFinalVal,
    fun a ha => by
      rw [mem_with_pc, hEm, core1_mem_writeMem_ite]
      have hne : a ≠ a10 (dstW + lim) := fun heq => by
        rw [heq, a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
        omega
      simp only [hne, ↓reduceIte]
      exact hFmL a (by omega),
    by rw [getR_with_pc, hsER, execOpsPure_getR_of_noWrite _ sL _ rfl, hx2L],
    by rw [getR_with_pc, hsER, execOpsPure_getR_of_noWrite _ sL _ rfl, hx8L],
    by rw [getR_with_pc, hsER, execOpsPure_getR_of_noWrite _ sL _ rfl, hx9L],
    by rw [getR_with_pc, hsER, execOpsPure_getR_of_noWrite _ sL _ rfl, hx26L],
    hfAll.1, hfAll.2.1, hfAll.2.2.1, hfAll.2.2.2⟩

/-- **Complete `sg_update_fg` Specification (`0x8a6..0x8f6`):**
Computes `(u * f + v * g) / 2^30` (exact floor division) over `L = lim + 1` signed 32-bit limbs
(`2 ≤ lim ≤ 8`), supporting both out-of-place `dstW = 981` (`36(sp)`) and in-place `dstW = 972`
(`0(sp)`), modifying ONLY words `[dstW..dstW + lim]`. -/
theorem core1_sg_update_fg_spec (cid : CoreId) (fs : FastState)
    (dstW lim : Nat) (u v : Int) (retPc : BitVec 32)
    (hdst : dstW = 972 ∨ dstW = 981) (hlimLo : 2 ≤ lim) (hlimHi : lim ≤ 8)
    (huv : iabs u + iabs v ≤ 2 ^ 30)
    (houtB : iabs ((u * memSignedVal fs 990 (lim + 1) +
      v * memSignedVal fs 972 (lim + 1)) / 2 ^ 30) <
      2 ^ (32 * (lim + 1) - 1))
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hpc : fs.pc = 0x000008a6#32) (hra : fs.getR .x1 = retPc)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 972))
    (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hx6 : fs.getR .x6 = BitVec.ofNat 32 lim)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 u) (hx9 : fs.getR .x9 = BitVec.ofInt 32 v) :
    ∃ fs', Core1Pure cid (sgUpdateFgPcs lim) fs fs' ∧
      fs'.pc = retPc ∧
      memSignedVal fs' dstW (lim + 1) =
        (u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) / 2 ^ 30 ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + lim + 1 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 972) ∧
      fs'.getR .x8 = BitVec.ofInt 32 u ∧ fs'.getR .x9 = BitVec.ofInt 32 v ∧
      fs'.getR .x26 = fs.getR .x26 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have ⟨s0, low30, hPro, hlo0, hlo1, hInv0⟩ :=
    sg_fg_prologue cid fs dstW lim u v retPc hlimLo hlimHi huv hpc hra hsp hx10 hx6 hx8 hx9
  have hLoopAll : ∀ k, k ≤ lim →
      ∃ s', Core1Pure cid ((List.range k).flatMap fun j => sgUpdateFgIterPcs (j == lim - 1)) s0 s' ∧
        SgFgInv fs dstW lim u v low30 retPc k s' := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s0, Core1Pure.refl cid s0, hInv0⟩
    | succ k ih =>
      intro hk
      have ⟨s1, hex1, hI1⟩ := ih (by omega)
      have ⟨s2, hex2, hI2⟩ :=
        sg_fg_loop_step cid fs dstW lim u v low30 retPc hdst hlimHi huv k s1 (by omega) hI1
      refine ⟨s2, ?_, hI2⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact hex1.trans hex2
  have ⟨sL, hLoop, hInvL⟩ := hLoopAll lim (Nat.le_refl lim)
  have ⟨fs', hEpi, hRest⟩ :=
    sg_fg_epilogue cid fs sL dstW lim u v low30 retPc hdst hlimHi ⟨hlo0, hlo1⟩ houtB hretAl hInvL
  have hPcsEq : ((((fastBlockPcs (decodeRangeTree core1Tree 0x8a6 4) ++ [0x000008ae#32]) ++
    sgMacStepPcs) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x8b0 2)) ++
      ((List.range lim).flatMap fun j => sgUpdateFgIterPcs (j == lim - 1))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x8e8 5) ++ [0x000008f6#32]) = sgUpdateFgPcs lim :=
        by
    dsimp only [sgUpdateFgPcs]
    rw [← List.append_assoc]
  exact ⟨fs', hPcsEq ▸ ((hPro.trans hLoop).trans hEpi), hRest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
