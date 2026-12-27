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
  have hC1 := cert_sg_blk 1 (by decide) _ _ _ _ rfl
  have hB := Core1Pure.of_straight cid _ 0x788 0x7a4 _ fs hC1.1 hC1.2.1 hC1.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s1, hs1eq⟩ : ∃ x,
    x = execOpsPure [.add .x15 .x15 .x13, .addi .x11 .x11 4#32, .sltu .x13 .x15 .x13] fs := ⟨_, rfl⟩
  obtain ⟨s2, hs2eq⟩ : ∃ x,
    x = execOpsPure [.add .x15 .x15 .x5, .addi .x12 .x12 4#32, .sltu .x14 .x15 .x5] s1 := ⟨_, rfl⟩
  obtain ⟨s3, hs3eq⟩ : ∃ x,
    x = execOpsPure [.srai .x5 .x5 31, .add .x3 .x3 .x4, .add .x5 .x5 .x3] s2 := ⟨_, rfl⟩
  obtain ⟨s4, hs4eq⟩ : ∃ x, x = execOpsPure [.add .x5 .x5 .x13, .add .x5 .x5 .x14] s3 := ⟨_, rfl⟩
  have hsplit : execOpsPure [.add .x15 .x15 .x13, .addi .x11 .x11 4#32, .sltu .x13 .x15 .x13,
      .add .x15 .x15 .x5, .addi .x12 .x12 4#32, .sltu .x14 .x15 .x5, .srai .x5 .x5 31,
      .add .x3 .x3 .x4, .add .x5 .x5 .x3, .add .x5 .x5 .x13, .add .x5 .x5 .x14] fs = s4 := by
    rw [show ([.add .x15 .x15 .x13, .addi .x11 .x11 4#32, .sltu .x13 .x15 .x13,
        .add .x15 .x15 .x5, .addi .x12 .x12 4#32, .sltu .x14 .x15 .x5, .srai .x5 .x5 31,
        .add .x3 .x3 .x4, .add .x5 .x5 .x3, .add .x5 .x5 .x13, .add .x5 .x5 .x14] : List FastOp) =
      [.add .x15 .x15 .x13, .addi .x11 .x11 4#32, .sltu .x13 .x15 .x13] ++
      ([.add .x15 .x15 .x5, .addi .x12 .x12 4#32, .sltu .x14 .x15 .x5] ++
       ([.srai .x5 .x5 31, .add .x3 .x3 .x4, .add .x5 .x5 .x3] ++
        [.add .x5 .x5 .x13, .add .x5 .x5 .x14])) from rfl]
    rw [execOpsPure_append, ← hs1eq, execOpsPure_append, ← hs2eq, execOpsPure_append, ← hs3eq,
      ← hs4eq]
  have hs1 : s1.getR .x15 = fs.getR .x15 + fs.getR .x13 ∧
      s1.getR .x11 = BitVec.ofNat 32 (4 * (w1 + 1)) ∧
      s1.getR .x13 = (if fs.getR .x15 + fs.getR .x13 < fs.getR .x13 then 1#32 else 0#32) ∧
      (∀ r, r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → s1.getR r = fs.getR r) ∧
      s1.mem = fs.mem ∧ s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2 = fs.f2 ∧ s1.f3 = fs.f3 := by
    rw [hs1eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r ha hb hc => by rw [getR_setR_ne _ _ _ _ (Ne.symm hc),
        getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR], by simp [f0_setR], by simp [f1_setR], by simp [f2_setR],
        by simp [f3_setR]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hx11]; exact bv32_ptr_add w1 1 hw1
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
  have hs2 : s2.getR .x15 = (fs.getR .x15 + fs.getR .x13) + fs.getR .x5 ∧
      s2.getR .x12 = BitVec.ofNat 32 (4 * (w2 + 1)) ∧
      s2.getR .x14 =
        (if (fs.getR .x15 + fs.getR .x13) + fs.getR .x5 < fs.getR .x5 then 1#32 else 0#32) ∧
      (∀ r, r ≠ .x15 → r ≠ .x12 → r ≠ .x14 → s2.getR r = s1.getR r) ∧
      s2.mem = fs.mem ∧ s2.f0 = fs.f0 ∧ s2.f1 = fs.f1 ∧ s2.f2 = fs.f2 ∧ s2.f3 = fs.f3 := by
    have h1_5 := hs1.2.2.2.1 .x5 (by decide) (by decide) (by decide)
    have h1_12 := (hs1.2.2.2.1 .x12 (by decide) (by decide) (by decide)).trans hx12
    rw [hs2eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, fun r ha hb hc => by rw [getR_setR_ne _ _ _ _ (Ne.symm hc),
        getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR, hs1.2.2.2.2.1], by simp [f0_setR, hs1.2.2.2.2.2.1],
      by simp [f1_setR, hs1.2.2.2.2.2.2.1], by simp [f2_setR, hs1.2.2.2.2.2.2.2.1],
      by simp [f3_setR, hs1.2.2.2.2.2.2.2.2]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hs1.1, h1_5]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h1_12]; exact bv32_ptr_add w2 1 hw2
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hs1.1, h1_5]
  have hs3 : s3.getR .x5 = (fs.getR .x5).sshiftRight 31 + (fs.getR .x3 + fs.getR .x4) ∧
      (∀ r, r ≠ .x5 → r ≠ .x3 → s3.getR r = s2.getR r) ∧
      s3.mem = fs.mem ∧ s3.f0 = fs.f0 ∧ s3.f1 = fs.f1 ∧ s3.f2 = fs.f2 ∧ s3.f3 = fs.f3 := by
    have h2_5 :=
      (hs2.2.2.2.1 .x5 (by decide) (by decide) (by decide)).trans (hs1.2.2.2.1 .x5 (by decide)
      (by decide) (by decide))
    have h2_3 :=
      (hs2.2.2.2.1 .x3 (by decide) (by decide) (by decide)).trans (hs1.2.2.2.1 .x3 (by decide)
      (by decide) (by decide))
    have h2_4 :=
      (hs2.2.2.2.1 .x4 (by decide) (by decide) (by decide)).trans (hs1.2.2.2.1 .x4 (by decide)
      (by decide) (by decide))
    rw [hs3eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, fun r ha hb => by rw [getR_setR_ne _ _ _ _ (Ne.symm ha),
        getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR, hs2.2.2.2.2.1], by simp [f0_setR, hs2.2.2.2.2.2.1],
      by simp [f1_setR, hs2.2.2.2.2.2.2.1], by simp [f2_setR, hs2.2.2.2.2.2.2.2.1],
      by simp [f3_setR, hs2.2.2.2.2.2.2.2.2]⟩
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h2_5, h2_3, h2_4]
  have hs4 : s4.getR .x5 = (fs.getR .x5).sshiftRight 31 + (fs.getR .x3 + fs.getR .x4) +
        s1.getR .x13 + s2.getR .x14 ∧
      (∀ r, r ≠ .x5 → s4.getR r = s3.getR r) ∧
      s4.mem = fs.mem ∧ s4.f0 = fs.f0 ∧ s4.f1 = fs.f1 ∧ s4.f2 = fs.f2 ∧ s4.f3 = fs.f3 := by
    have h3_13 :=
      (hs3.2.1 .x13 (by decide) (by decide)).trans (hs2.2.2.2.1 .x13 (by decide) (by decide)
      (by decide))
    have h3_14 := hs3.2.1 .x14 (by decide) (by decide)
    rw [hs4eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, fun r ha => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm ha), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR, hs3.2.2.1], by simp [f0_setR, hs3.2.2.2.1],
      by simp [f1_setR, hs3.2.2.2.2.1], by simp [f2_setR, hs3.2.2.2.2.2.1],
      by simp [f3_setR, hs3.2.2.2.2.2.2]⟩
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hs3.1, h3_13, h3_14]
  obtain ⟨t, hteq⟩ : ∃ x, x = { s4 with pc := 0x000007a4#32 } := ⟨_, rfl⟩
  have hB' : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x788 11)) fs t := by
    rw [hteq, ← hsplit]; exact hB
  have hRet :=
    sg_ctrl_step cid 0 (by decide) 0x7a4 (.jalr .x0 .x1 0#32) 2 t rfl rfl (by rw [hteq]) trivial
  have ht1 : t.getR .x1 = retPc := by
    rw [hteq, getR_with_pc, hs4.2.1 .x1 (by decide), hs3.2.1 .x1 (by decide) (by decide),
      hs2.2.2.2.1 .x1 (by decide) (by decide) (by decide),
      hs1.2.2.2.1 .x1 (by decide) (by decide) (by decide), hra]
  have hRetPc : (execFastOp cid {} (.jalr .x0 .x1 0#32) 2 t).pc = retPc := by
    dsimp only [execFastOp]; rw [ht1, BitVec.add_zero, hretAl]
  have hR : ∀ r, (execFastOp cid {} (.jalr .x0 .x1 0#32) 2 t).getR r = s4.getR r := fun r => by
    dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · simp only [h0, ↓reduceIte]; rw [hteq]; rfl
  refine ⟨execFastOp cid {} (.jalr .x0 .x1 0#32) 2 t, hB'.trans hRet, hRetPc, ?_, ?_, ?_,
    fun r h15 h11 h13 h12 h14 h5 h3 => ?_,
    by dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hteq, mem_with_pc, hs4.2.2.1],
    by dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hteq, f0_with_pc, hs4.2.2.2.1],
    by dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hteq, f1_with_pc, hs4.2.2.2.2.1],
    by dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hteq, f2_with_pc, hs4.2.2.2.2.2.1],
    by dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hteq, f3_with_pc, hs4.2.2.2.2.2.2]⟩
  · rw [hR .x15, hR .x5, hs4.2.1 .x15 (by decide), hs3.2.1 .x15 (by decide) (by decide), hs2.1,
      hs4.1, hs1.2.2.1, hs2.2.2.1]
    have ha :=
      sg_mac_acc_arith (fs.getR .x15) (fs.getR .x3) (fs.getR .x13) (fs.getR .x4) (fs.getR .x5) hbnd
    omega
  · rw [hR .x11, hs4.2.1 .x11 (by decide), hs3.2.1 .x11 (by decide) (by decide),
      hs2.2.2.2.1 .x11 (by decide) (by decide) (by decide), hs1.2.1]
  · rw [hR .x12, hs4.2.1 .x12 (by decide), hs3.2.1 .x12 (by decide) (by decide), hs2.2.1]
  · rw [hR r, hs4.2.1 r h5, hs3.2.1 r h5 h3, hs2.2.2.2.1 r h15 h12 h14, hs1.2.2.2.1 r h15 h11 h13]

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
  have hC0 := cert_sg_blk 0 (by decide) _ _ _ _ rfl
  have hlw1 : (fs.getR .x11 + 0#32).toNat < 0x1000 ∧ (fs.getR .x11 + 0#32).extractLsb' 0 2 = 0#2 :=
    by
    rw [hx11]; exact bv32_lw_ready w1 0 (by omega) rfl
  have hlw2 : (fs.getR .x12 + 0#32).toNat < 0x1000 ∧ (fs.getR .x12 + 0#32).extractLsb' 0 2 = 0#2 :=
    by
    rw [hx12]; exact bv32_lw_ready w2 0 (by omega) rfl
  have hPre := Core1Pure.of_straight cid _ 0x774 0x788 _ fs hC0.1 hC0.2.1 hC0.2.2 hpc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨hlw1, hlw2, trivial, trivial, trivial, trivial, trivial⟩)
  obtain ⟨p1, hp1eq⟩ : ∃ x, x = execOpsPure [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32] fs := ⟨_, rfl⟩
  obtain ⟨p1a, hp1aeq⟩ : ∃ x, x = execOpsPure [.mul .x15 .x8 .x13, .mulhsu .x3 .x8 .x13] p1 :=
    ⟨_, rfl⟩
  obtain ⟨p2, hp2eq⟩ : ∃ x, x = execOpsPure [.mul .x13 .x9 .x14, .mulhsu .x4 .x9 .x14] p1a :=
    ⟨_, rfl⟩
  have hsp : execOpsPure [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .mul .x15 .x8 .x13,
      .mulhsu .x3 .x8 .x13, .mul .x13 .x9 .x14, .mulhsu .x4 .x9 .x14] fs = p2 := by
    rw [show ([.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .mul .x15 .x8 .x13,
        .mulhsu .x3 .x8 .x13, .mul .x13 .x9 .x14, .mulhsu .x4 .x9 .x14] : List FastOp) =
      [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32] ++
      ([.mul .x15 .x8 .x13, .mulhsu .x3 .x8 .x13] ++
       [.mul .x13 .x9 .x14, .mulhsu .x4 .x9 .x14]) from rfl,
      execOpsPure_append, ← hp1eq, execOpsPure_append, ← hp1aeq, ← hp2eq]
  have hw1e : (fs.getR .x11 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 w1 := by
    rw [hx11]; simpa using extractWordIdx_add w1 0 (by omega)
  have hw2e : (fs.getR .x12 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 w2 := by
    rw [hx12]; simpa using extractWordIdx_add w2 0 (by omega)
  let a3 := fs.mem (BitVec.ofNat 10 w1)
  let a4 := fs.mem (BitVec.ofNat 10 w2)
  have hp1 : p1.getR .x13 = a3 ∧ p1.getR .x14 = a4 ∧
      (∀ r, r ≠ .x13 → r ≠ .x14 → p1.getR r = fs.getR r) ∧
      p1.mem = fs.mem ∧ p1.f0 = fs.f0 ∧ p1.f1 = fs.f1 ∧ p1.f2 = fs.f2 ∧ p1.f3 = fs.f3 := by
    rw [hp1eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR], by simp [f0_setR], by simp [f1_setR], by simp [f2_setR],
        by simp [f3_setR]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hw1e]; rfl
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, mem_setR, hw2e]; rfl
  have hp1a : p1a.getR .x15 = fs.getR .x8 * a3 ∧ p1a.getR .x3 = rvMulhsu (fs.getR .x8) a3 ∧
      (∀ r, r ≠ .x15 → r ≠ .x3 → p1a.getR r = p1.getR r) ∧
      p1a.mem = fs.mem ∧ p1a.f0 = fs.f0 ∧ p1a.f1 = fs.f1 ∧ p1a.f2 = fs.f2 ∧ p1a.f3 = fs.f3 := by
    have h8 := hp1.2.2.1 .x8 (by decide) (by decide)
    rw [hp1aeq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR, hp1.2.2.2.1], by simp [f0_setR, hp1.2.2.2.2.1],
      by simp [f1_setR, hp1.2.2.2.2.2.1], by simp [f2_setR, hp1.2.2.2.2.2.2.1],
      by simp [f3_setR, hp1.2.2.2.2.2.2.2]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h8, hp1.1]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h8, hp1.1]
  have hp2 : p2.getR .x15 = fs.getR .x8 * a3 ∧ p2.getR .x3 = rvMulhsu (fs.getR .x8) a3 ∧
      p2.getR .x13 = fs.getR .x9 * a4 ∧ p2.getR .x4 = rvMulhsu (fs.getR .x9) a4 ∧
      (∀ r, r ≠ .x15 → r ≠ .x3 → r ≠ .x13 → r ≠ .x4 → r ≠ .x14 → p2.getR r = fs.getR r) ∧
      p2.mem = fs.mem ∧ p2.f0 = fs.f0 ∧ p2.f1 = fs.f1 ∧ p2.f2 = fs.f2 ∧ p2.f3 = fs.f3 := by
    have h9 :=
      (hp1a.2.2.1 .x9 (by decide) (by decide)).trans (hp1.2.2.1 .x9 (by decide) (by decide))
    have h14 := (hp1a.2.2.1 .x14 (by decide) (by decide)).trans hp1.2.1
    rw [hp2eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, ?_, fun r ha hb hc hd he => by rw [getR_setR_ne _ _ _ _ (Ne.symm hd),
        getR_setR_ne _ _ _ _ (Ne.symm hc), hp1a.2.2.1 r ha hb, hp1.2.2.1 r hc he],
      by simp [mem_setR, hp1a.2.2.2.1], by simp [f0_setR, hp1a.2.2.2.2.1],
      by simp [f1_setR, hp1a.2.2.2.2.2.1], by simp [f2_setR, hp1a.2.2.2.2.2.2.1],
      by simp [f3_setR, hp1a.2.2.2.2.2.2.2]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hp1a.1]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hp1a.2.1]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h9, h14]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h9, h14]
  have huInt : (fs.getR .x8).toInt = u := by
    rw [hx8]
    exact bv32_ofInt_toInt_exact (by unfold iabs at huv; omega) (by unfold iabs at huv; omega)
  have hvInt : (fs.getR .x9).toInt = v := by
    rw [hx9]
    exact bv32_ofInt_toInt_exact (by unfold iabs at huv; omega) (by unfold iabs at huv; omega)
  have hm1 := bv32_mul_mulhsu_exact (fs.getR .x8) a3
  have hm2 := bv32_mul_mulhsu_exact (fs.getR .x9) a4
  rw [huInt] at hm1; rw [hvInt] at hm2
  have hbnd : iabs (rvMulhsu (fs.getR .x8) a3).toInt + iabs (rvMulhsu (fs.getR .x9) a4).toInt + 4 <
    2 ^ 31 := by
    have h1 := (fs.getR .x8 * a3).isLt; have h2 := (fs.getR .x9 * a4).isLt
    have ha3 := a3.isLt; have ha4 := a4.isLt
    have hu1 : iabs (u * a3.toNat) ≤ iabs u * (2 ^ 32 - 1) := by
      have := iabs_mul_nonneg (by omega : (0 : Int) ≤ a3.toNat) u
      rw [Int.mul_comm] at this; rw [this]
      have :=
        Int.mul_le_mul_of_nonneg_left (by omega : (a3.toNat : Int) ≤ 2 ^ 32 - 1) (iabs_nonneg u)
      grind
    have hv1 : iabs (v * a4.toNat) ≤ iabs v * (2 ^ 32 - 1) := by
      have := iabs_mul_nonneg (by omega : (0 : Int) ≤ a4.toNat) v
      rw [Int.mul_comm] at this; rw [this]
      have :=
        Int.mul_le_mul_of_nonneg_left (by omega : (a4.toNat : Int) ≤ 2 ^ 32 - 1) (iabs_nonneg v)
      grind
    have h3 : iabs (rvMulhsu (fs.getR .x8) a3).toInt ≤ iabs u + 1 := by unfold iabs at hu1 ⊢; omega
    have h4 : iabs (rvMulhsu (fs.getR .x9) a4).toInt ≤ iabs v + 1 := by unfold iabs at hv1 ⊢; omega
    omega
  obtain ⟨t, hteq⟩ : ∃ x, x = { p2 with pc := 0x00000788#32 } := ⟨_, rfl⟩
  have hPre' : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x774 6)) fs t := by
    rw [hteq, ← hsp]; exact hPre
  have ⟨fs', hAcc, hpc', hval', hw1', hw2', hfr', hm', hf0', hf1', hf2', hf3'⟩ :=
    core1_sg_mac_acc_spec cid t w1 w2 retPc hw1 hw2 hretAl
      (by simp only [hteq, getR_with_pc, hp2.2.1, hp2.2.2.2.1]; exact hbnd)
      (by rw [hteq])
      (by rw [hteq, getR_with_pc,
        hp2.2.2.2.2.1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hra])
      (by rw [hteq, getR_with_pc,
        hp2.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hx11])
      (by rw [hteq, getR_with_pc,
        hp2.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12])
  have hp2_5 : p2.getR .x5 = fs.getR .x5 :=
    hp2.2.2.2.2.1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEqVal : ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
      u * a3.toNat + v * a4.toNat + (fs.getR .x5).toInt := by
    rw [hteq] at hval'
    simp only [getR_with_pc, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2_5] at hval'
    omega
  have hc' : iabs (fs'.getR .x5).toInt ≤ 2 ^ 30 := by
    have h15 := (fs'.getR .x15).isLt; have ha3 := a3.isLt; have ha4 := a4.isLt
    have hu1 : iabs (u * a3.toNat) ≤ iabs u * (2 ^ 32 - 1) := by
      have := iabs_mul_nonneg (by omega : (0 : Int) ≤ a3.toNat) u
      rw [Int.mul_comm] at this; rw [this]
      have :=
        Int.mul_le_mul_of_nonneg_left (by omega : (a3.toNat : Int) ≤ 2 ^ 32 - 1) (iabs_nonneg u)
      grind
    have hv1 : iabs (v * a4.toNat) ≤ iabs v * (2 ^ 32 - 1) := by
      have := iabs_mul_nonneg (by omega : (0 : Int) ≤ a4.toNat) v
      rw [Int.mul_comm] at this; rw [this]
      have :=
        Int.mul_le_mul_of_nonneg_left (by omega : (a4.toNat : Int) ≤ 2 ^ 32 - 1) (iabs_nonneg v)
      grind
    have htot : iabs (u * a3.toNat + v * a4.toNat + (fs.getR .x5).toInt) ≤ 2 ^ 30 * 2 ^ 32 := by
      have h1 := iabs_add_le (u * a3.toNat + v * a4.toNat) (fs.getR .x5).toInt
      have h2 := iabs_add_le (u * a3.toNat) (v * a4.toNat)
      have h3 : (iabs u + iabs v) * (2 ^ 32 - 1) ≤ 2 ^ 30 * (2 ^ 32 - 1) :=
        Int.mul_le_mul_of_nonneg_right huv (by decide)
      grind
    unfold iabs at htot ⊢; omega
  refine ⟨fs', hPre'.trans hAcc, hpc', hEqVal, hc', hw1', hw2',
    fun r h15 h11 h13 h12 h14 h5 h3 h4 =>
      (hfr' r h15 h11 h13 h12 h14 h5 h3).trans (by
        rw [hteq, getR_with_pc]; exact hp2.2.2.2.2.1 r h15 h3 h13 h4 h14),
    hm'.trans (by rw [hteq, mem_with_pc, hp2.2.2.2.2.2.1]),
    hf0'.trans (by rw [hteq, f0_with_pc, hp2.2.2.2.2.2.2.1]),
    hf1'.trans (by rw [hteq, f1_with_pc, hp2.2.2.2.2.2.2.2.1]),
    hf2'.trans (by rw [hteq, f2_with_pc, hp2.2.2.2.2.2.2.2.2.1]),
    hf3'.trans (by rw [hteq, f3_with_pc, hp2.2.2.2.2.2.2.2.2.2])⟩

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
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; have := hi.isLt; omega
  have hlo : (lo >>> 30).toNat < 4 := by rw [h1]; have := lo.isLt; omega
  have hor : ∀ a b : Nat, a < 4 → (a ||| 4 * b) = a + 4 * b := by
    intro a b ha
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi2 : i < 2
    · have htb : ∀ n k, n.testBit k = ((n / 2 ^ k) % 2 != 0) := fun n k => by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      have hb : (4 * b).testBit i = false := by
        rw [htb]; have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [show (4 * b / 2 ^ 0) % 2 = 0 by omega]; rfl
        · rw [show (4 * b / 2 ^ 1) % 2 = 0 by omega]; rfl
      have hadd : (a + 4 * b).testBit i = a.testBit i := by
        rw [htb, htb]; have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [show ((a + 4 * b) / 2 ^ 0) % 2 = (a / 2 ^ 0) % 2 by omega]
        · rw [show ((a + 4 * b) / 2 ^ 1) % 2 = (a / 2 ^ 1) % 2 by omega]
      rw [hb, Bool.or_false, hadd]
    · have ha0 : a.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 <
          2) (by omega : 2 ≤ i)))
      have hadd : (a + 4 * b).testBit i = (4 * b).testBit i := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
          rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add,
          Nat.mul_div_right _ (by decide)]
      rw [ha0, Bool.false_or, hadd]
  rw [BitVec.toNat_or, h1, h2]
  exact hor _ _ (by rw [← h1]; exact hlo)

/-- Signed top-limb MAC step (`0x8bc..0x8d0` + `jal .Lsg_mac_acc`). -/
private theorem sg_fg_top_mac (cid : CoreId) (fs : FastState) (w1 w2 : Nat) (u v : Int)
    (hw1 : w1 + 1 ≤ 1024) (hw2 : w2 + 1 ≤ 1024)
    (huv : iabs u + iabs v ≤ 2 ^ 30) (_hc : iabs (fs.getR .x5).toInt ≤ 2 ^ 30)
    (hpc : fs.pc = 0x000008bc#32)
    (hx8 : fs.getR .x8 = BitVec.ofInt 32 u) (hx9 : fs.getR .x9 = BitVec.ofInt 32 v)
    (hx11 : fs.getR .x11 = BitVec.ofNat 32 (4 * w1))
    (hx12 : fs.getR .x12 = BitVec.ofNat 32 (4 * w2)) :
    ∃ fs', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6) ++
        [0x000008d0#32] ++ sgMacAccPcs) fs fs' ∧
      fs'.pc = 0x000008d2#32 ∧
      ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
        u * (fs.mem (BitVec.ofNat 10 w1)).toInt + v * (fs.mem (BitVec.ofNat 10 w2)).toInt +
        (fs.getR .x5).toInt ∧
      (∀ r : SReg, r ≠ .x1 → r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → r ≠ .x12 → r ≠ .x14 →
        r ≠ .x5 → r ≠ .x3 → r ≠ .x4 → fs'.getR r = fs.getR r) ∧
      fs'.mem = fs.mem ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC14 := cert_sg_blk 14 (by decide) _ _ _ _ rfl
  have hlw1 : (fs.getR .x11 + 0#32).toNat < 0x1000 ∧ (fs.getR .x11 + 0#32).extractLsb' 0 2 = 0#2 :=
    by
    rw [hx11]; exact bv32_lw_ready w1 0 (by omega) rfl
  have hlw2 : (fs.getR .x12 + 0#32).toNat < 0x1000 ∧ (fs.getR .x12 + 0#32).extractLsb' 0 2 = 0#2 :=
    by
    rw [hx12]; exact bv32_lw_ready w2 0 (by omega) rfl
  have hPre := Core1Pure.of_straight cid _ 0x8bc 0x8d0 _ fs hC14.1 hC14.2.1 hC14.2.2 hpc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨hlw1, hlw2, trivial, trivial, trivial, trivial, trivial⟩)
  obtain ⟨p1, hp1eq⟩ : ∃ x, x = execOpsPure [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32] fs := ⟨_, rfl⟩
  obtain ⟨p1a, hp1aeq⟩ : ∃ x, x = execOpsPure [.mul .x15 .x8 .x13, .mulh .x3 .x8 .x13] p1 :=
    ⟨_, rfl⟩
  obtain ⟨p2, hp2eq⟩ : ∃ x, x = execOpsPure [.mul .x13 .x9 .x14, .mulh .x4 .x9 .x14] p1a := ⟨_, rfl⟩
  have hsp : execOpsPure [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .mul .x15 .x8 .x13,
      .mulh .x3 .x8 .x13, .mul .x13 .x9 .x14, .mulh .x4 .x9 .x14] fs = p2 := by
    rw [show ([.lw .x13 .x11 0#32, .lw .x14 .x12 0#32, .mul .x15 .x8 .x13,
        .mulh .x3 .x8 .x13, .mul .x13 .x9 .x14, .mulh .x4 .x9 .x14] : List FastOp) =
      [.lw .x13 .x11 0#32, .lw .x14 .x12 0#32] ++
      ([.mul .x15 .x8 .x13, .mulh .x3 .x8 .x13] ++ [.mul .x13 .x9 .x14,
        .mulh .x4 .x9 .x14]) from rfl,
      execOpsPure_append, ← hp1eq, execOpsPure_append, ← hp1aeq, ← hp2eq]
  have hw1e : (fs.getR .x11 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 w1 := by
    rw [hx11]; simpa using extractWordIdx_add w1 0 (by omega)
  have hw2e : (fs.getR .x12 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 w2 := by
    rw [hx12]; simpa using extractWordIdx_add w2 0 (by omega)
  let a3 := fs.mem (BitVec.ofNat 10 w1)
  let a4 := fs.mem (BitVec.ofNat 10 w2)
  have hp1 : p1.getR .x13 = a3 ∧ p1.getR .x14 = a4 ∧
      (∀ r, r ≠ .x13 → r ≠ .x14 → p1.getR r = fs.getR r) ∧
      p1.mem = fs.mem ∧ p1.f0 = fs.f0 ∧ p1.f1 = fs.f1 ∧ p1.f2 = fs.f2 ∧ p1.f3 = fs.f3 := by
    rw [hp1eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR], by simp [f0_setR], by simp [f1_setR], by simp [f2_setR],
        by simp [f3_setR]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hw1e]; rfl
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, mem_setR, hw2e]; rfl
  have hp1a : p1a.getR .x15 = fs.getR .x8 * a3 ∧ p1a.getR .x3 = rvMulh (fs.getR .x8) a3 ∧
      (∀ r, r ≠ .x15 → r ≠ .x3 → p1a.getR r = p1.getR r) ∧
      p1a.mem = fs.mem ∧ p1a.f0 = fs.f0 ∧ p1a.f1 = fs.f1 ∧ p1a.f2 = fs.f2 ∧ p1a.f3 = fs.f3 := by
    have h8 := hp1.2.2.1 .x8 (by decide) (by decide)
    rw [hp1aeq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb => by
      rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR, hp1.2.2.2.1], by simp [f0_setR, hp1.2.2.2.2.1],
      by simp [f1_setR, hp1.2.2.2.2.2.1], by simp [f2_setR, hp1.2.2.2.2.2.2.1],
      by simp [f3_setR, hp1.2.2.2.2.2.2.2]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h8, hp1.1]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h8, hp1.1]
  have hp2 : p2.getR .x15 = fs.getR .x8 * a3 ∧ p2.getR .x3 = rvMulh (fs.getR .x8) a3 ∧
      p2.getR .x13 = fs.getR .x9 * a4 ∧ p2.getR .x4 = rvMulh (fs.getR .x9) a4 ∧
      (∀ r, r ≠ .x15 → r ≠ .x3 → r ≠ .x13 → r ≠ .x4 → r ≠ .x14 → p2.getR r = fs.getR r) ∧
      p2.mem = fs.mem ∧ p2.f0 = fs.f0 ∧ p2.f1 = fs.f1 ∧ p2.f2 = fs.f2 ∧ p2.f3 = fs.f3 := by
    have h9 :=
      (hp1a.2.2.1 .x9 (by decide) (by decide)).trans (hp1.2.2.1 .x9 (by decide) (by decide))
    have h14 := (hp1a.2.2.1 .x14 (by decide) (by decide)).trans hp1.2.1
    rw [hp2eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, ?_, ?_, fun r ha hb hc hd he => by rw [getR_setR_ne _ _ _ _ (Ne.symm hd),
        getR_setR_ne _ _ _ _ (Ne.symm hc), hp1a.2.2.1 r ha hb, hp1.2.2.1 r hc he],
      by simp [mem_setR, hp1a.2.2.2.1], by simp [f0_setR, hp1a.2.2.2.2.1],
      by simp [f1_setR, hp1a.2.2.2.2.2.1], by simp [f2_setR, hp1a.2.2.2.2.2.2.1],
      by simp [f3_setR, hp1a.2.2.2.2.2.2.2]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hp1a.1]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hp1a.2.1]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h9, h14]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, h9, h14]
  have huInt : (fs.getR .x8).toInt = u := by
    rw [hx8]
    exact bv32_ofInt_toInt_exact (by unfold iabs at huv; omega) (by unfold iabs at huv; omega)
  have hvInt : (fs.getR .x9).toInt = v := by
    rw [hx9]
    exact bv32_ofInt_toInt_exact (by unfold iabs at huv; omega) (by unfold iabs at huv; omega)
  have hm1 := bv32_mul_mulh_exact (fs.getR .x8) a3
  have hm2 := bv32_mul_mulh_exact (fs.getR .x9) a4
  rw [huInt] at hm1; rw [hvInt] at hm2
  have hbnd : iabs (rvMulh (fs.getR .x8) a3).toInt + iabs (rvMulh (fs.getR .x9) a4).toInt + 4 <
    2 ^ 31 := by
    have h1 := (fs.getR .x8 * a3).isLt; have h2 := (fs.getR .x9 * a4).isLt
    have ha3 : iabs a3.toInt ≤ 2 ^ 31 := by
      have := a3.le_toInt; have := a3.toInt_lt; simp at *; unfold iabs; omega
    have ha4 : iabs a4.toInt ≤ 2 ^ 31 := by
      have := a4.le_toInt; have := a4.toInt_lt; simp at *; unfold iabs; omega
    have hmulAbs : ∀ a b : Int, iabs (a * b) = iabs a * iabs b := fun a b => by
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
    have hu1 : iabs (u * a3.toInt) ≤ iabs u * 2 ^ 31 := by
      rw [hmulAbs]; exact Int.mul_le_mul_of_nonneg_left ha3 (iabs_nonneg u)
    have hv1 : iabs (v * a4.toInt) ≤ iabs v * 2 ^ 31 := by
      rw [hmulAbs]; exact Int.mul_le_mul_of_nonneg_left ha4 (iabs_nonneg v)
    have h3 : iabs (rvMulh (fs.getR .x8) a3).toInt ≤ iabs u + 1 := by unfold iabs at hu1 ⊢; omega
    have h4 : iabs (rvMulh (fs.getR .x9) a4).toInt ≤ iabs v + 1 := by unfold iabs at hv1 ⊢; omega
    omega
  obtain ⟨t, hteq⟩ : ∃ x, x = { p2 with pc := 0x000008d0#32 } := ⟨_, rfl⟩
  have hPre' : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6)) fs t := by
    rw [hteq, ← hsp]; exact hPre
  have hJal :=
    sg_ctrl_step cid 12 (by decide) 0x8d0 (.jal .x1 0xfffffeb8#32) 2 t rfl rfl
    (by rw [hteq]) trivial
  obtain ⟨tJ, htJeq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffeb8#32) 2 t := ⟨_, rfl⟩
  replace hJal := htJeq ▸ hJal
  have htJR : tJ.pc = 0x00000788#32 ∧ tJ.getR .x1 = 0x000008d2#32 ∧
      (∀ r, r ≠ .x1 → tJ.getR r = p2.getR r) ∧
      tJ.mem = fs.mem ∧ tJ.f0 = fs.f0 ∧ tJ.f1 = fs.f1 ∧ tJ.f2 = fs.f2 ∧ tJ.f3 = fs.f3 := by
    rw [htJeq]; dsimp only [execFastOp]
    refine ⟨by rw [hteq]; dsimp only; decide,
      by rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hteq]; dsimp only; decide,
      fun r hr => by rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hr), hteq, getR_with_pc],
      by rw [mem_with_pc, mem_setR, hteq, mem_with_pc, hp2.2.2.2.2.2.1],
      by rw [f0_with_pc, f0_setR, hteq, f0_with_pc, hp2.2.2.2.2.2.2.1],
      by rw [f1_with_pc, f1_setR, hteq, f1_with_pc, hp2.2.2.2.2.2.2.2.1],
      by rw [f2_with_pc, f2_setR, hteq, f2_with_pc, hp2.2.2.2.2.2.2.2.2.1],
      by rw [f3_with_pc, f3_setR, hteq, f3_with_pc, hp2.2.2.2.2.2.2.2.2.2]⟩
  have ⟨fs', hAcc, hpc', hval', _, _, hfr', hm', hf0', hf1', hf2', hf3'⟩ :=
    core1_sg_mac_acc_spec cid tJ w1 w2 0x000008d2#32 hw1 hw2 (by decide)
      (by rw [htJR.2.2.1 .x3 (by decide), htJR.2.2.1 .x4 (by decide), hp2.2.1,
        hp2.2.2.2.1]; exact hbnd)
      htJR.1 htJR.2.1
      (by rw [htJR.2.2.1 .x11 (by decide),
        hp2.2.2.2.2.1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), hx11])
      (by rw [htJR.2.2.1 .x12 (by decide),
        hp2.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12])
  have hp2_5 : p2.getR .x5 = fs.getR .x5 :=
    hp2.2.2.2.2.1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hEqVal : ((fs'.getR .x15).toNat : Int) + 2 ^ 32 * (fs'.getR .x5).toInt =
      u * a3.toInt + v * a4.toInt + (fs.getR .x5).toInt := by
    rw [htJR.2.2.1 .x15 (by decide), htJR.2.2.1 .x3 (by decide), htJR.2.2.1 .x13 (by decide),
      htJR.2.2.1 .x4 (by decide), htJR.2.2.1 .x5 (by decide),
      hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2_5] at hval'
    omega
  refine ⟨fs', (hPre'.trans hJal).trans hAcc, hpc', hEqVal,
    fun r h1 h15 h11 h13 h12 h14 h5 h3 h4 =>
      (hfr' r h15 h11 h13 h12 h14 h5 h3).trans
        ((htJR.2.2.1 r h1).trans (hp2.2.2.2.2.1 r h15 h3 h13 h4 h14)),
    hm'.trans htJR.2.2.2.1, hf0'.trans htJR.2.2.2.2.1, hf1'.trans htJR.2.2.2.2.2.1,
    hf2'.trans htJR.2.2.2.2.2.2.1, hf3'.trans htJR.2.2.2.2.2.2.2⟩

/-- Shift-store block (`0x8d2..0x8e4`, 7 ops) of `sg_update_fg`. -/
private theorem sg_fg_shift_store (cid : CoreId) (fs : FastState) (wDst : Nat) (cnt : BitVec 32)
    (hDstLo : 966 ≤ wDst) (hDstHi : wDst + 1 ≤ 1024)
    (hpc : fs.pc = 0x000008d2#32) (hx10 : fs.getR .x10 = BitVec.ofNat 32 (4 * wDst))
    (hx6 : fs.getR .x6 = cnt) :
    let packed := (fs.getR .x7 >>> 30) ||| (fs.getR .x15 <<< 2)
    ∃ fs', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8d2 7)) fs fs' ∧
      fs'.pc = 0x000008e4#32 ∧
      fs'.getR .x6 = cnt + 0xffffffff#32 ∧
      fs'.getR .x7 = fs.getR .x15 ∧
      fs'.getR .x10 = BitVec.ofNat 32 (4 * (wDst + 1)) ∧
      (∀ r : SReg, r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r ≠ .x7 → r ≠ .x10 → fs'.getR r = fs.getR r) ∧
      fs'.mem = (fs.writeMem (BitVec.ofNat 10 wDst) packed).mem ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hC15 := cert_sg_blk 15 (by decide) _ _ _ _ rfl
  have hsw : ed25519_1core.imageBytes ≤ (fs.getR .x10 + 0#32).toNat ∧
      (fs.getR .x10 + 0#32).toNat < 0x1000 ∧ (fs.getR .x10 + 0#32).extractLsb' 0 2 = 0#2 := by
    rw [hx10]; exact bv32_sw_ready wDst 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hB := Core1Pure.of_straight cid _ 0x8d2 0x8e4 _ fs hC15.1 hC15.2.1 hC15.2.2 hpc
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, trivial, hsw, trivial, trivial, trivial⟩)
  obtain ⟨s1, hs1eq⟩ : ∃ x, x = execOpsPure [.addi .x6 .x6 0xffffffff#32, .srli .x13 .x7 30,
      .slli .x14 .x15 2, .or_ .x13 .x13 .x14] fs := ⟨_, rfl⟩
  obtain ⟨s2, hs2eq⟩ : ∃ x, x = execOpsPure [.sw .x13 .x10 0#32, .add .x7 .x0 .x15,
      .addi .x10 .x10 4#32] s1 := ⟨_, rfl⟩
  have hsp : execOpsPure [.addi .x6 .x6 0xffffffff#32, .srli .x13 .x7 30, .slli .x14 .x15 2,
      .or_ .x13 .x13 .x14, .sw .x13 .x10 0#32, .add .x7 .x0 .x15, .addi .x10 .x10 4#32] fs = s2 :=
        by
    rw [show ([.addi .x6 .x6 0xffffffff#32, .srli .x13 .x7 30, .slli .x14 .x15 2,
        .or_ .x13 .x13 .x14, .sw .x13 .x10 0#32, .add .x7 .x0 .x15,
          .addi .x10 .x10 4#32] : List FastOp) =
      [.addi .x6 .x6 0xffffffff#32, .srli .x13 .x7 30, .slli .x14 .x15 2, .or_ .x13 .x13 .x14] ++
      [.sw .x13 .x10 0#32, .add .x7 .x0 .x15, .addi .x10 .x10 4#32] from rfl,
      execOpsPure_append, ← hs1eq, ← hs2eq]
  have hs1 : s1.getR .x6 = cnt + 0xffffffff#32 ∧
      s1.getR .x13 = (fs.getR .x7 >>> 30) ||| (fs.getR .x15 <<< 2) ∧
      (∀ r, r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → s1.getR r = fs.getR r) ∧
      s1.mem = fs.mem ∧ s1.f0 = fs.f0 ∧ s1.f1 = fs.f1 ∧ s1.f2 = fs.f2 ∧ s1.f3 = fs.f3 := by
    rw [hs1eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨?_, ?_, fun r ha hb hc => by rw [getR_setR_ne _ _ _ _ (Ne.symm hb),
        getR_setR_ne _ _ _ _ (Ne.symm hc), getR_setR_ne _ _ _ _ (Ne.symm hb),
        getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR], by simp [f0_setR], by simp [f1_setR], by simp [f2_setR],
        by simp [f3_setR]⟩
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hx6]
    · simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
  have h1_10 : s1.getR .x10 = BitVec.ofNat 32 (4 * wDst) :=
    (hs1.2.2.1 .x10 (by decide) (by decide) (by decide)).trans hx10
  have h1_15 : s1.getR .x15 = fs.getR .x15 := hs1.2.2.1 .x15 (by decide) (by decide) (by decide)
  have hidx : (s1.getR .x10 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 wDst := by
    rw [h1_10]; simpa using extractWordIdx_add wDst 0 (by omega)
  rw [hsp] at hB
  refine ⟨{ s2 with pc := 0x000008e4#32 }, hB, rfl, ?_, ?_, ?_, fun r ha hb hc hd he => ?_, ?_,
    by rw [f0_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f0_setR, f0_writeMem,
      hs1.2.2.2.2.1],
    by rw [f1_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f1_setR, f1_writeMem,
      hs1.2.2.2.2.2.1],
    by rw [f2_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f2_setR, f2_writeMem,
      hs1.2.2.2.2.2.2.1],
    by rw [f3_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]; simp [f3_setR, f3_writeMem,
      hs1.2.2.2.2.2.2.2]⟩
  · rw [getR_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_writeMem, hs1.1]
  · rw [getR_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), getR_writeMem,
      getR_writeMem, core1_getR_x0, BitVec.zero_add, h1_15]
  · rw [getR_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), getR_writeMem, h1_10]
    exact bv32_ptr_add wDst 1 hDstHi
  · rw [getR_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm he), getR_setR_ne _ _ _ _ (Ne.symm hd), getR_writeMem,
      hs1.2.2.1 r ha hb hc]
  · rw [mem_with_pc, hs2eq]; dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR, hidx, hs1.2.1]
    funext a; rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, hs1.2.2.2.1]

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
  have hBeq := sg_ctrl_step cid 9 (by decide) 0x8b4 (.beq .x6 .x0 8#32) 4 s rfl rfl hpc8b4 trivial
  obtain ⟨sB, hsBeq⟩ : ∃ x, x = execFastOp cid {} (.beq .x6 .x0 8#32) 4 s := ⟨_, rfl⟩
  replace hBeq := hsBeq ▸ hBeq
  have hsBR : ∀ r, sB.getR r = s.getR r := fun _ => by rw [hsBeq]; rfl
  have hsBm : sB.mem = s.mem := by rw [hsBeq]; rfl
  have hsBf : sB.f0 = fs.f0 ∧ sB.f1 = fs.f1 ∧ sB.f2 = fs.f2 ∧ sB.f3 = fs.f3 := by
    rw [hsBeq]; exact ⟨hf0', hf1', hf2', hf3'⟩
  have hfUnmod : s.mem (BitVec.ofNat 10 (990 + (j + 1))) =
    fs.mem (BitVec.ofNat 10 (990 + (j + 1))) :=
    hFm _ (by simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 990 + (j + 1) < 1024)]; omega)
  have hgUnmod : s.mem (BitVec.ofNat 10 (972 + (j + 1))) =
    fs.mem (BitVec.ofNat 10 (972 + (j + 1))) :=
    hFm _ (by simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 972 + (j + 1) < 1024)]; omega)
  have hMac : ∃ sM : FastState,
      Core1Pure cid (if (j == lim - 1) then fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6) ++
        [0x000008d0#32] ++ sgMacAccPcs
        else [0x000008b8#32] ++ sgMacStepPcs ++ [0x000008ba#32]) sB sM ∧
      sM.pc = 0x000008d2#32 ∧
      ((sM.getR .x15).toNat : Int) + 2 ^ 32 * (sM.getR .x5).toInt =
        (if j + 1 < lim then
          u * (fs.mem (BitVec.ofNat 10 (990 + (j + 1)))).toNat +
            v * (fs.mem (BitVec.ofNat 10 (972 + (j + 1)))).toNat
         else
          u * (fs.mem (BitVec.ofNat 10 (990 + (j + 1)))).toInt +
            v * (fs.mem (BitVec.ofNat 10 (972 + (j + 1)))).toInt) +
        (s.getR .x5).toInt ∧
      (j + 1 < lim → iabs (sM.getR .x5).toInt ≤ 2 ^ 30 ∧
        sM.getR .x11 = BitVec.ofNat 32 (4 * (990 + (j + 2))) ∧
        sM.getR .x12 = BitVec.ofNat 32 (4 * (972 + (j + 2)))) ∧
      (∀ r : SReg, r ≠ .x1 → r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → r ≠ .x12 → r ≠ .x14 →
        r ≠ .x5 → r ≠ .x3 → r ≠ .x4 → sM.getR r = s.getR r) ∧
      sM.mem = s.mem ∧ sM.f0 = fs.f0 ∧ sM.f1 = fs.f1 ∧ sM.f2 = fs.f2 ∧ sM.f3 = fs.f3 := by
    by_cases htop : j = lim - 1
    · have hbe : (j == lim - 1) = true := beq_iff_eq.mpr htop
      have hnotlt : ¬ j + 1 < lim := by omega
      have hpcB : sB.pc = 0x000008bc#32 := by
        rw [hsBeq]
        dsimp only [execFastOp]
        rw [hx6', hpc8b4, core1_getR_x0, show lim - 1 - j = 0 by omega]
        decide
      have ⟨sM, hExM, hMpc, hMv, hMfr, hMm, hMf0, hMf1, hMf2, hMf3⟩ :=
        sg_fg_top_mac cid sB (990 + (j + 1)) (972 + (j + 1)) u v (by omega) (by omega) huv
          (by rw [hsBR]; exact hc') hpcB (by rw [hsBR]; exact hx8') (by rw [hsBR]; exact hx9')
          (by rw [hsBR]; exact hx11') (by rw [hsBR]; exact hx12')
      rw [hsBm, hfUnmod, hgUnmod, hsBR] at hMv
      refine ⟨sM, by simp only [hbe, ↓reduceIte]; exact hExM, hMpc,
        by simp only [hnotlt, ↓reduceIte]; exact hMv,
        fun hc => False.elim (hnotlt hc), fun r h1 h15 h11 h13 h12 h14 h5 h3 h4 =>
          (hMfr r h1 h15 h11 h13 h12 h14 h5 h3 h4).trans (hsBR r),
        hMm.trans hsBm, hMf0.trans hsBf.1, hMf1.trans hsBf.2.1, hMf2.trans hsBf.2.2.1,
          hMf3.trans hsBf.2.2.2⟩
    · have hbe : (j == lim - 1) = false := beq_false_of_ne htop
      have hlt : j + 1 < lim := by omega
      have hne : BitVec.ofNat 32 (lim - 1 - j) ≠ 0#32 := bv32_ofNat_ne_zero _ (by omega) (by omega)
      have hpcB : sB.pc = 0x000008b8#32 := by
        rw [hsBeq]; dsimp only [execFastOp]; rw [hx6', hpc8b4, core1_getR_x0]; simp [hne]
      have hJm :=
        sg_ctrl_step cid 10 (by decide) 0x8b8 (.jal .x1 0xfffffebc#32) 2 sB rfl rfl hpcB trivial
      obtain ⟨sJ, hsJeq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffebc#32) 2 sB := ⟨_, rfl⟩
      replace hJm := hsJeq ▸ hJm
      have hsJR : sJ.pc = 0x00000774#32 ∧ sJ.getR .x1 = 0x000008ba#32 ∧
          (∀ r, r ≠ .x1 → sJ.getR r = s.getR r) ∧ sJ.mem = s.mem ∧
          sJ.f0 = fs.f0 ∧ sJ.f1 = fs.f1 ∧ sJ.f2 = fs.f2 ∧ sJ.f3 = fs.f3 := by
        rw [hsJeq]; dsimp only [execFastOp]
        refine ⟨by rw [hpcB]; decide,
          by rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hpcB]; decide,
          fun r hr => by rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hr), hsBR],
          by rw [mem_with_pc, mem_setR, hsBm], by rw [f0_with_pc, f0_setR, hsBf.1],
          by rw [f1_with_pc, f1_setR, hsBf.2.1], by rw [f2_with_pc, f2_setR, hsBf.2.2.1],
          by rw [f3_with_pc, f3_setR, hsBf.2.2.2]⟩
      have ⟨sM1, hExM, hMpc, hMv, hMc, hM11, hM12, hMfr, hMm, hMf0, hMf1, hMf2, hMf3⟩ :=
        core1_sg_mac_step_spec cid sJ (990 + (j + 1)) (972 + (j + 1)) u v 0x000008ba#32
          (by omega) (by omega) huv (by rw [hsJR.2.2.1 .x5 (by decide)]; exact hc') (by decide)
          hsJR.1 hsJR.2.1 (by rw [hsJR.2.2.1 .x8 (by decide)]; exact hx8')
          (by rw [hsJR.2.2.1 .x9 (by decide)]; exact hx9')
          (by rw [hsJR.2.2.1 .x11 (by decide)]; exact hx11')
          (by rw [hsJR.2.2.1 .x12 (by decide)]; exact hx12')
      rw [hsJR.2.2.2.1, hfUnmod, hgUnmod, hsJR.2.2.1 .x5 (by decide)] at hMv
      have hSkip :=
        sg_ctrl_step cid 11 (by decide) 0x8ba (.jal .x0 0x18#32) 2 sM1 rfl rfl hMpc trivial
      obtain ⟨sM, hsMeq⟩ : ∃ x, x = execFastOp cid {} (.jal .x0 0x18#32) 2 sM1 := ⟨_, rfl⟩
      replace hSkip := hsMeq ▸ hSkip
      have hsMR : ∀ r, sM.getR r = sM1.getR r := fun r => by
        rw [hsMeq]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]
        by_cases h0 : r = .x0; subst h0; rfl; simp only [h0, ↓reduceIte]
      refine ⟨sM,
        by simp only [hbe, Bool.false_eq_true, ↓reduceIte]; exact (hJm.trans hExM).trans hSkip,
        by rw [hsMeq]; dsimp only [execFastOp]; rw [hMpc]; decide,
        by simp only [hlt, ↓reduceIte, hsMR]; exact hMv,
        fun _ => ⟨by rw [hsMR]; exact hMc,
          by rw [hsMR, hM11, show 990 + (j + 1) + 1 = 990 + (j + 2) by omega],
          by rw [hsMR, hM12, show 972 + (j + 1) + 1 = 972 + (j + 2) by omega]⟩,
        fun r h1 h15 h11 h13 h12 h14 h5 h3 h4 =>
          (hsMR r).trans ((hMfr r h15 h11 h13 h12 h14 h5 h3 h4).trans (hsJR.2.2.1 r h1)),
        by rw [hsMeq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hMm, hsJR.2.2.2.1],
        by rw [hsMeq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hMf0, hsJR.2.2.2.2.1],
        by rw [hsMeq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hMf1, hsJR.2.2.2.2.2.1],
        by rw [hsMeq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hMf2, hsJR.2.2.2.2.2.2.1],
        by rw [hsMeq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hMf3, hsJR.2.2.2.2.2.2.2]⟩
  rcases hMac with ⟨sM, hExM, hMpc, hMv, hMnext, hMfr, hMm, hMf0, hMf1, hMf2, hMf3⟩
  have hM10 : sM.getR .x10 = BitVec.ofNat 32 (4 * (dstW + j)) :=
    (hMfr .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hx10'
  have hM6 : sM.getR .x6 = BitVec.ofNat 32 (lim - 1 - j) :=
    (hMfr .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hx6'
  have hM7 : sM.getR .x7 = s.getR .x7 :=
    hMfr .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have ⟨sS, hExS, hSpc, hS6, hS7, hS10, hSfr, hSm, hSf0, hSf1, hSf2, hSf3⟩ :=
    sg_fg_shift_store cid sM (dstW + j) (BitVec.ofNat 32 (lim - 1 - j))
      (by omega) (by omega) hMpc hM10 hM6
  have hBge :=
    sg_ctrl_step cid 13 (by decide) 0x8e4 (.bge .x6 .x0 0xffffffd0#32) 4 sS rfl rfl hSpc trivial
  obtain ⟨s', hs'eq⟩ : ∃ x, x = execFastOp cid {} (.bge .x6 .x0 0xffffffd0#32) 4 sS := ⟨_, rfl⟩
  replace hBge := hs'eq ▸ hBge
  have hs'R : ∀ r, s'.getR r = sS.getR r := fun _ => by rw [hs'eq]; rfl
  have hs'm : s'.mem = sS.mem := by rw [hs'eq]; rfl
  have hs'pc : s'.pc = if j + 1 < lim then 0x000008b4#32 else 0x000008e8#32 := by
    rw [hs'eq]; dsimp only [execFastOp]; rw [hS6, hSpc, core1_getR_x0]
    by_cases hlt : j + 1 < lim
    · have hdec : BitVec.ofNat 32 (lim - 1 - j) + 0xffffffff#32 =
        BitVec.ofNat 32 (lim - 1 - (j + 1)) := by
        have := bv32_dec_ofNat (lim - 1 - j) 0 (by omega) (by omega)
        simpa [show lim - 1 - j - 1 = lim - 1 - (j + 1) by omega] using this
      have hnslt : (BitVec.ofNat 32 (lim - 1 - (j + 1))).slt 0#32 = false := by
        unfold BitVec.slt
        exact decide_eq_false (by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.toInt_zero]
          have hlt31 : (lim - 1 - (j + 1)) % 2 ^ 32 < 2 ^ 31 := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega)
      rw [hdec, hnslt]; simp [hlt]
    · have heq0 : lim - 1 - j = 0 := by omega
      rw [heq0]; simp [hlt]
  have hTotPcs : (([0x000008b4#32] ++
      (if (j == lim - 1) then fastBlockPcs (decodeRangeTree core1Tree 0x8bc 6) ++ [0x000008d0#32] ++
        sgMacAccPcs
       else [0x000008b8#32] ++ sgMacStepPcs ++ [0x000008ba#32])) ++
      fastBlockPcs (decodeRangeTree core1Tree 0x8d2 7)) ++ [0x000008e4#32] =
      sgUpdateFgIterPcs (j == lim - 1) := by
    dsimp only [sgUpdateFgIterPcs]
  have hMemKeep : ∀ a : BitVec 10,
    a.toNat < dstW ∨ dstW + (j + 1) ≤ a.toNat → s'.mem a = fs.mem a := by
    intro a ha
    rw [hs'm, hSm, core1_mem_writeMem_ite]
    have hne : a ≠ BitVec.ofNat 10 (dstW + j) := by
      intro heq; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    simp only [hne, ↓reduceIte, hMm]
    exact hFm a (by omega)
  have hSum' : low30 + 2 ^ 30 * memUnsignedVal s' dstW (j + 1) +
      2 ^ (32 * (j + 1) + 30) * ((s'.getR .x7).toNat / 2 ^ 30 : Nat) +
      2 ^ (32 * (j + 1 + 1)) * (s'.getR .x5).toInt =
      (if j + 1 <
        lim then u * memUnsignedVal fs 990 (j + 1 + 1) + v * memUnsignedVal fs 972 (j + 1 + 1)
       else u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) := by
    rw [memUnsignedVal_snoc]
    have hpre : memUnsignedVal s' dstW j = memUnsignedVal s dstW j :=
      memUnsignedVal_congr j fun k hk => by
        rw [hs'm, hSm, core1_mem_writeMem_ite]
        have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + j) := by
          intro heq; have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
            Nat.mod_eq_of_lt (by omega : dstW + j < 1024)] at this; omega
        simp only [hne, ↓reduceIte, hMm]
    have hwr : s'.mem (BitVec.ofNat 10 (dstW + j)) = (s.getR .x7 >>> 30) ||| (sM.getR .x15 <<< 2) :=
      by
      rw [hs'm, hSm, core1_mem_writeMem_ite]; simp only [↓reduceIte, hM7]
    have hpack := bv32_pack_sr30_sl2 (s.getR .x7) (sM.getR .x15)
    have hs'7 : s'.getR .x7 = sM.getR .x15 := (hs'R .x7).trans hS7
    have hs'5 : s'.getR .x5 = sM.getR .x5 :=
      (hs'R .x5).trans (hSfr .x5 (by decide) (by decide) (by decide) (by decide) (by decide))
    rw [hpre, hwr, hs'7, hs'5]
    have h15sp : ((sM.getR .x15).toNat : Int) = ((sM.getR .x15).toNat % 2 ^ 30 : Nat) +
        2 ^ 30 * ((sM.getR .x15).toNat / 2 ^ 30 : Nat) := by omega
    have hpowA : (2 : Int) ^ (32 * j + 30) = 2 ^ 30 * 2 ^ (32 * j) := by rw [Int.pow_add]; grind
    have hpowB : (2 : Int) ^ (32 * (j + 1)) = 2 ^ (32 * j + 30) * 4 := by
      rw [show (4 : Int) = 2 ^ 2 by decide, ← Int.pow_add]; congr 1
    have hpowC : (2 : Int) ^ (32 * (j + 1) + 30) = 2 ^ (32 * (j + 1)) * 2 ^ 30 := by
      rw [Int.pow_add]
    have hpowD : (2 : Int) ^ (32 * (j + 1 + 1)) = 2 ^ (32 * (j + 1)) * 2 ^ 32 := by
      rw [← Int.pow_add]; congr 1
    have hcomb : 2 ^ 30 *
      (2 ^ (32 * j) * (((s.getR .x7 >>> 30) ||| (sM.getR .x15 <<< 2)).toNat : Int)) +
        2 ^ (32 * (j + 1) + 30) * ((sM.getR .x15).toNat / 2 ^ 30 : Nat) =
        2 ^ (32 * j + 30) * ((s.getR .x7).toNat / 2 ^ 30 : Nat) +
        2 ^ (32 * (j + 1)) * (sM.getR .x15).toNat := by
      rw [hpack, hpowC, h15sp]
      have hcast : (((s.getR .x7).toNat / 2 ^ 30 +
        4 * ((sM.getR .x15).toNat % 2 ^ 30) : Nat) : Int) =
          ((s.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * ((sM.getR .x15).toNat % 2 ^ 30 : Nat) := by
            omega
      rw [hcast, hpowB, hpowA]; grind
    simp only [hjl, ↓reduceIte] at hSum
    by_cases hlt : j + 1 < lim
    · simp only [hlt, ↓reduceIte] at hMv ⊢
      rw [memUnsignedVal_snoc fs 990 (j + 1), memUnsignedVal_snoc fs 972 (j + 1)]
      have hstepM : 2 ^ (32 * (j + 1)) * ((sM.getR .x15).toNat : Int) +
          2 ^ (32 * (j + 1 + 1)) * (sM.getR .x5).toInt =
          2 ^ (32 * (j + 1)) * (u * (fs.mem (BitVec.ofNat 10 (990 + (j + 1)))).toNat +
            v * (fs.mem (BitVec.ofNat 10 (972 + (j + 1)))).toNat + (s.getR .x5).toInt) := by
        rw [hpowD, ← hMv]; grind
      grind
    · have hjeq : j + 1 = lim := by omega
      simp only [hlt, ↓reduceIte] at hMv ⊢
      rw [memSignedVal_eq_prefix fs 990 lim, memSignedVal_eq_prefix fs 972 lim, ← hjeq]
      have hstepM : 2 ^ (32 * (j + 1)) * ((sM.getR .x15).toNat : Int) +
          2 ^ (32 * (j + 1 + 1)) * (sM.getR .x5).toInt =
          2 ^ (32 * (j + 1)) * (u * (fs.mem (BitVec.ofNat 10 (990 + (j + 1)))).toInt +
            v * (fs.mem (BitVec.ofNat 10 (972 + (j + 1)))).toInt + (s.getR .x5).toInt) := by
        rw [hpowD, ← hMv]; grind
      grind
  refine ⟨s', hTotPcs ▸ (((hBeq.trans hExM).trans hExS).trans hBge), by omega, hs'pc,
    (hs'R .x27).trans ((hSfr .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hMfr .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hx27')),
    (hs'R .x2).trans ((hSfr .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hMfr .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx2')),
    (hs'R .x8).trans ((hSfr .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hMfr .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx8')),
    (hs'R .x9).trans ((hSfr .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hMfr .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx9')),
    (hs'R .x26).trans ((hSfr .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hMfr .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hx26')),
    by rw [hs'R, hS10, show dstW + j + 1 = dstW + (j + 1) by omega],
    fun hlt => ⟨by rw [hs'R, hS6]; have := bv32_dec_ofNat (lim - 1 - j) 0 (by omega) (by omega)
                   simpa [show lim - 1 - j - 1 = lim - 1 - (j + 1) by omega] using this,
      (hs'R .x11).trans ((hSfr .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hMnext hlt).2.1),
      (hs'R .x12).trans ((hSfr .x12 (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans (hMnext hlt).2.2),
      by rw [hs'R,
        hSfr .x5 (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact (hMnext hlt).1⟩,
    hMemKeep, hSum',
    by rw [hs'eq]; exact hSf0.trans hMf0, by rw [hs'eq]; exact hSf1.trans hMf1,
    by rw [hs'eq]; exact hSf2.trans hMf2, by rw [hs'eq]; exact hSf3.trans hMf3⟩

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
  have hC12 := cert_sg_blk 12 (by decide) _ _ _ _ rfl
  have hC13 := cert_sg_blk 13 (by decide) _ _ _ _ rfl
  have hPro :=
    Core1Pure.of_straight cid _ 0x8a6 0x8ae _ fs hC12.1 hC12.2.1 hC12.2.2 hpc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨sPa, hsPaeq⟩ : ∃ x, x = execOpsPure [.add .x27 .x0 .x1, .addi .x11 .x2 0x48#32] fs :=
    ⟨_, rfl⟩
  obtain ⟨sPb, hsPbeq⟩ : ∃ x, x = execOpsPure [.add .x12 .x0 .x2, .addi .x5 .x0 0#32] sPa :=
    ⟨_, rfl⟩
  obtain ⟨sP, hsPeq⟩ : ∃ x, x = { sPb with pc := 0x000008ae#32 } := ⟨_, rfl⟩
  have hspP : execOpsPure [.add .x27 .x0 .x1, .addi .x11 .x2 0x48#32,
      .add .x12 .x0 .x2, .addi .x5 .x0 0#32] fs = sPb := by
    rw [show ([.add .x27 .x0 .x1, .addi .x11 .x2 0x48#32,
        .add .x12 .x0 .x2, .addi .x5 .x0 0#32] : List FastOp) =
      [.add .x27 .x0 .x1, .addi .x11 .x2 0x48#32] ++ [.add .x12 .x0 .x2,
        .addi .x5 .x0 0#32] from rfl,
      execOpsPure_append, ← hsPaeq, ← hsPbeq]
  have hPro' : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8a6 4)) fs sP := by
    rw [hsPeq, ← hspP]; exact hPro
  have hsPa : sPa.getR .x27 = retPc ∧ sPa.getR .x11 = BitVec.ofNat 32 (4 * 990) ∧
      (∀ r, r ≠ .x27 → r ≠ .x11 → sPa.getR r = fs.getR r) ∧
      sPa.mem = fs.mem ∧ sPa.f0 = fs.f0 ∧ sPa.f1 = fs.f1 ∧ sPa.f2 = fs.f2 ∧ sPa.f3 = fs.f3 := by
    rw [hsPaeq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨by rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide),
      core1_getR_x0, BitVec.zero_add, hra],
      by rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
        hsp]; exact bv32_ptr_add 972 18 (by decide),
      fun r ha hb => by rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by rw [mem_setR, mem_setR], by rw [f0_setR, f0_setR], by rw [f1_setR, f1_setR],
      by rw [f2_setR, f2_setR], by rw [f3_setR, f3_setR]⟩
  have hsP : sP.pc = 0x000008ae#32 ∧ sP.getR .x27 = retPc ∧
      sP.getR .x11 = BitVec.ofNat 32 (4 * 990) ∧ sP.getR .x12 = BitVec.ofNat 32 (4 * 972) ∧
      sP.getR .x5 = 0#32 ∧ (∀ r, r ≠ .x27 → r ≠ .x11 → r ≠ .x12 → r ≠ .x5 → sP.getR r = fs.getR r) ∧
      sP.mem = fs.mem ∧ sP.f0 = fs.f0 ∧ sP.f1 = fs.f1 ∧ sP.f2 = fs.f2 ∧ sP.f3 = fs.f3 := by
    refine ⟨by rw [hsPeq],
      by rw [hsPeq, getR_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]
         rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hsPa.1],
      by rw [hsPeq, getR_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]
         rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide), hsPa.2.1],
      by rw [hsPeq, getR_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]
         rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), core1_getR_x0,
           BitVec.zero_add,
             hsPa.2.2.1 .x2 (by decide) (by decide), hsp],
      by rw [hsPeq, getR_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]
         rw [getR_setR_same _ _ _ (by decide), core1_getR_x0, BitVec.zero_add],
      fun r ha hb hc hd => by
        rw [hsPeq, getR_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]
        rw [getR_setR_ne _ _ _ _ (Ne.symm hd), getR_setR_ne _ _ _ _ (Ne.symm hc),
          hsPa.2.2.1 r ha hb],
      by rw [hsPeq, mem_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]; rw [mem_setR,
        mem_setR, hsPa.2.2.2.1],
      by rw [hsPeq, f0_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR,
        hsPa.2.2.2.2.1],
      by rw [hsPeq, f1_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR,
        hsPa.2.2.2.2.2.1],
      by rw [hsPeq, f2_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR,
        hsPa.2.2.2.2.2.2.1],
      by rw [hsPeq, f3_with_pc, hsPbeq]; dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR,
        hsPa.2.2.2.2.2.2.2]⟩
  have hJ0 :=
    sg_ctrl_step cid 8 (by decide) 0x8ae (.jal .x1 0xfffffec6#32) 2 sP rfl rfl hsP.1 trivial
  obtain ⟨sJ0, hsJ0eq⟩ : ∃ x, x = execFastOp cid {} (.jal .x1 0xfffffec6#32) 2 sP := ⟨_, rfl⟩
  replace hJ0 := hsJ0eq ▸ hJ0
  have hsJ0 : sJ0.pc = 0x00000774#32 ∧ sJ0.getR .x1 = 0x000008b0#32 ∧
      (∀ r, r ≠ .x1 → sJ0.getR r = sP.getR r) ∧
      sJ0.mem = fs.mem ∧ sJ0.f0 = fs.f0 ∧ sJ0.f1 = fs.f1 ∧ sJ0.f2 = fs.f2 ∧ sJ0.f3 = fs.f3 := by
    rw [hsJ0eq]; dsimp only [execFastOp]
    refine ⟨by rw [hsP.1]; decide,
      by rw [getR_with_pc, getR_setR_same _ _ _ (by decide), hsP.1]; decide,
      fun r hr => by rw [getR_with_pc, getR_setR_ne _ _ _ _ (Ne.symm hr)],
      by rw [mem_with_pc, mem_setR, hsP.2.2.2.2.2.2.1],
      by rw [f0_with_pc, f0_setR, hsP.2.2.2.2.2.2.2.1],
      by rw [f1_with_pc, f1_setR, hsP.2.2.2.2.2.2.2.2.1],
      by rw [f2_with_pc, f2_setR, hsP.2.2.2.2.2.2.2.2.2.1],
      by rw [f3_with_pc, f3_setR, hsP.2.2.2.2.2.2.2.2.2.2]⟩
  have ⟨sM0, hM0, hM0pc, hM0v, hM0c, hM0_11, hM0_12, hM0fr, hM0m, hM0f0, hM0f1, hM0f2, hM0f3⟩ :=
    core1_sg_mac_step_spec cid sJ0 990 972 u v 0x000008b0#32 (by decide) (by decide) huv
      (by rw [hsJ0.2.2.1 .x5 (by decide), hsP.2.2.2.2.1,
        BitVec.toInt_zero]; unfold iabs; omega) (by decide) hsJ0.1 hsJ0.2.1
      (by rw [hsJ0.2.2.1 .x8 (by decide),
        hsP.2.2.2.2.2.1 .x8 (by decide) (by decide) (by decide) (by decide), hx8])
      (by rw [hsJ0.2.2.1 .x9 (by decide),
        hsP.2.2.2.2.2.1 .x9 (by decide) (by decide) (by decide) (by decide), hx9])
      (by rw [hsJ0.2.2.1 .x11 (by decide), hsP.2.2.1])
      (by rw [hsJ0.2.2.1 .x12 (by decide), hsP.2.2.2.1])
  rw [hsJ0.2.2.1 .x5 (by decide), hsP.2.2.2.2.1, hsJ0.2.2.2.1] at hM0v
  have hA0 :=
    Core1Pure.of_straight cid _ 0x8b0 0x8b4 _ sM0 hC13.1 hC13.2.1 hC13.2.2 hM0pc
    (opsReady_of_alu _ _ _ rfl)
  obtain ⟨s0, hs0eq⟩ : ∃ x,
    x =
      { execOpsPure [.add .x7 .x0 .x15, .addi .x6 .x6 0xffffffff#32] sM0 with
        pc := 0x000008b4#32 } := ⟨_, rfl⟩
  replace hA0 := hs0eq ▸ hA0
  let low30 : Int := ((sM0.getR .x15).toNat % 2 ^ 30 : Nat)
  have hsM0keep : ∀ r, r ≠ .x1 → r ≠ .x15 → r ≠ .x11 → r ≠ .x13 → r ≠ .x12 → r ≠ .x14 →
      r ≠ .x5 → r ≠ .x3 → r ≠ .x4 → r ≠ .x27 → sM0.getR r = fs.getR r :=
        fun r h1 h15 h11 h13 h12 h14 h5 h3 h4 h27 =>
    (hM0fr r h15 h11 h13 h12 h14 h5 h3 h4).trans
      ((hsJ0.2.2.1 r h1).trans (hsP.2.2.2.2.2.1 r h27 h11 h12 h5))
  have hsM0_27 : sM0.getR .x27 = retPc :=
    (hM0fr .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans
      ((hsJ0.2.2.1 .x27 (by decide)).trans hsP.2.1)
  have hs0R : ∀ r, r ≠ .x7 → r ≠ .x6 → s0.getR r = sM0.getR r := fun r ha hb => by
    rw [hs0eq, getR_with_pc]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm hb), getR_setR_ne _ _ _ _ (Ne.symm ha)]
  have hs0_7 : s0.getR .x7 = sM0.getR .x15 := by
    rw [hs0eq, getR_with_pc]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide), core1_getR_x0,
      BitVec.zero_add]
  have hs0_6 : s0.getR .x6 = BitVec.ofNat 32 (lim - 1 - 0) := by
    rw [hs0eq, getR_with_pc]; dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_setR_ne _ _ _ _ (by decide),
      hsM0keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx6]
    have hdec := bv32_dec_ofNat lim 0 (Nat.lt_of_lt_of_le (by decide : 0 < 2) hlimLo)
      (Nat.lt_of_le_of_lt hlimHi (by decide : 8 < 2 ^ 32))
    rw [show lim - 1 - 0 = lim - 0 - 1 from rfl]; exact hdec
  have hs0m : s0.mem = fs.mem := by
    rw [hs0eq, mem_with_pc]; dsimp only [execOpsPure, execOpPure]
    rw [mem_setR, mem_setR, hM0m, hsJ0.2.2.2.1]
  have hlt0 : 0 < lim := Nat.lt_of_lt_of_le (by decide : 0 < 2) hlimLo
  refine ⟨s0, low30, ((hPro'.trans hJ0).trans hM0).trans hA0,
    Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide : 0 < 2 ^ 30)),
    Nat.zero_le lim, by rw [hs0eq, ite_eq_left_of_eq_true _ _ (eq_true hlt0)],
    (hs0R .x27 (by decide) (by decide)).trans hsM0_27,
    (hs0R .x2 (by decide)
      (by decide)).trans ((hsM0keep .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp),
    (hs0R .x8 (by decide)
      (by decide)).trans ((hsM0keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8),
    (hs0R .x9 (by decide)
      (by decide)).trans ((hsM0keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9),
    (hs0R .x26 (by decide) (by decide)).trans (hsM0keep .x26 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
    by rw [Nat.add_zero]; exact (hs0R .x10 (by decide)
      (by decide)).trans ((hsM0keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10),
    fun _ => ⟨hs0_6, (hs0R .x11 (by decide) (by decide)).trans hM0_11,
      (hs0R .x12 (by decide) (by decide)).trans hM0_12,
        by rw [hs0R .x5 (by decide) (by decide)]; exact hM0c⟩,
    fun a _ => congrFun hs0m a, ?_,
    by rw [hs0eq, f0_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f0_setR, f0_setR, hM0f0,
      hsJ0.2.2.2.2.1],
    by rw [hs0eq, f1_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f1_setR, f1_setR, hM0f1,
      hsJ0.2.2.2.2.2.1],
    by rw [hs0eq, f2_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f2_setR, f2_setR, hM0f2,
      hsJ0.2.2.2.2.2.2.1],
    by rw [hs0eq, f3_with_pc]; dsimp only [execOpsPure, execOpPure]; rw [f3_setR, f3_setR, hM0f3,
      hsJ0.2.2.2.2.2.2.2]⟩
  rw [hs0_7, hs0R .x5 (by decide) (by decide)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)]
  have hmu0 : memUnsignedVal s0 dstW 0 = 0 := rfl
  have hmuF : memUnsignedVal fs 990 (0 + 1) = (fs.mem (BitVec.ofNat 10 990)).toNat := by
    simp only [memUnsignedVal, Int.mul_zero, Int.add_zero]
  have hmuG : memUnsignedVal fs 972 (0 + 1) = (fs.mem (BitVec.ofNat 10 972)).toNat := by
    simp only [memUnsignedVal, Int.mul_zero, Int.add_zero]
  rw [BitVec.toInt_zero, Int.add_zero] at hM0v
  rw [hmu0, hmuF, hmuG, Int.mul_zero, Int.add_zero]
  have hsp15 : ((sM0.getR .x15).toNat : Int) =
    low30 + 2 ^ 30 * ((sM0.getR .x15).toNat / 2 ^ 30 : Nat) := by
    dsimp only [low30]
    have h := Nat.mod_add_div (sM0.getR .x15).toNat (2 ^ 30)
    have h' := congrArg (Int.ofNat) h
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at h'
    exact h'.symm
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
  have hpc8e8 : sL.pc = 0x000008e8#32 := by simpa using hpcL
  have hC16 := cert_sg_blk 16 (by decide) _ _ _ _ rfl
  have hswL : ed25519_1core.imageBytes ≤ (sL.getR .x10 + 0#32).toNat ∧
      (sL.getR .x10 + 0#32).toNat < 0x1000 ∧ (sL.getR .x10 + 0#32).extractLsb' 0 2 = 0#2 := by
    rw [hx10L]
    exact bv32_sw_ready (dstW + lim) 0 (by rw [core1_imageBytes_eq]; omega) (by omega) rfl
  have hEpi := Core1Pure.of_straight cid _ 0x8e8 0x8f6 _ sL hC16.1 hC16.2.1 hC16.2.2 hpc8e8
    (by simp only [opsReady, execOpPure, fastOpReady, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, hswL, trivial, trivial⟩)
  obtain ⟨e1, he1eq⟩ : ∃ x,
    x = execOpsPure [.srli .x15 .x7 30, .slli .x13 .x5 2, .or_ .x15 .x15 .x13] sL := ⟨_, rfl⟩
  obtain ⟨e2, he2eq⟩ : ∃ x, x = execOpsPure [.sw .x15 .x10 0#32, .add .x1 .x0 .x27] e1 := ⟨_, rfl⟩
  have hspE : execOpsPure [.srli .x15 .x7 30, .slli .x13 .x5 2, .or_ .x15 .x15 .x13,
      .sw .x15 .x10 0#32, .add .x1 .x0 .x27] sL = e2 := by
    rw [show ([.srli .x15 .x7 30, .slli .x13 .x5 2, .or_ .x15 .x15 .x13,
        .sw .x15 .x10 0#32, .add .x1 .x0 .x27] : List FastOp) =
      [.srli .x15 .x7 30, .slli .x13 .x5 2, .or_ .x15 .x15 .x13] ++
      [.sw .x15 .x10 0#32, .add .x1 .x0 .x27] from rfl,
      execOpsPure_append, ← he1eq, ← he2eq]
  let topW := (sL.getR .x7 >>> 30) ||| (sL.getR .x5 <<< 2)
  have he1 : e1.getR .x15 = topW ∧ (∀ r, r ≠ .x15 → r ≠ .x13 → e1.getR r = sL.getR r) ∧
      e1.mem = sL.mem ∧ e1.f0 = fs.f0 ∧ e1.f1 = fs.f1 ∧ e1.f2 = fs.f2 ∧ e1.f3 = fs.f3 := by
    rw [he1eq]; dsimp only [execOpsPure, execOpPure]
    refine ⟨by simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte]; rfl,
      fun r ha hb => by rw [getR_setR_ne _ _ _ _ (Ne.symm ha), getR_setR_ne _ _ _ _ (Ne.symm hb),
        getR_setR_ne _ _ _ _ (Ne.symm ha)],
      by simp [mem_setR], by simp [f0_setR, hf0L], by simp [f1_setR, hf1L],
      by simp [f2_setR, hf2L], by simp [f3_setR, hf3L]⟩
  have hidxL : (e1.getR .x10 + 0#32).extractLsb' 2 10 = BitVec.ofNat 10 (dstW + lim) := by
    rw [he1.2.1 .x10 (by decide) (by decide), hx10L]
    simpa using extractWordIdx_add (dstW + lim) 0 (by omega)
  obtain ⟨sE, hsEeq⟩ : ∃ x, x = { e2 with pc := 0x000008f6#32 } := ⟨_, rfl⟩
  have hEpi' : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x8e8 5)) sL sE := by
    rw [hsEeq, ← hspE]; exact hEpi
  have hRet :=
    sg_ctrl_step cid 14 (by decide) 0x8f6 (.jalr .x0 .x1 0#32) 2 sE rfl rfl (by rw [hsEeq]) trivial
  obtain ⟨fs', hfs'eq⟩ : ∃ x, x = execFastOp cid {} (.jalr .x0 .x1 0#32) 2 sE := ⟨_, rfl⟩
  replace hRet := hfs'eq ▸ hRet
  have hfs'R : ∀ r, r ≠ .x1 → r ≠ .x15 → r ≠ .x13 → fs'.getR r = sL.getR r := fun r h1 h15 h13 => by
    rw [hfs'eq]; dsimp only [execFastOp]; rw [getR_with_pc, core1_getR_setR_ite]
    by_cases h0 : r = .x0; subst h0; rfl
    simp only [h0, ↓reduceIte]
    rw [hsEeq, getR_with_pc, he2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_ne _ _ _ _ (Ne.symm h1), getR_writeMem, he1.2.1 r h15 h13]
  have hfs'pc : fs'.pc = retPc := by
    rw [hfs'eq]
    dsimp only [execFastOp]
    rw [hsEeq, getR_with_pc, he2eq]
    dsimp only [execOpsPure, execOpPure]
    rw [getR_setR_same _ _ _ (by decide), getR_writeMem, getR_writeMem, core1_getR_x0,
      BitVec.zero_add,
      he1.2.1 .x27 (by decide) (by decide), hx27L, BitVec.add_zero, hretAl]
  have hfs'm : fs'.mem = (sL.writeMem (BitVec.ofNat 10 (dstW + lim)) topW).mem := by
    rw [hfs'eq]; dsimp only [execFastOp]; rw [mem_with_pc, mem_setR, hsEeq, mem_with_pc, he2eq]
    dsimp only [execOpsPure, execOpPure]; rw [mem_setR, hidxL, he1.1]
    funext a; rw [core1_mem_writeMem_ite, core1_mem_writeMem_ite, he1.2.2.1]
  have hFinalVal : memSignedVal fs' dstW (lim + 1) =
      (u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)) / 2 ^ 30 := by
    let S := u * memSignedVal fs 990 (lim + 1) + v * memSignedVal fs 972 (lim + 1)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hSumL
    have hSdiv : S / 2 ^ 30 = memUnsignedVal sL dstW lim +
        2 ^ (32 * lim) * (((sL.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * (sL.getR .x5).toInt) := by
      have hpowA : (2 : Int) ^ (32 * lim + 30) = 2 ^ 30 * 2 ^ (32 * lim) := by
        rw [Int.pow_add]; grind
      have hpowB : (2 : Int) ^ (32 * (lim + 1)) = 2 ^ 30 * (2 ^ (32 * lim) * 4) := by
        rw [show (4 : Int) = 2 ^ 2 by decide, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
      have hSeq : S = low30 + 2 ^ 30 * (memUnsignedVal sL dstW lim +
          2 ^ (32 * lim) * (((sL.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * (sL.getR .x5).toInt)) := by
        dsimp only [S]; rw [← hSumL, hpowA, hpowB]; grind
      rw [hSeq, Int.add_mul_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt hlow30.1 hlow30.2,
        Int.zero_add]
    have hpreEq : memUnsignedVal fs' dstW lim = memUnsignedVal sL dstW lim :=
      memUnsignedVal_congr lim fun k hk => by
        rw [hfs'm, core1_mem_writeMem_ite]
        have hne : BitVec.ofNat 10 (dstW + k) ≠ BitVec.ofNat 10 (dstW + lim) := by
          intro heq; have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024),
            Nat.mod_eq_of_lt (by omega : dstW + lim < 1024)] at this; omega
        simp only [hne, ↓reduceIte]
    have htopEq : fs'.mem (BitVec.ofNat 10 (dstW + lim)) = topW := by
      rw [hfs'm, core1_mem_writeMem_ite]; simp only [↓reduceIte]
    have htopMod : (2 : Int) ^ 32 ∣ (topW.toInt - (((sL.getR .x7).toNat / 2 ^ 30 : Nat) +
      4 * (sL.getR .x5).toInt)) := by
      have hp := bv32_pack_sr30_sl2 (sL.getR .x7) (sL.getR .x5)
      have ht1 : (2 : Int) ^ 32 ∣ (topW.toInt - (topW.toNat : Int)) := by
        rw [BitVec.toInt_eq_toNat_cond]; split
        · exact ⟨0, by omega⟩
        · exact ⟨-1, by omega⟩
      have ht2 : (2 : Int) ^ 32 ∣ (((sL.getR .x5).toNat : Int) - (sL.getR .x5).toInt) := by
        rw [BitVec.toInt_eq_toNat_cond]; split
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
      have ht3 : (topW.toNat : Int) - (((sL.getR .x7).toNat / 2 ^ 30 : Nat) +
        4 * ((sL.getR .x5).toNat : Int)) =
          -(2 ^ 32 * ((sL.getR .x5).toNat / 2 ^ 30 : Nat)) := by
        have h1 : (topW.toNat : Int) =
          ((sL.getR .x7).toNat / 2 ^ 30 : Nat) + 4 * ((sL.getR .x5).toNat % 2 ^ 30 : Nat) := by
          dsimp only [topW]; rw [hp]; omega
        omega
      rcases ht1 with ⟨q1, hq1⟩; rcases ht2 with ⟨q2, hq2⟩
      exact ⟨q1 + 4 * q2 - ((sL.getR .x5).toNat / 2 ^ 30 : Nat), by grind⟩
    have hModAll : (2 : Int) ^ (32 * (lim + 1)) ∣ (memSignedVal fs' dstW (lim + 1) - S / 2 ^ 30) :=
      by
      rw [memSignedVal_eq_prefix, hpreEq, htopEq, hSdiv]
      rcases htopMod with ⟨q, hq⟩
      have hpow : (2 : Int) ^ (32 * (lim + 1)) = 2 ^ (32 * lim) * 2 ^ 32 := by
        rw [← Int.pow_add]; congr 1
      exact ⟨q, by rw [hpow]; grind⟩
    have hrng := memSignedVal_range fs' dstW lim
    rcases hModAll with ⟨q, hq⟩
    have hpow : (2 : Int) ^ (32 * (lim + 1)) = 2 * 2 ^ (32 * (lim + 1) - 1) := by
      rw [show 32 * (lim + 1) = (32 * (lim + 1) - 1) + 1 by omega, Int.pow_succ]; grind
    have hdiff : iabs (memSignedVal fs' dstW (lim + 1) - S / 2 ^ 30) < 2 ^ (32 * (lim + 1)) := by
      rw [hpow]; unfold iabs at houtB ⊢; omega
    have hq0 : q = 0 := by
      rw [hq] at hdiff
      by_cases hqp : 1 ≤ q
      · have :=
          Int.mul_le_mul_of_nonneg_left hqp (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
          2) (32 * (lim + 1))))
        unfold iabs at hdiff; omega
      · by_cases hqn : q ≤ -1
        · have :=
            Int.mul_le_mul_of_nonneg_left hqn (Int.le_of_lt (int_pow_pos (by decide : (0 : Int) <
            2) (32 * (lim + 1))))
          unfold iabs at hdiff; omega
        · omega
    rw [hq0, Int.mul_zero] at hq; omega
  refine ⟨fs', hEpi'.trans hRet, hfs'pc, hFinalVal, ?_,
    (hfs'R .x2 (by decide) (by decide) (by decide)).trans hx2L,
    (hfs'R .x8 (by decide) (by decide) (by decide)).trans hx8L,
    (hfs'R .x9 (by decide) (by decide) (by decide)).trans hx9L,
    (hfs'R .x26 (by decide) (by decide) (by decide)).trans hx26L,
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f0_with_pc, f0_setR, hsEeq, f0_with_pc, he2eq]
       dsimp only [execOpsPure, execOpPure]; simp [f0_setR, f0_writeMem, he1.2.2.2.1],
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f1_with_pc, f1_setR, hsEeq, f1_with_pc, he2eq]
       dsimp only [execOpsPure, execOpPure]; simp [f1_setR, f1_writeMem, he1.2.2.2.2.1],
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f2_with_pc, f2_setR, hsEeq, f2_with_pc, he2eq]
       dsimp only [execOpsPure, execOpPure]; simp [f2_setR, f2_writeMem, he1.2.2.2.2.2.1],
    by rw [hfs'eq]; dsimp only [execFastOp]; rw [f3_with_pc, f3_setR, hsEeq, f3_with_pc, he2eq]
       dsimp only [execOpsPure, execOpPure]; simp [f3_setR, f3_writeMem, he1.2.2.2.2.2.2]⟩
  intro a ha
  rw [hfs'm, core1_mem_writeMem_ite]
  have hne : a ≠ BitVec.ofNat 10 (dstW + lim) := by
    intro heq; rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
  simp only [hne, ↓reduceIte]
  exact hFmL a (by omega)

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
    intro k; induction k with
    | zero => intro _; exact ⟨s0, Core1Pure.refl cid s0, hInv0⟩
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
    dsimp only [sgUpdateFgPcs]; rw [← List.append_assoc]
  exact ⟨fs', hPcsEq ▸ ((hPro.trans hLoop).trans hEpi), hRest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
