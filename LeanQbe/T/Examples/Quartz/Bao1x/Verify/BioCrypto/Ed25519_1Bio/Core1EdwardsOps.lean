/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsOpsA

/-!
# Assembly-Level `ext_madd` & `DBL` Verification (`Ed25519_1Bio.Core1EdwardsOps`)

Certifies all Edwards comb instruction blocks/control ops of `ed25519_1core.bin` (`0x43a..0x614`)
in a single `decide +kernel` check, certifies `.rodata` memory reads (`const_L`, `comb_table_0`,
`comb_table_1`), and verifies:
- `core1_ext_madd_spec` (`0x43a..0x4e6`, both `c = 1` / `want_t = 768` and `c = 0` / `want_t = 0`),
- `core1_ed_dbl_spec` (`0x592..0x5e2`, 4S + 4M twisted-Edwards doubling).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (edZMul)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

private def extMaddP1Pcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++ [0x0000048e#32] ++ feSubPcs ++
  [0x00000490#32, 0x00000492#32] ++ feAddPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x494 2) ++ [0x00000498#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x49a 2) ++ [0x0000049e#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2) ++ [0x000004a4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2) ++ [0x000004aa#32] ++ feDblPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4ac 3) ++ [0x000004b2#32] ++ feAddPcs ++
  [0x000004b4#32, 0x000004b6#32] ++ feSubPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4b8 3) ++ [0x000004be#32] ++ feSubPcs ++
  [0x000004c0#32, 0x000004c2#32] ++ feAddPcs

private def extMaddP2Pcs (wantT : Bool) : List (BitVec 32) :=
  [0x000004c4#32, 0x000004c6#32] ++
  (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x000004ce#32] ++
    feMulPcs else []) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4d0 2) ++ [0x000004d4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4d6 2) ++ [0x000004da#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4dc 3) ++ [0x000004e2#32] ++ feMulPcs ++
  [0x000004e4#32, 0x000004e6#32]

local syntax "fstep" : tactic
local macro_rules
  | `(tactic| fstep) =>
    `(tactic| (
      try dsimp only [execFastOp]
      simp only [execOpsPure, execOpPure, ↓getR_with_pc, ↓mem_with_pc,
        ↓f0_with_pc, ↓f1_with_pc, ↓f2_with_pc, ↓f3_with_pc, core1_getR_setR_ite,
        core1_getR_x0, getR_setFifo, mem_setR, mem_setFifo,
        f0_setR, f1_setR, f2_setR, f3_setR,
        f0_setFifo_1, f1_setFifo_1, f2_setFifo_1, f3_setFifo_1, getFifo_1,
        BitVec.zero_add, eq_self, reduceCtorEq, ↓reduceIte, ite_true, ite_false]))

private theorem feAdd_mod_eq (a b : Nat) : feAdd (a % p25519) (b % p25519) = feAdd a b := by
  simp only [feAdd, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem feSub_mod_eq (a b : Nat) : feSub (a % p25519) (b % p25519) = feSub a b := by
  have hle : b % p25519 ≤ p25519 := Nat.le_of_lt (Nat.mod_lt b p25519_pos)
  simp only [feSub, Nat.mod_mod, Nat.add_sub_assoc hle, Nat.mod_add_mod]

private theorem feMul_mod_left (a b : Nat) : feMul (a % p25519) b = feMul a b := by
  simp only [feMul, Nat.mod_mul_mod]

private theorem feSqr_mod_eq (a : Nat) : feSqr (a % p25519) = feSqr a := by
  simp only [feSqr, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem mv_slot {s' s : FastState} {w d : Nat}
    (hm : ∀ a : BitVec 10, a.toNat < d ∨ d + 8 ≤ a.toNat → s'.mem a = s.mem a)
    (hw : w + 8 ≤ 1024 := by decide) (hdisj : w + 8 ≤ d ∨ d + 8 ≤ w := by omega) :
    memVal8 s' w = memVal8 s w :=
  @memVal8_frame s' s w d (d + 8) hw hdisj hm

private theorem mv_mul {s' s : FastState} {w d : Nat}
    (hm : ∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
      (a.toNat < d ∨ d + 8 ≤ a.toNat) → s'.mem a = s.mem a)
    (hw : w + 8 ≤ 1024 := by decide) (h1 : w + 8 ≤ 972 ∨ 984 ≤ w := by omega)
    (h2 : w + 8 ≤ d ∨ d + 8 ≤ w := by omega) :
    memVal8 s' w = memVal8 s w :=
  memVal8_keep_mul hw h1 h2 hm

private theorem opsReady_of_isAlu (img : Nat) (ops : List FastOp) (fs : FastState)
    (h : ops.all FastOp.isAlu = true) : opsReady img ops fs :=
  opsReady_of_alu img ops fs (by
    rw [List.all_eq_true] at h ⊢
    intro op hop
    have := h op hop
    cases op <;> first | rfl | exact this)

private theorem ed_step_blk_addsub (cid : CoreId) (isSub : Bool)
    (blkIdx ctrlIdx off n callOff : Nat) {ops : List FastOp}
    (hbIdx : blkIdx < core1EdBlockSpecs.length)
    (hBlk : core1EdBlockSpecs[blkIdx] = (off, n, callOff, ops))
    (imm retPc : BitVec 32) (s : FastState) (dW s1W s2W : Nat)
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hOpsR : (execOpsPure ops s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execOpsPure ops s).getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      (execOpsPure ops s).getR .x11 = BitVec.ofNat 32 (4 * s1W) ∧
      (execOpsPure ops s).getR .x12 = BitVec.ofNat 32 (4 * s2W))
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 =
      if isSub then 0x00000074#32 else 0x00000008#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 966 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide)
    (hs1Lo : 1 ≤ s1W := by decide) (hs1Hi : s1W + 8 ≤ 1024 := by decide)
    (hs2Lo : 1 ≤ s2W := by decide) (hs2Hi : s2W + 8 ≤ 1024 := by decide)
    (hc1 : SlotCompat dW s1W := by exact core1_fe_slot_compat _ _ (by omega))
    (hc2 : SlotCompat dW s2W := by exact core1_fe_slot_compat _ _ (by omega))
    (hAlu : ops.all FastOp.isAlu = true := by rfl)
    (hOpsMem : (execOpsPure ops s).mem = s.mem := by fstep)
    (hOpsF : FifosEq (execOpsPure ops s) s := by exact ⟨by fstep, by fstep, by fstep, by fstep⟩) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n) ++
        ([BitVec.ofNat 32 callOff] ++ if isSub then feSubPcs else feAddPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 =
        (match isSub with
         | true => feSub (memVal8 s s1W) (memVal8 s s2W)
         | false => feAdd (memVal8 s s1W) (memVal8 s s2W)) ∧
      (∀ a : BitVec 10, a.toNat < dW ∨ dW + 8 ≤ a.toNat → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      s'.getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      s'.getR .x11 = BitVec.ofNat 32 (4 * s1W) ∧
      s'.getR .x12 = BitVec.ofNat 32 (4 * s2W) ∧ FifosEq s' s := by
  have hC := cert_ed_blk blkIdx hbIdx off n callOff ops hBlk
  have hA := Core1Pure.of_straight cid _ off callOff _ s hC.1 hC.2.1 hC.2.2 hpc
    (opsReady_of_isAlu _ _ s hAlu)
  obtain ⟨t, ht⟩ : ∃ x, x = execOpsPure ops s := ⟨_, rfl⟩
  rw [← ht] at hOpsMem hOpsF hOpsR
  replace hA := hA.castPost' (by rw [← ht])
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hCallee ⊢
    have ⟨s', hB, hpc', hv, hfm, hx2, hx10, hx11, hx12, hf0, hf1, hf2, hf3⟩ :=
      ed_call_fe_add cid ctrlIdx hcIdx callOff imm retPc { t with pc := BitVec.ofNat 32 callOff }
        dW s1W s2W hCtrl hCallee hRet hRetAl hdLo hdHi hs1Lo hs1Hi hs2Lo hs2Hi hc1 hc2 rfl
        hOpsR.2.1 hOpsR.2.2.1 hOpsR.2.2.2
    exact ⟨s', hA.trans hB, hpc',
      by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hOpsMem] using hv,
      fun a ha => (hfm a ha).trans (by rw [mem_with_pc, hOpsMem]),
      hx2.trans hOpsR.1, hx10.trans hOpsR.2.1, hx11.trans hOpsR.2.2.1, hx12.trans hOpsR.2.2.2,
      FifosEq.trans ⟨hf0, hf1, hf2, hf3⟩ hOpsF⟩
  · simp only [↓reduceIte] at hCallee ⊢
    have ⟨s', hB, hpc', hv, hfm, hx2, hx10, hx11, hx12, hf0, hf1, hf2, hf3⟩ :=
      ed_call_fe_sub cid ctrlIdx hcIdx callOff imm retPc { t with pc := BitVec.ofNat 32 callOff }
        dW s1W s2W hCtrl hCallee hRet hRetAl hdLo hdHi hs1Lo hs1Hi hs2Lo hs2Hi hc1 hc2 rfl
        hOpsR.2.1 hOpsR.2.2.1 hOpsR.2.2.2
    exact ⟨s', hA.trans hB, hpc',
      by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hOpsMem] using hv,
      fun a ha => (hfm a ha).trans (by rw [mem_with_pc, hOpsMem]),
      hx2.trans hOpsR.1, hx10.trans hOpsR.2.1, hx11.trans hOpsR.2.2.1, hx12.trans hOpsR.2.2.2,
      FifosEq.trans ⟨hf0, hf1, hf2, hf3⟩ hOpsF⟩

private theorem ed_step_op_addsub (cid : CoreId) (isSub : Bool)
    (opIdx ctrlIdx opOff callOff : Nat) (op : FastOp)
    (imm retPc : BitVec 32) (s : FastState) (dW s1W s2W : Nat)
    (hpc : s.pc = BitVec.ofNat 32 opOff)
    (hOpR : (execFastOp cid {} op 2 s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execFastOp cid {} op 2 s).getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      (execFastOp cid {} op 2 s).getR .x11 = BitVec.ofNat 32 (4 * s1W) ∧
      (execFastOp cid {} op 2 s).getR .x12 = BitVec.ofNat 32 (4 * s2W))
    (hoIdx : opIdx < core1EdCtrlSpecs.length := by decide)
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hOp : core1EdCtrlSpecs[opIdx] = (opOff, op, 2) := by rfl)
    (hCF : op.isClockFree = true := by rfl)
    (hRdy : fastOpReady ed25519_1core.imageBytes op s := by trivial)
    (hOpPc : ∀ s0 : FastState, s0.pc = BitVec.ofNat 32 opOff →
      (execFastOp cid {} op 2 s0).pc = BitVec.ofNat 32 callOff := by
        intro s0 hs0
        dsimp only [execFastOp]
        rw [hs0]
        decide)
    (hOpMem : (execFastOp cid {} op 2 s).mem = s.mem := by fstep)
    (hOpF : FifosEq (execFastOp cid {} op 2 s) s := by
      exact ⟨by fstep, by fstep, by fstep, by fstep⟩)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 =
      if isSub then 0x00000074#32 else 0x00000008#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 966 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide)
    (hs1Lo : 1 ≤ s1W := by decide) (hs1Hi : s1W + 8 ≤ 1024 := by decide)
    (hs2Lo : 1 ≤ s2W := by decide) (hs2Hi : s2W + 8 ≤ 1024 := by decide)
    (hc1 : SlotCompat dW s1W := by exact core1_fe_slot_compat _ _ (by omega))
    (hc2 : SlotCompat dW s2W := by exact core1_fe_slot_compat _ _ (by omega)) :
    ∃ s', Core1Pure cid ([BitVec.ofNat 32 opOff] ++
        ([BitVec.ofNat 32 callOff] ++ if isSub then feSubPcs else feAddPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 =
        (match isSub with
         | true => feSub (memVal8 s s1W) (memVal8 s s2W)
         | false => feAdd (memVal8 s s1W) (memVal8 s s2W)) ∧
      (∀ a : BitVec 10, a.toNat < dW ∨ dW + 8 ≤ a.toNat → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ FifosEq s' s := by
  have hA := core1_single_op_step cid opIdx hoIdx opOff op 2 s hOp hpc hCF hRdy
  have hOpPc' := hOpPc s hpc
  obtain ⟨t, ht⟩ : ∃ x, x = execFastOp cid {} op 2 s := ⟨_, rfl⟩
  rw [← ht] at hOpPc' hOpMem hOpF hOpR
  replace hA := hA.castPost' (by rw [← ht])
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hCallee ⊢
    have ⟨s', hB, hpc', hv, hfm, hx2, _, _, _, hf0, hf1, hf2, hf3⟩ :=
      ed_call_fe_add cid ctrlIdx hcIdx callOff imm retPc t dW s1W s2W hCtrl hCallee hRet hRetAl
        hdLo hdHi hs1Lo hs1Hi hs2Lo hs2Hi hc1 hc2 hOpPc' hOpR.2.1 hOpR.2.2.1 hOpR.2.2.2
    exact ⟨s', hA.trans hB, hpc',
      by simpa only [memVal8_eq_of_mem_eq hOpMem] using hv,
      fun a ha => (hfm a ha).trans (congrFun hOpMem a), hx2.trans hOpR.1,
      FifosEq.trans ⟨hf0, hf1, hf2, hf3⟩ hOpF⟩
  · simp only [↓reduceIte] at hCallee ⊢
    have ⟨s', hB, hpc', hv, hfm, hx2, _, _, _, hf0, hf1, hf2, hf3⟩ :=
      ed_call_fe_sub cid ctrlIdx hcIdx callOff imm retPc t dW s1W s2W hCtrl hCallee hRet hRetAl
        hdLo hdHi hs1Lo hs1Hi hs2Lo hs2Hi hc1 hc2 hOpPc' hOpR.2.1 hOpR.2.2.1 hOpR.2.2.2
    exact ⟨s', hA.trans hB, hpc',
      by simpa only [memVal8_eq_of_mem_eq hOpMem] using hv,
      fun a ha => (hfm a ha).trans (congrFun hOpMem a), hx2.trans hOpR.1,
      FifosEq.trans ⟨hf0, hf1, hf2, hf3⟩ hOpF⟩

private theorem ed_step_blk_mul_pop1 (cid : CoreId)
    (blkIdx ctrlIdx off n callOff : Nat) {ops : List FastOp}
    (hbIdx : blkIdx < core1EdBlockSpecs.length)
    (hBlk : core1EdBlockSpecs[blkIdx] = (off, n, callOff, ops))
    (imm retPc : BitVec 32) (s : FastState) (dW bW : Nat) (restF1 : List (BitVec 32))
    (hbHi : bW + 8 ≤ 1024) (hbDisj : 984 ≤ bW ∨ bW + 8 ≤ 972)
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hf1 : s.f1.entries = BitVec.ofNat 32 (4 * bW) :: restF1)
    (hf2 : s.f2.entries = [])
    (hRdy : opsReady ed25519_1core.imageBytes ops s)
    (hOpsR : (execOpsPure ops s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execOpsPure ops s).getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      (execOpsPure ops s).getR .x12 = BitVec.ofNat 32 (4 * bW))
    (hOpsF1 : (execOpsPure ops s).f1.entries = restF1)
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 = 0x000000ea#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 984 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide)
    (hOpsMem : (execOpsPure ops s).mem = s.mem := by fstep)
    (hOpsF023 : (execOpsPure ops s).f0 = s.f0 ∧ (execOpsPure ops s).f2 = s.f2 ∧
      (execOpsPure ops s).f3 = s.f3 := by exact ⟨by fstep, by fstep, by fstep⟩) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n) ++
        ([BitVec.ofNat 32 callOff] ++ feMulIpPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 = feMul (memVal8 s dW) (memVal8 s bW) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dW ∨ dW + 8 ≤ a.toNat) → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      s'.f0 = s.f0 ∧ s'.f1.entries = restF1 ∧ s'.f2.entries = [] ∧ s'.f3 = s.f3 := by
  have _ := hf1
  have hC := cert_ed_blk blkIdx hbIdx off n callOff ops hBlk
  have hA := Core1Pure.of_straight cid _ off callOff _ s hC.1 hC.2.1 hC.2.2 hpc hRdy
  obtain ⟨t, ht⟩ : ∃ x, x = execOpsPure ops s := ⟨_, rfl⟩
  rw [← ht] at hOpsMem hOpsF1 hOpsF023 hOpsR
  replace hA := hA.castPost' (by rw [← ht])
  have ⟨s', hB, hpc', hv, hfm, hx2, _, hf0, hf1', hf2', hf3⟩ :=
    ed_call_fe_mul_ip cid ctrlIdx hcIdx callOff imm retPc { t with pc := BitVec.ofNat 32 callOff }
      dW bW hCtrl hCallee hRet hRetAl hdLo hdHi hbHi hbDisj rfl
      hOpsR.1 hOpsR.2.1 hOpsR.2.2 (by rw [f2_with_pc, hOpsF023.2.1, hf2])
  exact ⟨s', hA.trans hB, hpc',
    by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hOpsMem] using hv,
    fun a h1 h2 => (hfm a h1 h2).trans (by rw [mem_with_pc, hOpsMem]),
    hx2, hf0.trans hOpsF023.1, by rw [hf1', f1_with_pc, hOpsF1], hf2', hf3.trans hOpsF023.2.2⟩

private theorem ed_step_blk_mul (cid : CoreId)
    (blkIdx ctrlIdx off n callOff : Nat) {ops : List FastOp}
    (hbIdx : blkIdx < core1EdBlockSpecs.length)
    (hBlk : core1EdBlockSpecs[blkIdx] = (off, n, callOff, ops))
    (imm retPc : BitVec 32) (s : FastState) (dW aW bW : Nat)
    (hpc : s.pc = BitVec.ofNat 32 off) (hf2 : s.f2.entries = [])
    (hOpsR : (execOpsPure ops s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execOpsPure ops s).getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      (execOpsPure ops s).getR .x11 = BitVec.ofNat 32 (4 * aW) ∧
      (execOpsPure ops s).getR .x12 = BitVec.ofNat 32 (4 * bW))
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 = 0x000000ec#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 984 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide)
    (haHi : aW + 8 ≤ 1024 := by decide) (hbHi : bW + 8 ≤ 1024 := by decide)
    (haDisj : 984 ≤ aW ∨ aW + 8 ≤ 972 := by decide)
    (hbDisj : 984 ≤ bW ∨ bW + 8 ≤ 972 := by decide)
    (hAlu : ops.all FastOp.isAlu = true := by rfl)
    (hOpsMem : (execOpsPure ops s).mem = s.mem := by fstep)
    (hOpsF : FifosEq (execOpsPure ops s) s := by exact ⟨by fstep, by fstep, by fstep, by fstep⟩) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n) ++
        ([BitVec.ofNat 32 callOff] ++ feMulPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 = feMul (memVal8 s aW) (memVal8 s bW) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dW ∨ dW + 8 ≤ a.toNat) → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ F013Eq s' s ∧ s'.f2.entries = [] := by
  have hC := cert_ed_blk blkIdx hbIdx off n callOff ops hBlk
  have hA := Core1Pure.of_straight cid _ off callOff _ s hC.1 hC.2.1 hC.2.2 hpc
    (opsReady_of_isAlu _ _ s hAlu)
  obtain ⟨t, ht⟩ : ∃ x, x = execOpsPure ops s := ⟨_, rfl⟩
  rw [← ht] at hOpsMem hOpsF hOpsR
  replace hA := hA.castPost' (by rw [← ht])
  have ⟨s', hB, hpc', hv, hfm, hx2, _, hf0, hf1, hf2', hf3⟩ :=
    ed_call_fe_mul cid ctrlIdx hcIdx callOff imm retPc { t with pc := BitVec.ofNat 32 callOff }
      dW aW bW hCtrl hCallee hRet hRetAl hdLo hdHi haHi haDisj hbHi hbDisj rfl
      hOpsR.1 hOpsR.2.1 hOpsR.2.2.1 hOpsR.2.2.2 (by rw [f2_with_pc, hOpsF.2.2.1, hf2])
  exact ⟨s', hA.trans hB, hpc',
    by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hOpsMem] using hv,
    fun a h1 h2 => (hfm a h1 h2).trans (by rw [mem_with_pc, hOpsMem]),
    hx2, F013Eq.trans ⟨hf0, hf1, hf3⟩ hOpsF.f013, hf2'⟩

private theorem ed_step_blk_mul_ip (cid : CoreId)
    (blkIdx ctrlIdx off n callOff : Nat) {ops : List FastOp}
    (hbIdx : blkIdx < core1EdBlockSpecs.length)
    (hBlk : core1EdBlockSpecs[blkIdx] = (off, n, callOff, ops))
    (imm retPc : BitVec 32) (s : FastState) (dW bW : Nat)
    (hpc : s.pc = BitVec.ofNat 32 off) (hf2 : s.f2.entries = [])
    (hOpsR : (execOpsPure ops s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execOpsPure ops s).getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      (execOpsPure ops s).getR .x12 = BitVec.ofNat 32 (4 * bW))
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 = 0x000000ea#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 984 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide)
    (hbHi : bW + 8 ≤ 1024 := by decide) (hbDisj : 984 ≤ bW ∨ bW + 8 ≤ 972 := by decide)
    (hAlu : ops.all FastOp.isAlu = true := by rfl)
    (hOpsMem : (execOpsPure ops s).mem = s.mem := by fstep)
    (hOpsF : FifosEq (execOpsPure ops s) s := by exact ⟨by fstep, by fstep, by fstep, by fstep⟩) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n) ++
        ([BitVec.ofNat 32 callOff] ++ feMulIpPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 = feMul (memVal8 s dW) (memVal8 s bW) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dW ∨ dW + 8 ≤ a.toNat) → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ F013Eq s' s ∧ s'.f2.entries = [] := by
  have hC := cert_ed_blk blkIdx hbIdx off n callOff ops hBlk
  have hA := Core1Pure.of_straight cid _ off callOff _ s hC.1 hC.2.1 hC.2.2 hpc
    (opsReady_of_isAlu _ _ s hAlu)
  obtain ⟨t, ht⟩ : ∃ x, x = execOpsPure ops s := ⟨_, rfl⟩
  rw [← ht] at hOpsMem hOpsF hOpsR
  replace hA := hA.castPost' (by rw [← ht])
  have ⟨s', hB, hpc', hv, hfm, hx2, _, hf0, hf1, hf2', hf3⟩ :=
    ed_call_fe_mul_ip cid ctrlIdx hcIdx callOff imm retPc { t with pc := BitVec.ofNat 32 callOff }
      dW bW hCtrl hCallee hRet hRetAl hdLo hdHi hbHi hbDisj rfl
      hOpsR.1 hOpsR.2.1 hOpsR.2.2 (by rw [f2_with_pc, hOpsF.2.2.1, hf2])
  exact ⟨s', hA.trans hB, hpc',
    by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hOpsMem] using hv,
    fun a h1 h2 => (hfm a h1 h2).trans (by rw [mem_with_pc, hOpsMem]),
    hx2, F013Eq.trans ⟨hf0, hf1, hf3⟩ hOpsF.f013, hf2'⟩

private theorem ed_step_op_sqr (cid : CoreId)
    (opIdx ctrlIdx opOff callOff : Nat) (op : FastOp)
    (imm retPc : BitVec 32) (s : FastState) (dW : Nat)
    (hpc : s.pc = BitVec.ofNat 32 opOff) (hf2 : s.f2.entries = [])
    (hOpR : (execFastOp cid {} op 2 s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execFastOp cid {} op 2 s).getR .x10 = BitVec.ofNat 32 (4 * dW))
    (hoIdx : opIdx < core1EdCtrlSpecs.length := by decide)
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hOp : core1EdCtrlSpecs[opIdx] = (opOff, op, 2) := by rfl)
    (hCF : op.isClockFree = true := by rfl)
    (hRdy : fastOpReady ed25519_1core.imageBytes op s := by trivial)
    (hOpPc : ∀ s0 : FastState, s0.pc = BitVec.ofNat 32 opOff →
      (execFastOp cid {} op 2 s0).pc = BitVec.ofNat 32 callOff := by
        intro s0 hs0
        dsimp only [execFastOp]
        rw [hs0]
        decide)
    (hOpMem : (execFastOp cid {} op 2 s).mem = s.mem := by fstep)
    (hOpF : FifosEq (execFastOp cid {} op 2 s) s := by
      exact ⟨by fstep, by fstep, by fstep, by fstep⟩)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 = 0x000000e8#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 984 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide) :
    ∃ s', Core1Pure cid ([BitVec.ofNat 32 opOff] ++
        ([BitVec.ofNat 32 callOff] ++ feSqrPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 = feSqr (memVal8 s dW) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dW ∨ dW + 8 ≤ a.toNat) → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      s'.getR .x10 = BitVec.ofNat 32 (4 * dW) ∧ F013Eq s' s ∧ s'.f2.entries = [] := by
  have hA := core1_single_op_step cid opIdx hoIdx opOff op 2 s hOp hpc hCF hRdy
  have hOpPc' := hOpPc s hpc
  obtain ⟨t, ht⟩ : ∃ x, x = execFastOp cid {} op 2 s := ⟨_, rfl⟩
  rw [← ht] at hOpPc' hOpMem hOpF hOpR
  replace hA := hA.castPost' (by rw [← ht])
  have ⟨s', hB, hpc', hv, hfm, hx2, hx10, hf0, hf1, hf2', hf3⟩ :=
    ed_call_fe_sqr cid ctrlIdx hcIdx callOff imm retPc t dW hCtrl hCallee hRet hRetAl
      hdLo hdHi hOpPc' hOpR.1 hOpR.2 (hOpF.2.2.1 ▸ hf2)
  exact ⟨s', hA.trans hB, hpc',
    by simpa only [memVal8_eq_of_mem_eq hOpMem] using hv,
    fun a h1 h2 => (hfm a h1 h2).trans (congrFun hOpMem a),
    hx2, hx10, F013Eq.trans ⟨hf0, hf1, hf3⟩ hOpF.f013, hf2'⟩

private theorem ed_step_blk_dbl (cid : CoreId)
    (blkIdx ctrlIdx off n callOff : Nat) {ops : List FastOp}
    (hbIdx : blkIdx < core1EdBlockSpecs.length)
    (hBlk : core1EdBlockSpecs[blkIdx] = (off, n, callOff, ops))
    (imm retPc : BitVec 32) (s : FastState) (dW : Nat)
    (hpc : s.pc = BitVec.ofNat 32 off)
    (hOpsR : (execOpsPure ops s).getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (execOpsPure ops s).getR .x10 = BitVec.ofNat 32 (4 * dW) ∧
      (execOpsPure ops s).getR .x11 = BitVec.ofNat 32 (4 * dW))
    (hcIdx : ctrlIdx < core1EdCtrlSpecs.length := by decide)
    (hCtrl : core1EdCtrlSpecs[ctrlIdx] = (callOff, .jal .x1 imm, 2) := by rfl)
    (hCallee : (BitVec.ofNat 32 callOff + imm) &&& ~~~1#32 = 0x00000006#32 := by decide)
    (hRet : (BitVec.ofNat 32 callOff + 2#32) &&& ~~~1#32 = retPc := by decide)
    (hRetAl : retPc &&& ~~~1#32 = retPc := by decide)
    (hdLo : 966 ≤ dW := by decide) (hdHi : dW + 8 ≤ 1024 := by decide)
    (hAlu : ops.all FastOp.isAlu = true := by rfl)
    (hOpsMem : (execOpsPure ops s).mem = s.mem := by fstep)
    (hOpsF : FifosEq (execOpsPure ops s) s := by exact ⟨by fstep, by fstep, by fstep, by fstep⟩) :
    ∃ s', Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n) ++
        ([BitVec.ofNat 32 callOff] ++ feDblPcs)) s s' ∧
      s'.pc = retPc ∧
      memVal8 s' dW % p25519 = feAdd (memVal8 s dW) (memVal8 s dW) ∧
      (∀ a : BitVec 10, a.toNat < dW ∨ dW + 8 ≤ a.toNat → s'.mem a = s.mem a) ∧
      s'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ FifosEq s' s := by
  have hC := cert_ed_blk blkIdx hbIdx off n callOff ops hBlk
  have hA := Core1Pure.of_straight cid _ off callOff _ s hC.1 hC.2.1 hC.2.2 hpc
    (opsReady_of_isAlu _ _ s hAlu)
  obtain ⟨t, ht⟩ : ∃ x, x = execOpsPure ops s := ⟨_, rfl⟩
  rw [← ht] at hOpsMem hOpsF hOpsR
  replace hA := hA.castPost' (by rw [← ht])
  have ⟨s', hB, hpc', hv, hfm, hx2, _, _, hf0, hf1, hf2, hf3⟩ :=
    ed_call_fe_dbl cid ctrlIdx hcIdx callOff imm retPc { t with pc := BitVec.ofNat 32 callOff }
      dW dW hCtrl hCallee hRet hRetAl hdLo hdHi (by omega) hdHi (Or.inl rfl) rfl
      hOpsR.2.1 hOpsR.2.2
  exact ⟨s', hA.trans hB, hpc',
    by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hOpsMem] using hv,
    fun a ha => (hfm a ha).trans (by rw [mem_with_pc, hOpsMem]),
    hx2.trans hOpsR.1, FifosEq.trans ⟨hf0, hf1, hf2, hf3⟩ hOpsF⟩

private theorem memVal8_imem_eq {s fs : FastState} {w : Nat}
    (hs : Core1ImemOk s) (hf : Core1ImemOk fs) (hw : w + 8 ≤ 966) :
    memVal8 s w = memVal8 fs w :=
  @memVal8_frame s fs w 966 1024 (by omega) (Or.inl (by omega)) fun a ha => by
    have hlt : a.toNat < 966 := by
      rcases ha with h | h
      exact h
      omega
    have h1 := hs a.toNat hlt
    have h2 := hf a.toNat hlt
    rw [BitVec.ofNat_toNat] at h1 h2
    exact h1.trans h2.symm

private noncomputable def extMaddP1aPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++ ([0x48e#32] ++ feSubPcs) ++
  [0x490#32] ++ ([0x492#32] ++ feAddPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x494 2) ++ ([0x498#32] ++ feMulIpPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x49a 2) ++ ([0x49e#32] ++ feMulIpPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2) ++ ([0x4a4#32] ++ feMulIpPcs) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2) ++ ([0x4aa#32] ++ feDblPcs)

private theorem core1_ext_madd_part1a (cid : CoreId) (fs : FastState)
    (pAw pBw pCw : Nat) (restF1 : List (BitVec 32))
    (hpA : pAw + 8 ≤ 966) (hpB : pBw + 8 ≤ 966) (hpC : pCw + 8 ≤ 966)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000488#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf1 : fs.f1.entries = BitVec.ofNat 32 (4 * pAw) :: BitVec.ofNat 32 (4 * pBw) ::
      BitVec.ofNat 32 (4 * pCw) :: restF1)
    (hf2 : fs.f2.entries = []) :
    let X0 := memVal8 fs 984
    let Y0 := memVal8 fs 992
    let Z0 := memVal8 fs 1000
    let T0 := memVal8 fs 1008
    let qA := memVal8 fs pAw
    let qB := memVal8 fs pBw
    let qC := memVal8 fs pCw
    ∃ s6, Core1Pure cid extMaddP1aPcs fs s6 ∧
      s6.pc = 0x000004ac#32 ∧
      memVal8 s6 1016 % p25519 = feMul (feSub (Y0 % p25519) (X0 % p25519)) qA ∧
      memVal8 s6 984 % p25519 = feMul (feAdd (Y0 % p25519) (X0 % p25519)) qB ∧
      memVal8 s6 1008 % p25519 = feMul (T0 % p25519) qC ∧
      memVal8 s6 1000 % p25519 = feAdd (Z0 % p25519) (Z0 % p25519) ∧
      s6.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ Core1ImemOk s6 ∧
      s6.f0 = fs.f0 ∧ s6.f1.entries = restF1 ∧ s6.f2.entries = [] ∧ s6.f3 = fs.f3 := by
  let X0 := memVal8 fs 984
  let Y0 := memVal8 fs 992
  let Z0 := memVal8 fs 1000
  let T0 := memVal8 fs 1008
  let qA := memVal8 fs pAw
  let qB := memVal8 fs pBw
  let qC := memVal8 fs pCw
  have ⟨s1, h1, h1pc, h1v, h1m, h1x2, _, h1x11, h1x12, h1F⟩ :=
    ed_step_blk_addsub cid true 2 1 0x488 3 0x48e
      (by decide) rfl 0xfffffbe6#32 0x490#32 fs 1016 992 984
      hpc (by
          fstep
          simp [hsp])
  have h1im : Core1ImemOk s1 := core1ImemOk_of_slot him (by decide) h1m
  have ⟨s2, h2, h2pc, h2v, h2m, h2x2, h2F⟩ :=
    ed_step_op_addsub cid false 2 3 0x490 0x492 (.add .x10 .x0 .x2) 0xfffffb76#32 0x494#32
      s1 984 992 984 h1pc (by
          fstep
          simp [h1x2, h1x11, h1x12])
  have h2im : Core1ImemOk s2 := core1ImemOk_of_slot h1im (by decide) h2m
  have h2f1e : s2.f1.entries = BitVec.ofNat 32 (4 * pAw) :: BitVec.ofNat 32 (4 * pBw) ::
      BitVec.ofNat 32 (4 * pCw) :: restF1 := by rw [h2F.2.1, h1F.2.1, hf1]
  have ⟨hR1a, hPop1a⟩ := bioFifo_pop_of_cons h2f1e
  have ⟨s3, h3, h3pc, h3v, h3m, h3x2, h3f0, h3f1, h3f2, h3f3⟩ :=
    ed_step_blk_mul_pop1 cid 3 4 0x494 2 0x498 (by decide) rfl 0xfffffc52#32 0x49a#32 s2 1016 pAw _
      (by omega) (by omega) h2pc h2f1e (by rw [h2F.2.2.1, h1F.2.2.1, hf2])
      (by
        dsimp only [opsReady, execOpPure, fastOpReady]
        rw [getFifo_1, f1_setR, hR1a]
        simp)
      (by
        fstep
        rw [hPop1a]
        simp [h2x2]) (by
            fstep
            rw [hPop1a])
  have h3im : Core1ImemOk s3 := core1ImemOk_of_mul h2im (by decide) h3m
  have ⟨hR1b, hPop1b⟩ := bioFifo_pop_of_cons h3f1
  have ⟨s4, h4, h4pc, h4v, h4m, h4x2, h4f0, h4f1, h4f2, h4f3⟩ :=
    ed_step_blk_mul_pop1 cid 4 5 0x49a 2 0x49e (by decide) rfl 0xfffffc4c#32 0x4a0#32 s3 984 pBw _
      (by omega) (by omega) h3pc h3f1 h3f2
      (by
        dsimp only [opsReady, execOpPure, fastOpReady]
        rw [getFifo_1, f1_setR, hR1b]
        simp)
      (by
        fstep
        rw [hPop1b]
        simp [h3x2]) (by
            fstep
            rw [hPop1b])
  have h4im : Core1ImemOk s4 := core1ImemOk_of_mul h3im (by decide) h4m
  have ⟨hR1c, hPop1c⟩ := bioFifo_pop_of_cons h4f1
  have ⟨s5, h5, h5pc, h5v, h5m, h5x2, h5f0, h5f1, h5f2, h5f3⟩ :=
    ed_step_blk_mul_pop1 cid 5 6 0x4a0 2 0x4a4 (by decide) rfl 0xfffffc46#32 0x4a6#32 s4 1008 pCw _
      (by omega) (by omega) h4pc h4f1 h4f2
      (by
        dsimp only [opsReady, execOpPure, fastOpReady]
        rw [getFifo_1, f1_setR, hR1c]
        simp)
      (by
        fstep
        rw [hPop1c]
        simp [h4x2]) (by
            fstep
            rw [hPop1c])
  have h5im : Core1ImemOk s5 := core1ImemOk_of_mul h4im (by decide) h5m
  have ⟨s6, h6, h6pc, h6v, h6m, h6x2, h6F⟩ :=
    ed_step_blk_dbl cid 6 7 0x4a6 2 0x4aa (by decide) rfl 0xfffffb5c#32 0x4ac#32 s5 1000 h5pc (by
        fstep
        simp [h5x2])
  have hEq1a : (((((fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++ ([0x48e#32] ++ feSubPcs)) ++
      ([0x490#32] ++ ([0x492#32] ++ feAddPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x494 2) ++ ([0x498#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x49a 2) ++ ([0x49e#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2) ++ ([0x4a4#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2) ++ ([0x4aa#32] ++ feDblPcs)) =
      extMaddP1aPcs := by
        dsimp only [extMaddP1aPcs]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨s6, hEq1a ▸ (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6), h6pc, ?_, ?_, ?_,
    ?_, h6x2, core1ImemOk_of_slot h5im (by decide) h6m,
    h6F.1.trans (h5f0.trans (h4f0.trans (h3f0.trans (h2F.1.trans h1F.1)))),
    by rw [h6F.2.1, h5f1], by rw [h6F.2.2.1, h5f2],
    h6F.2.2.2.trans (h5f3.trans (h4f3.trans (h3f3.trans (h2F.2.2.2.trans h1F.2.2.2))))⟩
  · rw [mv_slot h6m, mv_mul h5m, mv_mul h4m, h3v, memVal8_imem_eq h2im him hpA, ← feMul_mod_left,
      mv_slot h2m, h1v, feSub_mod_eq]
  · rw [mv_slot h6m, mv_mul h5m, h4v, memVal8_imem_eq h3im him hpB, ← feMul_mod_left,
      mv_mul h3m, h2v, mv_slot h1m, mv_slot h1m, feAdd_mod_eq]
  · rw [mv_slot h6m, h5v, memVal8_imem_eq h4im him hpC,
      (mv_mul h4m).trans ((mv_mul h3m).trans ((mv_slot h2m).trans (mv_slot h1m))), feMul_mod_left]
  · rw [h6v,
      (mv_mul h5m).trans
        ((mv_mul h4m).trans ((mv_mul h3m).trans ((mv_slot h2m).trans (mv_slot h1m)))),
      feAdd_mod_eq]

private theorem core1_ext_madd_part1 (cid : CoreId) (fs : FastState)
    (pAw pBw pCw : Nat) (restF1 : List (BitVec 32))
    (hpA : pAw + 8 ≤ 966) (hpB : pBw + 8 ≤ 966) (hpC : pCw + 8 ≤ 966)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000488#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf1 : fs.f1.entries = BitVec.ofNat 32 (4 * pAw) :: BitVec.ofNat 32 (4 * pBw) ::
      BitVec.ofNat 32 (4 * pCw) :: restF1)
    (hf2 : fs.f2.entries = []) :
    let X0 := memVal8 fs 984
    let Y0 := memVal8 fs 992
    let Z0 := memVal8 fs 1000
    let T0 := memVal8 fs 1008
    let qA := memVal8 fs pAw
    let qB := memVal8 fs pBw
    let qC := memVal8 fs pCw
    ∃ s, Core1Pure cid extMaddP1Pcs fs s ∧
      s.pc = 0x000004c4#32 ∧ s.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (∃ A B C D : Nat,
        A % p25519 = feMul (feSub (Y0 % p25519) (X0 % p25519)) qA ∧
        B % p25519 = feMul (feAdd (Y0 % p25519) (X0 % p25519)) qB ∧
        C % p25519 = feMul (T0 % p25519) qC ∧
        D % p25519 = feAdd (Z0 % p25519) (Z0 % p25519) ∧
        memVal8 s 992 % p25519 = feAdd B A ∧
        memVal8 s 984 % p25519 = feSub B A ∧
        memVal8 s 1016 % p25519 = feSub D C ∧
        memVal8 s 1000 % p25519 = feAdd D C) ∧
      Core1ImemOk s ∧ s.f0 = fs.f0 ∧ s.f1.entries = restF1 ∧
      s.f2.entries = [] ∧ s.f3 = fs.f3 := by
  have ⟨s6, hP1a, h6pc, h3A, h4B, h5C, h6D, h6x2, h6im, h6f0, h6f1, h6f2, h6f3⟩ :=
    core1_ext_madd_part1a cid fs pAw pBw pCw restF1 hpA hpB hpC him hpc hsp hf1 hf2
  have ⟨s7, h7, h7pc, h7v, h7m, h7x2, _, h7x11, h7x12, h7F⟩ :=
    ed_step_blk_addsub cid false 7 8 0x4ac 3 0x4b2
      (by decide) rfl 0xfffffb56#32 0x4b4#32 s6 992 984 1016
      h6pc (by
          fstep
          simp [h6x2])
  have ⟨s8, h8, h8pc, h8v, h8m, h8x2, h8F⟩ :=
    ed_step_op_addsub cid true 9 10 0x4b4 0x4b6 (.add .x10 .x0 .x2) 0xfffffbbe#32 0x4b8#32
      s7 984 984 1016 h7pc (by
          fstep
          simp [h7x2, h7x11, h7x12])
  have ⟨s9, h9, h9pc, h9v, h9m, h9x2, _, h9x11, h9x12, h9F⟩ :=
    ed_step_blk_addsub cid true 8 11 0x4b8 3 0x4be
      (by decide) rfl 0xfffffbb6#32 0x4c0#32 s8 1016 1000 1008
      h8pc (by
          fstep
          simp [h8x2])
  have ⟨s10, h10, h10pc, h10v, h10m, h10x2, h10F⟩ :=
    ed_step_op_addsub cid false 12 13 0x4c0 0x4c2 (.addi .x10 .x2 0x40#32) 0xfffffb46#32 0x4c4#32
      s9 1000 1000 1008 h9pc (by
          fstep
          simp [h9x2, h9x11, h9x12])
  have hEqPcs : (((extMaddP1aPcs ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4ac 3) ++ ([0x4b2#32] ++ feAddPcs))) ++
      ([0x4b4#32] ++ ([0x4b6#32] ++ feSubPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4b8 3) ++ ([0x4be#32] ++ feSubPcs))) ++
      ([0x4c0#32] ++ ([0x4c2#32] ++ feAddPcs)) = extMaddP1Pcs := by
    dsimp only [extMaddP1Pcs, extMaddP1aPcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h8D : memVal8 s8 1000 = memVal8 s6 1000 := (mv_slot h8m).trans (mv_slot h7m)
  have h8C : memVal8 s8 1008 = memVal8 s6 1008 := (mv_slot h8m).trans (mv_slot h7m)
  have hF := h10F.trans (h9F.trans (h8F.trans h7F))
  refine ⟨s10, hEqPcs ▸ ((((hP1a.trans h7).trans h8).trans h9).trans h10), h10pc, h10x2,
    ⟨memVal8 s6 1016, memVal8 s6 984, memVal8 s6 1008, memVal8 s6 1000, h3A, h4B, h5C, h6D,
      by rw [mv_slot h10m, mv_slot h9m, mv_slot h8m, h7v],
      by rw [mv_slot h10m, mv_slot h9m, h8v, mv_slot h7m, mv_slot h7m],
      by rw [mv_slot h10m, h9v, h8D, h8C],
      by rw [h10v, (mv_slot h9m).trans h8D, (mv_slot h9m).trans h8C]⟩,
    core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot h6im
      (by decide) h7m) (by decide) h8m) (by decide) h9m) (by decide) h10m,
    hF.1.trans h6f0, by rw [hF.2.1, h6f1], by rw [hF.2.2.1, h6f2], hF.2.2.2.trans h6f3⟩

private theorem core1_ext_madd_part2 (cid : CoreId) (s10 : FastState)
    (wantT neg : Bool) (retPc loopCnt : BitVec 32)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (him : Core1ImemOk s10)
    (hpc : s10.pc = 0x000004c4#32)
    (hsp : s10.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf1 : s10.f1.entries =
      [ BitVec.ofNat 32 (if wantT then 768 else 0)
      , BitVec.ofNat 32 (4 * (if neg then 1000 else 1016))
      , BitVec.ofNat 32 (4 * (if neg then 1016 else 1000))
      , retPc, loopCnt ])
    (hf2 : s10.f2.entries = []) :
    let E := memVal8 s10 984
    let H := memVal8 s10 992
    let G0 := memVal8 s10 1000
    let F0 := memVal8 s10 1016
    ∃ fs', Core1Pure cid (extMaddP2Pcs wantT) s10 fs' ∧
      fs'.pc = retPc ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 fs' 984 % p25519 = feMul E (if neg then G0 else F0) ∧
      memVal8 fs' 992 % p25519 = feMul H (if neg then F0 else G0) ∧
      memVal8 fs' 1000 % p25519 = feMul F0 G0 ∧
      (wantT = true → memVal8 fs' 1008 % p25519 = feMul E H) ∧
      Core1ImemOk fs' ∧ fs'.f0 = s10.f0 ∧ fs'.f1.entries = [loopCnt] ∧
      fs'.f2.entries = [] ∧ fs'.f3 = s10.f3 := by
  let E := memVal8 s10 984
  let H := memVal8 s10 992
  let G0 := memVal8 s10 1000
  let F0 := memVal8 s10 1016
  let pFw := if neg then 1000 else 1016
  let pGw := if neg then 1016 else 1000
  have hpF_bounds : 984 ≤ pFw ∧ pFw + 8 ≤ 1024 := by cases neg <;> decide
  have hpG_bounds : 984 ≤ pGw ∧ pGw + 8 ≤ 1024 := by cases neg <;> decide
  have ⟨hR1w, hPop1w⟩ := bioFifo_pop_of_cons hf1
  have hPopW := core1_single_op_step cid 14 (by decide) 0x4c4 (.fifoPop .x13 1) 2 s10 rfl hpc rfl
    (by
      dsimp only [fastOpReady]
      rw [getFifo_1, hR1w])
  obtain ⟨u0, hu0⟩ : ∃ x, x = execFastOp cid {} (.fifoPop .x13 1) 2 s10 := ⟨_, rfl⟩
  replace hPopW := hPopW.castPost' (by rw [← hu0])
  have hu0p : u0.pc = 0x4c6#32 ∧ u0.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      u0.getR .x13 = BitVec.ofNat 32 (if wantT then 768 else 0) ∧ u0.mem = s10.mem ∧
      u0.f0 = s10.f0 ∧ u0.f1.entries = [BitVec.ofNat 32 (4 * pFw), BitVec.ofNat 32 (4 * pGw), retPc,
        loopCnt] ∧ u0.f2.entries = [] ∧ u0.f3 = s10.f3 := by
    rw [hu0]
    refine ⟨by
        dsimp only [execFastOp]
        rw [hpc]
        decide,
        by
          fstep
          exact hsp,
      by
        fstep
        rw [hPop1w],
      by fstep,
      by fstep,
      by
        fstep
        rw [hPop1w],
      by
        fstep
        exact hf2,
      by fstep⟩
  have hBrW :=
    core1_single_op_step cid 15 (by decide) 0x4c6 (.beq .x13 .x0 0xa#32) 2 u0 rfl hu0p.1 rfl trivial
  have ⟨u1, hMid, hu1pc, hu1x2, hu1E, hu1H, hu1G0, hu1F0, hu1T3, hu1im, hu1f0, hu1f1, hu1f2, hu1f3⟩
    :
      ∃ u1, Core1Pure cid ([0x4c4#32, 0x4c6#32] ++
        (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x4ce#32] ++
          feMulPcs else [])) s10 u1 ∧
      u1.pc = 0x4d0#32 ∧ u1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 u1 984 = E ∧ memVal8 u1 992 = H ∧ memVal8 u1 1000 = G0 ∧ memVal8 u1 1016 = F0 ∧
      (wantT = true → memVal8 u1 1008 % p25519 = feMul E H) ∧
      Core1ImemOk u1 ∧ u1.f0 = s10.f0 ∧
      u1.f1.entries = [BitVec.ofNat 32 (4 * pFw), BitVec.ofNat 32 (4 * pGw), retPc, loopCnt] ∧
      u1.f2.entries = [] ∧ u1.f3 = s10.f3 := by
    cases wantT
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu0p ⊢
      have hBrEq : execFastOp cid {} (.beq .x13 .x0 0xa#32) 2 u0 = { u0 with pc := 0x4d0#32 } := by
        dsimp only [execFastOp]
        rw [hu0p.1, hu0p.2.2.1, core1_getR_x0]
        cases u0
        rfl
      refine ⟨{ u0 with pc := 0x4d0#32 }, by simpa using hPopW.trans (hBrW.castPost' hBrEq), rfl,
        by rw [getR_with_pc, hu0p.2.1],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, E],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, H],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, G0],
        by simp only [memVal8, memSlice8, hu0p.2.2.2.1, F0],
        (fun h => by cases h),
        fun w hw => by
          rw [mem_with_pc, hu0p.2.2.2.1]
          exact him w hw,
        by rw [f0_with_pc, hu0p.2.2.2.2.1], by rw [f1_with_pc, hu0p.2.2.2.2.2.1],
        by rw [f2_with_pc, hu0p.2.2.2.2.2.2.1], by rw [f3_with_pc, hu0p.2.2.2.2.2.2.2]⟩
    · simp only [↓reduceIte] at hu0p ⊢
      have hBr' := hBrW.castPost' (by
        dsimp only [execFastOp]
        rw [hu0p.1, hu0p.2.2.1, core1_getR_x0]
        cases u0
        rfl :
        execFastOp cid {} (.beq .x13 .x0 0xa#32) 2 u0 = { u0 with pc := 0x4c8#32 })
      have ⟨u1, hT, hu1pc, hu1v, hu1m, hu1x2, hu1F, hu1f2⟩ :=
        ed_step_blk_mul cid 9 16 0x4c8 3 0x4ce (by decide) rfl 0xfffffc1e#32 0x4d0#32
          { u0 with pc := 0x4c8#32 } 1008 984 992 rfl hu0p.2.2.2.2.2.2.1
          (by
            fstep
            simp [hu0p.2.1])
      have hu1m' : ∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
          (a.toNat < 1008 ∨ 1016 ≤ a.toNat) → u1.mem a = s10.mem a :=
        fun a h1 h2 => (hu1m a h1 h2).trans (by rw [mem_with_pc, hu0p.2.2.2.1])
      have hEqT : ([0x4c4#32] ++ [0x4c6#32]) ++
          (fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ ([0x4ce#32] ++ feMulPcs)) =
          [0x4c4#32, 0x4c6#32] ++
            (fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x4ce#32] ++ feMulPcs) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨u1, hEqT ▸ ((hPopW.trans hBr').trans hT), hu1pc, hu1x2,
        mv_mul hu1m', mv_mul hu1m', mv_mul hu1m', mv_mul hu1m',
        fun _ => by simpa only [memVal8_with_pc, memVal8_eq_of_mem_eq hu0p.2.2.2.1] using hu1v,
        core1ImemOk_of_mul him (by decide) hu1m',
        hu1F.1.trans hu0p.2.2.2.2.1, by rw [hu1F.2.1, f1_with_pc, hu0p.2.2.2.2.2.1], hu1f2,
        hu1F.2.2.trans hu0p.2.2.2.2.2.2.2⟩
  have ⟨hR1f, hPop1f⟩ := bioFifo_pop_of_cons hu1f1
  have ⟨u2, hX, hu2pc, hu2v, hu2m, hu2x2, hu2f0, hu2f1, hu2f2, hu2f3⟩ :=
    ed_step_blk_mul_pop1 cid 10 17 0x4d0 2 0x4d4 (by decide) rfl 0xfffffc16#32 0x4d6#32 u1 984 pFw _
      hpF_bounds.2 (Or.inl hpF_bounds.1) hu1pc hu1f1 hu1f2
      (by
        dsimp only [opsReady, execOpPure, fastOpReady]
        rw [getFifo_1, f1_setR, hR1f]
        simp)
      (by
        fstep
        rw [hPop1f]
        simp [hu1x2]) (by
            fstep
            rw [hPop1f])
  have ⟨hR1g, hPop1g⟩ := bioFifo_pop_of_cons hu2f1
  have ⟨u3, hY, hu3pc, hu3v, hu3m, hu3x2, hu3f0, hu3f1, hu3f2, hu3f3⟩ :=
    ed_step_blk_mul_pop1 cid 11 18 0x4d6 2 0x4da (by decide) rfl 0xfffffc10#32 0x4dc#32 u2 992 pGw _
      hpG_bounds.2 (Or.inl hpG_bounds.1) hu2pc hu2f1 hu2f2
      (by
        dsimp only [opsReady, execOpPure, fastOpReady]
        rw [getFifo_1, f1_setR, hR1g]
        simp)
      (by
        fstep
        rw [hPop1g]
        simp [hu2x2]) (by
            fstep
            rw [hPop1g])
  have ⟨u4, hZ, hu4pc, hu4v, hu4m, hu4x2, hu4F, hu4f2⟩ :=
    ed_step_blk_mul cid 12 19 0x4dc 3 0x4e2 (by decide) rfl 0xfffffc0a#32 0x4e4#32 u3 1000 1016 1000
      hu3pc hu3f2 (by
          fstep
          simp [hu3x2])
  have hu4f1' : u4.f1.entries = [retPc, loopCnt] := by rw [hu4F.2.1, hu3f1]
  have ⟨hR1r, hPop1r⟩ := bioFifo_pop_of_cons hu4f1'
  have hPopRa := core1_single_op_step cid 20 (by decide) 0x4e4 (.fifoPop .x1 1) 2 u4 rfl hu4pc rfl
    (by
      dsimp only [fastOpReady]
      rw [getFifo_1, hR1r])
  obtain ⟨u5, hu5⟩ : ∃ x, x = execFastOp cid {} (.fifoPop .x1 1) 2 u4 := ⟨_, rfl⟩
  replace hPopRa := hPopRa.castPost' (by rw [← hu5])
  have hu5p : u5.pc = 0x4e6#32 ∧ u5.getR .x1 = retPc ∧ u5.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      u5.mem = u4.mem ∧ u5.f0 = s10.f0 ∧ u5.f1.entries = [loopCnt] ∧ u5.f2.entries = [] ∧
      u5.f3 = s10.f3 := by
    rw [hu5]
    refine ⟨by
        dsimp only [execFastOp]
        rw [hu4pc]
        decide,
        by
          fstep
          rw [hPop1r],
      by
        fstep
        exact hu4x2,
      by fstep,
      by
        fstep
        exact hu4F.1.trans (hu3f0.trans (hu2f0.trans hu1f0)),
      by
        fstep
        rw [hPop1r],
      by
        fstep
        exact hu4f2,
      by
        fstep
        exact hu4F.2.2.trans (hu3f3.trans (hu2f3.trans hu1f3))⟩
  have hRet := (core1_single_op_step cid 21 (by decide) 0x4e6 (.jalr .x0 .x1 0#32) 2 u5 rfl hu5p.1
    rfl trivial).castPost' (execFastOp_jalr_ret cid 2 u5 retPc hu5p.2.1 hretAl)
  have hEqP2 : ((((([0x4c4#32, 0x4c6#32] ++
      (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x4ce#32] ++
        feMulPcs else [])) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4d0 2) ++ ([0x4d4#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4d6 2) ++ ([0x4da#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x4dc 3) ++ ([0x4e2#32] ++ feMulPcs))) ++
      [0x4e4#32]) ++ [0x4e6#32] = extMaddP2Pcs wantT := by
    dsimp only [extMaddP2Pcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2G : memVal8 u2 1000 = G0 := (mv_mul hu2m).trans hu1G0
  have h2F : memVal8 u2 1016 = F0 := (mv_mul hu2m).trans hu1F0
  refine ⟨{ u5 with pc := retPc },
    hEqP2 ▸ (((((hMid.trans hX).trans hY).trans hZ).trans hPopRa).trans hRet),
    rfl, by rw [getR_with_pc, hu5p.2.2.1], ?_, ?_, ?_, ?_,
    fun w hw => by
      rw [mem_with_pc, hu5p.2.2.2.1]
      exact core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul hu1im (by decide) hu2m)
        (by decide) hu3m) (by decide) hu4m w hw,
    by rw [f0_with_pc, hu5p.2.2.2.2.1], by rw [f1_with_pc, hu5p.2.2.2.2.2.1],
    by rw [f2_with_pc, hu5p.2.2.2.2.2.2.1], by rw [f3_with_pc, hu5p.2.2.2.2.2.2.2]⟩
  · rw [memVal8_with_pc, memVal8_eq_of_mem_eq hu5p.2.2.2.1, mv_mul hu4m, mv_mul hu3m, hu2v, hu1E]
    cases neg <;> simp only [pFw, Bool.false_eq_true, ↓reduceIte, hu1F0, hu1G0] <;> rfl
  · rw [memVal8_with_pc, memVal8_eq_of_mem_eq hu5p.2.2.2.1, mv_mul hu4m, hu3v,
      (mv_mul hu2m).trans hu1H]
    cases neg <;> simp only [pGw, Bool.false_eq_true, ↓reduceIte, h2F, h2G] <;> rfl
  · rw [memVal8_with_pc, memVal8_eq_of_mem_eq hu5p.2.2.2.1, hu4v,
      (mv_mul hu3m).trans h2F, (mv_mul hu3m).trans h2G]
  · intro hw
    rw [memVal8_with_pc, memVal8_eq_of_mem_eq hu5p.2.2.2.1, mv_mul hu4m, mv_mul hu3m, mv_mul hu2m]
    exact hu1T3 hw

/-- **Complete `ext_madd` Specification (`0x43a..0x4e6`):**
Pops 4 bits from FIFO0 via `pop_comb_bits`, selects signed Niels entry `combStepScalar c d`,
adds it to the extended point `P` in `sp[0..127]` (`984..1015`), and returns a valid extended
point `P'` equivalent to `edPointAdd P (edZMul (combStepScalar c d) edPointBase)` (storing `T'`
when `c = 1`, and keeping `(X', Y', Z')` matching `P'` when `c = 0`). -/
theorem core1_ext_madd_spec (cid : CoreId) (fs : FastState)
    (c : Fin 2) (w3 w2 w1 w0 : BitVec 32) (tail : List (BitVec 32))
    (loopCnt retPc : BitVec 32) (htail : tail.length ≤ 4)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x0000043a#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (c.val * 768))
    (hra : fs.getR .x1 = retPc)
    (hf0 : fs.f0.entries = w3 :: w2 :: w1 :: w0 :: tail)
    (hf1 : fs.f1.entries = [loopCnt])
    (hf2 : fs.f2.entries = [])
    (hPV : (ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
      (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)).Valid) :
    let d := (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
             (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)
    let P := ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
               (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)
    ∃ fs' : FastState, ∃ T' : Nat, Core1Pure cid (extMaddPcs (c.val == 1)) fs fs' ∧
      fs'.pc = retPc ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      (c.val = 1 → T' = memVal8 fs' 1008 % p25519) ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Valid ∧
      (ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) T').Equiv
        (edPointAdd P (edZMul (combStepScalar c d) edPointBase)) ∧
      Core1ImemOk fs' ∧
      fs'.f0.entries = tail ++ [w3 <<< 1, w2 <<< 1, w1 <<< 1, w0 <<< 1] ∧
      fs'.f1.entries = [loopCnt] ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let d := (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
           (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)
  let negB : Bool := d < 8
  let idx : Fin 8 := ⟨(if negB then 7 - d else d - 8) % 8, Nat.mod_lt _ (by decide)⟩
  let baseW := 582 + c.val * 192 + idx.val * 8
  let pAw := baseW + (if negB then 64 else 0)
  let pBw := baseW + (if negB then 0 else 64)
  let pCw := baseW + 128
  have hCw : c.val = 0 ∨ c.val = 1 := by
    have := c.isLt
    omega
  have hpb : pAw + 8 ≤ 966 ∧ pBw + 8 ≤ 966 ∧ pCw + 8 ≤ 966 := by
    have hi := idx.isLt
    dsimp only [pAw, pBw, pCw, baseW]
    rcases hCw with hc | hc <;> cases negB <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  have ⟨s0, hSetup, h0pc, h0sp, h0m, h0f0, h0f1, h0f2, h0f3⟩ :=
    core1_ext_madd_setup cid fs c w3 w2 w1 w0 tail loopCnt retPc htail hpc hsp ha0 hra hf0 hf1
  have h0im : Core1ImemOk s0 := fun w hw => by
    rw [h0m]
    exact him w hw
  have ⟨s1, hP1, h1pc, h1sp, ⟨A, B, C, D, hA, hB, hC, hD, hH, hE, hF0, hG0⟩,
      h1im, h1f0, h1f1, h1f2, h1f3⟩ :=
    core1_ext_madd_part1 cid s0 pAw pBw pCw
      [BitVec.ofNat 32 (c.val * 768),
       BitVec.ofNat 32 (4 * (if negB then 1000 else 1016)),
       BitVec.ofNat 32 (4 * (if negB then 1016 else 1000)), retPc, loopCnt]
      hpb.1 hpb.2.1 hpb.2.2 h0im h0pc h0sp h0f1 (by rw [h0f2, hf2])
  have hWantEq : BitVec.ofNat 32 (c.val * 768) =
    BitVec.ofNat 32 (if (c.val == 1) then 768 else 0) := by
    rcases hCw with h | h <;> simp [h]
  rw [hWantEq] at h1f1
  have ⟨fs', hP2, h2pc, h2sp, hX3, hY3, hZ3, hT3, h2im, h2f0, h2f1, h2f2, h2f3⟩ :=
    core1_ext_madd_part2 cid s1 (c.val == 1) negB retPc loopCnt hretAl h1im h1pc h1sp h1f1 h1f2
  -- Connect rodata reads `memVal8 s0 pAw/pBw/pCw` to `combRodataNiels c idx`
  have hRod := ed25519_1core_comb_rodata_cert c idx
  have hFe0 : memVal8 s0 baseW = combRodataFe c ⟨0, by decide⟩ idx := by
    rw [show baseW = 582 + (c.val * 24 + 0 * 8 + idx.val) * 8 by omega]
    exact core1Imem_combFe h0im c ⟨0, by decide⟩ idx
  have hFe1 : memVal8 s0 (baseW + 64) = combRodataFe c ⟨1, by decide⟩ idx := by
    rw [show baseW + 64 = 582 + (c.val * 24 + 1 * 8 + idx.val) * 8 by omega]
    exact core1Imem_combFe h0im c ⟨1, by decide⟩ idx
  have hFe2 : memVal8 s0 (baseW + 128) = combRodataFe c ⟨2, by decide⟩ idx := by
    rw [show baseW + 128 = 582 + (c.val * 24 + 2 * 8 + idx.val) * 8 by omega]
    exact core1Imem_combFe h0im c ⟨2, by decide⟩ idx
  have hqA : memVal8 s0 pAw = if negB then combRodataFe c ⟨1, by decide⟩ idx else combRodataFe c ⟨0,
    by decide⟩ idx := by
    dsimp only [pAw]
    cases negB <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hFe0, hFe1]
  have hqB : memVal8 s0 pBw = if negB then combRodataFe c ⟨0, by decide⟩ idx else combRodataFe c ⟨1,
    by decide⟩ idx := by
    dsimp only [pBw]
    cases negB <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hFe0, hFe1]
  have ⟨hQV, hQEq⟩ := edCombPoint_valid_equiv c idx
  let Tval := feMul (memVal8 s1 984) (memVal8 s1 992)
  have hMadd :=
    edExtMadd_valid_equiv (P := ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
    (memVal8 fs 1000 % p25519) (memVal8 fs 1008 % p25519)) (Q := edCombPoint c idx)
    hPV hQV hRod.2.2.2.2.1 hRod.2.2.2.2.2.1 hRod.2.2.2.2.2.2 negB
    (A := A) (B := B) (C := C) (D := D) (H := memVal8 s1 992) (E := memVal8 s1 984)
    (F0 := memVal8 s1 1016) (G0 := memVal8 s1 1000)
    (X3 := memVal8 fs' 984) (Y3 := memVal8 fs' 992) (Z3 := memVal8 fs' 1000) (T3 := Tval)
    (by
      rw [hqA, memVal8_eq_of_mem_eq h0m, memVal8_eq_of_mem_eq h0m] at hA
      exact hA)
    (by
      rw [hqB, memVal8_eq_of_mem_eq h0m, memVal8_eq_of_mem_eq h0m] at hB
      exact hB)
    (by
      rw [hFe2] at hC
      simp only [memVal8_eq_of_mem_eq h0m] at hC
      exact hC)
    (by
      simp only [memVal8_eq_of_mem_eq h0m] at hD
      exact hD)
    hH hE hF0 hG0 hX3 hY3 hZ3 (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos))
  have hQ'Eq : (if negB then Boot0.edPointNeg (edCombPoint c idx) else edCombPoint c idx).Equiv
      (edZMul (combStepScalar c d) edPointBase) := by
    dsimp only [combStepScalar]
    by_cases hlt : d < 8
    · have hnb : negB = true := decide_eq_true hlt
      simp only [hnb, hlt, ↓reduceIte]
      have hidx : (⟨(7 - d) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = idx := by
        apply Fin.ext
        dsimp only [idx]
        rw [hnb]
        rfl
      rw [hidx]
      exact Boot0.extPointEquiv_trans
        (Boot0.edPointNeg_valid (Boot0.edZMul_valid edPointBase_valid _))
        (Boot0.edPointNeg_congr hQV (Boot0.edZMul_valid edPointBase_valid _) hQEq)
        (Boot0.extPointEquiv_symm (edZMul_neg_pub edPointBase_valid _))
    · have hnb : negB = false := decide_eq_false hlt
      simp only [hnb, hlt, Bool.false_eq_true, ↓reduceIte]
      have hidx : (⟨(d - 8) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = idx := by
        apply Fin.ext
        dsimp only [idx]
        rw [hnb]
        rfl
      rw [hidx]
      exact hQEq
  have hQ'V : (if negB then Boot0.edPointNeg (edCombPoint c idx) else edCombPoint c idx).Valid := by
    cases negB <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exact hQV
    exact Boot0.edPointNeg_valid hQV
  have hFinalEq := Boot0.extPointEquiv_trans (Boot0.edPointAdd_valid hPV hQ'V) hMadd.2
    (Boot0.edPointAdd_congr hPV hPV hQ'V (Boot0.edZMul_valid edPointBase_valid _)
      (Boot0.extPointEquiv_refl _) hQ'Eq)
  have hTmod : Tval % p25519 = Tval := Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)
  have hEqTot : (extMaddSetupPcs ++ extMaddP1Pcs) ++
    extMaddP2Pcs (c.val == 1) = extMaddPcs (c.val == 1) := by
    dsimp only [extMaddPcs, extMaddBodyPcs, extMaddP1Pcs, extMaddP2Pcs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨fs', Tval, hEqTot ▸ ((hSetup.trans hP1).trans hP2), h2pc, h2sp,
    fun hc1 => by rw [hT3 (by simp [hc1])],
    by have h1 := hMadd.1
       rwa [hTmod] at h1,
    by rwa [hTmod] at hFinalEq,
    h2im, by rw [h2f0, h1f0, h0f0], h2f1, h2f2, by rw [h2f3, h1f3, h0f3]⟩

/-! ## 8. `4S + 4M` Point Doubling `core1_ed_dbl_spec` (`0x592..0x5e2`) -/

/-- **Complete `DBL (4S + 4M)` Specification (`0x592..0x5e2`):**
Doubles the extended point `P` stored in `984..1007` (`X, Y, Z`; independent of `T`!), writing
`edPointDouble P` into `984..1015` (`X3, Y3, Z3, T3`). -/
private noncomputable def edDblP1Pcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x592 3) ++ ([0x598#32] ++ feAddPcs) ++
  ([0x59a#32] ++ feSqrPcs) ++ [0x59c#32] ++ ([0x59e#32] ++ feSqrPcs) ++
  [0x5a0#32] ++ ([0x5a2#32] ++ feSqrPcs) ++ [0x5a4#32] ++ ([0x5a6#32] ++ feSqrPcs) ++
  [0x5a8#32] ++ ([0x5aa#32] ++ feDblPcs)

private theorem core1_ed_dbl_part1 (cid : CoreId) (fs : FastState)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000592#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf2 : fs.f2.entries = []) :
    let X0 := memVal8 fs 984
    let Y0 := memVal8 fs 992
    let Z0 := memVal8 fs 1000
    ∃ s6, Core1Pure cid edDblP1Pcs fs s6 ∧
      s6.pc = 0x000005ac#32 ∧ s6.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      memVal8 s6 1008 % p25519 = feSqr (feAdd (X0 % p25519) (Y0 % p25519)) ∧
      memVal8 s6 984 % p25519 = feSqr (X0 % p25519) ∧
      memVal8 s6 992 % p25519 = feSqr (Y0 % p25519) ∧
      memVal8 s6 1000 % p25519 = feAdd (feSqr (Z0 % p25519)) (feSqr (Z0 % p25519)) ∧
      Core1ImemOk s6 ∧ F013Eq s6 fs ∧ s6.f2.entries = [] := by
  let X0 := memVal8 fs 984
  let Y0 := memVal8 fs 992
  let Z0 := memVal8 fs 1000
  have ⟨s1, h1, h1pc, h1v, h1m, h1x2, h1x10, _, _, h1F⟩ :=
    ed_step_blk_addsub cid false 13 22 0x592 3 0x598
      (by decide) rfl 0xfffffa70#32 0x59a#32 fs 1008 984 992
      hpc (by
          fstep
          simp [hsp])
  have ⟨s2, h2, h2pc, h2v, h2m, h2x2, _, h2f0, h2f1, h2f2, h2f3⟩ :=
    ed_call_fe_sqr cid 23 (by decide) 0x59a 0xfffffb4e#32 0x59c#32 s1 1008
      rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      h1pc h1x2 h1x10 (by rw [h1F.2.2.1, hf2])
  have ⟨s3, h3, h3pc, h3v, h3m, h3x2, _, h3F, h3f2⟩ :=
    ed_step_op_sqr cid 24 25 0x59c 0x59e (.add .x10 .x0 .x2) 0xfffffb4a#32 0x5a0#32 s2 984
      h2pc h2f2 (by
          fstep
          simp [h2x2])
  have ⟨s4, h4, h4pc, h4v, h4m, h4x2, _, h4F, h4f2⟩ :=
    ed_step_op_sqr cid 26 27 0x5a0 0x5a2 (.addi .x10 .x2 0x20#32) 0xfffffb46#32 0x5a4#32 s3 992
      h3pc h3f2 (by
          fstep
          simp [h3x2])
  have ⟨s5, h5, h5pc, h5v, h5m, h5x2, h5x10, h5F, h5f2⟩ :=
    ed_step_op_sqr cid 28 29 0x5a4 0x5a6 (.addi .x10 .x2 0x40#32) 0xfffffb42#32 0x5a8#32 s4 1000
      h4pc h4f2 (by
          fstep
          simp [h4x2])
  have h6a :=
    core1_single_op_step cid 30 (by decide) 0x5a8 (.add .x11 .x0 .x10) 2 s5 rfl h5pc rfl trivial
  obtain ⟨t6, ht6⟩ : ∃ x, x = execFastOp cid {} (.add .x11 .x0 .x10) 2 s5 := ⟨_, rfl⟩
  replace h6a := h6a.castPost' (by rw [← ht6])
  have ⟨s6, h6b, h6pc, h6v, h6fm, h6x2, _, _, h6f0, h6f1, h6f2, h6f3⟩ :=
    ed_call_fe_dbl cid 31 (by decide) 0x5aa 0xfffffa5c#32 0x5ac#32 t6 1000 1000
      rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (core1_fe_slot_compat _ _ (by omega))
      (by
        rw [ht6]
        dsimp only [execFastOp]
        rw [h5pc]
        rfl)
      (by
        rw [ht6]
        fstep
        exact h5x10) (by
            rw [ht6]
            fstep
            exact h5x10)
  have ht6m : t6.mem = s5.mem := by
    rw [ht6]
    fstep
  have h6m : ∀ a : BitVec 10, a.toNat < 1000 ∨ 1008 ≤ a.toNat → s6.mem a = s5.mem a :=
    fun a ha => (h6fm a ha).trans (congrFun ht6m a)
  have hEq1 : ((((((fastBlockPcs (decodeRangeTree core1Tree 0x592 3) ++
      ([0x598#32] ++ feAddPcs)) ++ ([0x59a#32] ++ feSqrPcs)) ++
      ([0x59c#32] ++ ([0x59e#32] ++ feSqrPcs))) ++
      ([0x5a0#32] ++ ([0x5a2#32] ++ feSqrPcs))) ++
      ([0x5a4#32] ++ ([0x5a6#32] ++ feSqrPcs))) ++ [0x5a8#32]) ++ ([0x5aa#32] ++ feDblPcs) =
      edDblP1Pcs := by
        dsimp only [edDblP1Pcs]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  have ht6F : FifosEq t6 s5 := ht6 ▸ execFastOp_fifos_of_noFifo cid {} _ 2 s5 rfl
  refine ⟨s6, hEq1 ▸ ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6a).trans h6b), h6pc,
    h6x2.trans (by
        rw [ht6]
        fstep
        exact h5x2), ?_, ?_, ?_, ?_,
    core1ImemOk_of_slot (core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul
      (core1ImemOk_of_mul (core1ImemOk_of_slot him (by decide) h1m) (by decide) h2m)
      (by decide) h3m) (by decide) h4m) (by decide) h5m) (by decide) h6m,
    (F013Eq.trans ⟨h6f0, h6f1, h6f3⟩ ht6F.f013).trans
      (h5F.trans (h4F.trans (h3F.trans (F013Eq.trans ⟨h2f0, h2f1, h2f3⟩ h1F.f013)))),
    by rw [h6f2, ht6F.2.2.1, h5f2]⟩
  · rw [mv_slot h6m, mv_mul h5m, mv_mul h4m, mv_mul h3m, h2v, ← feSqr_mod_eq, h1v, feAdd_mod_eq]
  · rw [mv_slot h6m, mv_mul h5m, mv_mul h4m, h3v, feSqr_mod_eq, mv_mul h2m, mv_slot h1m]
  · rw [mv_slot h6m, mv_mul h5m, h4v, feSqr_mod_eq, mv_mul h3m, mv_mul h2m, mv_slot h1m]
  · rw [show memVal8 s6 1000 % p25519 = feAdd (memVal8 s5 1000) (memVal8 s5 1000) by
        simpa only [memVal8_eq_of_mem_eq ht6m] using h6v,
      ← feAdd_mod_eq, h5v, feSqr_mod_eq, mv_mul h4m, mv_mul h3m, mv_mul h2m, mv_slot h1m]

theorem core1_ed_dbl_spec (cid : CoreId) (fs : FastState) (Tghost : Nat)
    (him : Core1ImemOk fs)
    (hpc : fs.pc = 0x00000592#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (hf2 : fs.f2.entries = []) :
    let P := ExtPoint.mk (memVal8 fs 984 % p25519) (memVal8 fs 992 % p25519)
               (memVal8 fs 1000 % p25519) Tghost
    ∃ fs', Core1Pure cid edDblPcs fs fs' ∧
      fs'.pc = 0x000005e2#32 ∧ fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      ExtPoint.mk (memVal8 fs' 984 % p25519) (memVal8 fs' 992 % p25519)
        (memVal8 fs' 1000 % p25519) (memVal8 fs' 1008 % p25519) = edPointDouble P ∧
      Core1ImemOk fs' ∧ fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧
      fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  let X0 := memVal8 fs 984
  let Y0 := memVal8 fs 992
  let Z0 := memVal8 fs 1000
  have ⟨s6, hP1, h6pc, h6x2, h2S, h3A, h4B, h6C, h6im, h6F, h6f2⟩ :=
    core1_ed_dbl_part1 cid fs him hpc hsp hf2
  have ⟨s7, h7, h7pc, h7v, h7m, h7x2, _, h7x11, h7x12, h7F⟩ :=
    ed_step_blk_addsub cid false 14 32 0x5ac 3 0x5b2
      (by decide) rfl 0xfffffa56#32 0x5b4#32 s6 1016 984 992
      h6pc (by
          fstep
          simp [h6x2])
  have ⟨s8, h8, h8pc, h8v, h8m, h8x2, h8F⟩ :=
    ed_step_op_addsub cid true 33 34 0x5b4 0x5b6 (.addi .x10 .x2 0x20#32) 0xfffffabe#32 0x5b8#32
      s7 992 984 992 h7pc (by
          fstep
          simp [h7x2, h7x11, h7x12])
  have ⟨s9, h9, h9pc, h9v, h9m, h9x2, _, _, _, h9F⟩ :=
    ed_step_blk_addsub cid true 15 35 0x5b8 3 0x5be
      (by decide) rfl 0xfffffab6#32 0x5c0#32 s8 1008 1016 1008
      h8pc (by
          fstep
          simp [h8x2])
  have ⟨s10, h10, h10pc, h10v, h10m, h10x2, _, _, _, h10F⟩ :=
    ed_step_blk_addsub cid false 16 36 0x5c0 3 0x5c6
      (by decide) rfl 0xfffffa42#32 0x5c8#32 s9 1000 992 1000
      h9pc (by
          fstep
          simp [h9x2])
  have h10f2e : s10.f2.entries = [] := by rw [h10F.2.2.1, h9F.2.2.1, h8F.2.2.1, h7F.2.2.1, h6f2]
  have ⟨s11, h11, h11pc, h11v, h11m, h11x2, h11F, h11f2⟩ :=
    ed_step_blk_mul cid 17 37 0x5c8 3 0x5ce (by decide) rfl 0xfffffb1e#32 0x5d0#32 s10 984 1008 1000
      h10pc h10f2e (by
          fstep
          simp [h10x2])
  have ⟨s12, h12, h12pc, h12v, h12m, h12x2, h12F, h12f2⟩ :=
    ed_step_blk_mul_ip cid 18 38 0x5d0 2 0x5d4 (by decide) rfl 0xfffffb16#32 0x5d6#32 s11 1000 992
      h11pc h11f2 (by
          fstep
          simp [h11x2])
  have ⟨s13, h13, h13pc, h13v, h13m, h13x2, h13F, h13f2⟩ :=
    ed_step_blk_mul_ip cid 19 39 0x5d6 2 0x5da (by decide) rfl 0xfffffb10#32 0x5dc#32 s12 992 1016
      h12pc h12f2 (by
          fstep
          simp [h12x2])
  have ⟨s14, h14, h14pc, h14v, h14m, h14x2, h14F, h14f2⟩ :=
    ed_step_blk_mul_ip cid 20 40 0x5dc 2 0x5e0 (by decide) rfl 0xfffffb0a#32 0x5e2#32 s13 1008 1016
      h13pc h13f2 (by
          fstep
          simp [h13x2])
  have h10_992 : memVal8 s10 992 = memVal8 s8 992 := (mv_slot h10m).trans (mv_slot h9m)
  have h10_1008 : memVal8 s10 1008 = memVal8 s9 1008 := mv_slot h10m
  have h10_1016 : memVal8 s10 1016 = memVal8 s7 1016 :=
    (mv_slot h10m).trans ((mv_slot h9m).trans (mv_slot h8m))
  have hDblEq :=
    edDbl4S4M_eq_edPointDouble (ExtPoint.mk (X0 % p25519) (Y0 % p25519) (Z0 % p25519) Tghost)
    (X3 := memVal8 s14 984) (Y3 := memVal8 s14 992) (Z3 := memVal8 s14 1000)
    (T3 := memVal8 s14 1008) h2S h3A h4B h6C h7v
    (by rw [h8v, mv_slot h7m, mv_slot h7m])
    (by rw [h9v, mv_slot h8m, (mv_slot h8m).trans (mv_slot h7m)])
    (by rw [h10v, mv_slot h9m, (mv_slot h9m).trans ((mv_slot h8m).trans (mv_slot h7m))])
    (by rw [mv_mul h14m, mv_mul h13m, mv_mul h12m, h11v, h10_1008])
    (by rw [mv_mul h14m, h13v, (mv_mul h12m).trans ((mv_mul h11m).trans h10_992),
        (mv_mul h12m).trans ((mv_mul h11m).trans h10_1016)])
    (by rw [mv_mul h14m, mv_mul h13m, h12v, mv_mul h11m, (mv_mul h11m).trans h10_992])
    (by rw [h14v, (mv_mul h13m).trans ((mv_mul h12m).trans ((mv_mul h11m).trans h10_1008)),
        (mv_mul h13m).trans ((mv_mul h12m).trans ((mv_mul h11m).trans h10_1016))])
  have hEqPcs : (((((((edDblP1Pcs ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5ac 3) ++ ([0x5b2#32] ++ feAddPcs))) ++
      ([0x5b4#32] ++ ([0x5b6#32] ++ feSubPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5b8 3) ++ ([0x5be#32] ++ feSubPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5c0 3) ++ ([0x5c6#32] ++ feAddPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5c8 3) ++ ([0x5ce#32] ++ feMulPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5d0 2) ++ ([0x5d4#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5d6 2) ++ ([0x5da#32] ++ feMulIpPcs))) ++
      (fastBlockPcs (decodeRangeTree core1Tree 0x5dc 2) ++ ([0x5e0#32] ++ feMulIpPcs)) =
      edDblPcs := by
        dsimp only [edDblPcs, edDblP1Pcs]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hF := h14F.trans (h13F.trans (h12F.trans (h11F.trans
    ((h10F.trans (h9F.trans (h8F.trans h7F))).f013.trans h6F))))
  refine ⟨s14, hEqPcs ▸ ((((((((hP1.trans h7).trans h8).trans h9).trans h10).trans h11).trans
      h12).trans h13).trans h14), h14pc, h14x2, hDblEq,
    core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul (core1ImemOk_of_mul
      (core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot (core1ImemOk_of_slot h6im
        (by decide) h7m) (by decide) h8m) (by decide) h9m) (by decide) h10m)
      (by decide) h11m) (by decide) h12m) (by decide) h13m) (by decide) h14m,
    hF.1, hF.2.1, h14f2, hF.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
