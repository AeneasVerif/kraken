/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.CommonSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulMasterRed
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SyncKit

/-!
# Shared 2-Core Multiplier Master Core & Core 2 Entrypoints (`P256.Verify4Bio.SharedMulMasterLoop`)

Exact `CoreIoExec` proofs for the shared master multiplier body (`a[0..2] * b[0..7]` 8-iteration
schoolbook loop + conditional ACK wait/clear + `montRed8_exec` from `SharedMulMasterRed`) across
both Core 0 (`0x0244..0x0570`) and Core 2 (`0x033c..0x0668`), plus Core 2's public entrypoints
`c2_fe_mul_2c_master_exec` (`0x0300`) and `c2_fe_mul_2c_nodisp_master_exec` (`0x0338`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

theorem regFile_set_x13_comm {rf : BioRegs} {r : Reg} (hr : r ≠ .x13)
    (v1 v2 : W32) : (rf.set .x13 v1).set r v2 = (rf.set r v2).set .x13 v1 := by
  cases rf; cases r <;> first | exact absurd rfl hr | rfl

theorem regFile_set_x13_ow {rf : BioRegs} (v1 v2 : W32) :
    (rf.set .x13 v1).set .x13 v2 = rf.set .x13 v2 := by
  cases rf; rfl

def masterBodyBase (isC0 : Bool) : Nat := if isC0 then 0x0244 else 0x033c
def masterWaitMask (isC0 : Bool) : BitVec 24 := if isC0 then 0x80#24 else 0x200#24
def masterAckMask (isC0 : Bool) : BitVec 24 := if isC0 then 0x40#24 else 0x100#24

/-! ## 1. Pure 3×8-Limb Product Step & Exact Arithmetic -/

noncomputable def mul3Step (a0 a1 a2 bj t1 t2 t0 : W32) : W32 × W32 × W32 × W32 :=
  let o0 := a0 * bj + t1
  let c0 := mulhu32 a0 bj + if o0.ult t1 then 1#32 else 0#32
  let s1 := a1 * bj + c0
  let t2' := t2 + s1
  let c1 := mulhu32 a1 bj + (if s1.ult c0 then 1#32 else 0#32) +
    (if t2'.ult s1 then 1#32 else 0#32)
  let s2 := a2 * bj + c1
  let t0' := t0 + s2
  let c2 := mulhu32 a2 bj + (if s2.ult c1 then 1#32 else 0#32) +
    (if t0'.ult s2 then 1#32 else 0#32)
  (o0, t2', t0', c2)

private theorem mul3Step_exact (a0 a1 a2 bj t1 t2 t0 : W32) :
    let (o0, t1', t2', t0') := mul3Step a0 a1 a2 bj t1 t2 t0
    o0.toNat + 2 ^ 32 * words32Nat [t1', t2', t0'] =
      words32Nat [a0, a1, a2] * bj.toNat + words32Nat [t1, t2, t0] := by
  dsimp only [mul3Step, words32Nat]
  let c0 := mulhu32 a0 bj + if (a0 * bj + t1).ult t1 then 1#32 else 0#32
  let s1 := a1 * bj + c0
  let c1 := mulhu32 a1 bj + (if s1.ult c0 then 1#32 else 0#32) +
    (if (t2 + s1).ult s1 then 1#32 else 0#32)
  have h0 := head_mac32_exact a0 bj t1
  have h1 := dwmac32_exact a1 bj t2 c0
  have h2 := dwmac32_exact a2 bj t0 c1
  dsimp only at h0 h1 h2
  grind

noncomputable def mul3Run (a0 a1 a2 : W32) :
    L32 → W32 × W32 × W32 → L32 × (W32 × W32 × W32)
  | [], st => ([], st)
  | bj :: rest, (t1, t2, t0) =>
    let (o, t1', t2', t0') := mul3Step a0 a1 a2 bj t1 t2 t0
    let (os, st') := mul3Run a0 a1 a2 rest (t1', t2', t0')
    (o :: os, st')

theorem mul3Run_exact (a0 a1 a2 : W32) (bs : L32) (t1 t2 t0 : W32) :
    let (os, (t1', t2', t0')) := mul3Run a0 a1 a2 bs (t1, t2, t0)
    os.length = bs.length ∧
    words32Nat (os ++ [t1', t2', t0']) =
      words32Nat [a0, a1, a2] * words32Nat bs + words32Nat [t1, t2, t0] := by
  induction bs generalizing t1 t2 t0 with
  | nil => simp [mul3Run, words32Nat]
  | cons bj rest ih =>
    dsimp only [mul3Run]
    have hs := mul3Step_exact a0 a1 a2 bj t1 t2 t0
    rcases hst : mul3Step a0 a1 a2 bj t1 t2 t0 with ⟨o, t1', t2', t0'⟩
    rw [hst] at hs; dsimp only at hs
    have ihr := ih t1' t2' t0'
    rcases hrun : mul3Run a0 a1 a2 rest (t1', t2', t0') with ⟨os, ⟨r1, r2, r3⟩⟩
    rw [hrun] at ihr; dsimp only at ihr ⊢
    refine ⟨by simp [ihr.1], ?_⟩
    rw [List.cons_append, words32Nat_cons, ihr.2, Nat.mul_add, ← Nat.add_assoc,
      Nat.add_comm o.toNat, Nat.add_assoc, hs,
      show words32Nat (bj :: rest) = bj.toNat + 2 ^ 32 * words32Nat rest from rfl,
      Nat.mul_add, Nat.mul_left_comm]
    omega

/-! ## 2. Certified Chunked Blocks (`<= 8` Ops Each) -/

noncomputable def mBodyInitOpsA (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x00, .imm .addi .x2 .x2 (-64), 2), (b + 0x02, .sw .x5 .x2 56, 2),
   (b + 0x04, .sw .x1 .x2 44, 2), (b + 0x06, .sw .x10 .x2 48, 2),
   (b + 0x08, .lw .x8 .x11 0, 2), (b + 0x0a, .lw .x9 .x11 4, 4),
   (b + 0x0e, .lw .x3 .x11 8, 4)]

noncomputable def mBodyInitOpsB (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x12, .imm .addi .x6 .x0 0, 4), (b + 0x16, .imm .addi .x7 .x0 0, 4),
   (b + 0x1a, .imm .addi .x5 .x0 0, 4), (b + 0x1e, .imm .addi .x4 .x2 0, 4),
   (b + 0x22, .imm .addi .x26 .x0 8, 4), (b + 0x26, .nop, 2)]

noncomputable def mul3HeadOps (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x10 .x12 0, 4), (pc + 0x04, .bin .mul .x13 .x8 .x10, 4),
   (pc + 0x08, .bin .mulhu .x1 .x8 .x10, 4), (pc + 0x0c, .bin .add .x13 .x13 .x6, 4),
   (pc + 0x10, .sw .x13 .x4 0, 4), (pc + 0x14, .bin .sltu .x15 .x13 .x6, 4),
   (pc + 0x18, .bin .add .x1 .x1 .x15, 4)]

noncomputable def mul3TailOps (pc : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .add .x13 .x0 .x7, 2), (pc + 0x02, .bin .add .x7 .x0 .x5, 2),
   (pc + 0x04, .bin .add .x5 .x0 .x6, 2), (pc + 0x06, .bin .add .x6 .x0 .x13, 2),
   (pc + 0x08, .imm .addi .x12 .x12 4, 2), (pc + 0x0a, .imm .addi .x4 .x4 4, 2),
   (pc + 0x0c, .imm .addi .x26 .x26 (-1), 2), (pc + 0x0e, .nop, 2)]

noncomputable def mLoopEndOps (b : Nat) : List (Nat × MegaMiniOp × Nat) :=
  [(b + 0x88, .sw .x6 .x2 32, 4), (b + 0x8c, .sw .x7 .x2 36, 4),
   (b + 0x90, .sw .x5 .x2 40, 4), (b + 0x94, .lw .x13 .x2 56, 4),
   (b + 0x98, .imm .andi .x13 .x13 4, 4)]

noncomputable def mDispOpsA (pc : Nat) (f : FifoId) : List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lwFifo f .x11 12, 4), (pc + 0x04, .lwFifo f .x11 16, 4),
   (pc + 0x08, .lw .x13 .x11 20, 2), (pc + 0x0a, .fifoPush f .x13, 2),
   (pc + 0x0c, .lwFifo f .x11 24, 4), (pc + 0x10, .lwFifo f .x11 28, 4),
   (pc + 0x14, .lwFifo f .x12 0, 4), (pc + 0x18, .lwFifo f .x12 4, 4)]

noncomputable def mDispOpsB (pc : Nat) (f : FifoId) (mode : Int64) : List
    (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x1c, .lwFifo f .x12 8, 4), (pc + 0x20, .lwFifo f .x12 12, 4),
   (pc + 0x24, .lwFifo f .x12 16, 4), (pc + 0x28, .lw .x13 .x12 20, 2),
   (pc + 0x2a, .fifoPush f .x13, 2), (pc + 0x2c, .lwFifo f .x12 24, 4),
   (pc + 0x30, .lwFifo f .x12 28, 4), (pc + 0x34, .imm .addi .x5 .x0 mode, 2)]

noncomputable def c2EpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x668, .imm .addi .x2 .x2 64, 2), (0x66a, .imm .addi .x13 .x0 256, 4),
   (0x66e, .evSet .x13, 2)]

theorem cert_mBodyInitA (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0) 7 =
      some (mBodyInitOpsA (masterBodyBase isC0)) := by cases isC0 <;> decide
theorem cert_mBodyInitB (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0x12) 6 =
      some (mBodyInitOpsB (masterBodyBase isC0)) := by cases isC0 <;> decide
private theorem cert_mul3Head (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0x28) 7 =
      some (mul3HeadOps (masterBodyBase isC0 + 0x28)) := by cases isC0 <;> decide
private theorem cert_mul3Mid1 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0x44) 8 =
      some (dwmacA0Ops (masterBodyBase isC0 + 0x44) .x9 .x7 .x1 .x14) := by cases isC0 <;> decide
private theorem cert_mul3Mid2 (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0x5c) 8 =
      some (dwmacA0Ops (masterBodyBase isC0 + 0x5c) .x3 .x5 .x14 .x6) := by cases isC0 <;> decide
private theorem cert_mul3Tail (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0x74) 8 =
      some (mul3TailOps (masterBodyBase isC0 + 0x74)) := by cases isC0 <;> decide
private theorem cert_mul3Br (isC0 : Bool) :
    checkBranchAt (masterCid isC0) (masterBodyBase isC0 + 0x84) 1 .x26 .x0 (-92) 4 = true := by
  cases isC0 <;> decide
theorem cert_mLoopEnd (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0x88) 5 =
      some (mLoopEndOps (masterBodyBase isC0)) := by cases isC0 <;> decide
theorem cert_mWaitBr (isC0 : Bool) :
    checkBranchAt (masterCid isC0) (masterBodyBase isC0 + 0x9c) 0 .x13 .x0 16 4 = true := by
  cases isC0 <;> decide
theorem cert_mWaitSet (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (masterBodyBase isC0 + 0xa0) 1 =
      some [(masterBodyBase isC0 + 0xa0, .imm .addi .x27 .x0 (if isC0 then 128 else 512), 4)] := by
  cases isC0 <;> decide
theorem cert_mWaitOp (isC0 : Bool) :
    checkEvWaitAt (masterCid isC0) (masterBodyBase isC0 + 0xa4) .x13 4 = true := by
  cases isC0 <;> decide
theorem cert_mWaitClr (isC0 : Bool) :
    checkEvClrAt (masterCid isC0) (masterBodyBase isC0 + 0xa8) .x27 4 = true := by
  cases isC0 <;> decide

theorem cert_mDispA (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (if isC0 then 0x1c8 else 0x300) 8 =
      some (mDispOpsA (if isC0 then 0x1c8 else 0x300) (masterFid isC0)) := by cases isC0 <;> decide
theorem cert_mDispB (isC0 : Bool) :
    decodeMegaBlock (masterCid isC0) (if isC0 then 0x1e4 else 0x31c) 8 =
      some (mDispOpsB (if isC0 then 0x1c8 else 0x300) (masterFid isC0) 4) :=
        by cases isC0 <;> decide
theorem cert_c2DispJmp : checkJalAt 2 0x336 .x0 6 2 = true := by decide
theorem cert_c2NodispInit :
    decodeMegaBlock 2 0x338 2 = some [(0x338, .imm .addi .x5 .x0 4, 2), (0x33a, .nop, 2)] :=
      by decide
theorem cert_c2Epi : decodeMegaBlock 2 0x668 3 = some c2EpiOps := by decide
theorem cert_c2EpiJmp : checkJalAt 2 0x670 .x0 (-1164) 2 = true := by decide

/-! ## 3. Shared 3×8-Limb Schoolbook Loop (`mul3x8_loop_exec`) -/

private theorem mul3x8_step_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem)
    (a0 a1 a2 bj t1 t2 t0 bPtr dstPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hpc : c0.pc = w32 (masterBodyBase isC0 + 0x28))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h8 : getSReg c0 .x8 = a0) (h9 : getSReg c0 .x9 = a1) (h3 : getSReg c0 .x3 = a2)
    (h6 : getSReg c0 .x6 = t1) (h7 : getSReg c0 .x7 = t2) (h5 : getSReg c0 .x5 = t0)
    (h12 : getSReg c0 .x12 = bPtr) (h4 : getSReg c0 .x4 = dstPtr) (h26 : getSReg c0 .x26 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hdStk : isMegaStackWordAddr (masterCid isC0) dstPtr) :
    let (o0, t1', t2', t0') := mul3Step a0 a1 a2 bj t1 t2 t0
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterBodyBase isC0 + (if k = 1 then 0x88 else 0x28)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded (masterCid isC0) im1 ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a0 ∧ getSReg c1 .x9 = a1 ∧ getSReg c1 .x3 = a2 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + 4#32 ∧ getSReg c1 .x4 = dstPtr + 4#32 ∧
      getSReg c1 .x26 = w32 (k - 1) := by
  dsimp only [mul3Step]
  let b := masterBodyBase isC0
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw4 : isWritableSReg .x4 = true := by decide
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  obtain ⟨o0, ho0⟩ : ∃ v : W32, a0 * bj + t1 = v := ⟨_, rfl⟩
  obtain ⟨c0v, hc0v⟩ : ∃ v : W32, mulhu32 a0 bj + (if o0.ult t1 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v : W32, a1 * bj + c0v = v := ⟨_, rfl⟩
  obtain ⟨t2', ht2'⟩ : ∃ v : W32, t2 + s1 = v := ⟨_, rfl⟩
  obtain ⟨c1v, hc1v⟩ : ∃ v : W32,
      mulhu32 a1 bj + (if s1.ult c0v then 1#32 else 0#32) + (if t2'.ult s1 then 1#32 else 0#32) =
        v :=
    ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ v : W32, a2 * bj + c1v = v := ⟨_, rfl⟩
  obtain ⟨t0', ht0'⟩ : ∃ v : W32, t0 + s2 = v := ⟨_, rfl⟩
  obtain ⟨c2v, hc2v⟩ : ∃ v : W32,
      mulhu32 a2 bj + (if s2.ult c1v then 1#32 else 0#32) + (if t0'.ult s2 then 1#32 else 0#32) =
        v :=
    ⟨_, rfl⟩
  let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
  have hld1 : MegaImemLoaded (masterCid isC0) im1 := megaImemLoaded_writeWord_stack hld hdStk
  -- Part 1: mul3HeadOps (7 ops, x13-independent)
  have hpcH : (evalMegaBlock (mul3HeadOps (b + 0x28)) c0 im0 []).1.pc = w32 (b + 0x44) := by
    rw [evalMegaBlock_pc, hpc]; dsimp only [blockBytes, mul3HeadOps, b,
      masterBodyBase]; cases isC0 <;> decide
  let rH := evalMegaBlock (mul3HeadOps (b + 0x28)) c0 im0 []
  have hblkH_x13 : CoreIoExec (masterCid isC0) rH.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = rH.1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (masterCid isC0) im) := by
    refine (CoreIoExec.exists_elim (α := W32)
      (P := fun v c im => c = setSReg c0 .x13 v ∧ im = im0) ?_).conseq
      (fun _ _ ⟨⟨v, hc⟩, him⟩ => ⟨v, hc, him⟩) (fun _ _ h => h)
    intro v
    let cv := setSReg c0 .x13 v
    have hpcv : cv.pc = w32 (b + 0x28) := by simp only [cv, setSReg_pc, hpc, b]
    have hntv : cv.trapped = false := by simp only [cv, setSReg_trapped, hnt]
    have hnpv : cv.pendingWb = none := by simp only [cv, setSReg_pendingWb, hnp]
    have h8v : getSReg cv .x8 = a0 :=
      by simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h8]
    have h6v : getSReg cv .x6 = t1 :=
      by simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h6]
    have h12v : getSReg cv .x12 = bPtr :=
      by simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h12]
    have h4v : getSReg cv .x4 = dstPtr :=
      by simp only [cv, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h4]
    have hpHv : MegaBlockPre (masterCid isC0) (mul3HeadOps (b + 0x28)) cv im0 [] := by
      simp only [mul3HeadOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, h12v, h4v, i64w (0 : Int64) 0#32, BitVec.add_zero]
      exact ⟨hbLoc, trivial, trivial, trivial, hdStk, trivial, trivial, trivial⟩
    have hblk := coreIoExec_of_megaBlock (masterCid isC0) 7 (b + 0x28) (mul3HeadOps (b + 0x28))
      (cert_mul3Head isC0) cv im0 [] hpcv hntv hnpv hld hpHv
    dsimp only at hblk
    have htrEq : (evalMegaBlock (mul3HeadOps (b + 0x28)) cv im0 []).2.2.2 = rH.2.2.2 := rfl
    have himHv : (evalMegaBlock (mul3HeadOps (b + 0x28)) cv im0 []).2.1 = im1 := by
      simp only [mul3HeadOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, h12v, h4v, h8v, h6v, i64w (0 : Int64) 0#32, BitVec.add_zero,
        hbVal, ho0, im1]
    have hcHv : (evalMegaBlock (mul3HeadOps (b + 0x28)) cv im0 []).1 = rH.1 := by
      dsimp only [rH, mul3HeadOps, evalMegaBlock, execMegaMini, evalMegaBinOp]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
        cv, h12, h8, h6, i64w (0 : Int64) 0#32, BitVec.add_zero, hbVal]
      simp only [setSReg]
      rw [regFile_set_x13_comm (r := .x10) (by decide), regFile_set_x13_ow]
    rw [htrEq] at hblk
    exact hblk.conseq (fun _ _ h => h) (fun c im h => ⟨hcHv ▸ h.1, himHv ▸ h.2.1, h.2.2⟩)
  have hregH : getSReg rH.1 .x1 = c0v ∧ getSReg rH.1 .x10 = bj ∧
      getSReg rH.1 .x8 = a0 ∧ getSReg rH.1 .x9 = a1 ∧ getSReg rH.1 .x3 = a2 ∧
      getSReg rH.1 .x7 = t2 ∧ getSReg rH.1 .x5 = t0 ∧ getSReg rH.1 .x12 = bPtr ∧
      getSReg rH.1 .x4 = dstPtr ∧ getSReg rH.1 .x26 = w32 k ∧ getSReg rH.1 .x2 = getSReg c0 .x2 :=
        by
    simp only [rH, mul3HeadOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, h12, h4, h8, h9, h3, h6, h7, h5, h26,
      i64w (0 : Int64) 0#32, BitVec.add_zero, hbVal, rvMulhu_eq_mulhu32, ho0, hc0v, and_self]
  obtain ⟨cH, trH, hblkH', hpcH', htrH', hnpH', hcmH', hregH'⟩ :
      ∃ cH trH,
        CoreIoExec (masterCid isC0) trH (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
          (fun c im => c = cH ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (masterCid isC0) im) ∧
        cH.pc = w32 (b + 0x44) ∧ cH.trapped = false ∧ cH.pendingWb = none ∧ commProj trH = [] ∧
        (getSReg cH .x1 = c0v ∧ getSReg cH .x10 = bj ∧ getSReg cH .x8 = a0 ∧ getSReg cH .x9 = a1 ∧
          getSReg cH .x3 = a2 ∧ getSReg cH .x7 = t2 ∧ getSReg cH .x5 = t0 ∧
          getSReg cH .x12 = bPtr ∧ getSReg cH .x4 = dstPtr ∧ getSReg cH .x26 = w32 k ∧
          getSReg cH .x2 = getSReg c0 .x2) :=
    ⟨rH.1, rH.2.2.2, hblkH_x13,
      hpcH, (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, rfl,
        hregH⟩
  -- Part 2: dwmacA0 (a1, x7, x1 -> x14) (8 ops)
  obtain ⟨hpM1, hpcM1, himM1, _, hcmM1, h7M1, h14M1, hfrM1⟩ :=
    eval_dwmacA0 (masterCid isC0) (b + 0x44) .x9 .x7 .x1 .x14 cH im1 []
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpcH'
  let rM1 := evalMegaBlock (dwmacA0Ops (b + 0x44) .x9 .x7 .x1 .x14) cH im1 []
  have hblkM1 := coreIoExec_of_megaBlock (masterCid isC0) 8 (b + 0x44)
    (dwmacA0Ops (b + 0x44) .x9 .x7 .x1 .x14) (cert_mul3Mid1 isC0) cH im1 [] hpcH' htrH' hnpH' hld1
      hpM1
  dsimp only at hblkM1
  rw [hregH'.2.2.2.1, hregH'.2.1, hregH'.2.2.2.2.2.1, hregH'.1, hs1, ht2'] at h7M1 h14M1
  rw [hc1v] at h14M1
  obtain ⟨cM1, trM1, hblkM1', hpcM1', htrM1', hnpM1', hcmM1', h7M1', h14M1', hfrM1'⟩ :
      ∃ cM1 trM1,
        CoreIoExec (masterCid isC0) trM1 (fun c im => c = cH ∧ im = im1)
          (fun c im => c = cM1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (masterCid isC0) im) ∧
        cM1.pc = w32 (b + 0x5c) ∧ cM1.trapped = false ∧ cM1.pendingWb = none ∧ commProj trM1 = [] ∧
        getSReg cM1 .x7 = t2' ∧ getSReg cM1 .x14 = c1v ∧
        ∀ reg, reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x7 → reg ≠ .x14 →
          getSReg cM1 reg = getSReg cH reg :=
    ⟨rM1.1, rM1.2.2.2, hblkM1.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, himM1 ▸ h.2.1, h.2.2⟩),
      by rw [show b + 0x44 + 24 = b + 0x5c by omega] at hpcM1; exact hpcM1,
      (evalMegaBlock_trapped ..).trans htrH', (evalMegaBlock_pendingWb ..).trans hnpH',
      hcmM1, h7M1, h14M1, hfrM1⟩
  -- Part 3: dwmacA0 (a2, x5, x14 -> x6) (8 ops)
  obtain ⟨hpM2, hpcM2, himM2, _, hcmM2, h5M2, h6M2, hfrM2⟩ :=
    eval_dwmacA0 (masterCid isC0) (b + 0x5c) .x3 .x5 .x14 .x6 cM1 im1 []
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpcM1'
  let rM2 := evalMegaBlock (dwmacA0Ops (b + 0x5c) .x3 .x5 .x14 .x6) cM1 im1 []
  have hblkM2 := coreIoExec_of_megaBlock (masterCid isC0) 8 (b + 0x5c)
    (dwmacA0Ops (b + 0x5c) .x3 .x5 .x14 .x6) (cert_mul3Mid2 isC0) cM1 im1 [] hpcM1' htrM1' hnpM1'
      hld1 hpM2
  dsimp only at hblkM2
  rw [(hfrM1' .x3 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.2.2.1,
      (hfrM1' .x10 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.1,
      (hfrM1' .x5 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.2.2.2.2.1,
      h14M1', hs2, ht0'] at h5M2 h6M2
  rw [hc2v] at h6M2
  obtain ⟨cM2, trM2, hblkM2', hpcM2', htrM2', hnpM2', hcmM2', h5M2', h6M2', hfrM2'⟩ :
      ∃ cM2 trM2,
        CoreIoExec (masterCid isC0) trM2 (fun c im => c = cM1 ∧ im = im1)
          (fun c im => c = cM2 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded (masterCid isC0) im) ∧
        cM2.pc = w32 (b + 0x74) ∧ cM2.trapped = false ∧ cM2.pendingWb = none ∧ commProj trM2 = [] ∧
        getSReg cM2 .x5 = t0' ∧ getSReg cM2 .x6 = c2v ∧
        ∀ reg, reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x5 → reg ≠ .x6 →
          getSReg cM2 reg = getSReg cM1 reg :=
    ⟨rM2.1, rM2.2.2.2, hblkM2.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, himM2 ▸ h.2.1, h.2.2⟩),
      by rw [show b + 0x5c + 24 = b + 0x74 by omega] at hpcM2; exact hpcM2,
      (evalMegaBlock_trapped ..).trans htrM1', (evalMegaBlock_pendingWb ..).trans hnpM1',
      hcmM2, h5M2, h6M2, hfrM2⟩
  -- Part 4: mul3TailOps (8 ops) + bne
  have hpT : MegaBlockPre (masterCid isC0) (mul3TailOps (b + 0x74)) cM2 im1 [] := by
    simp [mul3TailOps, MegaBlockPre, MegaMiniPre]
  let rT := evalMegaBlock (mul3TailOps (b + 0x74)) cM2 im1 []
  have hblkT := coreIoExec_of_megaBlock (masterCid isC0) 8 (b + 0x74) (mul3TailOps (b + 0x74))
    (cert_mul3Tail isC0) cM2 im1 [] hpcM2' htrM2' hnpM2' hld1 hpT
  dsimp only at hblkT
  have hpcT : rT.1.pc = w32 (b + 0x84) := by
    rw [evalMegaBlock_pc, hpcM2']; dsimp only [blockBytes, mul3TailOps, b,
      masterBodyBase]; cases isC0 <;> decide
  have htrT : rT.1.trapped = false := (evalMegaBlock_trapped ..).trans htrM2'
  have hnpT : rT.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpM2'
  have hm2_7 : getSReg cM2 .x7 = t2' :=
    (hfrM2' .x7 (by decide) (by decide) (by decide) (by decide)).trans h7M1'
  have hm2_12 : getSReg cM2 .x12 = bPtr :=
    (hfrM2' .x12 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x12 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.2.2.2.2.2.1)
  have hm2_4 : getSReg cM2 .x4 = dstPtr :=
    (hfrM2' .x4 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x4 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.2.2.2.2.2.2.1)
  have hm2_26 : getSReg cM2 .x26 = w32 k :=
    (hfrM2' .x26 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x26 (by decide) (by decide) (by decide) (by decide)).trans
        hregH'.2.2.2.2.2.2.2.2.2.1)
  have hm2_2 : getSReg cM2 .x2 = getSReg c0 .x2 :=
    (hfrM2' .x2 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x2 (by decide) (by decide) (by decide) (by decide)).trans
        hregH'.2.2.2.2.2.2.2.2.2.2)
  have hm2_8 : getSReg cM2 .x8 = a0 :=
    (hfrM2' .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x8 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.1)
  have hm2_9 : getSReg cM2 .x9 = a1 :=
    (hfrM2' .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x9 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.2.1)
  have hm2_3 : getSReg cM2 .x3 = a2 :=
    (hfrM2' .x3 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfrM1' .x3 (by decide) (by decide) (by decide) (by decide)).trans hregH'.2.2.2.2.1)
  have hregT : getSReg rT.1 .x2 = getSReg c0 .x2 ∧ getSReg rT.1 .x8 = a0 ∧ getSReg rT.1 .x9 = a1 ∧
      getSReg rT.1 .x3 = a2 ∧ getSReg rT.1 .x6 = t2' ∧ getSReg rT.1 .x7 = t0' ∧
      getSReg rT.1 .x5 = c2v ∧ getSReg rT.1 .x12 = bPtr + 4#32 ∧ getSReg rT.1 .x4 = dstPtr + 4#32 ∧
      getSReg rT.1 .x26 = w32 (k - 1) := by
    simp only [rT, mul3TailOps, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw4, getSReg_setSReg_ite _ hw5,
      getSReg_setSReg_ite _ hw6, getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw26, reduceCtorEq, ↓reduceIte,
      hm2_2, hm2_8, hm2_9, hm2_3, hm2_7, h5M2', h6M2', hm2_12, hm2_4, hm2_26,
      show getSReg cM2 .x0 = 0#32 from rfl, BitVec.zero_add, i64w (4 : Int64) 4#32,
      bv32_add_neg1 k hk1 (by omega), and_self]
  have hbr := coreIoExec_branch_tgt (masterCid isC0) (b + 0x84) 1 .x26 .x0 (-92) 4
    (w32 (b + 0x28)) (w32 (b + 0x88)) (cert_mul3Br isC0)
    (by cases isC0 <;> decide) (by cases isC0 <;> decide)
    (by apply bv32_even_and_not1 <;> cases isC0 <;> simp [b, masterBodyBase])
    rT.1 im1 hpcT htrT hnpT hld1
  have hcond : branchCond 1 (getSReg rT.1 .x26) (getSReg rT.1 .x0) = decide (k ≠ 1) := by
    rw [hregT.2.2.2.2.2.2.2.2.2]
    change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
    by_cases hk : k = 1
    · subst hk; decide
    · have hne : w32 (k - 1) ≠ 0#32 := by
        intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
      simp [bne, beq_false_of_ne hne, hk]
  have hrun := (((hblkH'.trans (hblkM1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkM2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hbr.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  rw [ho0, hc0v, hs1, ht2', hc1v, hs2, ht0', hc2v]
  let npc := if branchCond 1 (getSReg rT.1 .x26) (getSReg rT.1 .x0) then w32 (b + 0x28)
    else w32 (b + 0x88)
  let cFin := { rT.1 with pc := npc }
  refine ⟨_, cFin,
    by simp only [commProj_append, hcmH', hcmM1', hcmM2']; rfl,
    hrun, by dsimp only [cFin, npc, b]; rw [hcond]; by_cases hk : k = 1 <;> simp [hk], htrT, hnpT,
      hld1,
    by rw [getSReg_with_pc]; exact hregT.1, by rw [getSReg_with_pc]; exact hregT.2.1,
    by rw [getSReg_with_pc]; exact hregT.2.2.1, by rw [getSReg_with_pc]; exact hregT.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregT.2.2.2.2.1,
      by rw [getSReg_with_pc]; exact hregT.2.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregT.2.2.2.2.2.2.1,
      by rw [getSReg_with_pc]; exact hregT.2.2.2.2.2.2.2.1,
    by rw [getSReg_with_pc]; exact hregT.2.2.2.2.2.2.2.2.1,
      by rw [getSReg_with_pc]; exact hregT.2.2.2.2.2.2.2.2.2⟩

theorem mul3x8_loop_x13_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem)
    (a0 a1 a2 : W32) (bPtr dstPtr : W32) (bs : L32) (t1 t2 t0 : W32)
    (hbs1 : 1 ≤ bs.length) (hbs8 : bs.length ≤ 8)
    (hpc : c0.pc = w32 (masterBodyBase isC0 + 0x28))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h8 : getSReg c0 .x8 = a0) (h9 : getSReg c0 .x9 = a1) (h3 : getSReg c0 .x3 = a2)
    (h6 : getSReg c0 .x6 = t1) (h7 : getSReg c0 .x7 = t2) (h5 : getSReg c0 .x5 = t0)
    (h12 : getSReg c0 .x12 = bPtr) (h4 : getSReg c0 .x4 = dstPtr)
    (h26 : getSReg c0 .x26 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs)
    (hdLo : megaImageBytes (masterCid isC0) ≤ dstPtr.toNat)
    (hdAlign : dstPtr.toNat % 4 = 0) (hdHi : dstPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hdisj : bPtr.toNat + 4 * bs.length ≤ dstPtr.toNat ∨
      dstPtr.toNat + 4 * bs.length ≤ bPtr.toNat) :
    let (os, (t1', t2', t0')) := mul3Run a0 a1 a2 bs (t1, t2, t0)
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterBodyBase isC0 + 0x88) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded (masterCid isC0) im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + bs.length) ∧
      readWords im1 dstPtr bs.length = os ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧ getSReg c1 .x5 = t0' := by
  have hself : ∀ c : CSt, setSReg c .x13 (getSReg c .x13) = c := fun c => by cases c; rfl
  induction bs generalizing c0 im0 bPtr dstPtr t1 t2 t0 with
  | nil => cases hbs1
  | cons bj rest ih =>
    simp only [List.length_cons] at hbs1 hbs8 h26 hbHi hbRead hdHi hdisj
    rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
    injection hbRead with hbjVal hrestRead
    obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, h2_1, h8_1, h9_1, h3_1,
      h6_1, h7_1, h5_1, h12_1, h4_1, h26_1⟩ :=
      mul3x8_step_exec isC0 c0 im0 a0 a1 a2 bj t1 t2 t0 bPtr dstPtr (rest.length + 1)
        (by omega) hbs8 hpc hnt hnp hld h8 h9 h3 h6 h7 h5 h12 h4 h26
        ⟨by omega, hbAlign⟩ hbjVal ⟨hdLo, by omega, hdAlign⟩
    let o0 := a0 * bj + t1
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
    have hag1 : imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    cases rest with
    | nil =>
      simp only [mul3Run, mul3Step, List.length_nil] at hpc1 ⊢
      have hrd1 : readWords im1 dstPtr 1 = [o0] := by
        rw [readWords_cons im1 dstPtr 0 (by omega)]
        simp [readWords, im1, WordMem.readWord_writeWord_same]
      refine ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hrd1, h2_1, h6_1, h7_1, h5_1⟩
    | cons b2 rest2 =>
      simp only [List.length_cons] at hpc1 h26_1 hbs8 hbHi hdHi hrestRead hdisj
      have hne1 : rest2.length + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte] at hpc1
      have hb4Nat : (bPtr + 4#32).toNat = bPtr.toNat + 4 := w32_add_nat_eq bPtr 4 (by omega)
      have hd4Nat : (dstPtr + 4#32).toNat = dstPtr.toNat + 4 := w32_add_nat_eq dstPtr 4 (by omega)
      have hrestRead1 : readWords im1 (bPtr + 4#32) (rest2.length + 1) = b2 :: rest2 := by
        rw [← hrestRead]
        apply readWords_eq_of_agreeOutside hag1 (by omega) (by omega)
        rcases hdisj with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hih := ih c1 im1 (bPtr + 4#32) (dstPtr + 4#32) _ _ _
        (by simp) (by simp; omega) hpc1 hnt1 hnp1 hld1 h8_1 h9_1 h3_1 h6_1 h7_1 h5_1
        h12_1 h4_1 (by simpa [Nat.add_sub_cancel] using h26_1)
        (by omega) (by simp; omega) (by simpa using hrestRead1)
        (by omega) (by omega) (by simp; omega)
        (by simp only [List.length_cons, hb4Nat, hd4Nat]; omega)
      rcases hRun : mul3Run a0 a1 a2 (b2 :: rest2) _ with ⟨os2, ⟨f1, f2, f3⟩⟩
      rw [hRun] at hih; dsimp only at hih
      rw [show mul3Run a0 a1 a2 (bj :: b2 :: rest2) (t1, t2, t0) = (o0 :: os2, (f1, f2, f3)) by
        unfold mul3Run; dsimp only [mul3Step, o0]; rw [hRun]]
      dsimp only [List.length_cons]
      obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2, hrd2, h2_2, h6_2, h7_2,
        h5_2⟩ := hih
      have hag12 : imemAgreeOutside im0 im2 (dstPtr.toNat / 4)
          (dstPtr.toNat / 4 + (rest2.length + 1 + 1)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hag2 (by omega) (by simp [hd4Nat]; omega))
      have ho0Eq : im2.readWord (dstPtr.extractLsb' 2 10) = o0 := by
        have hi : (dstPtr.extractLsb' 2 10).toNat < (dstPtr + 4#32).toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            hd4Nat]; omega
        rw [hag2 _ (Or.inl hi)]; exact WordMem.readWord_writeWord_same _ _ _
      have hrd12 : readWords im2 dstPtr (rest2.length + 1 + 1) = o0 :: os2 := by
        rw [readWords_cons im2 dstPtr (rest2.length + 1) (by omega), ho0Eq]
        simpa using congrArg (o0 :: ·) hrd2
      refine ⟨tr1 ++ tr2, c2, im2, by rw [commProj_append, hcm1, hcm2]; rfl,
        hex1.trans (hex2.conseq (fun c im h => ⟨⟨_, h.1.trans (hself c1).symm⟩,
          h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, hld2, hag12, hrd12, h2_2.trans h2_1, h6_2, h7_2, h5_2⟩

theorem mul3x8_loop_exec (isC0 : Bool) (c0 : CSt) (im0 : Imem)
    (a0 a1 a2 : W32) (bPtr dstPtr : W32) (bs : L32) (t1 t2 t0 : W32)
    (hbs1 : 1 ≤ bs.length) (hbs8 : bs.length ≤ 8)
    (hpc : c0.pc = w32 (masterBodyBase isC0 + 0x28))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (masterCid isC0) im0)
    (h8 : getSReg c0 .x8 = a0) (h9 : getSReg c0 .x9 = a1) (h3 : getSReg c0 .x3 = a2)
    (h6 : getSReg c0 .x6 = t1) (h7 : getSReg c0 .x7 = t2) (h5 : getSReg c0 .x5 = t0)
    (h12 : getSReg c0 .x12 = bPtr) (h4 : getSReg c0 .x4 = dstPtr)
    (h26 : getSReg c0 .x26 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs)
    (hdLo : megaImageBytes (masterCid isC0) ≤ dstPtr.toNat)
    (hdAlign : dstPtr.toNat % 4 = 0) (hdHi : dstPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hdisj : bPtr.toNat + 4 * bs.length ≤ dstPtr.toNat ∨
      dstPtr.toNat + 4 * bs.length ≤ bPtr.toNat) :
    let (os, (t1', t2', t0')) := mul3Run a0 a1 a2 bs (t1, t2, t0)
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec (masterCid isC0) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (masterCid isC0) im) ∧
      c1.pc = w32 (masterBodyBase isC0 + 0x88) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded (masterCid isC0) im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + bs.length) ∧
      readWords im1 dstPtr bs.length = os ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧ getSReg c1 .x5 = t0' := by
  have h := mul3x8_loop_x13_exec isC0 c0 im0 a0 a1 a2 bPtr dstPtr bs t1 t2 t0 hbs1 hbs8
    hpc hnt hnp hld h8 h9 h3 h6 h7 h5 h12 h4 h26 hbAlign hbHi hbRead hdLo hdAlign hdHi hdisj
  rcases hr : mul3Run a0 a1 a2 bs (t1, t2, t0) with ⟨os, ⟨t1', t2', t0'⟩⟩
  dsimp only at h ⊢
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ := h
  rw [hr] at hrest
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun c im hc => ⟨⟨getSReg c0 .x13, by rw [hc.1]; cases c0; rfl⟩, hc.2⟩)
      (fun _ _ h => h), hrest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
