/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedMulSlave

/-!
# Shared 2-Core Distributed Multiplier Slave Loops (`P256.Verify4Bio.SharedMulSlaveLoops`)

Loop-level `CoreIoExec` proofs for `fe_mul_2c_slave` / `fe_mul_2c_nodisp_slave` across
Core 1 (`F0`, `0x0218`) and Core 3 (`F1`, `0x0008`):
- `p1a_loop_exec`: Pass 1a (`j = 0..3`, pushes `paLo[0..3]`),
- `p1b_loop_exec`: Pass 1b (`j = 4..7`, stores `paHi[0..3]` to `32..44(sp)`),
- `p2a_loop_exec`: Pass 2a (`j = 0..3`, row 7 + `paHi[0..3]`),
- `p2b_epilogue_exec`: Pass 2b (`j = 4..7`, row 7 + registers, final carry, `ret`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

theorem w32_add_nat_eq (a : W32) (k : Nat) (h : a.toNat + k < 2 ^ 32) :
    (a + w32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt h]

theorem addr_off_stack (cid : CoreId) (sp : W32) (off : Nat)
    (hlo : megaImageBytes cid ≤ sp.toNat) (hhi : sp.toNat + off < 0x1000)
    (hsp4 : sp.toNat % 4 = 0) (hoff4 : off % 4 = 0) :
    isMegaStackWordAddr cid (sp + w32 off) := by
  have hn := w32_add_nat_eq sp off (by omega)
  exact ⟨by omega, by omega, by omega⟩

theorem addr_off_local (base : W32) (off : Nat)
    (hhi : base.toNat + off < 0x1000) (hb4 : base.toNat % 4 = 0) (hoff4 : off % 4 = 0) :
    isLocalWordAddr (base + w32 off) := by
  have hn := w32_add_nat_eq base off (by omega)
  exact ⟨by omega, by omega⟩

theorem w32_extract_eq_of_add (a : W32) (off : Nat) (h : a.toNat + off < 0x1000) :
    ((a + w32 off).extractLsb' 2 10).toNat = (a.toNat + off) / 4 := by
  have hn := w32_add_nat_eq a off (by omega)
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hn]
  omega

theorem readWord_writeWord_of_ne_addr (im : Imem) (a1 a2 v : W32)
    (h1 : a1.toNat < 0x1000) (h2 : a2.toNat < 0x1000) (hne : a1.toNat / 4 ≠ a2.toNat / 4) :
    (im.writeWord (a1.extractLsb' 2 10) v).readWord (a2.extractLsb' 2 10) =
      im.readWord (a2.extractLsb' 2 10) := by
  apply WordMem.readWord_writeWord_ne
  intro heq
  apply hne
  have := congrArg BitVec.toNat heq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
  omega

/-! ## 1. Pass 1a Loop (`j = 0..3`, 4 Iterations) -/

private theorem p1a_step_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x60))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj) :
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    ∃ tr c1,
      commProj tr = [.fifoPush (slaveFid isC1) o0] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + (if k = 1 then 0xd0 else 0x60)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a3 ∧ getSReg c1 .x9 = a4 ∧
      getSReg c1 .x3 = a5 ∧ getSReg c1 .x4 = a6 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + 4#32 ∧ getSReg c1 .x27 = w32 (k - 1) := by
  dsimp only [p1Step]
  obtain ⟨hpre, hpcM, himM, hcmM, h2, h8, h9, h3, h4, h6, h7, h26, h5, h12, h27⟩ :=
    eval_p1a_body isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr k hk1 hk4
      hpc hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 hx27 hbLoc hbVal
  let r := evalMegaBlock (p1aBodyOps isC1) c0 im0 []
  have htrR : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpR : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 37 (slaveBase isC1 + 0x60)
    (p1aBodyOps isC1) (cert_p1aBody isC1) c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hbr := coreIoExec_branch_tgt (slaveCid isC1) (slaveBase isC1 + 0xcc) 1 .x27 .x0 (-108) 4
    (w32 (slaveBase isC1 + 0x60)) (w32 (slaveBase isC1 + 0xd0)) (cert_p1aBr isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)
    (slave_pc_even isC1 0x60 (by decide) (by decide)) r.1 r.2.1 hpcM htrR hnpR (himM ▸ hld)
  have hrun := hblk.trans (hbr.conseq (fun c im h => ⟨h.1, h.2.1⟩)
    (Q' := fun c im => c = _ ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im)
    (fun c im h => ⟨h.1, himM ▸ h.2.1, h.2.2⟩))
  have hcond : branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0) = decide (k ≠ 1) := by
    rw [h27]
    change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
    by_cases hk : k = 1
    · subst hk
      decide
    · have hne : w32 (k - 1) ≠ 0#32 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofNat] at this
        omega
      simp [bne, beq_false_of_ne hne, hk]
  refine ⟨r.2.2.2 ++ [(w32 (slaveBase isC1 + 0xcc), .pure)],
    { r.1 with pc := if branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0)
        then w32 (slaveBase isC1 + 0x60) else w32 (slaveBase isC1 + 0xd0) },
    by rw [commProj_append, hcmM]; rfl, hrun,
    by rw [hcond]; by_cases hk : k = 1 <;> simp [hk], htrR, hnpR,
    by rw [getSReg_with_pc]; exact h2, by rw [getSReg_with_pc]; exact h8,
    by rw [getSReg_with_pc]; exact h9, by rw [getSReg_with_pc]; exact h3,
    by rw [getSReg_with_pc]; exact h4, by rw [getSReg_with_pc]; exact h6,
    by rw [getSReg_with_pc]; exact h7, by rw [getSReg_with_pc]; exact h26,
    by rw [getSReg_with_pc]; exact h5, by rw [getSReg_with_pc]; exact h12,
    by rw [getSReg_with_pc]; exact h27⟩

theorem p1a_loop_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 : W32) (bPtr : W32) (bs : L32) (t1 t2 x26 t0 : W32)
    (hbs1 : 1 ≤ bs.length) (hbs4 : bs.length ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x60))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (hx27 : getSReg c0 .x27 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs) :
    let (os, (t1', t2', x26', t0')) := p1Run a3 a4 a5 a6 bs (t1, t2, x26, t0)
    ∃ tr c1,
      commProj tr = os.map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + 0xd0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a3 ∧ getSReg c1 .x9 = a4 ∧
      getSReg c1 .x3 = a5 ∧ getSReg c1 .x4 = a6 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + w32 (4 * bs.length) := by
  induction bs generalizing c0 bPtr t1 t2 x26 t0 with
  | nil => cases hbs1
  | cons bj rest ih =>
    simp only [List.length_cons] at hbs1 hbs4 hx27 hbHi hbRead
    rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
    injection hbRead with hbjVal hrestRead
    have hbLoc : isLocalWordAddr bPtr := ⟨by omega, hbAlign⟩
    obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h2_1, h8_1, h9_1, h3_1, h4_1, h6_1, h7_1,
      h26_1, h5_1, h12_1, h27_1⟩ :=
      p1a_step_exec isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr (rest.length + 1)
        (by omega) hbs4 hpc hnt hnp hld hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 hx27 hbLoc hbjVal
    cases rest with
    | nil =>
      simp only [p1Run, List.length_nil] at hpc1 h27_1 ⊢
      refine ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h2_1, h8_1, h9_1, h3_1, h4_1, h6_1, h7_1,
        h26_1, h5_1, by simpa using h12_1⟩
    | cons b2 rest2 =>
      simp only [List.length_cons] at hpc1 h27_1 hbs4 hbHi hrestRead
      have hne1 : rest2.length + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte] at hpc1
      have hb4Nat : (bPtr + 4#32).toNat = bPtr.toNat + 4 := w32_add_nat_eq bPtr 4 (by omega)
      have hih := ih c1 (bPtr + 4#32) _ _ _ _ (by simp) (by simp; omega)
        hpc1 hnt1 hnp1 h8_1 h9_1 h3_1 h4_1 h6_1 h7_1 h26_1 h5_1 h12_1
        (by simpa [Nat.add_sub_cancel] using h27_1)
        (by omega) (by simp; omega) (by simpa using hrestRead)
      rcases hRun : p1Run a3 a4 a5 a6 (b2 :: rest2) _ with ⟨os2, ⟨f1, f2, f3, f4⟩⟩
      rw [hRun] at hih
      dsimp only at hih
      rw [show p1Run a3 a4 a5 a6 (bj :: b2 :: rest2) (t1, t2, x26, t0) =
          ((a3 * bj + t1) :: os2, (f1, f2, f3, f4)) by
        unfold p1Run; dsimp only [p1Step]; rw [hRun]]
      dsimp only [List.length_cons]
      obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h2_2, h8_2, h9_2, h3_2, h4_2, h6_2, h7_2,
        h26_2, h5_2, h12_2⟩ := hih
      have hptr : bPtr + 4#32 + w32 (4 * (rest2.length + 1)) =
          bPtr + w32 (4 * (rest2.length + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      refine ⟨tr1 ++ tr2, c2, by rw [commProj_append, hcm1, hcm2]; rfl,
        hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, h2_2.trans h2_1, h8_2, h9_2, h3_2, h4_2, h6_2, h7_2, h26_2, h5_2,
        by rw [h12_2]; simpa using hptr⟩

/-! ## 2. Pass 1b Loop (`j = 4..7`, Stores `paHi[0..3]` at `32..44(sp)`) -/

private theorem eval_p1b_tail (cid : CoreId) (pc : Nat) (c0 : CSt) (im0 : Imem) (pops : L32)
    (bPtr dstPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hpc : c0.pc = w32 pc)
    (ha2 : getSReg c0 .x12 = bPtr) (ha1 : getSReg c0 .x11 = dstPtr)
    (hx27 : getSReg c0 .x27 = w32 k) :
    let tail : List (Nat × MegaMiniOp × Nat) :=
      [(pc, .bin .add .x6 .x0 .x7, 2), (pc + 2, .bin .add .x7 .x0 .x26, 2),
       (pc + 4, .bin .add .x26 .x0 .x5, 2), (pc + 6, .bin .add .x5 .x0 .x14, 2),
       (pc + 8, .imm .addi .x12 .x12 4, 2), (pc + 10, .imm .addi .x11 .x11 4, 2),
       (pc + 12, .imm .addi .x27 .x27 (-1), 2), (pc + 14, .nop, 2)]
    MegaBlockPre cid tail c0 im0 pops ∧
    let r := evalMegaBlock tail c0 im0 pops
    r.1.pc = w32 (pc + 16) ∧ r.2.1 = im0 ∧ r.2.2.1 = pops ∧ commProj r.2.2.2 = [] ∧
    getSReg r.1 .x6 = getSReg c0 .x7 ∧ getSReg r.1 .x7 = getSReg c0 .x26 ∧
    getSReg r.1 .x26 = getSReg c0 .x5 ∧ getSReg r.1 .x5 = getSReg c0 .x14 ∧
    getSReg r.1 .x12 = bPtr + 4#32 ∧ getSReg r.1 .x11 = dstPtr + 4#32 ∧
    getSReg r.1 .x27 = w32 (k - 1) ∧
    ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x26 → reg ≠ .x5 →
      reg ≠ .x12 → reg ≠ .x11 → reg ≠ .x27 → getSReg r.1 reg = getSReg c0 reg := by
  have hpc16 : w32 pc + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = w32 (pc + 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  have hw5 : isWritableSReg .x5 = true := by decide
  have hw6 : isWritableSReg .x6 = true := by decide
  have hw7 : isWritableSReg .x7 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw26 : isWritableSReg .x26 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_⟩
  dsimp only [evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp, commProj, BioIoOp.isComm]
  refine ⟨by simp only [hpc, hpc16], rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add]
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add]
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add]
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      show getSReg c0 .x0 = 0#32 from rfl, BitVec.zero_add]
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      ha2, i64w (4 : Int64) 4#32]
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      ha1, i64w (4 : Int64) 4#32]
  · simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw5, getSReg_setSReg_ite _ hw6,
      getSReg_setSReg_ite _ hw7, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
      getSReg_setSReg_ite _ hw26, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hx27, bv32_add_neg1 k hk1 (by omega)]
  · intro reg h6 h7 h26 h5 h12 h11 h27
    simp only [getSReg_with_pc, hget _ _ _ _ h6, hget _ _ _ _ h7, hget _ _ _ _ h26,
      hget _ _ _ _ h5, hget _ _ _ _ h12, hget _ _ _ _ h11, hget _ _ _ _ h27]

private theorem eval_p1b_body (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr dstPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0xd8))
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (ha1 : getSReg c0 .x11 = dstPtr)
    (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hdStk : isMegaStackWordAddr (slaveCid isC1) dstPtr) :
    MegaBlockPre (slaveCid isC1) (p1bBodyOps isC1) c0 im0 [] ∧
    let r := evalMegaBlock (p1bBodyOps isC1) c0 im0 []
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    r.1.pc = w32 (slaveBase isC1 + 0x148) ∧
    r.2.1 = im0.writeWord (dstPtr.extractLsb' 2 10) o0 ∧
    commProj r.2.2.2 = [] ∧
    getSReg r.1 .x2 = getSReg c0 .x2 ∧
    getSReg r.1 .x8 = a3 ∧ getSReg r.1 .x9 = a4 ∧
    getSReg r.1 .x3 = a5 ∧ getSReg r.1 .x4 = a6 ∧
    getSReg r.1 .x6 = t1' ∧ getSReg r.1 .x7 = t2' ∧
    getSReg r.1 .x26 = x26' ∧ getSReg r.1 .x5 = t0' ∧
    getSReg r.1 .x12 = bPtr + 4#32 ∧ getSReg r.1 .x11 = dstPtr + 4#32 ∧
    getSReg r.1 .x27 = w32 (k - 1) := by
  let b := slaveBase isC1
  let head : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0xd8, .lw .x10 .x12 0, 4), (b + 0xdc, .bin .mul .x13 .x8 .x10, 4),
     (b + 0xe0, .bin .mulhu .x1 .x8 .x10, 4), (b + 0xe4, .bin .add .x13 .x13 .x6, 2),
     (b + 0xe6, .sw .x13 .x11 0, 2), (b + 0xe8, .bin .sltu .x15 .x13 .x6, 4),
     (b + 0xec, .bin .add .x1 .x1 .x15, 4)]
  let mid : List (Nat × MegaMiniOp × Nat) :=
    dwmacA0Ops (b + 0xf0) .x9 .x7 .x1 .x14 ++
    dwmacA0Ops (b + 0xf0 + 24) .x3 .x26 .x14 .x1 ++
    dwmacA0Ops (b + 0xf0 + 48) .x4 .x5 .x1 .x14
  let tail : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x138, .bin .add .x6 .x0 .x7, 2), (b + 0x138 + 2, .bin .add .x7 .x0 .x26, 2),
     (b + 0x138 + 4, .bin .add .x26 .x0 .x5, 2), (b + 0x138 + 6, .bin .add .x5 .x0 .x14, 2),
     (b + 0x138 + 8, .imm .addi .x12 .x12 4, 2), (b + 0x138 + 10, .imm .addi .x11 .x11 4, 2),
     (b + 0x138 + 12, .imm .addi .x27 .x27 (-1), 2), (b + 0x138 + 14, .nop, 2)]
  have hsplit : p1bBodyOps isC1 = (head ++ mid) ++ tail := by
    simp only [p1bBodyOps, head, mid, tail, b, List.append_assoc]
  rw [hsplit, megaBlockPre_append, megaBlockPre_append]
  have hev : evalMegaBlock ((head ++ mid) ++ tail) c0 im0 [] =
      let rH := evalMegaBlock head c0 im0 []
      let rM := evalMegaBlock mid rH.1 rH.2.1 rH.2.2.1
      let rT := evalMegaBlock tail rM.1 rM.2.1 rM.2.2.1
      (rT.1, rT.2.1, rT.2.2.1, (rH.2.2.2 ++ rM.2.2.2) ++ rT.2.2.2) := by
    rw [evalMegaBlock_append, evalMegaBlock_append]
  rw [hev]
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hpreH : MegaBlockPre (slaveCid isC1) head c0 im0 [] := by
    simp only [head, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, ha2, ha1, i64w (0 : Int64) 0#32, BitVec.add_zero]
    exact ⟨hbLoc, trivial, trivial, trivial, hdStk, trivial, trivial, trivial⟩
  let rH := evalMegaBlock head c0 im0 []
  have hpcH : rH.1.pc = w32 (b + 0xf0) := by
    rw [evalMegaBlock_pc, hpc]
    cases isC1 <;> decide
  have himH : rH.2.1 = im0.writeWord (dstPtr.extractLsb' 2 10) (a3 * bj + t1) := by
    simp only [rH, head, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, ha2, ha1, i64w (0 : Int64) 0#32, BitVec.add_zero, hbVal, hs0, ht1]
  have hcmH : commProj rH.2.2.2 = [] := rfl
  have hregH : getSReg rH.1 .x9 = a4 ∧ getSReg rH.1 .x3 = a5 ∧ getSReg rH.1 .x4 = a6 ∧
      getSReg rH.1 .x10 = bj ∧ getSReg rH.1 .x7 = t2 ∧ getSReg rH.1 .x26 = x26 ∧
      getSReg rH.1 .x5 = t0 ∧ getSReg rH.1 .x8 = a3 ∧ getSReg rH.1 .x2 = getSReg c0 .x2 ∧
      getSReg rH.1 .x12 = bPtr ∧ getSReg rH.1 .x11 = dstPtr ∧ getSReg rH.1 .x27 = w32 k ∧
      getSReg rH.1 .x1 = mulhu32 a3 bj + if (a3 * bj + t1).ult t1 then 1#32 else 0#32 := by
    simp only [rH, head, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte, ha2, ha1, i64w (0 : Int64) 0#32,
      BitVec.add_zero, hbVal, hs0, hs1, hgp, htp, ht1, ht2, hx26, ht0, hx27, rvMulhu, mulhu32,
      and_self]
  obtain ⟨hpreM, hpcM, himM, _, hcmM, hw7M, hw26M, hw5M, hw14M, hfrM⟩ :=
    eval_p1Dwmac3 (slaveCid isC1) (b + 0xf0) rH.1 rH.2.1 rH.2.2.1 a4 a5 a6 bj t2 x26 t0
      (mulhu32 a3 bj + if (a3 * bj + t1).ult t1 then 1#32 else 0#32) hpcH
      hregH.1 hregH.2.1 hregH.2.2.1 hregH.2.2.2.1 hregH.2.2.2.2.1 hregH.2.2.2.2.2.1
      hregH.2.2.2.2.2.2.1 hregH.2.2.2.2.2.2.2.2.2.2.2.2
  let rM := evalMegaBlock mid rH.1 rH.2.1 rH.2.2.1
  have hfr2 : getSReg rM.1 .x2 = getSReg c0 .x2 :=
    (hfrM .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.2.2.2.2.2.2.2.1
  have hfr8 : getSReg rM.1 .x8 = a3 :=
    (hfrM .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.2.2.2.2.2.2.1
  have hfr9 : getSReg rM.1 .x9 = a4 :=
    (hfrM .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.1
  have hfr3 : getSReg rM.1 .x3 = a5 :=
    (hfrM .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.1
  have hfr4 : getSReg rM.1 .x4 = a6 :=
    (hfrM .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.2.1
  have hfr12 : getSReg rM.1 .x12 = bPtr :=
    (hfrM .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.2.2.2.2.2.2.2.2.1
  have hfr11 : getSReg rM.1 .x11 = dstPtr :=
    (hfrM .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.2.2.2.2.2.2.2.2.2.1
  have hfr27 : getSReg rM.1 .x27 = w32 k :=
    (hfrM .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans
      hregH.2.2.2.2.2.2.2.2.2.2.2.1
  have hpcM' : rM.1.pc = w32 (b + 0x138) := by
    rw [show b + 0xf0 + 72 = b + 0x138 by omega] at hpcM
    exact hpcM
  obtain ⟨hpreT, hpcT, himT, _, hcmT, h6T, h7T, h26T, h5T, h12T, h11T, h27T, hfrT⟩ :=
    eval_p1b_tail (slaveCid isC1) (b + 0x138) rM.1 rM.2.1 rM.2.2.1 bPtr dstPtr k hk1 hk4
      hpcM' hfr12 hfr11 hfr27
  refine ⟨⟨⟨hpreH, hpreM⟩, by rw [evalMegaBlock_append]; exact hpreT⟩, ?_⟩
  refine ⟨by rw [show b + 0x138 + 16 = b + 0x148 by omega] at hpcT; exact hpcT,
    himT.trans (himM.trans himH),
    by rw [commProj_append, commProj_append, hcmH, hcmM, hcmT]; rfl,
    (hfrT .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans hfr2,
    (hfrT .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans hfr8,
    (hfrT .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans hfr9,
    (hfrT .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans hfr3,
    (hfrT .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide)).trans hfr4,
    h6T.trans hw7M, h7T.trans hw26M, h26T.trans hw5M, h5T.trans hw14M, h12T, h11T, h27T⟩

private theorem p1b_step_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr dstPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0xd8))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (ha1 : getSReg c0 .x11 = dstPtr)
    (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hdStk : isMegaStackWordAddr (slaveCid isC1) dstPtr) :
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + (if k = 1 then 0x14c else 0xd8)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x8 = a3 ∧ getSReg c1 .x9 = a4 ∧
      getSReg c1 .x3 = a5 ∧ getSReg c1 .x4 = a6 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' ∧
      getSReg c1 .x12 = bPtr + 4#32 ∧ getSReg c1 .x11 = dstPtr + 4#32 ∧
      getSReg c1 .x27 = w32 (k - 1) := by
  dsimp only [p1Step]
  obtain ⟨hpre, hpcM, himM, hcmM, h2, h8, h9, h3, h4, h6, h7, h26, h5, h12, h11, h27⟩ :=
    eval_p1b_body isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr dstPtr k hk1 hk4
      hpc hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 ha1 hx27 hbLoc hbVal hdStk
  let r := evalMegaBlock (p1bBodyOps isC1) c0 im0 []
  have htrR : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpR : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hld1 : MegaImemLoaded (slaveCid isC1) (im0.writeWord (dstPtr.extractLsb' 2 10)
      (p1Step a3 a4 a5 a6 bj t1 t2 x26 t0).1) :=
    megaImemLoaded_writeWord_stack hld hdStk
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 39 (slaveBase isC1 + 0xd8)
    (p1bBodyOps isC1) (cert_p1bBody isC1) c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hbr := coreIoExec_branch_tgt (slaveCid isC1) (slaveBase isC1 + 0x148) 1 .x27 .x0 (-112) 4
    (w32 (slaveBase isC1 + 0xd8)) (w32 (slaveBase isC1 + 0x14c)) (cert_p1bBr isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)
    (slave_pc_even isC1 0xd8 (by decide) (by decide)) r.1 r.2.1 hpcM htrR hnpR (himM ▸ hld1)
  have hrun := hblk.trans (hbr.conseq (fun c im h => ⟨h.1, h.2.1⟩)
    (Q' := fun c im => c = _ ∧ im = im0.writeWord (dstPtr.extractLsb' 2 10)
      (a3 * bj + t1) ∧ c.trapped = false ∧ c.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im)
    (fun c im h => ⟨h.1, himM ▸ h.2.1, h.2.2⟩))
  have hcond : branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0) = decide (k ≠ 1) := by
    rw [h27]
    change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
    by_cases hk : k = 1
    · subst hk
      decide
    · have hne : w32 (k - 1) ≠ 0#32 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofNat] at this
        omega
      simp [bne, beq_false_of_ne hne, hk]
  refine ⟨r.2.2.2 ++ [(w32 (slaveBase isC1 + 0x148), .pure)],
    { r.1 with pc := if branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0)
        then w32 (slaveBase isC1 + 0xd8) else w32 (slaveBase isC1 + 0x14c) },
    by rw [commProj_append, hcmM]; rfl, hrun,
    by rw [hcond]; by_cases hk : k = 1 <;> simp [hk], htrR, hnpR, hld1,
    by rw [getSReg_with_pc]; exact h2, by rw [getSReg_with_pc]; exact h8,
    by rw [getSReg_with_pc]; exact h9, by rw [getSReg_with_pc]; exact h3,
    by rw [getSReg_with_pc]; exact h4, by rw [getSReg_with_pc]; exact h6,
    by rw [getSReg_with_pc]; exact h7, by rw [getSReg_with_pc]; exact h26,
    by rw [getSReg_with_pc]; exact h5, by rw [getSReg_with_pc]; exact h12,
    by rw [getSReg_with_pc]; exact h11, by rw [getSReg_with_pc]; exact h27⟩

theorem p1b_loop_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 : W32) (bPtr dstPtr : W32) (bs : L32) (t1 t2 x26 t0 : W32)
    (hbs1 : 1 ≤ bs.length) (hbs4 : bs.length ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0xd8))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (ha1 : getSReg c0 .x11 = dstPtr)
    (hx27 : getSReg c0 .x27 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs)
    (hdLo : megaImageBytes (slaveCid isC1) ≤ dstPtr.toNat)
    (hdAlign : dstPtr.toNat % 4 = 0) (hdHi : dstPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hdisj : bPtr.toNat + 4 * bs.length ≤ dstPtr.toNat ∨
      dstPtr.toNat + 4 * bs.length ≤ bPtr.toNat) :
    let (os, (t1', t2', x26', t0')) := p1Run a3 a4 a5 a6 bs (t1, t2, x26, t0)
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + 0x14c) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + bs.length) ∧
      readWords im1 dstPtr bs.length = os ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = t1' ∧ getSReg c1 .x7 = t2' ∧
      getSReg c1 .x26 = x26' ∧ getSReg c1 .x5 = t0' := by
  induction bs generalizing c0 im0 bPtr dstPtr t1 t2 x26 t0 with
  | nil => cases hbs1
  | cons bj rest ih =>
    simp only [List.length_cons] at hbs1 hbs4 hx27 hbHi hbRead hdHi hdisj
    rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
    injection hbRead with hbjVal hrestRead
    have hbLoc : isLocalWordAddr bPtr := ⟨by omega, hbAlign⟩
    have hdStk : isMegaStackWordAddr (slaveCid isC1) dstPtr := ⟨hdLo, by omega, hdAlign⟩
    obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, h2_1, h8_1, h9_1, h3_1, h4_1, h6_1,
      h7_1, h26_1, h5_1, h12_1, h11_1, h27_1⟩ :=
      p1b_step_exec isC1 c0 im0 a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr dstPtr (rest.length + 1)
        (by omega) hbs4 hpc hnt hnp hld hs0 hs1 hgp htp ht1 ht2 hx26 ht0 ha2 ha1 hx27
        hbLoc hbjVal hdStk
    let o0 := a3 * bj + t1
    let im1 := im0.writeWord (dstPtr.extractLsb' 2 10) o0
    have hag1 : imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 1) :=
      imemAgreeOutside_writeWord_addr (by omega) (by omega) (by omega)
    cases rest with
    | nil =>
      simp only [p1Run, p1Step, List.length_nil] at hpc1 ⊢
      have hrd1 : readWords im1 dstPtr 1 = [o0] := by
        rw [readWords_cons im1 dstPtr 0 (by omega)]
        simp [readWords, im1, WordMem.readWord_writeWord_same]
      refine ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hrd1,
        h2_1, h6_1, h7_1, h26_1, h5_1⟩
    | cons b2 rest2 =>
      simp only [List.length_cons] at hpc1 h27_1 hbs4 hbHi hdHi hrestRead hdisj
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
      have hih := ih c1 im1 (bPtr + 4#32) (dstPtr + 4#32) _ _ _ _
        (by simp) (by simp; omega) hpc1 hnt1 hnp1 hld1 h8_1 h9_1 h3_1 h4_1 h6_1 h7_1 h26_1 h5_1
        h12_1 h11_1 (by simpa [Nat.add_sub_cancel] using h27_1)
        (by omega) (by simp; omega) (by simpa using hrestRead1)
        (by omega) (by omega) (by simp; omega)
        (by simp only [List.length_cons, hb4Nat, hd4Nat]; omega)
      rcases hRun : p1Run a3 a4 a5 a6 (b2 :: rest2) _ with ⟨os2, ⟨f1, f2, f3, f4⟩⟩
      rw [hRun] at hih
      dsimp only at hih
      rw [show p1Run a3 a4 a5 a6 (bj :: b2 :: rest2) (t1, t2, x26, t0) =
          (o0 :: os2, (f1, f2, f3, f4)) by
        unfold p1Run; dsimp only [p1Step, o0]; rw [hRun]]
      dsimp only [List.length_cons]
      obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2, hrd2, h2_2, h6_2, h7_2,
        h26_2, h5_2⟩ := hih
      have hag12 : imemAgreeOutside im0 im2 (dstPtr.toNat / 4)
          (dstPtr.toNat / 4 + (rest2.length + 1 + 1)) :=
        imemAgreeOutside_trans
          (imemAgreeOutside_mono hag1 (Nat.le_refl _) (by omega))
          (imemAgreeOutside_mono hag2 (by omega) (by simp [hd4Nat]; omega))
      have ho0Eq : im2.readWord (dstPtr.extractLsb' 2 10) = o0 := by
        have hidx : (dstPtr.extractLsb' 2 10).toNat < (dstPtr + 4#32).toNat / 4 := by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd4Nat]
          omega
        rw [hag2 _ (Or.inl hidx)]
        exact WordMem.readWord_writeWord_same _ _ _
      have hrd12 : readWords im2 dstPtr (rest2.length + 1 + 1) = o0 :: os2 := by
        rw [readWords_cons im2 dstPtr (rest2.length + 1) (by omega), ho0Eq]
        simpa using congrArg (o0 :: ·) hrd2
      refine ⟨tr1 ++ tr2, c2, im2, by rw [commProj_append, hcm1, hcm2]; rfl,
        hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpc2, hnt2, hnp2, hld2, hag12, hrd12, h2_2.trans h2_1, h6_2, h7_2, h26_2, h5_2⟩

/-! ## 3. Pass 2a Loop (`j = 0..3`, Row 7 + `paHi[0..3]`) -/

private theorem eval_p2a_body (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 bj pa cin bPtr paPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x158))
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hgp : getSReg c0 .x3 = paPtr) (hra : getSReg c0 .x1 = cin)
    (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hpLoc : isLocalWordAddr paPtr) (hpVal : im0.readWord (paPtr.extractLsb' 2 10) = pa) :
    MegaBlockPre (slaveCid isC1) (p2aBodyOps isC1) c0 im0 [] ∧
    let r := evalMegaBlock (p2aBodyOps isC1) c0 im0 []
    let (lo, cout) := p2Step a7 bj pa cin
    r.1.pc = w32 (slaveBase isC1 + 0x184) ∧ r.2.1 = im0 ∧
    commProj r.2.2.2 = [.fifoPush (slaveFid isC1) lo] ∧
    getSReg r.1 .x8 = a7 ∧ getSReg r.1 .x12 = bPtr + 4#32 ∧
    getSReg r.1 .x3 = paPtr + 4#32 ∧ getSReg r.1 .x1 = cout ∧
    getSReg r.1 .x27 = w32 (k - 1) ∧
    ∀ reg, reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x13 → reg ≠ .x15 →
      reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x27 → getSReg r.1 reg = getSReg c0 reg := by
  let b := slaveBase isC1
  let f := slaveFid isC1
  let pA : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x158, .lw .x10 .x12 0, 2), (b + 0x15a, .imm .addi .x12 .x12 4, 2),
     (b + 0x15c, .lw .x14 .x3 0, 4), (b + 0x160, .bin .mul .x13 .x8 .x10, 4),
     (b + 0x164, .bin .mulhu .x15 .x8 .x10, 4), (b + 0x168, .bin .add .x13 .x13 .x14, 4),
     (b + 0x16c, .bin .sltu .x14 .x13 .x14, 4)]
  let pB : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x170, .bin .add .x13 .x13 .x1, 4), (b + 0x174, .bin .sltu .x1 .x13 .x1, 4),
     (b + 0x178, .fifoPush f .x13, 2), (b + 0x17a, .bin .add .x15 .x15 .x14, 2),
     (b + 0x17c, .bin .add .x1 .x15 .x1, 4), (b + 0x180, .imm .addi .x3 .x3 4, 2),
     (b + 0x182, .imm .addi .x27 .x27 (-1), 2)]
  have hsplit : p2aBodyOps isC1 = pA ++ pB := rfl
  rw [hsplit, megaBlockPre_append, evalMegaBlock_append]
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw3 : isWritableSReg .x3 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hw27 : isWritableSReg .x27 = true := by decide
  have hget : ∀ c r1 r2 v, r1 ≠ r2 → getSReg (setSReg c r2 v) r1 = getSReg c r1 :=
    fun c r1 r2 v hne => getSReg_setSReg_ne c (Ne.symm hne) v
  have hpreA : MegaBlockPre (slaveCid isC1) pA c0 im0 [] := by
    simp only [pA, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
      ha2, hgp, i64w (0 : Int64) 0#32, BitVec.add_zero]
    exact ⟨hbLoc, trivial, hpLoc, trivial, trivial, trivial, trivial, trivial⟩
  let rA := evalMegaBlock pA c0 im0 []
  have hpreB : MegaBlockPre (slaveCid isC1) pB rA.1 rA.2.1 rA.2.2.1 := by
    simp [pB, MegaBlockPre, MegaMiniPre]
  have hpcA : rA.1.pc = w32 (b + 0x170) := by
    rw [evalMegaBlock_pc, hpc]
    cases isC1 <;> decide
  have hregA : getSReg rA.1 .x13 = a7 * bj + pa ∧
      getSReg rA.1 .x14 = (if (a7 * bj + pa).ult pa then 1#32 else 0#32) ∧
      getSReg rA.1 .x15 = mulhu32 a7 bj ∧ getSReg rA.1 .x1 = cin ∧
      getSReg rA.1 .x8 = a7 ∧ getSReg rA.1 .x12 = bPtr + 4#32 ∧
      getSReg rA.1 .x3 = paPtr ∧ getSReg rA.1 .x27 = w32 k := by
    simp only [rA, pA, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw12, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15, reduceCtorEq, ↓reduceIte,
      ha2, hgp, hs0, hra, hx27, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, BitVec.add_zero,
      hbVal, hpVal, rvMulhu, mulhu32, and_self]
  have hfrA : ∀ reg, reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x13 → reg ≠ .x15 →
      getSReg rA.1 reg = getSReg c0 reg := fun reg h10 h12 h14 h13 h15 => by
    simp only [rA, pA, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h10,
      hget _ _ _ _ h12, hget _ _ _ _ h14, hget _ _ _ _ h13, hget _ _ _ _ h15]
  refine ⟨⟨hpreA, hpreB⟩, ?_⟩
  dsimp only [p2Step]
  change let rB := evalMegaBlock pB rA.1 rA.2.1 rA.2.2.1
    rB.1.pc = w32 (b + 0x184) ∧ rB.2.1 = im0 ∧
    commProj (rA.2.2.2 ++ rB.2.2.2) = [.fifoPush f ((a7 * bj + pa) + cin)] ∧
    getSReg rB.1 .x8 = a7 ∧ getSReg rB.1 .x12 = bPtr + 4#32 ∧
    getSReg rB.1 .x3 = paPtr + 4#32 ∧
    getSReg rB.1 .x1 = mulhu32 a7 bj + (if (a7 * bj + pa).ult pa then 1#32 else 0#32) +
      (if ((a7 * bj + pa) + cin).ult cin then 1#32 else 0#32) ∧
    getSReg rB.1 .x27 = w32 (k - 1) ∧
    ∀ reg, reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x13 → reg ≠ .x15 →
      reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x27 → getSReg rB.1 reg = getSReg c0 reg
  have hpcB : (evalMegaBlock pB rA.1 rA.2.1 rA.2.2.1).1.pc = w32 (b + 0x184) := by
    rw [evalMegaBlock_pc, hpcA]
    cases isC1 <;> decide
  refine ⟨hpcB, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [commProj_append, show commProj rA.2.2.2 = [] from rfl, List.nil_append]
    simp only [pB, evalMegaBlock, execMegaMini, evalMegaBinOp, commProj, BioIoOp.isComm,
      getSReg_with_pc, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw1, reduceCtorEq,
      ↓reduceIte, hregA.1, hregA.2.2.2.1]
  · simp only [pB, evalMegaBlock, execMegaMini, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
      getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, hregA.2.2.2.2.1]
  · simp only [pB, evalMegaBlock, execMegaMini, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
      getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw15,
      getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, hregA.2.2.2.2.2.1]
  · simp only [pB, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hregA.2.2.2.2.2.2.1, i64w (4 : Int64) 4#32]
  · simp only [pB, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hregA.1, hregA.2.1, hregA.2.2.1, hregA.2.2.2.1]
  · simp only [pB, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw3, getSReg_setSReg_ite _ hw13,
      getSReg_setSReg_ite _ hw15, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte,
      hregA.2.2.2.2.2.2.2, bv32_add_neg1 k hk1 (by omega)]
  · intro reg h10 h12 h14 h13 h15 h1 h3 h27
    simp only [pB, evalMegaBlock, execMegaMini, getSReg_with_pc, hget _ _ _ _ h13,
      hget _ _ _ _ h1, hget _ _ _ _ h15, hget _ _ _ _ h3, hget _ _ _ _ h27]
    exact hfrA reg h10 h12 h14 h13 h15

private theorem p2a_step_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 bj pa cin bPtr paPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x158))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hgp : getSReg c0 .x3 = paPtr) (hra : getSReg c0 .x1 = cin)
    (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj)
    (hpLoc : isLocalWordAddr paPtr) (hpVal : im0.readWord (paPtr.extractLsb' 2 10) = pa) :
    let (lo, cout) := p2Step a7 bj pa cin
    ∃ tr c1,
      commProj tr = [.fifoPush (slaveFid isC1) lo] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + (if k = 1 then 0x188 else 0x158)) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x8 = a7 ∧ getSReg c1 .x12 = bPtr + 4#32 ∧
      getSReg c1 .x3 = paPtr + 4#32 ∧ getSReg c1 .x1 = cout ∧
      getSReg c1 .x27 = w32 (k - 1) ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = getSReg c0 .x6 ∧ getSReg c1 .x7 = getSReg c0 .x7 ∧
      getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x5 = getSReg c0 .x5 := by
  dsimp only [p2Step]
  obtain ⟨hpre, hpcM, himM, hcmM, h8, h12, h3, h1, h27, hfr⟩ :=
    eval_p2a_body isC1 c0 im0 a7 bj pa cin bPtr paPtr k hk1 hk4
      hpc hs0 ha2 hgp hra hx27 hbLoc hbVal hpLoc hpVal
  let r := evalMegaBlock (p2aBodyOps isC1) c0 im0 []
  have htrR : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpR : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 14 (slaveBase isC1 + 0x158)
    (p2aBodyOps isC1) (cert_p2aBody isC1) c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  have hbr := coreIoExec_branch_tgt (slaveCid isC1) (slaveBase isC1 + 0x184) 1 .x27 .x0 (-44) 4
    (w32 (slaveBase isC1 + 0x158)) (w32 (slaveBase isC1 + 0x188)) (cert_p2aBr isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)
    (slave_pc_even isC1 0x158 (by decide) (by decide)) r.1 r.2.1 hpcM htrR hnpR (himM ▸ hld)
  have hrun := hblk.trans (hbr.conseq (fun c im h => ⟨h.1, h.2.1⟩)
    (Q' := fun c im => c = _ ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im)
    (fun c im h => ⟨h.1, himM ▸ h.2.1, h.2.2⟩))
  have hcond : branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0) = decide (k ≠ 1) := by
    rw [h27]
    change (w32 (k - 1) != 0#32) = decide (k ≠ 1)
    by_cases hk : k = 1
    · subst hk
      decide
    · have hne : w32 (k - 1) ≠ 0#32 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofNat] at this
        omega
      simp [bne, beq_false_of_ne hne, hk]
  refine ⟨r.2.2.2 ++ [(w32 (slaveBase isC1 + 0x184), .pure)],
    { r.1 with pc := if branchCond 1 (getSReg r.1 .x27) (getSReg r.1 .x0)
        then w32 (slaveBase isC1 + 0x158) else w32 (slaveBase isC1 + 0x188) },
    by rw [commProj_append, hcmM]; rfl, hrun,
    by rw [hcond]; by_cases hk : k = 1 <;> simp [hk], htrR, hnpR,
    by rw [getSReg_with_pc]; exact h8, by rw [getSReg_with_pc]; exact h12,
    by rw [getSReg_with_pc]; exact h3, by rw [getSReg_with_pc]; exact h1,
    by rw [getSReg_with_pc]; exact h27,
    (by rw [getSReg_with_pc]
        exact hfr .x2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)),
    (by rw [getSReg_with_pc]
        exact hfr .x6 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)),
    (by rw [getSReg_with_pc]
        exact hfr .x7 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)),
    (by rw [getSReg_with_pc]
        exact hfr .x26 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)),
    (by rw [getSReg_with_pc]
        exact hfr .x5 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide))⟩

theorem p2a_loop_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 : W32) (bPtr paPtr : W32) (bs pas : L32) (cin : W32)
    (hl : bs.length = pas.length) (hbs1 : 1 ≤ bs.length) (hbs4 : bs.length ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x158))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hgp : getSReg c0 .x3 = paPtr) (hra : getSReg c0 .x1 = cin)
    (hx27 : getSReg c0 .x27 = w32 bs.length)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hbRead : readWords im0 bPtr bs.length = bs)
    (hpAlign : paPtr.toNat % 4 = 0) (hpHi : paPtr.toNat + 4 * bs.length ≤ 0x1000)
    (hpRead : readWords im0 paPtr bs.length = pas) :
    let (los, cfin) := p2Run a7 bs pas cin
    ∃ tr c1,
      commProj tr = los.map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (slaveBase isC1 + 0x188) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x8 = a7 ∧ getSReg c1 .x12 = bPtr + w32 (4 * bs.length) ∧
      getSReg c1 .x1 = cfin ∧
      getSReg c1 .x2 = getSReg c0 .x2 ∧
      getSReg c1 .x6 = getSReg c0 .x6 ∧ getSReg c1 .x7 = getSReg c0 .x7 ∧
      getSReg c1 .x26 = getSReg c0 .x26 ∧ getSReg c1 .x5 = getSReg c0 .x5 := by
  induction bs generalizing c0 bPtr paPtr pas cin with
  | nil => cases hbs1
  | cons bj rest ih =>
    cases pas with
    | nil => cases hl
    | cons pa past =>
      simp only [List.length_cons] at hl hbs1 hbs4 hx27 hbHi hbRead hpHi hpRead
      rw [readWords_cons im0 bPtr rest.length hbHi] at hbRead
      rw [readWords_cons im0 paPtr rest.length hpHi] at hpRead
      injection hbRead with hbjVal hrestRead
      injection hpRead with hpaVal hpastRead
      obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h8_1, h12_1, h3_1, h1_1, h27_1,
        h2_1, h6_1, h7_1, h26_1, h5_1⟩ :=
        p2a_step_exec isC1 c0 im0 a7 bj pa cin bPtr paPtr (rest.length + 1) (by omega) hbs4
          hpc hnt hnp hld hs0 ha2 hgp hra hx27 ⟨by omega, hbAlign⟩ hbjVal ⟨by omega, hpAlign⟩ hpaVal
      cases rest with
      | nil =>
        cases past with
        | cons _ _ => cases hl
        | nil =>
          simp only [p2Run, p2Step, List.length_nil] at hpc1 ⊢
          refine ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, h8_1, by simpa using h12_1,
            h1_1, h2_1, h6_1, h7_1, h26_1, h5_1⟩
      | cons b2 rest2 =>
        cases past with
        | nil => cases hl
        | cons pa2 past2 =>
          simp only [List.length_cons] at hl hpc1 h27_1 hbs4 hbHi hpHi hrestRead hpastRead
          have hne1 : rest2.length + 1 + 1 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte] at hpc1
          have hb4Nat : (bPtr + 4#32).toNat = bPtr.toNat + 4 := w32_add_nat_eq bPtr 4 (by omega)
          have hp4Nat : (paPtr + 4#32).toNat = paPtr.toNat + 4 := w32_add_nat_eq paPtr 4 (by omega)
          have hih := ih c1 (bPtr + 4#32) (paPtr + 4#32) (pa2 :: past2) _
            (by simp; omega) (by simp) (by simp; omega) hpc1 hnt1 hnp1 h8_1 h12_1 h3_1 h1_1
            (by simpa [Nat.add_sub_cancel] using h27_1)
            (by omega) (by simp; omega) (by simpa using hrestRead)
            (by omega) (by simp; omega) (by simpa using hpastRead)
          rcases hRun : p2Run a7 (b2 :: rest2) (pa2 :: past2) _ with ⟨los2, cfin⟩
          rw [hRun] at hih
          dsimp only at hih
          rw [show p2Run a7 (bj :: b2 :: rest2) (pa :: pa2 :: past2) cin =
              ((a7 * bj + pa + cin) :: los2, cfin) by
            unfold p2Run; dsimp only [p2Step]; rw [hRun]]
          dsimp only [List.length_cons]
          obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, h8_2, h12_2, h1_2,
            h2_2, h6_2, h7_2, h26_2, h5_2⟩ := hih
          have hptr : bPtr + 4#32 + w32 (4 * (rest2.length + 1)) =
              bPtr + w32 (4 * (rest2.length + 1 + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          refine ⟨tr1 ++ tr2, c2, by rw [commProj_append, hcm1, hcm2]; rfl,
            hex1.trans (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
            hpc2, hnt2, hnp2, h8_2, by rw [h12_2]; simpa using hptr, h1_2,
            h2_2.trans h2_1, h6_2.trans h6_1, h7_2.trans h7_1, h26_2.trans h26_1, h5_2.trans h5_1⟩

/-! ## 4. Pass 2b Epilogue (`j = 4..7` + Push Final Carry + `ret`) -/

private theorem cert_row7 (isC1 : Bool) (i : Fin 4) :
    let (off, bOfs, paReg) := match i.1 with
      | 0 => (0x188, (0 : Int64), Reg.x6) | 1 => (0x1ac, (4 : Int64), Reg.x7)
      | 2 => (0x1d0, (8 : Int64), Reg.x26) | _ => (0x1f4, (12 : Int64), Reg.x5)
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + off) 10 =
      some (row7RegOps (slaveBase isC1 + off) (slaveFid isC1) bOfs paReg) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only; cases isC1 <;> decide

private theorem cert_p2bTail (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x218) 3 =
      some [(slaveBase isC1 + 0x218, .fifoPush (slaveFid isC1) .x1, 2),
            (slaveBase isC1 + 0x21a, .lw .x1 .x2 52, 2),
            (slaveBase isC1 + 0x21c, .imm .addi .x2 .x2 64, 2)] := by
  cases isC1 <;> decide

private theorem row7Reg_exec (isC1 : Bool) (pc : Nat) (bOfs : Int64) (paReg : Reg)
    (hcert : decodeMegaBlock (slaveCid isC1) pc 10 =
      some (row7RegOps pc (slaveFid isC1) bOfs paReg))
    (c0 : CSt) (im0 : Imem) (a7 bj pa cin bPtr : W32)
    (hpa : paReg ≠ .x10 ∧ paReg ≠ .x13 ∧ paReg ≠ .x14 ∧ paReg ≠ .x15 ∧ paReg ≠ .x1)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hpaV : getSReg c0 paReg = pa) (hra : getSReg c0 .x1 = cin)
    (hloc : isLocalWordAddr (bPtr + bOfs.toBitVec.setWidth 32))
    (hbj : im0.readWord ((bPtr + bOfs.toBitVec.setWidth 32).extractLsb' 2 10) = bj) :
    let (lo, cout) := p2Step a7 bj pa cin
    ∃ tr c1,
      commProj tr = [.fifoPush (slaveFid isC1) lo] ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = w32 (pc + 36) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = cout ∧
      ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x1 →
        getSReg c1 reg = getSReg c0 reg := by
  dsimp only [p2Step]
  obtain ⟨hpre, hpc1, him1, _, hcm1, hc1, hfr1⟩ :=
    eval_row7Reg (slaveCid isC1) pc (slaveFid isC1) bOfs paReg c0 im0 [] a7 bj pa cin bPtr
      hpa hpc hs0 ha2 hpaV hra hloc hbj
  let r := evalMegaBlock (row7RegOps pc (slaveFid isC1) bOfs paReg) c0 im0 []
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 10 pc
    (row7RegOps pc (slaveFid isC1) bOfs paReg) hcert c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  exact ⟨r.2.2.2, r.1, hcm1, hblk.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, him1 ▸ h.2.1,
    h.2.2⟩),
    hpc1, (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp, hc1, hfr1⟩

theorem p2b_epilogue_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a7 b4 b5 b6 b7 t1 t2 x26 t0 cMid bHiPtr sp ra : W32)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x188))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bHiPtr)
    (hsp : getSReg c0 .x2 = sp) (hra : getSReg c0 .x1 = cMid)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (hbAlign : bHiPtr.toNat % 4 = 0) (hbHi : bHiPtr.toNat + 16 ≤ 0x1000)
    (hbRead : readWords im0 bHiPtr 4 = [b4, b5, b6, b7])
    (hspAlign : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (hraVal : im0.readWord ((sp + 52#32).extractLsb' 2 10) = ra)
    (hraEven : ra &&& ~~~1#32 = ra) :
    let (p2Hi, cFin) := p2Run a7 [b4, b5, b6, b7] [t1, t2, x26, t0] cMid
    ∃ tr c1,
      commProj tr = (p2Hi ++ [cFin]).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp + 64#32 := by
  let b := slaveBase isC1
  let f := slaveFid isC1
  have hb4v : im0.readWord ((bHiPtr + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b4 ∧
      im0.readWord ((bHiPtr + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b5 ∧
      im0.readWord ((bHiPtr + (8 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b6 ∧
      im0.readWord ((bHiPtr + (12 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = b7 := by
    rw [readWords_cons im0 bHiPtr 3 (by omega)] at hbRead; injection hbRead with h4 hr1
    rw [readWords_cons im0 (bHiPtr + 4#32) 2 (by rw [w32_add_nat_eq bHiPtr 4 (by omega)]; omega)]
      at hr1
    injection hr1 with h5 hr2
    have h8e : bHiPtr + 4#32 + 4#32 = bHiPtr + 8#32 := by bv_omega
    have h12e : bHiPtr + 8#32 + 4#32 = bHiPtr + 12#32 := by bv_omega
    rw [h8e, readWords_cons im0 (bHiPtr +
      8#32) 1 (by rw [w32_add_nat_eq bHiPtr 8 (by omega)]; omega)] at hr2
    injection hr2 with h6 hr3
    rw [h12e, readWords_cons im0 (bHiPtr +
      12#32) 0 (by rw [w32_add_nat_eq bHiPtr 12 (by omega)]; omega)] at hr3
    injection hr3 with h7 _
    exact ⟨by simpa [i64w (0 : Int64) 0#32] using h4, by simpa [i64w (4 : Int64) 4#32] using h5,
      by simpa [i64w (8 : Int64) 8#32] using h6, by simpa [i64w (12 : Int64) 12#32] using h7⟩
  have hloc0 : isLocalWordAddr (bHiPtr + (0 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (0 : Int64) 0#32] using addr_off_local bHiPtr 0 (by omega) hbAlign (by decide)
  have hloc4 : isLocalWordAddr (bHiPtr + (4 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (4 : Int64) 4#32] using addr_off_local bHiPtr 4 (by omega) hbAlign (by decide)
  have hloc8 : isLocalWordAddr (bHiPtr + (8 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (8 : Int64) 8#32] using addr_off_local bHiPtr 8 (by omega) hbAlign (by decide)
  have hloc12 : isLocalWordAddr (bHiPtr + (12 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (12 : Int64) 12#32] using addr_off_local bHiPtr 12 (by omega) hbAlign (by decide)
  obtain ⟨o4, c4, hs0e⟩ : ∃ o c, p2Step a7 b4 t1 cMid = (o, c) := ⟨_, _, rfl⟩
  have h0 := row7Reg_exec isC1 (b + 0x188) 0 .x6 (cert_row7 isC1 0) c0 im0 a7 b4 t1 cMid bHiPtr
    (by decide) hpc hnt hnp hld hs0 ha2 ht1 hra hloc0 hb4v.1
  rw [hs0e] at h0; dsimp only at h0
  obtain ⟨tr0, s0, hcm0, hex0, hpc0, hnt0, hnp0, hc0, hfr0⟩ := h0
  have h0_8 := (hfr0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs0
  have h0_12 := (hfr0 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha2
  have h0_7 := (hfr0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht2
  have h0_26 := (hfr0 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx26
  have h0_5 := (hfr0 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ht0
  have h0_2 := (hfr0 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp
  obtain ⟨o5, c5, hs1e⟩ : ∃ o c, p2Step a7 b5 t2 c4 = (o, c) := ⟨_, _, rfl⟩
  have h1 := row7Reg_exec isC1 (b + 0x1ac) 4 .x7 (cert_row7 isC1 1) s0 im0 a7 b5 t2 c4 bHiPtr
    (by decide) (by rw [show b + 0x188 + 36 = b + 0x1ac by omega] at hpc0; exact hpc0)
    hnt0 hnp0 hld h0_8 h0_12 h0_7 hc0 hloc4 hb4v.2.1
  rw [hs1e] at h1; dsimp only at h1
  obtain ⟨tr1, s1, hcm1, hex1, hpc1, hnt1, hnp1, hc1, hfr1⟩ := h1
  have h1_8 := (hfr1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_8
  have h1_12 := (hfr1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_12
  have h1_26 := (hfr1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_26
  have h1_5 := (hfr1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_5
  have h1_2 := (hfr1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0_2
  obtain ⟨o6, c6, hs2e⟩ : ∃ o c, p2Step a7 b6 x26 c5 = (o, c) := ⟨_, _, rfl⟩
  have h2 := row7Reg_exec isC1 (b + 0x1d0) 8 .x26 (cert_row7 isC1 2) s1 im0 a7 b6 x26 c5 bHiPtr
    (by decide) (by rw [show b + 0x1ac + 36 = b + 0x1d0 by omega] at hpc1; exact hpc1)
    hnt1 hnp1 hld h1_8 h1_12 h1_26 hc1 hloc8 hb4v.2.2.1
  rw [hs2e] at h2; dsimp only at h2
  obtain ⟨tr2, s2, hcm2, hex2, hpc2, hnt2, hnp2, hc2, hfr2⟩ := h2
  have h2_8 := (hfr2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_8
  have h2_12 := (hfr2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_12
  have h2_5 := (hfr2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_5
  have h2_2 := (hfr2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1_2
  obtain ⟨o7, cFin, hs3e⟩ : ∃ o c, p2Step a7 b7 t0 c6 = (o, c) := ⟨_, _, rfl⟩
  have h3 := row7Reg_exec isC1 (b + 0x1f4) 12 .x5 (cert_row7 isC1 3) s2 im0 a7 b7 t0 c6 bHiPtr
    (by decide) (by rw [show b + 0x1d0 + 36 = b + 0x1f4 by omega] at hpc2; exact hpc2)
    hnt2 hnp2 hld h2_8 h2_12 h2_5 hc2 hloc12 hb4v.2.2.2
  rw [hs3e] at h3; dsimp only at h3
  obtain ⟨tr3, s3, hcm3, hex3, hpc3, hnt3, hnp3, hc3, hfr3⟩ := h3
  have h3_2 := (hfr3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2_2
  have hpc3' : s3.pc = w32 (b + 0x218) := by
    rw [show b + 0x1f4 + 36 = b + 0x218 by omega] at hpc3; exact hpc3
  let tail : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x218, .fifoPush f .x1, 2), (b + 0x21a, .lw .x1 .x2 52, 2),
     (b + 0x21c, .imm .addi .x2 .x2 64, 2)]
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hlocRa : isLocalWordAddr (sp + (52 : Int64).toBitVec.setWidth 32) := by
    simpa [i64w (52 : Int64) 52#32] using addr_off_local sp 52 (by omega) hspAlign (by decide)
  have hpreT : MegaBlockPre (slaveCid isC1) tail s3 im0 [] := by
    simp only [tail, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, h3_2]
    exact ⟨trivial, hlocRa, trivial, trivial⟩
  let rT := evalMegaBlock tail s3 im0 []
  have hblkT := coreIoExec_of_megaBlock (slaveCid isC1) 3 (b + 0x218) tail (cert_p2bTail isC1)
    s3 im0 [] hpc3' hnt3 hnp3 hld hpreT
  dsimp only at hblkT
  have hpcT : rT.1.pc = w32 (b + 0x21e) := by
    rw [evalMegaBlock_pc, hpc3']; cases isC1 <;> decide
  have htrT : rT.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt3
  have hnpT : rT.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp3
  have hregT : getSReg rT.1 .x1 = ra ∧ getSReg rT.1 .x2 = sp + 64#32 := by
    simp only [rT, tail, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte,
      h3_2, i64w (52 : Int64) 52#32, i64w (64 : Int64) 64#32, hraVal, and_self]
  have hcmT : commProj rT.2.2.2 = [.fifoPush f cFin] := by
    simp [rT, tail, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm, hc3]
  have hret := coreIoExec_jalr (slaveCid isC1) (b + 0x21e) .x1 (cert_ret isC1)
    rT.1 rT.2.1 hpcT htrT hnpT hld (by rw [hregT.1]; exact hraEven)
  have hrun := (((((hex0.trans (hex1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
  simp only [p2Run, hs0e, hs1e, hs2e, hs3e]
  refine ⟨((((tr0 ++ tr1) ++ tr2) ++ tr3) ++ rT.2.2.2) ++ [(w32 (b + 0x21e), .pure)],
    { rT.1 with pc := getSReg rT.1 .x1 },
    by rw [commProj_append, commProj_append, commProj_append, commProj_append, commProj_append,
      hcm0, hcm1, hcm2, hcm3, hcmT]; rfl,
    hrun, hregT.1, htrT, hnpT, by rw [getSReg_with_pc]; exact hregT.1,
    by rw [getSReg_with_pc]; exact hregT.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
