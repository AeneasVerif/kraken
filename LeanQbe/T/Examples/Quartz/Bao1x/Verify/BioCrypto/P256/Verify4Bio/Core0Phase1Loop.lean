/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Phase1Madd

/-!
# Core 0 Phase-1 Command Loop (`P256.Verify4Bio.Core0Phase1Loop`)

Exact `CoreIoExec 0` verification of Core 0's Phase-1 command loop (`0xcc0..0xcfa`),
handling `CMD_DONE` (`0`), `CMD_DBL` (`1`), `CMD_MADD` (`2`), and `CMD_LOAD` (`3`),
and refining to `c0P1LoopSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

private theorem c0l_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private noncomputable def p1HdrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xcc0, .fifoPop .x10 0, 2), (0xcc2, .fifoPush 2 .x10, 2)]

private noncomputable def p1Disp1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xcc6, .imm .andi .x13 .x10 3, 4), (0xcca, .imm .addi .x14 .x0 1, 2)]

private noncomputable def p1Disp2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xcd0, .imm .addi .x14 .x0 3, 2)]

private noncomputable def p1AckOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x8a8, .imm .addi .x13 .x0 0x40, 4), (0x8ac, .evSet .x13, 2)]

private noncomputable def p1LoadInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xce2, .sw .x0 .x2 0x130, 4), (0xce6, .bin .add .x10 .x0 .x2, 2)]

private theorem cert_p1Hdr : decodeMegaBlock 0 0xcc0 2 = some p1HdrOps := by decide
private theorem cert_p1BrDone : checkBranchAt 0 0xcc4 0 .x10 .x0 52 2 = true := by decide
private theorem cert_p1Disp1 : decodeMegaBlock 0 0xcc6 2 = some p1Disp1Ops := by decide
private theorem cert_p1BrDbl : checkBranchAt 0 0xccc 0 .x13 .x14 16 4 = true := by decide
private theorem cert_p1Disp2 : decodeMegaBlock 0 0xcd0 1 = some p1Disp2Ops := by decide
private theorem cert_p1BrLoad : checkBranchAt 0 0xcd2 0 .x13 .x14 16 4 = true := by decide
private theorem cert_p1MaddAck : checkJalAt 0 0xcd6 .x1 (c0RelI64 0x8a8 0xcd6) 2 = true := by decide
private theorem cert_p1MaddCall : checkJalAt 0 0xcd8 .x1 (c0RelI64 0xa68 0xcd8) 2 = true :=
    by decide
private theorem cert_p1MaddBk : checkJalAt 0 0xcda .x0 (c0RelI64 0xcc0 0xcda) 2 = true := by decide
private theorem cert_p1DblAck : checkJalAt 0 0xcdc .x1 (c0RelI64 0x8a8 0xcdc) 2 = true := by decide
private theorem cert_p1DblCall : checkJalAt 0 0xcde .x1 (c0RelI64 0x9e8 0xcde) 2 = true := by decide
private theorem cert_p1DblBk : checkJalAt 0 0xce0 .x0 (c0RelI64 0xcc0 0xce0) 2 = true := by decide
private theorem cert_p1LoadInf : decodeMegaBlock 0 0xce2 2 = some p1LoadInfOps := by decide
private theorem cert_p1LoadPopX : checkJalAt 0 0xce8 .x1 (c0RelI64 0x8b0 0xce8) 2 = true :=
    by decide
private theorem cert_p1LoadPushS :
    decodeMegaBlock 0 0xcea 1 = some [(0xcea, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_p1LoadPushJ : checkJalAt 0 0xcec .x1 (c0RelI64 0x8f8 0xcec) 2 = true :=
    by decide
private theorem cert_p1LoadPopYS :
    decodeMegaBlock 0 0xcee 1 = some [(0xcee, .imm .addi .x10 .x2 0x20, 2)] := by decide
private theorem cert_p1LoadPopYJ : checkJalAt 0 0xcf0 .x1 (c0RelI64 0x91c 0xcf0) 2 = true :=
    by decide
private theorem cert_p1LoadPopZS :
    decodeMegaBlock 0 0xcf2 1 = some [(0xcf2, .imm .addi .x10 .x2 0x40, 2)] := by decide
private theorem cert_p1LoadPopZJ : checkJalAt 0 0xcf4 .x1 (c0RelI64 0x91c 0xcf4) 2 = true :=
    by decide
private theorem cert_p1LoadBk : checkJalAt 0 0xcf6 .x0 (c0RelI64 0xcc0 0xcf6) 2 = true := by decide
private theorem cert_p1DoneAck : checkJalAt 0 0xcf8 .x1 (c0RelI64 0x8a8 0xcf8) 2 = true := by decide
private theorem cert_p1AckOps : decodeMegaBlock 0 0x8a8 2 = some p1AckOps := by decide
private theorem cert_p1AckRet : checkJalrAt 0 0x8ae .x1 = true := by decide

private theorem c0_ack_c1_x13_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (hpc : c0.pc = 0x8a8#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1,
      commProj tr = [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      ∀ reg, reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw13 : isWritableSReg .x13 = true := by decide
  let r := evalMegaBlock p1AckOps c0 im0 []
  have hblk : CoreIoExec 0 r.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = r.1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by
    apply CoreIoExec.elim_x13; intro v
    have h1 := coreIoExec_of_megaBlock 0 2 0x8a8 p1AckOps cert_p1AckOps (setSReg c0 .x13 v) im0 []
      (by simp only [setSReg_pc, hpc]) (by simp only [setSReg_trapped, hnt])
      (by simp only [setSReg_pendingWb, hnp]) hld (by simp [p1AckOps, MegaBlockPre, MegaMiniPre])
    dsimp only at h1
    have htr : (evalMegaBlock p1AckOps (setSReg c0 .x13 v) im0 []).2.2.2 = r.2.2.2 := by
      dsimp only [r, p1AckOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
      simp only [getSReg_with_pc, getSReg_setSReg_same _ hw13, c0l_getSReg_x0, setSReg_pc]
    have hc : (evalMegaBlock p1AckOps (setSReg c0 .x13 v) im0 []).1 = r.1 := by
      dsimp only [r, p1AckOps, evalMegaBlock, execMegaMini, evalMegaImmOp]
      simp only [c0l_getSReg_x0, setSReg]
      rw [regFile_set_x13_ow]
    rw [htr] at h1
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨hc ▸ h.1, h.2⟩)
  have hpcR : r.1.pc = 0x8ae#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntR : r.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpR : r.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hgetR : ∀ reg, reg ≠ .x13 → getSReg r.1 reg = getSReg c0 reg := fun reg hne => by
    simp only [r, p1AckOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ne _ hne.symm]
  have hret := coreIoExec_jalr 0 0x8ae .x1 cert_p1AckRet r.1 im0 hpcR hntR hnpR hld
    (by rw [(hgetR .x1 (by decide)).trans hra]; exact hraEv)
  have hret' : CoreIoExec 0 [(0x8ae#32, .pure)] (fun c im => c = r.1 ∧ im = im0)
      (fun c im => c = { r.1 with pc := ra } ∧ im = im0 ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
    simpa [(hgetR .x1 (by decide)).trans hra] using hret
  have hcmR : commProj r.2.2.2 = [.evSet 0x40#24] := by
    simp only [r, p1AckOps, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj, BioIoOp.isComm,
      ↓reduceIte, Bool.false_eq_true, getSReg_with_pc, getSReg_setSReg_same _ hw13,
      c0l_getSReg_x0, BitVec.zero_add, i64w (0x40 : Int64) 0x40#32]; rfl
  refine ⟨_, { r.1 with pc := ra }, ?_,
    hblk.trans (hret'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    rfl, hntR, hnpR, fun reg hne => by rw [getSReg_with_pc]; exact hgetR reg hne⟩
  rw [commProj_append, hcmR]; rfl

private theorem c0_call_ack_c1_exec (pc : Nat) (_hlt : pc < 0x1000)
    (hjal : checkJalAt 0 pc .x1 (c0RelI64 0x8a8 pc) 2 = true)
    (htgt : w32 pc + (c0RelI64 0x8a8 pc).toBitVec.setWidth 32 = 0x8a8#32)
    (hret : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1,
      commProj tr = [.evSet 0x40#24] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c0Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj := coreIoExec_jal_tgt 0 pc .x1 (c0RelI64 0x8a8 pc) 2 0x8a8#32 (w32 (pc + 2))
    hjal (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x8a8#32 }
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hfr1⟩ :=
    c0_ack_c1_exec cJ im0 (w32 (pc + 2)) rfl (by simp only [cJ, setSReg_trapped, hnt])
      (by simp only [cJ, setSReg_pendingWb, hnp]) hld
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  refine ⟨_, c1, ?_, hj.trans (hexA.conseq
      (fun c im h => ⟨⟨getSReg cJ .x13, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, ?_⟩
  · simp only [commProj_append, show commProj [(w32 pc, .pure)] = [] from rfl, hcmA,
      List.nil_append]
  · rw [hfr1 .x2 (by decide)]
    simp only [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hsp]

private theorem c0_jmp_cc0_x13_exec (pc : Nat) (hjal : checkJalAt 0 pc .x0 (c0RelI64 0xcc0 pc) 2 =
    true)
    (htgt : w32 pc + (c0RelI64 0xcc0 pc).toBitVec.setWidth 32 = 0xcc0#32)
    (hnext : w32 pc + w32 2 = w32 (pc + 2)) (_hret : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) :
    CoreIoExec 0 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg { c0 with pc := 0xcc0#32 } .x13 v) ∧ im = im0) := by
  apply CoreIoExec.elim_x13; intro v
  have h1 := coreIoExec_jal_tgt 0 pc .x0 (c0RelI64 0xcc0 pc) 2 0xcc0#32 (w32 (pc + 2))
    hjal hnext htgt (by decide) (setSReg c0 .x13 v) im0 (by simp only [setSReg_pc, hpc])
    (by simp only [setSReg_trapped, hnt]) (by simp only [setSReg_pendingWb, hnp]) hld
  exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by rw [h.1]; rfl⟩, h.2.1⟩)

private theorem c0MaddBodySpec_valid {x1 y1 z1 : L32} {isInf : Bool} {m : C0MaddData}
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hyL : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256) (hm : m.valid) :
    let mRes := c0MaddBodySpec x1 y1 z1 isInf m
    (mRes.2.1.length = 8 ∧ words32Nat mRes.2.1 < p256) ∧
    (mRes.2.2.1.length = 8 ∧ words32Nat mRes.2.2.1 < p256) ∧
    (mRes.2.2.2.1.length = 8 ∧ words32Nat mRes.2.2.2.1 < p256) := by
  dsimp only [c0MaddBodySpec]
  by_cases hH : words32Nat (natToWords32 8 (fpSub (words32Nat (natToWords32 8
      (montMul (words32Nat m.x2Full) (words32Nat (natToWords32 8
        (montMul (words32Nat z1) (words32Nat z1))))))) (words32Nat x1))) = 0
  · rw [ite_eq_left hH]
    by_cases hR : words32Nat m.rW = 0
    · rw [ite_eq_left hR]; dsimp only [c0DblBodySpec]
      exact ⟨c0_natToWords_lt (fpSub_lt ..), c0_natToWords_lt (fpSub_lt ..),
        ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
    · rw [ite_eq_right hR]; exact ⟨⟨hxL, hxLt⟩, ⟨hyL, hyLt⟩, ⟨hzL, hzLt⟩⟩
  · rw [ite_eq_right hH]
    exact ⟨c0_natToWords_lt (fpSub_lt ..), c0_natToWords_lt (fpSub_lt ..),
      ⟨hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1⟩⟩

private theorem c0_p1_loop_nil_exec (c0 : CSt) (im0 : Imem) (x1 y1 z1 : L32) (isInf : Bool)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdY : readWords im0 (c0Slot 1) 8 = y1)
    (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hinfM : im0.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hpc : c0.pc = 0xcc0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let res := c0P1LoopSpec x1 y1 z1 isInf []
    ∃ tr c1 im1,
      commProj tr = res.1 ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xcfa#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = res.2.1 ∧
      readWords im1 (c0Slot 1) 8 = res.2.2.1 ∧
      readWords im1 (c0Slot 2) 8 = res.2.2.2.1 ∧
      im1.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) =
        (if res.2.2.2.2 then 1#32 else 0#32) ∧
      c0P1PreservesNoInf im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let rH := evalMegaBlock p1HdrOps c0 im0 [0#32]
  have hblkH : CoreIoExec 0 rH.2.2.2
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg rH.1 .x13 v) ∧ im = im0) :=
    coreIoExec_of_megaBlock_x13 0 2 0xcc0 p1HdrOps cert_p1Hdr (by decide) c0 im0 [0#32]
      hpc hnt hnp hld (by simp [p1HdrOps, MegaBlockPre, MegaMiniPre])
  have hpcH : rH.1.pc = 0xcc4#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntH : rH.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpH : rH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h10H : getSReg rH.1 .x10 = 0#32 := by
    simp only [rH, p1HdrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw10, List.headD]
  have h2H : getSReg rH.1 .x2 = c0Sp := by
    simp only [rH, p1HdrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
  have hcmH : commProj rH.2.2.2 = [.fifoPop 0 0#32, .fifoPush 2 0#32] := by
    simp only [rH, p1HdrOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm, ↓reduceIte,
      getSReg_with_pc, getSReg_setSReg_same _ hw10, List.headD]
  let cDone := { rH.1 with pc := 0xcf8#32 }
  have hbr : CoreIoExec 0 [(0xcc4#32, .pure)]
      (fun c im => (∃ v, c = setSReg rH.1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cDone .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13; intro v
    have h1 := coreIoExec_branch_tgt 0 0xcc4 0 .x10 .x0 52 2 0xcf8#32 0xcc6#32 cert_p1BrDone
      (by decide) (by decide) (by decide) (setSReg rH.1 .x13 v) im0
      (by simp only [setSReg_pc, hpcH]) (by simp only [setSReg_trapped, hntH])
      (by simp only [setSReg_pendingWb, hnpH]) hld
    have hcT : branchCond 0 (getSReg (setSReg rH.1 .x13 v) .x10)
        (getSReg (setSReg rH.1 .x13 v) .x0) = true := by
      simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10H, c0l_getSReg_x0]; rfl
    have h1' : CoreIoExec 0 [(0xcc4#32, .pure)] (fun c im => c = setSReg rH.1 .x13 v ∧ im = im0)
        (fun c im => c = { setSReg rH.1 .x13 v with pc := 0xcf8#32 } ∧ im = im0 ∧
          c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using h1
    exact h1'.conseq (fun _ _ h => h)
      (fun c im h => ⟨⟨v, by rw [h.1]; dsimp only [cDone]; rfl⟩, h.2.1⟩)
  let cJA := { setSReg cDone .x1 0xcfa#32 with pc := 0x8a8#32 }
  have hjA : CoreIoExec 0 [(0xcf8#32, .pure)]
      (fun c im => (∃ v, c = setSReg cDone .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJA .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13; intro v
    have h1 := coreIoExec_jal_tgt 0 0xcf8 .x1 (c0RelI64 0x8a8 0xcf8) 2 0x8a8#32 0xcfa#32
      cert_p1DoneAck (by decide) (by decide) (by decide) (setSReg cDone .x13 v) im0
      (by simp only [setSReg_pc]; rfl) (by simp only [setSReg_trapped, cDone, hntH])
      (by simp only [setSReg_pendingWb, cDone, hnpH]) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h =>
      ⟨⟨v, by rw [h.1]; dsimp only [cJA]; simp only [setSReg]
              rw [regFile_set_x13_comm (r := .x1) (by decide)]⟩, h.2.1⟩)
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hfr1⟩ :=
    c0_ack_c1_x13_exec cJA im0 0xcfa#32 rfl (by simp only [cJA, cDone, setSReg_trapped, hntH])
      (by simp only [cJA, cDone, setSReg_pendingWb, hnpH]) hld
      (by simp only [cJA, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  refine ⟨_, c1, im0, ?_, ((hblkH.trans hbr).trans hjA).trans hexA, hpc1, hnt1, hnp1, hld,
    by rw [hfr1 .x2 (by decide)]; simp only [cJA, cDone, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, h2H],
    hrdX, hrdY, hrdZ, hinfM, fun _ _ => rfl⟩
  simp only [commProj_append, hcmH, show commProj [(0xcc4#32, .pure)] = [] from rfl,
    show commProj [(0xcf8#32, .pure)] = [] from rfl, hcmA, List.append_nil,
    c0P1LoopSpec]
  rfl

theorem c0_p1_loop_exec (cmds : List C0P1Cmd) (hcmds : ∀ cmd ∈ cmds, cmd.valid)
    (c0 : CSt) (im0 : Imem) (x1 y1 z1 : L32) (isInf : Bool)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hyL : y1.length = 8) (hyLt : words32Nat y1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdY : readWords im0 (c0Slot 1) 8 = y1)
    (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hinfM : im0.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hpc : c0.pc = 0xcc0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let res := c0P1LoopSpec x1 y1 z1 isInf cmds
    ∃ tr c1 im1,
      commProj tr = res.1 ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xcfa#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = res.2.1 ∧
      readWords im1 (c0Slot 1) 8 = res.2.2.1 ∧
      readWords im1 (c0Slot 2) 8 = res.2.2.2.1 ∧
      im1.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) =
        (if res.2.2.2.2 then 1#32 else 0#32) ∧
      c0P1PreservesNoInf im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  induction cmds generalizing c0 im0 x1 y1 z1 isInf with
  | nil =>
    exact c0_p1_loop_nil_exec c0 im0 x1 y1 z1 isInf hrdX hrdY hrdZ hinfM hpc hnt hnp hld hsp
  | cons cmd rest ih =>
    have hcmdV : cmd.valid := hcmds cmd (List.Mem.head ..)
    have hrestV : ∀ c ∈ rest, c.valid := fun c hc => hcmds c (List.Mem.tail _ hc)
    -- Common helper: pop `cmdW ≠ 0`, branch not taken at 0xcc4, execute 0xcc6..0xcca (eliminates
    -- x13!)
    have hStepHdr : ∀ cmdW : W32, cmdW ≠ 0#32 →
        ∃ tr cD,
          commProj tr = [.fifoPop 0 cmdW, .fifoPush 2 cmdW] ∧
          CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
            (fun c im => c = cD ∧ im = im0) ∧
          cD.pc = 0xccc#32 ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
          getSReg cD .x2 = c0Sp ∧ getSReg cD .x13 = (cmdW &&& 3#32) ∧
          getSReg cD .x14 = 1#32 := by
      intro cmdW hnz
      let rH := evalMegaBlock p1HdrOps c0 im0 [cmdW]
      have hblkH : CoreIoExec 0 rH.2.2.2
          (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
          (fun c im => (∃ v, c = setSReg rH.1 .x13 v) ∧ im = im0) :=
        coreIoExec_of_megaBlock_x13 0 2 0xcc0 p1HdrOps cert_p1Hdr (by decide) c0 im0 [cmdW]
          hpc hnt hnp hld (by simp [p1HdrOps, MegaBlockPre, MegaMiniPre])
      have hpcH : rH.1.pc = 0xcc4#32 := by rw [evalMegaBlock_pc, hpc]; decide
      have hntH : rH.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpH : rH.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have h10H : getSReg rH.1 .x10 = cmdW := by
        simp only [rH, p1HdrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_same _ hw10, List.headD]
      have h2H : getSReg rH.1 .x2 = c0Sp := by
        simp only [rH, p1HdrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, hsp]
      have hcmH : commProj rH.2.2.2 = [.fifoPop 0 cmdW, .fifoPush 2 cmdW] := by
        simp only [rH, p1HdrOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm, ↓reduceIte,
          getSReg_with_pc, getSReg_setSReg_same _ hw10, List.headD]
      let cF := { rH.1 with pc := 0xcc6#32 }
      have hbr : CoreIoExec 0 [(0xcc4#32, .pure)]
          (fun c im => (∃ v, c = setSReg rH.1 .x13 v) ∧ im = im0)
          (fun c im => (∃ v, c = setSReg cF .x13 v) ∧ im = im0) := by
        apply CoreIoExec.elim_x13; intro v
        have h1 := coreIoExec_branch_tgt 0 0xcc4 0 .x10 .x0 52 2 0xcf8#32 0xcc6#32 cert_p1BrDone
          (by decide) (by decide) (by decide) (setSReg rH.1 .x13 v) im0
          (by simp only [setSReg_pc, hpcH]) (by simp only [setSReg_trapped, hntH])
          (by simp only [setSReg_pendingWb, hnpH]) hld
        have hcF : branchCond 0 (getSReg (setSReg rH.1 .x13 v) .x10)
            (getSReg (setSReg rH.1 .x13 v) .x0) = false := by
          simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h10H, c0l_getSReg_x0,
            branchCond, beq_eq_false_iff_ne]; exact hnz
        have h1' : CoreIoExec 0 [(0xcc4#32, .pure)] (fun c im => c = setSReg rH.1 .x13 v ∧ im = im0)
            (fun c im => c = { setSReg rH.1 .x13 v with pc := 0xcc6#32 } ∧ im = im0 ∧
              c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) :=
                by simpa [hcF] using h1
        exact h1'.conseq (fun _ _ h => h)
          (fun c im h => ⟨⟨v, by rw [h.1]; dsimp only [cF]; rfl⟩, h.2.1⟩)
      let rD := evalMegaBlock p1Disp1Ops cF im0 []
      have hblkD : CoreIoExec 0 rD.2.2.2
          (fun c im => (∃ v, c = setSReg cF .x13 v) ∧ im = im0)
          (fun c im => c = rD.1 ∧ im = im0) := by
        apply CoreIoExec.elim_x13; intro v
        have h1 := coreIoExec_of_megaBlock 0 2 0xcc6 p1Disp1Ops cert_p1Disp1 (setSReg cF .x13 v)
          im0 [] (by simp only [setSReg_pc]; rfl) (by simp only [setSReg_trapped, cF, hntH])
          (by simp only [setSReg_pendingWb, cF, hnpH]) hld (by simp [p1Disp1Ops, MegaBlockPre,
            MegaMiniPre])
        dsimp only at h1
        have htr : (evalMegaBlock p1Disp1Ops (setSReg cF .x13 v) im0 []).2.2.2 = rD.2.2.2 := rfl
        have hc : (evalMegaBlock p1Disp1Ops (setSReg cF .x13 v) im0 []).1 = rD.1 := by
          dsimp only [rD, p1Disp1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp]
          simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c0l_getSReg_x0]
          simp only [setSReg]; rw [regFile_set_x13_ow]
        rw [htr] at h1
        exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨hc ▸ h.1, h.2.1⟩)
      refine ⟨_, rD.1, ?_, (hblkH.trans hbr).trans hblkD,
        by rw [evalMegaBlock_pc]; dsimp [cF]; decide,
        (evalMegaBlock_trapped ..).trans hntH, (evalMegaBlock_pendingWb ..).trans hnpH,
        by simp only [rD, p1Disp1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cF,
            h2H],
        by simp only [rD, p1Disp1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cF,
          h10H, i64w (3 : Int64) 3#32],
        by simp only [rD, p1Disp1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, c0l_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32]⟩
      simp only [commProj_append, hcmH, show commProj [(0xcc4#32, .pure)] = [] from rfl,
        show commProj rD.2.2.2 = [] from rfl, List.append_nil]
    cases cmd with
    | dbl d =>
      obtain ⟨trH, cD, hcmH, hexH, hpcD, hntD, hnpD, h2D, h13D, h14D⟩ := hStepHdr 1#32 (by decide)
      have hbr1 := coreIoExec_branch_tgt 0 0xccc 0 .x13 .x14 16 4 0xcdc#32 0xcd0#32 cert_p1BrDbl
        (by decide) (by decide) (by decide) cD im0 hpcD hntD hnpD hld
      have hcT : branchCond 0 (getSReg cD .x13) (getSReg cD .x14) = true := by
        rw [h13D, h14D]; rfl
      let cA0 := { cD with pc := 0xcdc#32 }
      have hbr1a : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cA0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcT, cA0] using hbr1
      have hbr1' : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cA0 ∧ im = im0) :=
        hbr1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hspA⟩ :=
        c0_call_ack_c1_exec 0xcdc (by decide) cert_p1DblAck (by decide) (by decide) cA0 im0
          rfl hntD hnpD hld (by rw [getSReg_with_pc]; exact h2D)
      have hjD := coreIoExec_jal_tgt 0 0xcde .x1 (c0RelI64 0x9e8 0xcde) 2 0x9e8#32 0xce0#32
        cert_p1DblCall (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
      let cJD := { setSReg cA .x1 0xce0#32 with pc := 0x9e8#32 }
      obtain ⟨trDb, cDb, imDb, hcmDb, hexDb, hpcDb, hntDb, hnpDb, hldDb, hspDb,
        hrdXDb, hrdYDb, hrdZDb, hpresDb⟩ :=
        c0_do_dbl4c_exec cJD im0 0xce0#32 x1 y1 z1 d hcmdV hxL hxLt hzL hzLt hrdX hrdZ (by decide)
          rfl (by simp only [cJD, setSReg_trapped, hntA]) (by simp only [cJD, setSReg_pendingWb,
            hnpA])
          hld (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hspA])
          (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      have hjBk := c0_jmp_cc0_x13_exec 0xce0 cert_p1DblBk (by decide) (by decide) (by decide)
        cDb imDb hpcDb hntDb hnpDb hldDb
      let dRes := c0DblBodySpec x1 y1 z1 d
      have hXDb : dRes.2.1.length = 8 ∧ words32Nat dRes.2.1 < p256 := by
        dsimp only [dRes, c0DblBodySpec]; exact c0_natToWords_lt (fpSub_lt ..)
      have hYDb : dRes.2.2.1.length = 8 ∧ words32Nat dRes.2.2.1 < p256 := by
        dsimp only [dRes, c0DblBodySpec]; exact c0_natToWords_lt (fpSub_lt ..)
      have hZDb : dRes.2.2.2.length = 8 ∧ words32Nat dRes.2.2.2 < p256 :=
        ⟨hcmdV.2.2.2.2.2.2.2.2.1, hcmdV.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE,
        hrdXE, hrdYE, hrdZE, hinfE, hpresE⟩ :=
        ih hrestV { cDb with pc := 0xcc0#32 } imDb dRes.2.1 dRes.2.2.1 dRes.2.2.2 isInf
          hXDb.1 hXDb.2 hYDb.1 hYDb.2 hZDb.1 hZDb.2 hrdXDb hrdYDb hrdZDb
          ((hpresDb _ (Or.inr (Or.inr (by decide)))).trans hinfM) rfl hntDb hnpDb hldDb
          (by rw [getSReg_with_pc]; exact hspDb)
      refine ⟨_, cEnd, imEnd, ?_,
        ((((((hexH.trans hbr1').trans
          (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
            h.2.1⟩))).trans hexDb).trans hjBk).trans hexR),
        hpcE, hntE, hnpE, hldE, hspE, hrdXE, hrdYE, hrdZE, hinfE,
        c0P1PreservesNoInf_trans (c0P1Preserves_to_noInf hpresDb) hpresE⟩
      simp only [commProj_append, hcmH, show commProj [(0xccc#32, .pure)] = [] from rfl, hcmA,
        show commProj [(0xcde#32, .pure)] = [] from rfl, hcmDb,
        show commProj [(0xce0#32, .pure)] = [] from rfl, hcmR, List.nil_append,
        List.append_assoc, c0P1LoopSpec, dRes]
      simp only [List.cons_append, List.nil_append]
    | load cmdW nx ny nz =>
      obtain ⟨hnz, hlo3, hnxL, hnxLt, hnyL, hnyLt, hnzL, hnzLt⟩ := hcmdV
      obtain ⟨trH, cD, hcmH, hexH, hpcD, hntD, hnpD, h2D, h13D, h14D⟩ := hStepHdr cmdW hnz
      have hbr1 := coreIoExec_branch_tgt 0 0xccc 0 .x13 .x14 16 4 0xcdc#32 0xcd0#32 cert_p1BrDbl
        (by decide) (by decide) (by decide) cD im0 hpcD hntD hnpD hld
      have hc1F : branchCond 0 (getSReg cD .x13) (getSReg cD .x14) = false := by
        rw [h13D, h14D, hlo3]; rfl
      let cD2 := { cD with pc := 0xcd0#32 }
      have hbr1a : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cD2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
      have hbr1' : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cD2 ∧ im = im0) :=
        hbr1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      let rD2 := evalMegaBlock p1Disp2Ops cD2 im0 []
      have hblkD2 := coreIoExec_of_megaBlock 0 1 0xcd0 p1Disp2Ops cert_p1Disp2 cD2 im0 []
        rfl hntD hnpD hld (by simp [p1Disp2Ops, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkD2
      have hpcD2 : rD2.1.pc = 0xcd2#32 := by rw [evalMegaBlock_pc]; dsimp [cD2]; decide
      have hntD2 : rD2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD
      have hnpD2 : rD2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD
      have hbr2 := coreIoExec_branch_tgt 0 0xcd2 0 .x13 .x14 16 4 0xce2#32 0xcd6#32 cert_p1BrLoad
        (by decide) (by decide) (by decide) rD2.1 im0 hpcD2 hntD2 hnpD2 hld
      have hc2T : branchCond 0 (getSReg rD2.1 .x13) (getSReg rD2.1 .x14) = true := by
        simp only [rD2, p1Disp2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cD2,
          h13D, hlo3, c0l_getSReg_x0, BitVec.zero_add, i64w (3 : Int64) 3#32]; rfl
      let cL0 := { rD2.1 with pc := 0xce2#32 }
      have hbr2a : CoreIoExec 0 [(0xcd2#32, .pure)] (fun c im => c = rD2.1 ∧ im = im0)
          (fun c im => c = cL0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc2T, cL0] using hbr2
      have hbr2' : CoreIoExec 0 [(0xcd2#32, .pure)] (fun c im => c = rD2.1 ∧ im = im0)
          (fun c im => c = cL0 ∧ im = im0) :=
        hbr2a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      have h2L0 : getSReg cL0 .x2 = c0Sp := by
        simp only [cL0, rD2, p1Disp2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cD2, h2D]
      have h130S : isMegaStackWordAddr 0 (c0Sp + 0x130#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
      let rLI := evalMegaBlock p1LoadInfOps cL0 im0 []
      have hblkLI := coreIoExec_of_megaBlock 0 2 0xce2 p1LoadInfOps cert_p1LoadInf cL0 im0 []
        rfl hntD2 hnpD2 hld (by simp only [p1LoadInfOps, MegaBlockPre, MegaMiniPre, h2L0,
          i64w (0x130 : Int64) 0x130#32, h130S, and_self])
      dsimp only at hblkLI
      let imI := im0.writeWord ((c0Sp + 0x130#32).extractLsb' 2 10) 0#32
      have himI : rLI.2.1 = imI := by
        simp only [rLI, p1LoadInfOps, evalMegaBlock, execMegaMini, h2L0, c0l_getSReg_x0,
          i64w (0x130 : Int64) 0x130#32, imI]
      have hagI : imemAgreeOutside im0 imI 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c0Sp + 0x130#32) (by decide) (by decide) (by decide)
      have hldI : MegaImemLoaded 0 imI := megaImemLoaded_writeWord_stack hld h130S
      have hpcLI : rLI.1.pc = 0xce8#32 := by rw [evalMegaBlock_pc]; dsimp [cL0]; decide
      have hntLI : rLI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD2
      have hnpLI : rLI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD2
      have h2LI : getSReg rLI.1 .x2 = c0Sp := by
        simp only [rLI, p1LoadInfOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, h2L0]
      have h10LI : getSReg rLI.1 .x10 = c0Slot 0 := by
        simp only [rLI, p1LoadInfOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw10, c0l_getSReg_x0, h2L0, BitVec.zero_add]; rfl
      -- pop8_x16 -> slot 0 (nx)
      have hjPX := coreIoExec_jal_tgt 0 0xce8 .x1 (c0RelI64 0x8b0 0xce8) 2 0x8b0#32 0xcea#32
        cert_p1LoadPopX (by decide) (by decide) (by decide) rLI.1 imI hpcLI hntLI hnpLI hldI
      let cJPX := { setSReg rLI.1 .x1 0xcea#32 with pc := 0x8b0#32 }
      obtain ⟨trPX, cPX, imX, hcmPX, hexPX, hpcPX, hntPX, hnpPX, hldX, hagX, hrdNX, hfrPX⟩ :=
        c0_pop8_x16_exec cJPX imI (c0Slot 0) 0xcea#32 nx hnxL rfl
          (by simp only [cJPX, setSReg_trapped, hntLI]) (by simp only [cJPX, setSReg_pendingWb,
            hnpLI])
          hldI (by simp only [cJPX, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          (by simp only [cJPX, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
            h10LI])
          (by decide) (by decide) (by decide)
      have h2PX : getSReg cPX .x2 = c0Sp := by
        rw [hfrPX .x2]; simp only [cJPX, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, h2LI]
      -- push8_x18(slot 0 = nx)
      obtain ⟨trPush, cPush, hcmPush, hexPush, hpcPush, hntPush, hnpPush, hspPush⟩ :=
        c0_call_1arg_push_exec 0xcea 0 2 (by decide) (Or.inr ⟨rfl,
          by decide⟩) (.bin .add .x10 .x0 .x2)
          cert_p1LoadPushS (fun c im hpc hsp => by
            refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
            simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0l_getSReg_x0, hsp, hpc,
              BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
                show (0xcea#32 : W32) + 2#32 = 0xcec#32 from rfl])
          0x8f8 rfl cert_p1LoadPushJ (by decide) (by decide) cPX imX nx hnxL hrdNX hpcPX hntPX hnpPX
            hldX h2PX
      -- pop8_x19(slot 1 = ny) + pop8_x19(slot 2 = nz)
      obtain ⟨trPY, cPY, imY, hcmPY, hexPY, hpcPY, hntPY, hnpPY, hldY, hspPY, hagY, hrdNY⟩ :=
        c0_call_1arg_pop19_exec 0xcee 1 (by decide) (by decide) (.imm .addi .x10 .x2 0x20)
          cert_p1LoadPopYS (fun c im hpc hsp => by
            refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
            simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
              i64w (0x20 : Int64) 0x20#32,
              show c0Sp + 0x20#32 = c0Slot 1 from by decide,
                show (0xcee#32 : W32) + 2#32 = 0xcf0#32 from rfl])
          cert_p1LoadPopYJ (by decide) (by decide) cPush imX ny hnyL hpcPush hntPush hnpPush hldX
            hspPush
      obtain ⟨trPZ, cPZ, imZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hldZ, hspPZ, hagZ, hrdNZ⟩ :=
        c0_call_1arg_pop19_exec 0xcf2 2 (by decide) (by decide) (.imm .addi .x10 .x2 0x40)
          cert_p1LoadPopZS (fun c im hpc hsp => by
            refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
            simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
              i64w (0x40 : Int64) 0x40#32,
              show c0Sp + 0x40#32 = c0Slot 2 from by decide,
                show (0xcf2#32 : W32) + 2#32 = 0xcf4#32 from rfl])
          cert_p1LoadPopZJ (by decide) (by decide) cPY imY nz hnzL hpcPY hntPY hnpPY hldY hspPY
      have hjBk := coreIoExec_jal_tgt 0 0xcf6 .x0 (c0RelI64 0xcc0 0xcf6) 2 0xcc0#32 0xcf8#32
        cert_p1LoadBk (by decide) (by decide) (by decide) cPZ imZ hpcPZ hntPZ hnpPZ hldZ
      have hrdNXZ : readWords imZ (c0Slot 0) 8 = nx :=
        (c0Slot_agree_ne (by decide) (by decide) (by decide) hagZ).trans
          ((c0Slot_agree_ne (by decide) (by decide) (by decide) hagY).trans hrdNX)
      have hrdNYZ : readWords imZ (c0Slot 1) 8 = ny :=
        (c0Slot_agree_ne (by decide) (by decide) (by decide) hagZ).trans hrdNY
      have hinfZ : imZ.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = 0#32 := by
        rw [hagZ _ (Or.inr (by decide)), hagY _ (Or.inr (by decide)), hagX _ (Or.inr (by decide))]
        exact WordMem.readWord_writeWord_same ..
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE,
        hrdXE, hrdYE, hrdZE, hinfE, hpresE⟩ :=
        ih hrestV { cPZ with pc := 0xcc0#32 } imZ nx ny nz false hnxL hnxLt hnyL hnyLt hnzL hnzLt
          hrdNXZ hrdNYZ hrdNZ hinfZ rfl hntPZ hnpPZ hldZ (by rw [getSReg_with_pc]; exact hspPZ)
      have hpresL : c0P1PreservesNoInf im0 imZ := fun w hw => by
        have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
        have h1N : (c0Slot 1).toNat / 4 = 952 := by decide
        have h2N : (c0Slot 2).toNat / 4 = 960 := by decide
        rw [hagZ w (Or.inr (by omega)), hagY w (Or.inr (by omega)), hagX w (Or.inr (by omega)),
          hagI w (Or.inl (by omega))]
      refine ⟨_, cEnd, imEnd, ?_,
        ((((((((((hexH.trans hbr1').trans
          (hblkD2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbr2').trans
          (hblkLI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himI ▸ h.2.1⟩))).trans
          (hjPX.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexPX.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexPush.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexPY.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexPZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjBk.conseq (fun _ _ h => h) (fun c im h =>
            ⟨⟨getSReg { cPZ with pc := 0xcc0#32 } .x13, by rw [h.1]; cases cPZ; rfl⟩,
              h.2.1⟩))).trans hexR,
        hpcE, hntE, hnpE, hldE, hspE, hrdXE, hrdYE, hrdZE, hinfE,
        c0P1PreservesNoInf_trans hpresL hpresE⟩
      simp only [commProj_append, hcmH, show commProj [(0xccc#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock p1Disp2Ops cD2 im0 []).2.2.2 = [] from rfl,
        show commProj [(0xcd2#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock p1LoadInfOps cL0 im0 []).2.2.2 = [] from rfl,
        show commProj [(0xce8#32, .pure)] = [] from rfl,
        hcmPX, hcmPush, hcmPY, hcmPZ, show commProj [(0xcf6#32, .pure)] = [] from rfl, hcmR,
        List.nil_append, List.append_assoc, c0P1LoopSpec,
        show (2 = 0) = False from by decide, ↓reduceIte]
    | madd cmdW m =>
      obtain ⟨hnz, hlo2, hmV⟩ := hcmdV
      obtain ⟨trH, cD, hcmH, hexH, hpcD, hntD, hnpD, h2D, h13D, h14D⟩ := hStepHdr cmdW hnz
      have hbr1 := coreIoExec_branch_tgt 0 0xccc 0 .x13 .x14 16 4 0xcdc#32 0xcd0#32 cert_p1BrDbl
        (by decide) (by decide) (by decide) cD im0 hpcD hntD hnpD hld
      have hc1F : branchCond 0 (getSReg cD .x13) (getSReg cD .x14) = false := by
        rw [h13D, h14D, hlo2]; rfl
      let cD2 := { cD with pc := 0xcd0#32 }
      have hbr1a : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cD2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
      have hbr1' : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cD2 ∧ im = im0) :=
        hbr1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      let rD2 := evalMegaBlock p1Disp2Ops cD2 im0 []
      have hblkD2 := coreIoExec_of_megaBlock 0 1 0xcd0 p1Disp2Ops cert_p1Disp2 cD2 im0 []
        rfl hntD hnpD hld (by simp [p1Disp2Ops, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkD2
      have hpcD2 : rD2.1.pc = 0xcd2#32 := by rw [evalMegaBlock_pc]; dsimp [cD2]; decide
      have hntD2 : rD2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntD
      have hnpD2 : rD2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpD
      have hbr2 := coreIoExec_branch_tgt 0 0xcd2 0 .x13 .x14 16 4 0xce2#32 0xcd6#32 cert_p1BrLoad
        (by decide) (by decide) (by decide) rD2.1 im0 hpcD2 hntD2 hnpD2 hld
      have hc2F : branchCond 0 (getSReg rD2.1 .x13) (getSReg rD2.1 .x14) = false := by
        simp only [rD2, p1Disp2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cD2,
          h13D, hlo2, c0l_getSReg_x0, BitVec.zero_add, i64w (3 : Int64) 3#32]; rfl
      let cA0 := { rD2.1 with pc := 0xcd6#32 }
      have hbr2a : CoreIoExec 0 [(0xcd2#32, .pure)] (fun c im => c = rD2.1 ∧ im = im0)
          (fun c im => c = cA0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hc2F, cA0] using hbr2
      have hbr2' : CoreIoExec 0 [(0xcd2#32, .pure)] (fun c im => c = rD2.1 ∧ im = im0)
          (fun c im => c = cA0 ∧ im = im0) :=
        hbr2a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      have h2A0 : getSReg cA0 .x2 = c0Sp := by
        simp only [cA0, rD2, p1Disp2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cD2, h2D]
      obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hspA⟩ :=
        c0_call_ack_c1_exec 0xcd6 (by decide) cert_p1MaddAck (by decide) (by decide) cA0 im0
          rfl hntD2 hnpD2 hld h2A0
      have hjM := coreIoExec_jal_tgt 0 0xcd8 .x1 (c0RelI64 0xa68 0xcd8) 2 0xa68#32 0xcda#32
        cert_p1MaddCall (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
      let cJM := { setSReg cA .x1 0xcda#32 with pc := 0xa68#32 }
      obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM,
        hrdXM, hrdYM, hrdZM, hinfM', hpresM⟩ :=
        c0_do_madd4c_exec cJM im0 0xcda#32 x1 y1 z1 isInf m hmV hxL hxLt hzL hzLt
          hrdX hrdY hrdZ hinfM (by decide) rfl
          (by simp only [cJM, setSReg_trapped, hntA]) (by simp only [cJM, setSReg_pendingWb, hnpA])
          hld (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hspA])
          (by simp only [cJM, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      have hjBk := c0_jmp_cc0_x13_exec 0xcda cert_p1MaddBk (by decide) (by decide) (by decide)
        cM imM hpcM hntM hnpM hldM
      have hMVal := c0MaddBodySpec_valid (isInf := isInf) hxL hxLt hyL hyLt hzL hzLt hmV
      rcases hmEq : c0MaddBodySpec x1 y1 z1 isInf m with ⟨mOps, mX, mY, mZ, mInf⟩
      rw [hmEq] at hcmM hrdXM hrdYM hrdZM hinfM' hMVal
      dsimp only at hcmM hrdXM hrdYM hrdZM hinfM' hMVal
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE,
        hrdXE, hrdYE, hrdZE, hinfE, hpresE⟩ :=
        ih hrestV { cM with pc := 0xcc0#32 } imM mX mY mZ mInf
          hMVal.1.1 hMVal.1.2 hMVal.2.1.1 hMVal.2.1.2 hMVal.2.2.1 hMVal.2.2.2
          hrdXM hrdYM hrdZM hinfM' rfl hntM hnpM hldM (by rw [getSReg_with_pc]; exact hspM)
      have hspecEq : c0P1LoopSpec x1 y1 z1 isInf (.madd cmdW m :: rest) =
          ([.fifoPop 0 cmdW, .fifoPush 2 cmdW, .evSet 0x40#24] ++ mOps ++
            (c0P1LoopSpec mX mY mZ mInf rest).1,
           (c0P1LoopSpec mX mY mZ mInf rest).2.1,
           (c0P1LoopSpec mX mY mZ mInf rest).2.2.1,
           (c0P1LoopSpec mX mY mZ mInf rest).2.2.2.1,
           (c0P1LoopSpec mX mY mZ mInf rest).2.2.2.2) := by
        conv => lhs; unfold c0P1LoopSpec
        rw [hmEq]
      refine ⟨_, cEnd, imEnd, ?_,
        ((((((((hexH.trans hbr1').trans
          (hblkD2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbr2').trans
          (hexA.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjM.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
            h.2.1⟩))).trans hexM).trans hjBk).trans hexR),
        hpcE, hntE, hnpE, hldE, hspE, by rw [hspecEq]; exact hrdXE, by rw [hspecEq]; exact hrdYE,
        by rw [hspecEq]; exact hrdZE, by rw [hspecEq]; exact hinfE,
        c0P1PreservesNoInf_trans hpresM hpresE⟩
      rw [hspecEq]
      rw [commProj_append, commProj_append, commProj_append, commProj_append,
        commProj_append, commProj_append, commProj_append, commProj_append,
        hcmH, show commProj [(0xccc#32, .pure)] = [] from rfl,
        show commProj (evalMegaBlock p1Disp2Ops cD2 im0 []).2.2.2 = [] from rfl,
        show commProj [(0xcd2#32, .pure)] = [] from rfl,
        hcmA, show commProj [(0xcd8#32, .pure)] = [] from rfl,
        hcmM, show commProj [(0xcda#32, .pure)] = [] from rfl, hcmR]
      simp only [List.append_nil, List.nil_append, List.cons_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
