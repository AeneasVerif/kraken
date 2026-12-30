/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Phase1

/-!
# Core 2 Full End-to-End Driver (`P256.Verify4Bio.Core2Driver`)

Complete `CoreIoExec 2` proof of `p256_verify_mega_c2.S` from reset (`pc = 0x0000`) through
Phase 0A/0B/0C handoffs and Phase 1 Pair-B Master loop to clean halt (`pc = 0x0936`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Full Core 2 Input Bundle & Communication Specification -/

structure C2RunData where
  qx : L32
  qy : L32
  okRs : W32
  s : L32
  r : L32
  z : L32
  u1 : L32
  u2 : L32
  okCurve : W32
  y1Q : L32
  zFinal : L32
  dP : L32
  y7Q : L32
  y5Q : L32
  y3Q : L32
  cmds : List C2P1Cmd

def C2RunData.tblYQ (d : C2RunData) : Fin 4 → L32
  | ⟨0, _⟩ => d.y1Q
  | ⟨1, _⟩ => d.y3Q
  | ⟨2, _⟩ => d.y5Q
  | ⟨3, _⟩ => d.y7Q

def C2RunData.valid (d : C2RunData) : Prop :=
  d.qx.length = 8 ∧ d.qy.length = 8 ∧
  (d.okRs = 0#32 ∨ d.okRs = 1#32) ∧
  d.s.length = 8 ∧ d.r.length = 8 ∧ d.z.length = 8 ∧
  d.u1.length = 8 ∧ d.u2.length = 8 ∧
  (d.okCurve = 0#32 ∨ d.okCurve = 1#32) ∧
  d.y1Q.length = 8 ∧ d.zFinal.length = 8 ∧ d.dP.length = 8 ∧
  d.y7Q.length = 8 ∧ d.y5Q.length = 8 ∧ d.y3Q.length = 8 ∧
  (d.okCurve ≠ 0#32 →
    (∀ j : Fin 4, 1 ≤ words32Nat (d.tblYQ j) ∧ words32Nat (d.tblYQ j) < p256) ∧
    (∀ c ∈ d.cmds, c.valid) ∧
    (∀ c, d.cmds.head? = some c → ∃ w nx, c = .load w nx))

noncomputable def c2MainComm (d : C2RunData) (hv : d.valid) : List BioIoOp :=
  let okQx : W32 := if words32Nat d.qx < p256 then 1#32 else 0#32
  let okQy : W32 := if words32Nat d.qy < p256 then 1#32 else 0#32
  let okBasic : W32 := (okQx &&& okQy) &&& d.okRs
  let hdr :=
    d.qx.map (.fifoPop 1) ++ d.qy.map (.fifoPop 1) ++ [.evSet 4#24] ++
    [.fifoPop 2 d.okRs, .fifoPush 3 okBasic, .fifoPush 1 okBasic]
  if okBasic = 0#32 then
    hdr ++ [.evSet 0x10#24, .halt]
  else
    let p0a :=
      d.s.map (.fifoPop 2) ++ d.s.map (.fifoPush 1) ++
      d.r.map (.fifoPop 2) ++ d.z.map (.fifoPop 2) ++
      d.qx.map (.fifoPush 3) ++ d.qy.map (.fifoPush 3) ++
      d.r.map (.fifoPush 1) ++ d.z.map (.fifoPush 1) ++
      [.evWait 0x200#32, .evClr 0x200#24] ++
      d.u1.map (.fifoPop 1) ++ d.u2.map (.fifoPop 1) ++
      [.evSet 0x100#24, .fifoPop 2 d.okCurve, .fifoPush 1 d.okCurve]
    if hcur : d.okCurve = 0#32 then
      hdr ++ p0a ++ [.evSet 0x10#24, .halt]
    else
      let p0bc :=
        d.y1Q.map (.fifoPop 2) ++
        d.zFinal.map (.fifoPop 2) ++ d.zFinal.map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        d.dP.map (.fifoPop 1) ++ [.evSet 0x100#24] ++
        d.dP.map (.fifoPush 3) ++
        d.y7Q.map (.fifoPop 2) ++ d.y5Q.map (.fifoPop 2) ++ d.y3Q.map (.fifoPop 2) ++
        d.u1.map (.fifoPush 3) ++ d.u2.map (.fifoPush 3)
      hdr ++ p0a ++ p0bc ++
        c2P1LoopComm d.tblYQ d.qx d.qy d.zFinal d.cmds
          (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hcur).2.1

/-! ## 2. Certified Phase 0 Blocks & Call Certificates -/

private theorem cert_c2StartLui :
    decodeMegaBlock 2 0x000 1 = some [(0x000, .imm .lui .x2 .x0 1, 4)] := by decide
private theorem cert_c2StartJmp : checkJalAt 2 0x004 .x0 1900 2 = true := by decide
private theorem cert_c2ProSp :
    decodeMegaBlock 2 0x770 1 = some [(0x770, .imm .addi .x2 .x2 (-352), 2)] := by decide
private theorem cert_c2PopQxA :
    decodeMegaBlock 2 0x772 1 = some [(0x772, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c2PopQxJ : checkJalAt 2 0x774 .x1 (-184) 2 = true := by decide
private theorem cert_c2PopQyA :
    decodeMegaBlock 2 0x776 1 = some [(0x776, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c2PopQyJ : checkJalAt 2 0x778 .x1 (-188) 2 = true := by decide

private noncomputable def c2WakeLt1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x77a, .imm .addi .x13 .x0 4, 2), (0x77c, .evSet .x13, 2),
   (0x77e, .bin .add .x10 .x0 .x2, 2), (0x780, .imm .auipc .x11 .x0 0, 4),
   (0x784, .imm .addi .x11 .x11 448, 4)]
private theorem cert_c2WakeLt1 : decodeMegaBlock 2 0x77a 5 = some c2WakeLt1Ops := by decide
private theorem cert_c2Lt1J : checkJalAt 2 0x788 .x1 (-260) 2 = true := by decide

private noncomputable def c2Lt2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x78a, .bin .add .x9 .x0 .x10, 2), (0x78c, .imm .addi .x10 .x2 32, 2),
   (0x78e, .imm .auipc .x11 .x0 0, 4), (0x792, .imm .addi .x11 .x11 434, 4)]
private theorem cert_c2Lt2 : decodeMegaBlock 2 0x78a 4 = some c2Lt2Ops := by decide
private theorem cert_c2Lt2J : checkJalAt 2 0x796 .x1 (-274) 2 = true := by decide

private noncomputable def c2OkBasicOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x798, .bin .and .x9 .x9 .x10, 2), (0x79a, .fifoPop .x13 2, 2),
   (0x79c, .bin .and .x9 .x9 .x13, 2), (0x79e, .fifoPush 3 .x9, 2),
   (0x7a0, .fifoPush 1 .x9, 2)]
private theorem cert_c2OkBasic : decodeMegaBlock 2 0x798 5 = some c2OkBasicOps := by decide
private theorem cert_c2BrBasic : checkBranchAt 2 0x7a2 0 .x9 .x0 398 4 = true := by decide

private theorem cert_c2P0A1A :
    decodeMegaBlock 2 0x7a6 1 = some [(0x7a6, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2P0A1J : checkJalAt 2 0x7a8 .x1 (-204) 2 = true := by decide
private theorem cert_c2P0A2A :
    decodeMegaBlock 2 0x7aa 1 = some [(0x7aa, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2P0A2J : checkJalAt 2 0x7ac .x1 (-224) 2 = true := by decide
private theorem cert_c2P0A3A :
    decodeMegaBlock 2 0x7ae 1 = some [(0x7ae, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2P0A3J : checkJalAt 2 0x7b0 .x1 (-212) 2 = true := by decide
private theorem cert_c2P0A4A :
    decodeMegaBlock 2 0x7b2 1 = some [(0x7b2, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_c2P0A4J : checkJalAt 2 0x7b4 .x1 (-216) 2 = true := by decide
private theorem cert_c2P0A5A :
    decodeMegaBlock 2 0x7b6 1 = some [(0x7b6, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c2P0A5J : checkJalAt 2 0x7b8 .x1 (-184) 2 = true := by decide
private theorem cert_c2P0A6A :
    decodeMegaBlock 2 0x7ba 1 = some [(0x7ba, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c2P0A6J : checkJalAt 2 0x7bc .x1 (-188) 2 = true := by decide
private theorem cert_c2P0A7A :
    decodeMegaBlock 2 0x7be 1 = some [(0x7be, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2P0A7J : checkJalAt 2 0x7c0 .x1 (-244) 2 = true := by decide
private theorem cert_c2P0A8A :
    decodeMegaBlock 2 0x7c2 1 = some [(0x7c2, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_c2P0A8J : checkJalAt 2 0x7c4 .x1 (-248) 2 = true := by decide
private theorem cert_c2P0AWaitJ : checkJalAt 2 0x7c6 .x1 (-286) 2 = true := by decide
private theorem cert_c2P0A9A :
    decodeMegaBlock 2 0x7c8 1 = some [(0x7c8, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2P0A9J : checkJalAt 2 0x7ca .x1 (-270) 2 = true := by decide
private theorem cert_c2P0A10A :
    decodeMegaBlock 2 0x7cc 1 = some [(0x7cc, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_c2P0A10J : checkJalAt 2 0x7ce .x1 (-274) 2 = true := by decide
private theorem cert_c2P0AAckJ : checkJalAt 2 0x7d0 .x1 (-284) 2 = true := by decide

private noncomputable def c2OkCurveOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x7d2, .fifoPop .x13 2, 2), (0x7d4, .fifoPush 1 .x13, 2)]
private theorem cert_c2OkCurve : decodeMegaBlock 2 0x7d2 2 = some c2OkCurveOps := by decide
private theorem cert_c2BrCurve : checkBranchAt 2 0x7d6 0 .x13 .x0 346 4 = true := by decide

private theorem cert_c2P0B1A :
    decodeMegaBlock 2 0x7da 1 = some [(0x7da, .imm .addi .x10 .x2 224, 2)] := by decide
private theorem cert_c2P0B1J : checkJalAt 2 0x7dc .x1 (-256) 2 = true := by decide
private theorem cert_c2P0B2A :
    decodeMegaBlock 2 0x7de 1 = some [(0x7de, .imm .addi .x10 .x2 160, 2)] := by decide
private theorem cert_c2P0B2J : checkJalAt 2 0x7e0 .x1 (-260) 2 = true := by decide
private theorem cert_c2P0B3A :
    decodeMegaBlock 2 0x7e2 1 = some [(0x7e2, .imm .addi .x10 .x2 160, 2)] := by decide
private theorem cert_c2P0B3J : checkJalAt 2 0x7e4 .x1 (-280) 2 = true := by decide
private theorem cert_c2P0BWaitJ : checkJalAt 2 0x7e6 .x1 (-318) 2 = true := by decide
private theorem cert_c2P0B4A :
    decodeMegaBlock 2 0x7e8 1 = some [(0x7e8, .imm .addi .x10 .x2 160, 2)] := by decide
private theorem cert_c2P0B4J : checkJalAt 2 0x7ea .x1 (-302) 2 = true := by decide
private theorem cert_c2P0BAckJ : checkJalAt 2 0x7ec .x1 (-312) 2 = true := by decide
private theorem cert_c2P0B5A :
    decodeMegaBlock 2 0x7ee 1 = some [(0x7ee, .imm .addi .x10 .x2 160, 2)] := by decide
private theorem cert_c2P0B5J : checkJalAt 2 0x7f0 .x1 (-240) 2 = true := by decide
private theorem cert_c2P0C1A :
    decodeMegaBlock 2 0x7f2 1 = some [(0x7f2, .imm .addi .x10 .x2 320, 2)] := by decide
private theorem cert_c2P0C1J : checkJalAt 2 0x7f4 .x1 (-280) 2 = true := by decide
private theorem cert_c2P0C2A :
    decodeMegaBlock 2 0x7f6 1 = some [(0x7f6, .imm .addi .x10 .x2 288, 2)] := by decide
private theorem cert_c2P0C2J : checkJalAt 2 0x7f8 .x1 (-284) 2 = true := by decide
private theorem cert_c2P0C3A :
    decodeMegaBlock 2 0x7fa 1 = some [(0x7fa, .imm .addi .x10 .x2 256, 2)] := by decide
private theorem cert_c2P0C3J : checkJalAt 2 0x7fc .x1 (-288) 2 = true := by decide
private theorem cert_c2P0C4A :
    decodeMegaBlock 2 0x7fe 1 = some [(0x7fe, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_c2P0C4J : checkJalAt 2 0x800 .x1 (-256) 2 = true := by decide
private theorem cert_c2P0C5A :
    decodeMegaBlock 2 0x802 1 = some [(0x802, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_c2P0C5J : checkJalAt 2 0x804 .x1 (-260) 2 = true := by decide
private noncomputable def c2AlignNops : List (Nat × MegaMiniOp × Nat) :=
  [(0x806, .nop, 2), (0x808, .nop, 4), (0x80c, .nop, 4)]
private theorem cert_c2AlignNops : decodeMegaBlock 2 0x806 3 = some c2AlignNops := by decide

/-! ## 3. Phase 0 Helper Stages (`0x000..0x7a6`, `0x7a6..0x7da`, `0x7da..0x810`) -/

private theorem c2_stage_hdr_exec (c0 : CSt) (im0 : Imem) (qx qy : L32) (okRs : W32)
    (hqxLen : qx.length = 8) (hqyLen : qy.length = 8)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) :
    let okQx : W32 := if words32Nat qx < p256 then 1#32 else 0#32
    let okQy : W32 := if words32Nat qy < p256 then 1#32 else 0#32
    let okBasic : W32 := (okQx &&& okQy) &&& okRs
    ∃ tr c1 im1,
      commProj tr =
        qx.map (.fifoPop 1) ++ qy.map (.fifoPop 1) ++ [.evSet 4#24] ++
        [.fifoPop 2 okRs, .fifoPush 3 okBasic, .fifoPush 1 okBasic] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = (if okBasic = 0#32 then 0x930#32 else 0x7a6#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 0) 8 = qx ∧ readWords im1 (c2Slot 1) 8 = qy := by
  dsimp only
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw9 : isWritableSReg .x9 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  -- _start (0x000..0x004) + addi sp, sp, -352 (0x770)
  let luiOps : List (Nat × MegaMiniOp × Nat) := [(0x000, .imm .lui .x2 .x0 1, 4)]
  let r0 := evalMegaBlock luiOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 2 1 0x000 luiOps cert_c2StartLui c0 im0 []
    hpc hnt hnp hld (by simp [luiOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0x004#32 := by
    rw [show r0.1.pc = c0.pc + w32 (blockBytes luiOps) from evalMegaBlock_pc .., hpc]; decide
  have htr0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hsp0 : getSReg r0.1 .x2 = 0x1000#32 := by
    simp [r0, luiOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw2]
  have hj0 := coreIoExec_jal_tgt 2 0x004 .x0 1900 2 0x770#32 0x006#32 cert_c2StartJmp
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 htr0 hnp0 hld
  let cM := { r0.1 with pc := 0x770#32 }
  let proOps : List (Nat × MegaMiniOp × Nat) := [(0x770, .imm .addi .x2 .x2 (-352), 2)]
  let rP := evalMegaBlock proOps cM im0 []
  have hblkP := coreIoExec_of_megaBlock 2 1 0x770 proOps cert_c2ProSp cM im0 []
    rfl htr0 hnp0 hld (by simp [proOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkP
  have hpcP : rP.1.pc = 0x772#32 := by
    rw [show rP.1.pc = cM.pc + w32 (blockBytes proOps) from evalMegaBlock_pc ..]
    dsimp only [cM]; decide
  have htrP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans htr0
  have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp0
  have hspP : getSReg rP.1 .x2 = c2Sp := by
    simp [rP, proOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc, cM,
      getSReg_setSReg_same _ hw2, hsp0]; decide
  -- Pop qx -> S0, qy -> S1
  obtain ⟨trQx, cQx, im1, hcmQx, hexQx, hpcQx, hntQx, hnpQx, hld1, hag1, hqxRd, hspQx⟩ :=
    c2_call_pop17_x13 0x772 0 (-184) (by decide) cert_c2PopQxA cert_c2PopQxJ (by decide) (by decide)
      (by decide) rP.1 im0 qx hqxLen hpcP htrP hnpP hld hspP
  obtain ⟨trQy, cQy, im2, hcmQy, hexQy, hpcQy, hntQy, hnpQy, hld2, hag2, hqyRd, hspQy⟩ :=
    c2_call_pop17_x13 0x776 1 (-188) (by decide) cert_c2PopQyA cert_c2PopQyJ (by decide) (by decide)
      (by decide) cQx im1 qy hqyLen hpcQx hntQx hnpQx hld1 hspQx
  have hqx2 : readWords im2 (c2Slot 0) 8 = qx :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hqxRd
  -- Wake C3 (ev 4) + call c2_lt8(qx, const_P)
  let rW := evalMegaBlock c2WakeLt1Ops cQy im2 []
  have hblkW := coreIoExec_of_megaBlock 2 5 0x77a c2WakeLt1Ops cert_c2WakeLt1 cQy im2 []
    hpcQy hntQy hnpQy hld2 (by simp [c2WakeLt1Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkW
  have hpcW : rW.1.pc = 0x788#32 := by
    rw [show rW.1.pc = cQy.pc + w32 (blockBytes c2WakeLt1Ops) from evalMegaBlock_pc ..,
      hpcQy]; decide
  have htrW : rW.1.trapped = false := (evalMegaBlock_trapped ..).trans hntQy
  have hnpW : rW.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpQy
  have hcmW : commProj (evalMegaBlock c2WakeLt1Ops cQy im2 []).2.2.2 = [.evSet 4#24] := by
    dsimp only [c2WakeLt1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj, BioIoOp.isComm]
    simp only [getSReg_with_pc, getSReg_setSReg_same _ hw13,
      show getSReg cQy .x0 = 0#32 from rfl, BitVec.zero_add, Bool.false_eq_true, ↓reduceIte]
    decide
  have hregW : getSReg rW.1 .x2 = c2Sp ∧ getSReg rW.1 .x10 = c2Slot 0 ∧
      getSReg rW.1 .x11 = 0x0940#32 := by
    simp only [rW, c2WakeLt1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspQy, hpcQy,
      show getSReg cQy .x0 = 0#32 from rfl, BitVec.zero_add]
    exact ⟨trivial, rfl, by decide⟩
  have hjLt1 := coreIoExec_jal_tgt 2 0x788 .x1 (-260) 2 0x684#32 0x78a#32 cert_c2Lt1J
    (by decide) (by decide) (by decide) rW.1 im2 hpcW htrW hnpW hld2
  let cLt1 := { setSReg rW.1 .x1 0x78a#32 with pc := 0x684#32 }
  obtain ⟨trL1, cL1, hcmL1, hexL1, hpcL1, hntL1, hnpL1, h10L1, hfrL1⟩ :=
    c2_lt8_exec cLt1 im2 (c2Slot 0) 0x0940#32 0x78a#32 qx constPWords hqxLen rfl rfl htrW hnpW hld2
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregW.2.1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregW.2.2])
      (by decide) (by decide) hqx2 (by decide) (by decide) (c2_rodata_const_P hld2)
  rw [words32Nat_constP] at h10L1
  have hspL1 : getSReg cL1 .x2 = c2Sp := by
    rw [hfrL1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide),
      getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregW.1]
  -- Move okQx -> s1, call c2_lt8(qy, const_P)
  let rL2 := evalMegaBlock c2Lt2Ops cL1 im2 []
  have hblkL2 := coreIoExec_of_megaBlock 2 4 0x78a c2Lt2Ops cert_c2Lt2 cL1 im2 []
    hpcL1 hntL1 hnpL1 hld2 (by simp [c2Lt2Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkL2
  have hpcL2 : rL2.1.pc = 0x796#32 := by
    rw [show rL2.1.pc = cL1.pc + w32 (blockBytes c2Lt2Ops) from evalMegaBlock_pc .., hpcL1]; decide
  have htrL2 : rL2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL1
  have hnpL2 : rL2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL1
  have hregL2 : getSReg rL2.1 .x2 = c2Sp ∧
      getSReg rL2.1 .x9 = (if words32Nat qx < p256 then 1#32 else 0#32) ∧
      getSReg rL2.1 .x10 = c2Slot 1 ∧ getSReg rL2.1 .x11 = 0x0940#32 := by
    simp only [rL2, c2Lt2Ops, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw10,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hspL1, h10L1, hpcL1,
      show getSReg cL1 .x0 = 0#32 from rfl, BitVec.zero_add,
      show (32 : Int64).toBitVec.setWidth 32 = w32 (32 * 1) from by decide,
      c2Sp_add_slot (k := 1) (by decide)]
    exact ⟨trivial, trivial, trivial, by decide⟩
  have hjLt2 := coreIoExec_jal_tgt 2 0x796 .x1 (-274) 2 0x684#32 0x798#32 cert_c2Lt2J
    (by decide) (by decide) (by decide) rL2.1 im2 hpcL2 htrL2 hnpL2 hld2
  let cLt2 := { setSReg rL2.1 .x1 0x798#32 with pc := 0x684#32 }
  obtain ⟨trL2, cL2, hcmL2, hexL2, hpcL2', hntL2', hnpL2', h10L2, hfrL2⟩ :=
    c2_lt8_exec cLt2 im2 (c2Slot 1) 0x0940#32 0x798#32 qy constPWords hqyLen rfl rfl htrL2 hnpL2
      hld2
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregL2.2.2.1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregL2.2.2.2])
      (by decide) (by decide) hqyRd (by decide) (by decide) (c2_rodata_const_P hld2)
  rw [words32Nat_constP] at h10L2
  have hspL2 : getSReg cL2 .x2 = c2Sp := by
    rw [hfrL2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide),
      getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregL2.1]
  have h9L2 : getSReg cL2 .x9 = (if words32Nat qx < p256 then 1#32 else 0#32) := by
    rw [hfrL2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      decide),
      getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hregL2.2.1]
  -- Combine ok_basic, push F3, push F1, branch beqz s1, 0x930
  let okB := ((if words32Nat qx < p256 then 1#32 else 0#32) &&&
    (if words32Nat qy < p256 then 1#32 else 0#32)) &&& okRs
  let rB := evalMegaBlock c2OkBasicOps cL2 im2 [okRs]
  have hblkB := coreIoExec_of_megaBlock 2 5 0x798 c2OkBasicOps cert_c2OkBasic cL2 im2 [okRs]
    hpcL2' hntL2' hnpL2' hld2 (by simp [c2OkBasicOps, MegaBlockPre, MegaMiniPre, execMegaMini])
  dsimp only at hblkB
  have hpcB : rB.1.pc = 0x7a2#32 := by
    rw [show rB.1.pc = cL2.pc + w32 (blockBytes c2OkBasicOps) from evalMegaBlock_pc ..,
      hpcL2']; decide
  have htrB : rB.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL2'
  have hnpB : rB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL2'
  have h9B : getSReg rB.1 .x9 = okB := by
    simp only [rB, c2OkBasicOps, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      List.headD_cons, getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13,
      reduceCtorEq, ↓reduceIte, h9L2, h10L2, okB]
  have h2B : getSReg rB.1 .x2 = c2Sp := by
    simp only [rB, c2OkBasicOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw9, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspL2]
  have hcmB : commProj (evalMegaBlock c2OkBasicOps cL2 im2 [okRs]).2.2.2 =
      [.fifoPop 2 okRs, .fifoPush 3 okB, .fifoPush 1 okB] := by
    dsimp only [c2OkBasicOps, evalMegaBlock, execMegaMini, evalMegaBinOp, commProj, BioIoOp.isComm]
    simp only [List.headD_cons, getSReg_with_pc, getSReg_setSReg_ite _ hw9,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, h9L2, h10L2, okB]
  have hbr := coreIoExec_branch_tgt 2 0x7a2 0 .x9 .x0 398 4 0x930#32 0x7a6#32 cert_c2BrBasic
    (by decide) (by decide) (by decide) rB.1 im2 hpcB htrB hnpB hld2
  have hcond : branchCond 0 (getSReg rB.1 .x9) (getSReg rB.1 .x0) = decide (okB = 0#32) := by
    rw [h9B, show getSReg rB.1 .x0 = 0#32 from rfl]; rfl
  have hbr' : CoreIoExec 2 [(0x7a2#32, .pure)] (fun c im => c = rB.1 ∧ im = im2)
      (fun c im => c = { rB.1 with pc := if okB = 0#32 then 0x930#32 else 0x7a6#32 } ∧
        im = im2 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 2 im) := by
    simpa [hcond] using hbr
  have hcm0 : commProj (evalMegaBlock luiOps c0 im0 []).2.2.2 = [] := rfl
  have hcmP : commProj (evalMegaBlock proOps cM im0 []).2.2.2 = [] := rfl
  have hcmL2ops : commProj (evalMegaBlock c2Lt2Ops cL1 im2 []).2.2.2 = [] := rfl
  have hrun := (((((((((hblk0.trans
      (hj0.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexQx.conseq (fun c im h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))).trans
      (hexQy.conseq (fun c im h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))).trans
      (hblkW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjLt1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexL1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkL2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjLt2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      ((hexL2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hblkB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))))
  refine ⟨_, { rB.1 with pc := if okB = 0#32 then 0x930#32 else 0x7a6#32 }, im2, ?_, hrun,
    rfl, htrB, hnpB, hld2, h2B, hqx2, hqyRd⟩
  simp only [commProj_append, hcm0, hcmP, hcmQx, hcmQy, hcmW, hcmL1, hcmL2ops, hcmL2, hcmB,
    commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.append_assoc, okB]

private theorem c2_stage_p0a_exec (c0 : CSt) (im0 : Imem) (d : C2RunData) (hv : d.valid)
    (hqxRd : readWords im0 (c2Slot 0) 8 = d.qx) (hqyRd : readWords im0 (c2Slot 1) 8 = d.qy)
    (hpc : c0.pc = 0x7a6#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr =
        d.s.map (.fifoPop 2) ++ d.s.map (.fifoPush 1) ++
        d.r.map (.fifoPop 2) ++ d.z.map (.fifoPop 2) ++
        d.qx.map (.fifoPush 3) ++ d.qy.map (.fifoPush 3) ++
        d.r.map (.fifoPush 1) ++ d.z.map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        d.u1.map (.fifoPop 1) ++ d.u2.map (.fifoPop 1) ++
        [.evSet 0x100#24, .fifoPop 2 d.okCurve, .fifoPush 1 d.okCurve] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = (if d.okCurve = 0#32 then 0x930#32 else 0x7da#32) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      readWords im1 (c2Slot 3) 8 = d.u1 ∧ readWords im1 (c2Slot 4) 8 = d.u2 := by
  rcases hv with ⟨hqxL, hqyL, _, hsL, hrL, hzL, hu1L, hu2L, _⟩
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hsRd, hsp1⟩ :=
    c2_call_pop18 0x7a6 3 (-204) (by decide) cert_c2P0A1A cert_c2P0A1J (by decide) (by decide)
      (by decide) c0 im0 d.s hsL hpc hnt hnp hld hsp
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c2_call_push17 0x7aa 3 (-224) (by decide) cert_c2P0A2A cert_c2P0A2J (by decide) (by decide)
      (by decide) c1 im1 d.s hsL hsRd hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3, c3, im2, hcm3, hex3, hpc3, hnt3, hnp3, hld2, hag2, hrRd, hsp3⟩ :=
    c2_call_pop18 0x7ae 3 (-212) (by decide) cert_c2P0A3A cert_c2P0A3J (by decide) (by decide)
      (by decide) c2 im1 d.r hrL hpc2 hnt2 hnp2 hld1 hsp2
  obtain ⟨tr4, c4, im3, hcm4, hex4, hpc4, hnt4, hnp4, hld3, hag3, hzRd, hsp4⟩ :=
    c2_call_pop18 0x7b2 4 (-216) (by decide) cert_c2P0A4A cert_c2P0A4J (by decide) (by decide)
      (by decide) c3 im2 d.z hzL hpc3 hnt3 hnp3 hld2 hsp3
  have hqx3 : readWords im3 (c2Slot 0) 8 = d.qx :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hqxRd))
  have hqy3 : readWords im3 (c2Slot 1) 8 = d.qy :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hqyRd))
  have hr3 : readWords im3 (c2Slot 3) 8 = d.r :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans hrRd
  obtain ⟨tr5, c5, hcm5, hex5, hpc5, hnt5, hnp5, hsp5⟩ :=
    c2_call_push19 0x7b6 0 (-184) (by decide) cert_c2P0A5A cert_c2P0A5J (by decide) (by decide)
      (by decide) c4 im3 d.qx hqxL hqx3 hpc4 hnt4 hnp4 hld3 hsp4
  obtain ⟨tr6, c6, hcm6, hex6, hpc6, hnt6, hnp6, hsp6⟩ :=
    c2_call_push19 0x7ba 1 (-188) (by decide) cert_c2P0A6A cert_c2P0A6J (by decide) (by decide)
      (by decide) c5 im3 d.qy hqyL hqy3 hpc5 hnt5 hnp5 hld3 hsp5
  obtain ⟨tr7, c7, hcm7, hex7, hpc7, hnt7, hnp7, hsp7⟩ :=
    c2_call_push17 0x7be 3 (-244) (by decide) cert_c2P0A7A cert_c2P0A7J (by decide) (by decide)
      (by decide) c6 im3 d.r hrL hr3 hpc6 hnt6 hnp6 hld3 hsp6
  obtain ⟨tr8, c8, hcm8, hex8, hpc8, hnt8, hnp8, hsp8⟩ :=
    c2_call_push17 0x7c2 4 (-248) (by decide) cert_c2P0A8A cert_c2P0A8J (by decide) (by decide)
      (by decide) c7 im3 d.z hzL hzRd hpc7 hnt7 hnp7 hld3 hsp7
  -- wait_c3 (0x7c6), pop u1 -> S3 (0x7c8), pop u2 -> S4 (0x7cc), ack_c3 (0x7d0)
  have hjW := coreIoExec_jal_tgt 2 0x7c6 .x1 (-286) 2 0x6a8#32 0x7c8#32 cert_c2P0AWaitJ
    (by decide) (by decide) (by decide) c8 im3 hpc8 hnt8 hnp8 hld3
  let cWJ := { setSReg c8 .x1 0x7c8#32 with pc := 0x6a8#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c2_wait_c3_exec cWJ im3 0x7c8#32 rfl hnt8 hnp8 hld3
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspW : getSReg cW .x2 = c2Sp := by
    rw [hfrW .x2 (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp8]
  obtain ⟨tr9, c9, im4, hcm9, hex9, hpc9, hnt9, hnp9, hld4, hag4, hu1Rd, hsp9⟩ :=
    c2_call_pop17_x13 0x7c8 3 (-270) (by decide) cert_c2P0A9A cert_c2P0A9J (by decide) (by decide)
      (by decide) cW im3 d.u1 hu1L hpcW hntW hnpW hld3 hspW
  obtain ⟨tr10, c10, im5, hcm10, hex10, hpc10, hnt10, hnp10, hld5, hag5, hu2Rd, hsp10⟩ :=
    c2_call_pop17_x13 0x7cc 4 (-274) (by decide) cert_c2P0A10A cert_c2P0A10J (by decide) (by decide)
      (by decide) c9 im4 d.u2 hu2L hpc9 hnt9 hnp9 hld4 hsp9
  have hu1_5 : readWords im5 (c2Slot 3) 8 = d.u1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hu1Rd
  have hjAck := coreIoExec_jal_tgt 2 0x7d0 .x1 (-284) 2 0x6b4#32 0x7d2#32 cert_c2P0AAckJ
    (by decide) (by decide) (by decide) c10 im5 hpc10 hnt10 hnp10 hld5
  let cAJ := { setSReg c10 .x1 0x7d2#32 with pc := 0x6b4#32 }
  obtain ⟨trAck, cAck, hcmAck, hexAck, hpcAck, hntAck, hnpAck, hfrAck⟩ :=
    c2_ack_c3_exec cAJ im5 0x7d2#32 rfl hnt10 hnp10 hld5
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspAck : getSReg cAck .x2 = c2Sp := by
    rw [hfrAck .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp10]
  -- Pop okCurve -> F2, forward -> F1, beqz a3, 0x930
  let rC := evalMegaBlock c2OkCurveOps cAck im5 [d.okCurve]
  have hblkC := coreIoExec_of_megaBlock 2 2 0x7d2 c2OkCurveOps cert_c2OkCurve cAck im5 [d.okCurve]
    hpcAck hntAck hnpAck hld5 (by simp [c2OkCurveOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkC
  have hpcC : rC.1.pc = 0x7d6#32 := by
    rw [show rC.1.pc = cAck.pc + w32 (blockBytes c2OkCurveOps) from evalMegaBlock_pc ..,
      hpcAck]; decide
  have htrC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans hntAck
  have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpAck
  have h13C : getSReg rC.1 .x13 = d.okCurve := by
    simp [rC, c2OkCurveOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw13]
  have h2C : getSReg rC.1 .x2 = c2Sp := by
    simp only [rC, c2OkCurveOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspAck]
  have hcmC : commProj (evalMegaBlock c2OkCurveOps cAck im5 [d.okCurve]).2.2.2 =
      [.fifoPop 2 d.okCurve, .fifoPush 1 d.okCurve] := by
    dsimp only [c2OkCurveOps, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm]
    simp only [List.headD_cons, getSReg_with_pc, getSReg_setSReg_same _ hw13,
      ↓reduceIte]
  have hbr := coreIoExec_branch_tgt 2 0x7d6 0 .x13 .x0 346 4 0x930#32 0x7da#32 cert_c2BrCurve
    (by decide) (by decide) (by decide) rC.1 im5 hpcC htrC hnpC hld5
  have hcond : branchCond 0 (getSReg rC.1 .x13) (getSReg rC.1 .x0) = decide (d.okCurve = 0#32) := by
    rw [h13C, show getSReg rC.1 .x0 = 0#32 from rfl]; rfl
  have hbr' : CoreIoExec 2 [(0x7d6#32, .pure)] (fun c im => c = rC.1 ∧ im = im5)
      (fun c im => c = { rC.1 with pc := if d.okCurve = 0#32 then 0x930#32 else 0x7da#32 } ∧
        im = im5 ∧ c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 2 im) := by
    simpa [hcond] using hbr
  have hrun := ((((((((((hex1.trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex8.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex9.trans
      ((hex10.conseq (fun c im h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h)).trans
      ((hjAck.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hexAck.conseq (fun c im h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h)).trans
      ((hblkC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))))))))
  refine ⟨_, { rC.1 with pc := if d.okCurve = 0#32 then 0x930#32 else 0x7da#32 }, im5, ?_, hrun,
    rfl, htrC, hnpC, hld5, h2C, hu1_5, hu2Rd⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcm4, hcm5, hcm6, hcm7, hcm8, hcmW,
    hcm9, hcm10, hcmAck, hcmC, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.cons_append, List.append_assoc]

private theorem c2_stage_p0bc_exec (c0 : CSt) (im0 : Imem) (d : C2RunData) (hv : d.valid)
    (hu1Rd : readWords im0 (c2Slot 3) 8 = d.u1) (hu2Rd : readWords im0 (c2Slot 4) 8 = d.u2)
    (hpc : c0.pc = 0x7da#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) (hsp : getSReg c0 .x2 = c2Sp) :
    ∃ tr c1 im1,
      commProj tr =
        d.y1Q.map (.fifoPop 2) ++
        d.zFinal.map (.fifoPop 2) ++ d.zFinal.map (.fifoPush 1) ++
        [.evWait 0x200#32, .evClr 0x200#24] ++
        d.dP.map (.fifoPop 1) ++ [.evSet 0x100#24] ++
        d.dP.map (.fifoPush 3) ++
        d.y7Q.map (.fifoPop 2) ++ d.y5Q.map (.fifoPop 2) ++ d.y3Q.map (.fifoPop 2) ++
        d.u1.map (.fifoPush 3) ++ d.u2.map (.fifoPush 3) ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = 0x810#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg c1 .x2 = c2Sp ∧
      ∀ j : Fin 4, readWords im1 (c2Sp + w32 (224 + 32 * j.val)) 8 = d.tblYQ j := by
  rcases hv with ⟨_, _, _, _, _, _, hu1L, hu2L, _, hy1L, hzFL, hdPL, hy7L, hy5L, hy3L, _⟩
  have hw1 : isWritableSReg .x1 = true := by decide
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hag1, hy1Rd, hsp1⟩ :=
    c2_call_pop18 0x7da 7 (-256) (by decide) cert_c2P0B1A cert_c2P0B1J (by decide) (by decide)
      (by decide) c0 im0 d.y1Q hy1L hpc hnt hnp hld hsp
  obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hag2, hzFRd, hsp2⟩ :=
    c2_call_pop18 0x7de 5 (-260) (by decide) cert_c2P0B2A cert_c2P0B2J (by decide) (by decide)
      (by decide) c1 im1 d.zFinal hzFL hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, hsp3⟩ :=
    c2_call_push17 0x7e2 5 (-280) (by decide) cert_c2P0B3A cert_c2P0B3J (by decide) (by decide)
      (by decide) c2 im2 d.zFinal hzFL hzFRd hpc2 hnt2 hnp2 hld2 hsp2
  have hjW := coreIoExec_jal_tgt 2 0x7e6 .x1 (-318) 2 0x6a8#32 0x7e8#32 cert_c2P0BWaitJ
    (by decide) (by decide) (by decide) c3 im2 hpc3 hnt3 hnp3 hld2
  let cWJ := { setSReg c3 .x1 0x7e8#32 with pc := 0x6a8#32 }
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hfrW⟩ :=
    c2_wait_c3_exec cWJ im2 0x7e8#32 rfl hnt3 hnp3 hld2
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspW : getSReg cW .x2 = c2Sp := by
    rw [hfrW .x2 (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp3]
  obtain ⟨tr4, c4, im3, hcm4, hex4, hpc4, hnt4, hnp4, hld3, hag3, hdPRd, hsp4⟩ :=
    c2_call_pop17_x13 0x7e8 5 (-302) (by decide) cert_c2P0B4A cert_c2P0B4J (by decide) (by decide)
      (by decide) cW im2 d.dP hdPL hpcW hntW hnpW hld2 hspW
  have hjAck := coreIoExec_jal_tgt 2 0x7ec .x1 (-312) 2 0x6b4#32 0x7ee#32 cert_c2P0BAckJ
    (by decide) (by decide) (by decide) c4 im3 hpc4 hnt4 hnp4 hld3
  let cAJ := { setSReg c4 .x1 0x7ee#32 with pc := 0x6b4#32 }
  obtain ⟨trAck, cAck, hcmAck, hexAck, hpcAck, hntAck, hnpAck, hfrAck⟩ :=
    c2_ack_c3_exec cAJ im3 0x7ee#32 rfl hnt4 hnp4 hld3
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have hspAck : getSReg cAck .x2 = c2Sp := by
    rw [hfrAck .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp4]
  obtain ⟨tr5, c5, hcm5, hex5, hpc5, hnt5, hnp5, hsp5⟩ :=
    c2_call_push19 0x7ee 5 (-240) (by decide) cert_c2P0B5A cert_c2P0B5J (by decide) (by decide)
      (by decide) cAck im3 d.dP hdPL hdPRd hpcAck hntAck hnpAck hld3 hspAck
  -- Phase 0C: pop 7Q.y (S10), 5Q.y (S9), 3Q.y (S8), push u1 (S3), push u2 (S4), 3 nops
  obtain ⟨tr6, c6, im4, hcm6, hex6, hpc6, hnt6, hnp6, hld4, hag4, hy7Rd, hsp6⟩ :=
    c2_call_pop18 0x7f2 10 (-280) (by decide) cert_c2P0C1A cert_c2P0C1J (by decide) (by decide)
      (by decide) c5 im3 d.y7Q hy7L hpc5 hnt5 hnp5 hld3 hsp5
  obtain ⟨tr7, c7, im5, hcm7, hex7, hpc7, hnt7, hnp7, hld5, hag5, hy5Rd, hsp7⟩ :=
    c2_call_pop18 0x7f6 9 (-284) (by decide) cert_c2P0C2A cert_c2P0C2J (by decide) (by decide)
      (by decide) c6 im4 d.y5Q hy5L hpc6 hnt6 hnp6 hld4 hsp6
  obtain ⟨tr8, c8, im6, hcm8, hex8, hpc8, hnt8, hnp8, hld6, hag6, hy3Rd, hsp8⟩ :=
    c2_call_pop18 0x7fa 8 (-288) (by decide) cert_c2P0C3A cert_c2P0C3J (by decide) (by decide)
      (by decide) c7 im5 d.y3Q hy3L hpc7 hnt7 hnp7 hld5 hsp7
  have hu1_6 : readWords im6 (c2Slot 3) 8 = d.u1 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
          ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
            ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
              ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hu1Rd)))))
  have hu2_6 : readWords im6 (c2Slot 4) 8 = d.u2 :=
    (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans
      ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
          ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
            ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans
              ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag1).trans hu2Rd)))))
  obtain ⟨tr9, c9, hcm9, hex9, hpc9, hnt9, hnp9, hsp9⟩ :=
    c2_call_push19 0x7fe 3 (-256) (by decide) cert_c2P0C4A cert_c2P0C4J (by decide) (by decide)
      (by decide) c8 im6 d.u1 hu1L hu1_6 hpc8 hnt8 hnp8 hld6 hsp8
  obtain ⟨tr10, c10, hcm10, hex10, hpc10, hnt10, hnp10, hsp10⟩ :=
    c2_call_push19 0x802 4 (-260) (by decide) cert_c2P0C5A cert_c2P0C5J (by decide) (by decide)
      (by decide) c9 im6 d.u2 hu2L hu2_6 hpc9 hnt9 hnp9 hld6 hsp9
  let rN := evalMegaBlock c2AlignNops c10 im6 []
  have hblkN := coreIoExec_of_megaBlock 2 3 0x806 c2AlignNops cert_c2AlignNops c10 im6 []
    hpc10 hnt10 hnp10 hld6 (by simp [c2AlignNops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkN
  have hpcN : rN.1.pc = 0x810#32 := by
    rw [show rN.1.pc = c10.pc + w32 (blockBytes c2AlignNops) from evalMegaBlock_pc ..,
      hpc10]; decide
  have hspN : getSReg rN.1 .x2 = c2Sp := by
    simp [rN, c2AlignNops, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp10]
  have hQ6 : ∀ j : Fin 4, readWords im6 (c2Sp + w32 (224 + 32 * j.val)) 8 = d.tblYQ j := by
    intro j
    rcases j with ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      change readWords im6 (c2Sp + w32 (32 * 7)) 8 = d.y1Q
      rw [c2Sp_add_slot (by decide)]
      exact (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans
          ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans
            ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag3).trans
              ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag2).trans hy1Rd))))
    | 1, _ =>
      change readWords im6 (c2Sp + w32 (32 * 8)) 8 = d.y3Q
      rw [c2Sp_add_slot (by decide)]; exact hy3Rd
    | 2, _ =>
      change readWords im6 (c2Sp + w32 (32 * 9)) 8 = d.y5Q
      rw [c2Sp_add_slot (by decide)]
      exact (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans hy5Rd
    | 3, _ =>
      change readWords im6 (c2Sp + w32 (32 * 10)) 8 = d.y7Q
      rw [c2Sp_add_slot (by decide)]
      exact (c2Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans
        ((c2Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hy7Rd)
  have hcmN : commProj (evalMegaBlock c2AlignNops c10 im6 []).2.2.2 = [] := rfl
  have hrun := ((((hex1.trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex4.trans
      ((hjAck.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hexAck.conseq (fun c im h => ⟨⟨_, h.1.trans (setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h)).trans
      ((hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hex7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hex8.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hex9.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      ((hex10.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans
      (hblkN.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))))))))))
  refine ⟨_, rN.1, im6, ?_, hrun, hpcN, (evalMegaBlock_trapped ..).trans hnt10,
    (evalMegaBlock_pendingWb ..).trans hnp10, hld6, hspN, hQ6⟩
  simp only [commProj_append, hcm1, hcm2, hcm3, hcmW, hcm4, hcmAck, hcm5, hcm6, hcm7, hcm8,
    hcm9, hcm10, hcmN, commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, List.append_assoc]

/-! ## 4. Top-Level Core 2 End-to-End Theorem (`c2_full_exec`) -/

/-- **Complete Core 2 End-to-End Theorem (`c2_full_exec`):**
Starting from any clean reset Core 2 state (`pc = 0#32`, `trapped = false`, `pendingWb = none`,
`MegaImemLoaded 2 im0`), executes `p256_verify_mega_c2.S` with exact communication projection
`c2MainComm d hv` to clean halt trap at `pc = megaHaltPc 2 = 0x0936#32`. -/
theorem c2_full_exec (c0 : CSt) (im0 : Imem) (d : C2RunData) (hv : d.valid)
    (hpc : c0.pc = 0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0) :
    ∃ tr cEnd imEnd,
      commProj tr = c2MainComm d hv ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cEnd ∧ im = imEnd ∧ c.trapped = true ∧ c.pc = megaHaltPc 2 ∧
          MegaImemLoaded 2 im) ∧
      cEnd.trapped = true ∧ cEnd.pc = megaHaltPc 2 := by
  obtain ⟨trH, cH, imH, hcmH, hexH, hpcH, hntH, hnpH, hldH, hspH, hqxH, hqyH⟩ :=
    c2_stage_hdr_exec c0 im0 d.qx d.qy d.okRs hv.1 hv.2.1 hpc hnt hnp hld
  let okB : W32 := ((if words32Nat d.qx < p256 then 1#32 else 0#32) &&&
    (if words32Nat d.qy < p256 then 1#32 else 0#32)) &&& d.okRs
  by_cases hB : okB = 0#32
  · have hpcH' : cH.pc = 0x930#32 := by simpa [okB, hB] using hpcH
    obtain ⟨trD, cEnd, hcmD, hexD, htrE, hpcE⟩ := c2_done_exec cH imH hpcH' hntH hnpH hldH
    refine ⟨_, cEnd, imH, ?_,
      hexH.trans (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), htrE, hpcE⟩
    unfold c2MainComm
    dsimp only
    rw [ite_eq_left hB, commProj_append, hcmH, hcmD]
  · have hpcH' : cH.pc = 0x7a6#32 := by simpa [okB, hB] using hpcH
    obtain ⟨trA, cA, imA, hcmA, hexA, hpcA, hntA, hnpA, hldA, hspA, hu1A, hu2A⟩ :=
      c2_stage_p0a_exec cH imH d hv hqxH hqyH hpcH' hntH hnpH hldH hspH
    by_cases hC : d.okCurve = 0#32
    · have hpcA' : cA.pc = 0x930#32 := by simpa [hC] using hpcA
      obtain ⟨trD, cEnd, hcmD, hexD, htrE, hpcE⟩ := c2_done_exec cA imA hpcA' hntA hnpA hldA
      refine ⟨_, cEnd, imA, ?_,
        (hexH.trans (hexA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)), htrE, hpcE⟩
      unfold c2MainComm
      dsimp only
      rw [ite_eq_right hB, dite_eq_left hC, commProj_append, commProj_append, hcmH, hcmA, hcmD]
    · have hpcA' : cA.pc = 0x7da#32 := by simpa [hC] using hpcA
      obtain ⟨trBC, cBC, imBC, hcmBC, hexBC, hpcBC, hntBC, hnpBC, hldBC, hspBC, hQBC⟩ :=
        c2_stage_p0bc_exec cA imA d hv hu1A hu2A hpcA' hntA hnpA hldA hspA
      have hRest := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hC
      have hQLen : ∀ j : Fin 4, (d.tblYQ j).length = 8 := by
        intro j; rcases j with ⟨n, hn⟩
        match n, hn with
        | 0, _ => exact hv.2.2.2.2.2.2.2.2.2.1
        | 1, _ => exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        | 2, _ => exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        | 3, _ => exact hv.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨trL, cEnd, imEnd, hcmL, hexL, htrE, hpcE⟩ :=
        c2_p1_entry_exec d.tblYQ d.qx d.qy d.zFinal d.cmds hRest.2.1 hRest.2.2 hRest.1 hQLen
          cBC imBC hQBC hpcBC hntBC hnpBC hldBC hspBC
      refine ⟨_, cEnd, imEnd, ?_,
        ((hexH.trans (hexA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexBC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        htrE, hpcE⟩
      unfold c2MainComm
      dsimp only
      rw [ite_eq_right hB, dite_eq_right hC, commProj_append, commProj_append, commProj_append,
        hcmH, hcmA, hcmBC, hcmL]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
