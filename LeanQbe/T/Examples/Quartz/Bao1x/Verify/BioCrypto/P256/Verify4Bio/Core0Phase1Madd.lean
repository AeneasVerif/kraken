/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Phase1

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
     readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 5. `do_madd4c_body` (`0xa68..0xb1e`) -/

private noncomputable def maddOps0 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa68, .sw .x1 .x2 0x138, 4)]
private noncomputable def maddOps1 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa6c, .imm .addi .x10 .x2 0x60, 2), (0xa6e, .imm .addi .x11 .x2 0x40, 2),
   (0xa70, .bin .add .x12 .x0 .x11, 2)]
private noncomputable def maddOps4 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa86, .imm .addi .x10 .x2 0x80, 2), (0xa88, .imm .addi .x11 .x2 0xc0, 2),
   (0xa8a, .imm .addi .x12 .x2 0x60, 2), (0xa8c, .nop, 2)]
private noncomputable def maddOps5 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa92, .imm .addi .x10 .x2 0x80, 2), (0xa94, .imm .addi .x11 .x2 0x80, 2),
   (0xa96, .bin .add .x12 .x0 .x2, 2)]
private noncomputable def maddOps6 : List (Nat × MegaMiniOp × Nat) :=
  [(0xa9c, .imm .addi .x10 .x2 0x60, 2), (0xa9e, .imm .addi .x11 .x2 0x80, 2),
   (0xaa0, .bin .add .x12 .x0 .x11, 2)]
private noncomputable def maddOpsDbl : List (Nat × MegaMiniOp × Nat) :=
  [(0xab6, .imm .addi .x13 .x0 1, 2), (0xab8, .fifoPush 0 .x13, 2),
   (0xaba, .fifoPush 2 .x13, 2), (0xabc, .lw .x1 .x2 0x138, 4)]
private noncomputable def maddOpsInf : List (Nat × MegaMiniOp × Nat) :=
  [(0xac2, .imm .addi .x13 .x0 2, 2), (0xac4, .fifoPush 0 .x13, 2),
   (0xac6, .fifoPush 2 .x13, 2), (0xac8, .imm .addi .x13 .x0 1, 2),
   (0xaca, .sw .x13 .x2 0x130, 4)]
private noncomputable def maddOpsCont0 : List (Nat × MegaMiniOp × Nat) :=
  [(0xad6, .fifoPushZero 0, 2), (0xad8, .fifoPushZero 2, 2)]
private noncomputable def maddOpsContV : List (Nat × MegaMiniOp × Nat) :=
  [(0xae2, .imm .addi .x10 .x2 0x80, 2), (0xae4, .bin .add .x11 .x0 .x2, 2),
   (0xae6, .imm .addi .x12 .x2 0x60, 2)]
private noncomputable def maddOpsContX3a : List (Nat × MegaMiniOp × Nat) :=
  [(0xaec, .bin .add .x10 .x0 .x2, 2), (0xaee, .imm .addi .x11 .x2 0xa0, 2),
   (0xaf0, .bin .add .x12 .x0 .x11, 2)]
private noncomputable def maddOpsContX3b : List (Nat × MegaMiniOp × Nat) :=
  [(0xaf4, .bin .add .x10 .x0 .x2, 2), (0xaf6, .bin .add .x11 .x0 .x2, 2),
   (0xaf8, .imm .addi .x12 .x2 0x80, 2)]
private noncomputable def maddOpsContX3 : List (Nat × MegaMiniOp × Nat) :=
  [(0xafe, .bin .add .x10 .x0 .x2, 2), (0xb00, .bin .add .x11 .x0 .x2, 2),
   (0xb02, .imm .addi .x12 .x2 0x80, 2)]
private noncomputable def maddOpsContDv : List (Nat × MegaMiniOp × Nat) :=
  [(0xb0c, .imm .addi .x10 .x2 0x60, 2), (0xb0e, .imm .addi .x11 .x2 0x80, 2),
   (0xb10, .bin .add .x12 .x0 .x2, 2)]
private noncomputable def maddOpsContY3 : List (Nat × MegaMiniOp × Nat) :=
  [(0xb16, .imm .addi .x10 .x2 0x20, 2), (0xb18, .imm .addi .x11 .x2 0xa0, 2),
   (0xb1a, .imm .addi .x12 .x2 0x60, 2)]

private theorem cert_madd0 : decodeMegaBlock 0 0xa68 1 = some maddOps0 := by decide
private theorem cert_madd1 : decodeMegaBlock 0 0xa6c 3 = some maddOps1 := by decide
private theorem cert_madd1J : checkJalAt 0 0xa72 .x1 (c0RelI64 0x1c8 0xa72) 4 = true := by decide
private theorem cert_madd2S :
    decodeMegaBlock 0 0xa76 1 = some [(0xa76, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_madd2J : checkJalAt 0 0xa78 .x1 (c0RelI64 0x8f8 0xa78) 2 = true := by decide
private theorem cert_madd3S :
    decodeMegaBlock 0 0xa7a 1 = some [(0xa7a, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_madd3J : checkJalAt 0 0xa7c .x1 (c0RelI64 0x8d4 0xa7c) 2 = true := by decide
private theorem cert_madd4W : checkJalAt 0 0xa7e .x1 (c0RelI64 0x89c 0xa7e) 2 = true := by decide
private theorem cert_madd4P : decodeMegaBlock 0 0xa80 3 = some
    [(0xa80, .swFifo 0 .x2 0xc0, 2), (0xa82, .swFifo 0 .x2 0xc4, 2),
     (0xa84, .swFifo 0 .x2 0xc8, 2)] := by decide
private theorem cert_madd4 : decodeMegaBlock 0 0xa86 4 = some maddOps4 := by decide
private theorem cert_madd4J : checkJalAt 0 0xa8e .x1 (c0RelI64 0x200 0xa8e) 4 = true := by decide
private theorem cert_madd5 : decodeMegaBlock 0 0xa92 3 = some maddOps5 := by decide
private theorem cert_madd5J : checkJalAt 0 0xa98 .x1 (c0RelI64 0x8 0xa98) 4 = true := by decide
private theorem cert_madd6 : decodeMegaBlock 0 0xa9c 3 = some maddOps6 := by decide
private theorem cert_madd6J : checkJalAt 0 0xaa2 .x1 (c0RelI64 0x1c8 0xaa2) 4 = true := by decide
private theorem cert_madd7S :
    decodeMegaBlock 0 0xaa6 1 = some [(0xaa6, .imm .addi .x10 .x2 0xa0, 2)] := by decide
private theorem cert_madd7J : checkJalAt 0 0xaa8 .x1 (c0RelI64 0x91c 0xaa8) 2 = true := by decide
private theorem cert_maddIsZH :
    decodeMegaBlock 0 0xaaa 1 = some [(0xaaa, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_maddIsZHJ : checkJalAt 0 0xaac .x1 (c0RelI64 0x7c0 0xaac) 2 = true := by decide
private theorem cert_maddBrH : checkBranchAt 0 0xaae 0 .x10 .x0 40 2 = true := by decide
private theorem cert_maddIsZR :
    decodeMegaBlock 0 0xab0 1 = some [(0xab0, .imm .addi .x10 .x2 0xa0, 2)] := by decide
private theorem cert_maddIsZRJ : checkJalAt 0 0xab2 .x1 (c0RelI64 0x7c0 0xab2) 2 = true := by decide
private theorem cert_maddBrR : checkBranchAt 0 0xab4 0 .x10 .x0 14 2 = true := by decide
private theorem cert_maddDbl : decodeMegaBlock 0 0xab6 4 = some maddOpsDbl := by decide
private theorem cert_maddDblJ : checkJalAt 0 0xac0 .x0 (c0RelI64 0x9e8 0xac0) 2 = true := by decide
private theorem cert_maddInf : decodeMegaBlock 0 0xac2 5 = some maddOpsInf := by decide
private theorem cert_maddInfW : checkJalAt 0 0xace .x1 (c0RelI64 0x89c 0xace) 2 = true := by decide
private theorem cert_maddInfLw :
    decodeMegaBlock 0 0xad0 1 = some [(0xad0, .lw .x1 .x2 0x138, 4)] := by decide
private theorem cert_maddInfRet : checkJalrAt 0 0xad4 .x1 = true := by decide
private theorem cert_maddCont0 : decodeMegaBlock 0 0xad6 2 = some maddOpsCont0 := by decide
private theorem cert_maddContH :
    decodeMegaBlock 0 0xada 1 = some [(0xada, .imm .addi .x10 .x2 0x80, 2)] := by decide
private theorem cert_maddContHJ : checkJalAt 0 0xadc .x1 (c0RelI64 0x8f8 0xadc) 2 = true :=
    by decide
private theorem cert_maddContHH :
    decodeMegaBlock 0 0xade 1 = some [(0xade, .imm .addi .x10 .x2 0x60, 2)] := by decide
private theorem cert_maddContHHJ : checkJalAt 0 0xae0 .x1 (c0RelI64 0x8f8 0xae0) 2 = true :=
    by decide
private theorem cert_maddContV : decodeMegaBlock 0 0xae2 3 = some maddOpsContV := by decide
private theorem cert_maddContVJ : checkJalAt 0 0xae8 .x1 (c0RelI64 0x1c8 0xae8) 4 = true :=
    by decide
private theorem cert_maddContX3a : decodeMegaBlock 0 0xaec 3 = some maddOpsContX3a := by decide
private theorem cert_maddContX3aJ : checkJalAt 0 0xaf2 .x1 (c0RelI64 0x7ac 0xaf2) 2 = true :=
    by decide
private theorem cert_maddContX3b : decodeMegaBlock 0 0xaf4 3 = some maddOpsContX3b := by decide
private theorem cert_maddContX3bJ : checkJalAt 0 0xafa .x1 (c0RelI64 0x8 0xafa) 4 = true :=
    by decide
private theorem cert_maddContX3 : decodeMegaBlock 0 0xafe 3 = some maddOpsContX3 := by decide
private theorem cert_maddContX3J : checkJalAt 0 0xb04 .x1 (c0RelI64 0x8 0xb04) 4 = true := by decide
private theorem cert_maddContPX3 :
    decodeMegaBlock 0 0xb08 1 = some [(0xb08, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_maddContPX3J : checkJalAt 0 0xb0a .x1 (c0RelI64 0x8f8 0xb0a) 2 = true :=
    by decide
private theorem cert_maddContDv : decodeMegaBlock 0 0xb0c 3 = some maddOpsContDv := by decide
private theorem cert_maddContDvJ : checkJalAt 0 0xb12 .x1 (c0RelI64 0x8 0xb12) 4 = true := by decide
private theorem cert_maddContY3 : decodeMegaBlock 0 0xb16 3 = some maddOpsContY3 := by decide
private theorem cert_maddContY3J : checkJalAt 0 0xb1c .x1 (c0RelI64 0x7ac 0xb1c) 2 = true :=
    by decide
private theorem cert_maddContJT : checkJalAt 0 0xb1e .x0 (c0RelI64 0xa54 0xb1e) 2 = true :=
    by decide

theorem c0_call_is_zero8_exec (pc slot : Nat) (hslot : slot ≤ 6) (_hlt : pc + 4 < 0x1000)
    (setupOp : MegaMiniOp) (hset : decodeMegaBlock 0 pc 1 = some [(pc, setupOp, 2)])
    (hsetupOk : ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 [(pc, setupOp, 2)] c im [] ∧
      (evalMegaBlock [(pc, setupOp, 2)] c im []).1 =
        { setSReg c .x10 (c0Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, setupOp, 2)] c im []).2.1 = im)
    (hjal : checkJalAt 0 (pc + 2) .x1 (c0RelI64 0x7c0 (pc + 2)) 2 = true)
    (htgt : w32 (pc + 2) + (c0RelI64 0x7c0 (pc + 2)).toBitVec.setWidth 32 = 0x7c0#32)
    (hret : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsL : ws.length = 8)
    (hrd : readWords im0 (c0Slot slot) 8 = ws)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp)
    (hpure : ∀ c im, (execMegaMini setupOp 2 c im []).2.2.2 = .pure := by intros; rfl) :
    ∃ tr c1,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c0Sp ∧
      getSReg c1 .x10 = (if words32Nat ws = 0 then 1#32 else 0#32) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hsN := c0Slot_toNat (by omega : slot ≤ 8)
  have ⟨hpre, hcS, himS⟩ := hsetupOk c0 im0 hpc hsp
  have hblk := coreIoExec_of_megaBlock 0 1 pc [(pc, setupOp, 2)] hset c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblk
  let cS := { setSReg c0 .x10 (c0Slot slot) with pc := w32 (pc + 2) }
  have hblk' : CoreIoExec 0 (evalMegaBlock [(pc, setupOp, 2)] c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cS ∧ im = im0) :=
    hblk.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1.trans hcS, h.2.1.trans himS⟩)
  have hntS : cS.trapped = false := by simp only [cS, setSReg_trapped, hnt]
  have hnpS : cS.pendingWb = none := by simp only [cS, setSReg_pendingWb, hnp]
  have hj := coreIoExec_jal_tgt 0 (pc + 2) .x1 (c0RelI64 0x7c0 (pc + 2)) 2 0x7c0#32
    (w32 (pc + 4)) hjal (by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    htgt (by decide) cS im0 rfl hntS hnpS hld
  let cJ := { setSReg cS .x1 (w32 (pc + 4)) with pc := 0x7c0#32 }
  obtain ⟨trZ, c1, hcmZ, hexZ, hpc1, hnt1, hnp1, h10_1, hfr1⟩ :=
    c0_is_zero8_exec cJ im0 (c0Slot slot) (w32 (pc + 4)) ws hwsL (by omega) (by omega) hrd rfl
      (by simp only [cJ, setSReg_trapped, hntS]) (by simp only [cJ, setSReg_pendingWb, hnpS]) hld
      (by simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte])
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  have hcm0 : commProj (evalMegaBlock [(pc, setupOp, 2)] c0 im0 []).2.2.2 = [] := by
    dsimp only [evalMegaBlock]; rw [commProj_cons_ite, hpure c0 im0]; rfl
  refine ⟨_, c1, ?_,
    (hblk'.trans hj).trans (hexZ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, ?_, h10_1⟩
  · simp only [commProj_append, hcm0, show commProj [(w32 (pc + 2), .pure)] = [] from rfl, hcmZ,
      List.nil_append]
  · rw [hfr1 .x2 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
      reduceCtorEq, ↓reduceIte, hsp]

private theorem c0_do_madd4c_pre_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (x1 y1 z1 : L32) (m : C0MaddData) (hm : m.valid)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdY : readWords im0 (c0Slot 1) 8 = y1)
    (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hpc : c0.pc = 0xa68#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (hra : getSReg c0 .x1 = ra) :
    let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
    let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
    let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
    let hh := natToWords32 8 (montMul (words32Nat h) (words32Nat h))
    ∃ tr c1 im1,
      commProj tr =
        c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
        c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
        c0MulMasterComm h h ++ m.rW.map (.fifoPop 3) ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xaae#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      getSReg c1 .x10 = (if words32Nat h = 0 then 1#32 else 0#32) ∧
      im1.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra ∧
      readWords im1 (c0Slot 0) 8 = x1 ∧ readWords im1 (c0Slot 1) 8 = y1 ∧
      readWords im1 (c0Slot 2) 8 = z1 ∧ readWords im1 (c0Slot 3) 8 = hh ∧
      readWords im1 (c0Slot 4) 8 = h ∧ readWords im1 (c0Slot 5) 8 = m.rW ∧
      c0P1Preserves im0 im1 := by
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h138S : isMegaStackWordAddr 0 (c0Sp + 0x138#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  -- 0. sw ra, 0x138(sp)
  let r0 := evalMegaBlock maddOps0 c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 1 0xa68 maddOps0 cert_madd0 c0 im0 [] hpc hnt hnp hld
    (by simp only [maddOps0, MegaBlockPre, MegaMiniPre, hsp, i64w (0x138 : Int64) 0x138#32, h138S,
      and_self])
  dsimp only at hblk0
  let imA := im0.writeWord ((c0Sp + 0x138#32).extractLsb' 2 10) ra
  have himA : r0.2.1 = imA := by
    simp only [r0, maddOps0, evalMegaBlock, execMegaMini, hsp, hra, i64w (0x138 : Int64) 0x138#32,
      imA]
  have hagA : imemAgreeOutside im0 imA 1022 1023 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x138#32) (by decide) (by decide) (by decide)
  have hldA : MegaImemLoaded 0 imA := megaImemLoaded_writeWord_stack hld h138S
  have hpcA : r0.1.pc = 0xa6c#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntA : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpA : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hspA : getSReg r0.1 .x2 = c0Sp := by
    simp only [r0, maddOps0, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp]
  have hrdXA : readWords imA (c0Slot 0) 8 = x1 :=
    (readWords_eq_of_agreeOutside hagA (by decide) (by decide) (Or.inl (by decide))).trans hrdX
  have hrdYA : readWords imA (c0Slot 1) 8 = y1 :=
    (readWords_eq_of_agreeOutside hagA (by decide) (by decide) (Or.inl (by decide))).trans hrdY
  have hrdZA : readWords imA (c0Slot 2) 8 = z1 :=
    (readWords_eq_of_agreeOutside hagA (by decide) (by decide) (Or.inl (by decide))).trans hrdZ
  have hraA : imA.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    WordMem.readWord_writeWord_same ..
  -- 1. z1z1 = fe_mul_2c_master(slot 3, slot 2, slot 2)
  obtain ⟨tr1s, c1s, hcm1s, hex1s, hpc1s, hnt1s, hnp1s, h1_1s, h2_1s, h10_1s, h11_1s, h12_1s⟩ :=
    c0_call_setup3_exec 0xa6c 0xa72 0x1c8 0xa76 3 2 2 3 4 maddOps1 cert_madd1
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOps1, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOps1, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x60 : Int64) 0x60#32, i64w (0x40 : Int64) 0x40#32, BitVec.zero_add] <;> decide)
      cert_madd1J (by decide) (by decide) (by decide) r0.1 imA hpcA hntA hnpA hldA hspA
  obtain ⟨tr1m, c1, im1, hcm1m, hex1m, hpc1, hnt1, hnp1, hld1, hag1, hrdZsq, _, hsp1⟩ :=
    c0_fe_mul_2c_master_exec c1s imA (c0Slot 3) (c0Slot 2) (c0Slot 2) c0Sp 0xa76#32 z1 z1
      hzL hzL hzLt hzLt hpc1s hnt1s hnp1s hldA h2_1s h1_1s (by decide) h10_1s h11_1s h12_1s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdZA (by decide) (by decide) (by decide) hrdZA (by decide)
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  have ⟨hzsqL, hzsqLt⟩ := c0_natToWords_lt (montMul_lt (words32Nat z1) (words32Nat z1))
  have hrdX1 : readWords im1 (c0Slot 0) 8 = x1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag1).trans hrdXA
  have hrdY1 : readWords im1 (c0Slot 1) 8 = y1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag1).trans hrdYA
  have hrdZ1 : readWords im1 (c0Slot 2) 8 = z1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag1).trans hrdZA
  have hra1 : im1.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag1 _ (by decide)).trans hraA
  -- 2-3. push18(slot 3) + push16(slot 3)
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c0_call_1arg_push_exec 0xa76 3 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x60)
      cert_madd2S (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x60 : Int64) 0x60#32,
          show c0Sp + 0x60#32 = c0Slot 3 from by decide,
            show (0xa76#32 : W32) + 2#32 = 0xa78#32 from rfl])
      0x8f8 rfl cert_madd2J (by decide) (by decide) c1 im1 z1z1 hzsqL hrdZsq hpc1 hnt1 hnp1 hld1
        hsp1
  obtain ⟨tr3, c3, hcm3, hex3, hpc3, hnt3, hnp3, hsp3⟩ :=
    c0_call_1arg_push_exec 0xa7a 3 0 (by decide) (Or.inl ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x60)
      cert_madd3S (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x60 : Int64) 0x60#32,
          show c0Sp + 0x60#32 = c0Slot 3 from by decide,
            show (0xa7a#32 : W32) + 2#32 = 0xa7c#32 from rfl])
      0x8d4 rfl cert_madd3J (by decide) (by decide) c2 im1 z1z1 hzsqL hrdZsq hpc2 hnt2 hnp2 hld1
        hsp2
  -- 4. wait_c1 + pop3(x2Full) -> slot 6 + nodisp(slot 4, slot 6, slot 3) -> u2
  obtain ⟨tr4w, c4w, hcm4w, hex4w, hpc4w, hnt4w, hnp4w, hsp4w⟩ :=
    c0_call_wait_c1_exec 0xa7e (by decide) cert_madd4W (by decide) (by decide)
      c3 im1 hpc3 hnt3 hnp3 hld1 hsp3
  obtain ⟨tr4p, c4p, im4p, hcm4p, hex4p, hpc4p, hnt4p, hnp4p, hld4p, hag4p, hrdX2_3, hfr4p⟩ :=
    c0_pop3_slot6_x13_exec 0xa80 (by decide) cert_madd4P c4w im1 m.x2Full hm.1
      hpc4w hnt4w hnp4w hld1 hsp4w
  have hrdZsq4p : readWords im4p (c0Slot 3) 8 = z1z1 :=
    (readWords_eq_of_agreeOutside hag4p (by decide) (by decide) (Or.inl (by decide))).trans hrdZsq
  obtain ⟨tr4s, c4s, hcm4s, hex4s, hpc4s, hnt4s, hnp4s, h1_4s, h2_4s, h10_4s, h11_4s, h12_4s⟩ :=
    c0_call_setup3_x13_exec 0xa86 0xa8e 0x200 0xa92 4 6 3 4 4 maddOps4 cert_madd4
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOps4, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_, fun v => ⟨rfl, ?_⟩⟩
        · simp only [maddOps4, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
            reduceCtorEq, ↓reduceIte, hsp]
        · simp only [maddOps4, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
            reduceCtorEq, ↓reduceIte, hsp, i64w (0x80 : Int64) 0x80#32]; decide
        · simp only [maddOps4, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
            reduceCtorEq, ↓reduceIte, hsp, i64w (0xc0 : Int64) 0xc0#32]; decide
        · simp only [maddOps4, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
            getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
            reduceCtorEq, ↓reduceIte, hsp, i64w (0x60 : Int64) 0x60#32]; decide
        · dsimp only [maddOps4, evalMegaBlock, execMegaMini, evalMegaImmOp]
          simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
            getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp]
          simp only [setSReg]
          rw [regFile_set_x13_comm (r := .x10) (by decide),
            regFile_set_x13_comm (r := .x11) (by decide),
            regFile_set_x13_comm (r := .x12) (by decide)])
      cert_madd4J (by decide) (by decide) (by decide) c4p im4p hpc4p hnt4p hnp4p hld4p
      ((hfr4p .x2).trans hsp4w)
  obtain ⟨tr4m, c4, im4, hcm4m, hex4m, hpc4, hnt4, hnp4, hld4, hag4, hrdU2, _, hsp4⟩ :=
    c0_fe_mul_2c_nodisp_master_lo3_exec c4s im4p (c0Slot 4) (c0Slot 6) (c0Slot 3) c0Sp 0xa92#32
      m.x2Full z1z1 hm.1 hzsqL hm.2.1 hzsqLt hpc4s hnt4s hnp4s hld4p h2_4s h1_4s (by decide)
      h10_4s h11_4s h12_4s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdX2_3 (by decide) (by decide) (by decide) hrdZsq4p (by decide)
  let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
  have ⟨hu2L, hu2Lt⟩ := c0_natToWords_lt (montMul_lt (words32Nat m.x2Full) (words32Nat z1z1))
  have hrdX4 : readWords im4 (c0Slot 0) 8 = x1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag4).trans
      ((readWords_eq_of_agreeOutside hag4p (by decide) (by decide) (Or.inl (by decide))).trans
        hrdX1)
  have hrdY4 : readWords im4 (c0Slot 1) 8 = y1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag4).trans
      ((readWords_eq_of_agreeOutside hag4p (by decide) (by decide) (Or.inl (by decide))).trans
        hrdY1)
  have hrdZ4 : readWords im4 (c0Slot 2) 8 = z1 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag4).trans
      ((readWords_eq_of_agreeOutside hag4p (by decide) (by decide) (Or.inl (by decide))).trans
        hrdZ1)
  have hra4 : im4.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag4 _ (by decide)).trans
      ((hag4p _ (Or.inr (by decide))).trans hra1)
  -- 5. h = fe_sub(slot 4, slot 4, slot 0)
  obtain ⟨tr5s, c5s, hcm5s, hex5s, hpc5s, hnt5s, hnp5s, h1_5s, h2_5s, h10_5s, h11_5s, h12_5s⟩ :=
    c0_call_setup3_exec 0xa92 0xa98 0x8 0xa9c 4 4 0 3 4 maddOps5 cert_madd5
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOps5, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOps5, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x80 : Int64) 0x80#32, BitVec.zero_add] <;> decide)
      cert_madd5J (by decide) (by decide) (by decide) c4 im4 hpc4 hnt4 hnp4 hld4 hsp4
  obtain ⟨tr5f, c5, im5, hcm5f, hex5f, hpc5, hnt5, hnp5, hld5, hag5, hrdH, _, hsp5⟩ :=
    fe_sub_exec 0 (Or.inl rfl) c5s im4 (c0Slot 4) (c0Slot 4) (c0Slot 0) 0xa9c#32 u2 x1
      hu2L hxL hu2Lt hxLt hpc5s hnt5s hnp5s hld4 h10_5s h11_5s h12_5s h1_5s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdU2
      (by decide) (by decide) hrdX4
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  have ⟨hhL0, hhLt0⟩ := c0_natToWords_lt (fpSub_lt (words32Nat u2) (words32Nat x1))
  have hsp5' : getSReg c5 .x2 = c0Sp := hsp5.trans h2_5s
  have hrdX5 : readWords im5 (c0Slot 0) 8 = x1 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hrdX4
  have hrdY5 : readWords im5 (c0Slot 1) 8 = y1 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hrdY4
  have hrdZ5 : readWords im5 (c0Slot 2) 8 = z1 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hrdZ4
  have hra5 : im5.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag5 _ (Or.inr (by decide))]; exact hra4
  -- 6. hh = fe_mul_2c_master(slot 3, slot 4, slot 4)
  obtain ⟨tr6s, c6s, hcm6s, hex6s, hpc6s, hnt6s, hnp6s, h1_6s, h2_6s, h10_6s, h11_6s, h12_6s⟩ :=
    c0_call_setup3_exec 0xa9c 0xaa2 0x1c8 0xaa6 3 4 4 3 4 maddOps6 cert_madd6
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOps6, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOps6, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x60 : Int64) 0x60#32, i64w (0x80 : Int64) 0x80#32, BitVec.zero_add] <;> decide)
      cert_madd6J (by decide) (by decide) (by decide) c5 im5 hpc5 hnt5 hnp5 hld5 hsp5'
  obtain ⟨tr6m, c6, im6, hcm6m, hex6m, hpc6, hnt6, hnp6, hld6, hag6, hrdHH, _, hsp6⟩ :=
    c0_fe_mul_2c_master_exec c6s im5 (c0Slot 3) (c0Slot 4) (c0Slot 4) c0Sp 0xaa6#32 h h
      hhL0 hhL0 hhLt0 hhLt0 hpc6s hnt6s hnp6s hld5 h2_6s h1_6s (by decide) h10_6s h11_6s h12_6s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdH (by decide) (by decide) (by decide) hrdH (by decide)
  let hh := natToWords32 8 (montMul (words32Nat h) (words32Nat h))
  -- 7. pop19(slot 5 = rW)
  obtain ⟨tr7, c7, im7, hcm7, hex7, hpc7, hnt7, hnp7, hld7, hsp7, hag7, hrdR⟩ :=
    c0_call_1arg_pop19_exec 0xaa6 5 (by decide) (by decide) (.imm .addi .x10 .x2 0xa0)
      cert_madd7S (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0xa0 : Int64) 0xa0#32,
          show c0Sp + 0xa0#32 = c0Slot 5 from by decide,
            show (0xaa6#32 : W32) + 2#32 = 0xaa8#32 from rfl])
      cert_madd7J (by decide) (by decide) c6 im6 m.rW hm.2.2.1 hpc6 hnt6 hnp6 hld6 hsp6
  have hrdH7 : readWords im7 (c0Slot 4) 8 = h :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag7).trans
      ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag6).trans hrdH)
  -- 8. is_zero8(slot 4 = h)
  obtain ⟨tr8, c8, hcm8, hex8, hpc8, hnt8, hnp8, hsp8, h10_8⟩ :=
    c0_call_is_zero8_exec 0xaaa 4 (by decide) (by decide) (.imm .addi .x10 .x2 0x80)
      cert_maddIsZH (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x80 : Int64) 0x80#32,
          show c0Sp + 0x80#32 = c0Slot 4 from by decide,
            show (0xaaa#32 : W32) + 2#32 = 0xaac#32 from rfl])
      cert_maddIsZHJ (by decide) (by decide) c7 im7 h hhL0 hrdH7 hpc7 hnt7 hnp7 hld7 hsp7
  have hblk0' : CoreIoExec 0 r0.2.2.2 (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = r0.1 ∧ im = imA) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himA ▸ h.2.1⟩)
  have hexAll : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c8 ∧ im = im7 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) :=
    ((((((((((((((hblk0'.trans hex1s).trans
      (hex1m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hex2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hex3.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex4w).trans
      hex4p).trans hex4s).trans
      (hex4m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex5s).trans
      (hex5f.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex6s).trans
      (hex6m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hex7.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex8)
  refine ⟨_, c8, im7, ?_, hexAll, hpc8, hnt8, hnp8, hld7, hsp8, h10_8,
    (hag7 _ (Or.inr (by decide))).trans
      ((c0Word_agree_mul (by decide) hag6 _ (by decide)).trans hra5),
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag7).trans
      ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag6).trans hrdX5),
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag7).trans
      ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag6).trans hrdY5),
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag7).trans
      ((c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag6).trans hrdZ5),
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag7).trans hrdHH,
    hrdH7, hrdR, ?_⟩
  · simp only [commProj_append, show commProj r0.2.2.2 = [] from rfl, hcm1s, hcm1m, hcm2, hcm3,
      hcm4w, hcm4p, hcm4s, hcm4m, hcm5s, hcm5f, hcm6s, hcm6m, hcm7, hcm8, List.nil_append,
      List.append_nil, List.append_assoc, c0MulMasterComm, c0NodispComm, c0WaitComm, ↓reduceIte,
      show (2 = 0) = False from by decide, z1z1, u2, h]
  · intro w hw
    have hw1008 : 1008 ≤ w.toNat := by omega
    have hwNot1022 : w.toNat ≠ 1022 := by omega
    have h4N : (c0Slot 4).toNat / 4 = 976 := by decide
    have h5N : (c0Slot 5).toNat / 4 = 984 := by decide
    have h6N : (c0Slot 6).toNat / 4 = 992 := by decide
    rw [hag7 w (Or.inr (by omega)), c0Word_agree_mul (by decide) hag6 w hw1008,
      hag5 w (Or.inr (by omega)), c0Word_agree_mul (by decide) hag4 w hw1008,
      hag4p w (Or.inr (by omega)), c0Word_agree_mul (by decide) hag1 w hw1008, hagA w (by omega)]

private theorem c0_do_madd4c_cont_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (x1 h hh rW hhh t2 z3 : L32)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hhL : h.length = 8) (hhhL : hh.length = 8) (hhhLt : words32Nat hh < p256)
    (hrL : rW.length = 8) (hrLt : words32Nat rW < p256)
    (h3L : hhh.length = 8) (h3Lt : words32Nat hhh < p256)
    (ht2L : t2.length = 8) (ht2Lt : words32Nat t2 < p256) (hz3L : z3.length = 8)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdHH : readWords im0 (c0Slot 3) 8 = hh)
    (hrdH : readWords im0 (c0Slot 4) 8 = h) (hrdR : readWords im0 (c0Slot 5) 8 = rW)
    (hraEv : ra &&& ~~~1#32 = ra) (hraM : im0.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra)
    (hpc : c0.pc = 0xad6#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let v := natToWords32 8 (montMul (words32Nat x1) (words32Nat hh))
    let x3a := natToWords32 8 (fpSub (montMul (words32Nat rW) (words32Nat rW)) (words32Nat hhh))
    let x3b := natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v))
    let x3 := natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v))
    let dv := natToWords32 8 (fpSub (words32Nat v) (words32Nat x3))
    let y3 := natToWords32 8 (fpSub (montMul (words32Nat rW) (words32Nat dv)) (words32Nat t2))
    ∃ tr c1 im1,
      commProj tr =
        [.fifoPush 0 0#32, .fifoPush 2 0#32] ++ h.map (.fifoPush 2) ++ hh.map (.fifoPush 2) ++
        c0MulMasterComm x1 hh ++ c0DispSubfifoComm rW rW hhh ++ x3.map (.fifoPush 2) ++
        c0DispSubfifoComm rW dv t2 ++ c0DblTailComm x3 y3 z3 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = x3 ∧ readWords im1 (c0Slot 1) 8 = y3 ∧
      readWords im1 (c0Slot 2) 8 = z3 ∧ c0P1Preserves im0 im1 := by
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  -- 0. push 0 to F0, F2
  let r0 := evalMegaBlock maddOpsCont0 c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 2 0xad6 maddOpsCont0 cert_maddCont0 c0 im0 []
    hpc hnt hnp hld (by simp [maddOpsCont0, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0xada#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hsp0 : getSReg r0.1 .x2 = c0Sp := by
    simp only [r0, maddOpsCont0, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp]
  have hcm0 : commProj (evalMegaBlock maddOpsCont0 c0 im0 []).2.2.2 =
      [.fifoPush 0 0#32, .fifoPush 2 0#32] := rfl
  -- 1-2. push18(slot 4 = h) + push18(slot 3 = hh)
  obtain ⟨tr1, c1, hcm1, hex1, hpc1, hnt1, hnp1, hsp1⟩ :=
    c0_call_1arg_push_exec 0xada 4 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x80)
      cert_maddContH (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x80 : Int64) 0x80#32,
          show c0Sp + 0x80#32 = c0Slot 4 from by decide,
            show (0xada#32 : W32) + 2#32 = 0xadc#32 from rfl])
      0x8f8 rfl cert_maddContHJ (by decide) (by decide) r0.1 im0 h hhL hrdH hpc0 hnt0 hnp0 hld hsp0
  obtain ⟨tr2, c2, hcm2, hex2, hpc2, hnt2, hnp2, hsp2⟩ :=
    c0_call_1arg_push_exec 0xade 3 2 (by decide) (Or.inr ⟨rfl,
      by decide⟩) (.imm .addi .x10 .x2 0x60)
      cert_maddContHH (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
          i64w (0x60 : Int64) 0x60#32,
          show c0Sp + 0x60#32 = c0Slot 3 from by decide,
            show (0xade#32 : W32) + 2#32 = 0xae0#32 from rfl])
      0x8f8 rfl cert_maddContHHJ (by decide) (by decide) c1 im0 hh hhhL hrdHH hpc1 hnt1 hnp1 hld
        hsp1
  -- 3. v = fe_mul_2c_master(slot 4, slot 0, slot 3)
  obtain ⟨tr3s, c3s, hcm3s, hex3s, hpc3s, hnt3s, hnp3s, h1_3s, h2_3s, h10_3s, h11_3s, h12_3s⟩ :=
    c0_call_setup3_exec 0xae2 0xae8 0x1c8 0xaec 4 0 3 3 4 maddOpsContV cert_maddContV
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOpsContV, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOpsContV, evalMegaBlock, execMegaMini, evalMegaImmOp,
          evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x80 : Int64) 0x80#32, i64w (0x60 : Int64) 0x60#32, BitVec.zero_add] <;> decide)
      cert_maddContVJ (by decide) (by decide) (by decide) c2 im0 hpc2 hnt2 hnp2 hld hsp2
  obtain ⟨tr3m, c3, im3, hcm3m, hex3m, hpc3, hnt3, hnp3, hld3, hag3, hrdV, _, hsp3⟩ :=
    c0_fe_mul_2c_master_exec c3s im0 (c0Slot 4) (c0Slot 0) (c0Slot 3) c0Sp 0xaec#32 x1 hh
      hxL hhhL hxLt hhhLt hpc3s hnt3s hnp3s hld h2_3s h1_3s (by decide) h10_3s h11_3s h12_3s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdX (by decide) (by decide) (by decide) hrdHH (by decide)
  let v := natToWords32 8 (montMul (words32Nat x1) (words32Nat hh))
  have ⟨hvL, hvLt⟩ := c0_natToWords_lt (montMul_lt (words32Nat x1) (words32Nat hh))
  have hrdR3 : readWords im3 (c0Slot 5) 8 = rW :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag3).trans hrdR
  have hra3 : im3.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag3 _ (by decide)).trans hraM
  -- 4. x3a = c0_mul_subfifo(slot 0, slot 5, slot 5)
  obtain ⟨tr4s, c4s, hcm4s, hex4s, hpc4s, hnt4s, hnp4s, h1_4s, h2_4s, h10_4s, h11_4s, h12_4s⟩ :=
    c0_call_setup3_exec 0xaec 0xaf2 0x7ac 0xaf4 0 5 5 3 2 maddOpsContX3a cert_maddContX3a
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOpsContX3a, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOpsContX3a, evalMegaBlock, execMegaMini, evalMegaImmOp,
          evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0xa0 : Int64) 0xa0#32, BitVec.zero_add] <;> decide)
      cert_maddContX3aJ (by decide) (by decide) (by decide) c3 im3 hpc3 hnt3 hnp3 hld3 hsp3
  obtain ⟨tr4m, c4, im4, hcm4m, hex4m, hpc4, hnt4, hnp4, hld4, hag4, hrdX3a, _, hsp4⟩ :=
    c0_mul_subfifo_exec c4s im3 (c0Slot 0) (c0Slot 5) (c0Slot 5) c0Sp 0xaf4#32 rW rW hhh
      hrL hrL h3L hrLt hrLt h3Lt hpc4s hnt4s hnp4s hld3 h2_4s h1_4s (by decide) h10_4s h11_4s h12_4s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdR3 (by decide) (by decide) (by decide) hrdR3 (by decide)
  let x3a := natToWords32 8 (fpSub (montMul (words32Nat rW) (words32Nat rW)) (words32Nat hhh))
  have ⟨hx3aL, hx3aLt⟩ := c0_natToWords_lt
    (fpSub_lt (montMul (words32Nat rW) (words32Nat rW)) (words32Nat hhh))
  have hrdV4 : readWords im4 (c0Slot 4) 8 = v :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag4).trans hrdV
  have hrdR4 : readWords im4 (c0Slot 5) 8 = rW :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag4).trans hrdR3
  have hra4 : im4.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag4 _ (by decide)).trans hra3
  -- 5. x3b = fe_sub(slot 0, slot 0, slot 4)
  obtain ⟨tr5s, c5s, hcm5s, hex5s, hpc5s, hnt5s, hnp5s, h1_5s, h2_5s, h10_5s, h11_5s, h12_5s⟩ :=
    c0_call_setup3_exec 0xaf4 0xafa 0x8 0xafe 0 0 4 3 4 maddOpsContX3b cert_maddContX3b
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOpsContX3b, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOpsContX3b, evalMegaBlock, execMegaMini, evalMegaImmOp,
          evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x80 : Int64) 0x80#32, BitVec.zero_add] <;> decide)
      cert_maddContX3bJ (by decide) (by decide) (by decide) c4 im4 hpc4 hnt4 hnp4 hld4 hsp4
  obtain ⟨tr5f, c5, im5, hcm5f, hex5f, hpc5, hnt5, hnp5, hld5, hag5, hrdX3b, _, hsp5⟩ :=
    fe_sub_exec 0 (Or.inl rfl) c5s im4 (c0Slot 0) (c0Slot 0) (c0Slot 4) 0xafe#32 x3a v
      hx3aL hvL hx3aLt hvLt hpc5s hnt5s hnp5s hld4 h10_5s h11_5s h12_5s h1_5s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdX3a
      (by decide) (by decide) hrdV4
  let x3b := natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v))
  have ⟨hx3bL, hx3bLt⟩ := c0_natToWords_lt (fpSub_lt (words32Nat x3a) (words32Nat v))
  have hsp5' : getSReg c5 .x2 = c0Sp := hsp5.trans h2_5s
  have hrdV5 : readWords im5 (c0Slot 4) 8 = v :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hrdV4
  have hrdR5 : readWords im5 (c0Slot 5) 8 = rW :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag5).trans hrdR4
  have hra5 : im5.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag5 _ (Or.inr (by decide))]; exact hra4
  -- 6. x3 = fe_sub(slot 0, slot 0, slot 4)
  obtain ⟨tr6s, c6s, hcm6s, hex6s, hpc6s, hnt6s, hnp6s, h1_6s, h2_6s, h10_6s, h11_6s, h12_6s⟩ :=
    c0_call_setup3_exec 0xafe 0xb04 0x8 0xb08 0 0 4 3 4 maddOpsContX3 cert_maddContX3
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOpsContX3, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOpsContX3, evalMegaBlock, execMegaMini, evalMegaImmOp,
          evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x80 : Int64) 0x80#32, BitVec.zero_add] <;> decide)
      cert_maddContX3J (by decide) (by decide) (by decide) c5 im5 hpc5 hnt5 hnp5 hld5 hsp5'
  obtain ⟨tr6f, c6, im6, hcm6f, hex6f, hpc6, hnt6, hnp6, hld6, hag6, hrdX3, _, hsp6⟩ :=
    fe_sub_exec 0 (Or.inl rfl) c6s im5 (c0Slot 0) (c0Slot 0) (c0Slot 4) 0xb08#32 x3b v
      hx3bL hvL hx3bLt hvLt hpc6s hnt6s hnp6s hld5 h10_6s h11_6s h12_6s h1_6s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdX3b
      (by decide) (by decide) hrdV5
  let x3 := natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v))
  have ⟨hx3L, hx3Lt⟩ := c0_natToWords_lt (fpSub_lt (words32Nat x3b) (words32Nat v))
  have hsp6' : getSReg c6 .x2 = c0Sp := hsp6.trans h2_6s
  have hrdV6 : readWords im6 (c0Slot 4) 8 = v :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans hrdV5
  have hrdR6 : readWords im6 (c0Slot 5) 8 = rW :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag6).trans hrdR5
  have hra6 : im6.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag6 _ (Or.inr (by decide))]; exact hra5
  -- 7. push18(slot 0 = x3)
  obtain ⟨tr7, c7, hcm7, hex7, hpc7, hnt7, hnp7, hsp7⟩ :=
    c0_call_1arg_push_exec 0xb08 0 2 (by decide) (Or.inr ⟨rfl, by decide⟩) (.bin .add .x10 .x0 .x2)
      cert_maddContPX3 (fun c im hpc hsp => by
        refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
        simp only [evalMegaBlock, execMegaMini, evalMegaBinOp, c0p1_getSReg_x0, hsp, hpc,
          BitVec.zero_add, show c0Sp = c0Slot 0 from rfl,
            show (0xb08#32 : W32) + 2#32 = 0xb0a#32 from rfl])
      0x8f8 rfl cert_maddContPX3J (by decide) (by decide) c6 im6 x3 hx3L hrdX3 hpc6 hnt6 hnp6 hld6
        hsp6'
  -- 8. dv = fe_sub(slot 3, slot 4, slot 0)
  obtain ⟨tr8s, c8s, hcm8s, hex8s, hpc8s, hnt8s, hnp8s, h1_8s, h2_8s, h10_8s, h11_8s, h12_8s⟩ :=
    c0_call_setup3_exec 0xb0c 0xb12 0x8 0xb16 3 4 0 3 4 maddOpsContDv cert_maddContDv
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOpsContDv, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOpsContDv, evalMegaBlock, execMegaMini, evalMegaImmOp,
          evalMegaBinOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, c0p1_getSReg_x0,
          i64w (0x60 : Int64) 0x60#32, i64w (0x80 : Int64) 0x80#32, BitVec.zero_add] <;> decide)
      cert_maddContDvJ (by decide) (by decide) (by decide) c7 im6 hpc7 hnt7 hnp7 hld6 hsp7
  obtain ⟨tr8f, c8, im8, hcm8f, hex8f, hpc8, hnt8, hnp8, hld8, hag8, hrdDv, _, hsp8⟩ :=
    fe_sub_exec 0 (Or.inl rfl) c8s im6 (c0Slot 3) (c0Slot 4) (c0Slot 0) 0xb16#32 v x3
      hvL hx3L hvLt hx3Lt hpc8s hnt8s hnp8s hld6 h10_8s h11_8s h12_8s h1_8s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdV6
      (by decide) (by decide) hrdX3
  let dv := natToWords32 8 (fpSub (words32Nat v) (words32Nat x3))
  have ⟨hdvL, hdvLt⟩ := c0_natToWords_lt (fpSub_lt (words32Nat v) (words32Nat x3))
  have hsp8' : getSReg c8 .x2 = c0Sp := hsp8.trans h2_8s
  have hrdX8 : readWords im8 (c0Slot 0) 8 = x3 :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag8).trans hrdX3
  have hrdR8 : readWords im8 (c0Slot 5) 8 = rW :=
    (c0Slot_agree_ne (by decide) (by decide) (by decide) hag8).trans hrdR6
  have hra8 : im8.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra := by
    rw [hag8 _ (Or.inr (by decide))]; exact hra6
  -- 9. y3 = c0_mul_subfifo(slot 1, slot 5, slot 3)
  obtain ⟨tr9s, c9s, hcm9s, hex9s, hpc9s, hnt9s, hnp9s, h1_9s, h2_9s, h10_9s, h11_9s, h12_9s⟩ :=
    c0_call_setup3_exec 0xb16 0xb1c 0x7ac 0xb1e 1 5 3 3 2 maddOpsContY3 cert_maddContY3
      (fun c im hpc hsp => by
        refine ⟨by simp [maddOpsContY3, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [maddOpsContY3, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp, i64w (0x20 : Int64) 0x20#32,
          i64w (0xa0 : Int64) 0xa0#32, i64w (0x60 : Int64) 0x60#32] <;> decide)
      cert_maddContY3J (by decide) (by decide) (by decide) c8 im8 hpc8 hnt8 hnp8 hld8 hsp8'
  obtain ⟨tr9m, c9, im9, hcm9m, hex9m, hpc9, hnt9, hnp9, hld9, hag9, hrdY3, _, hsp9⟩ :=
    c0_mul_subfifo_exec c9s im8 (c0Slot 1) (c0Slot 5) (c0Slot 3) c0Sp 0xb1e#32 rW dv t2
      hrL hdvL ht2L hrLt hdvLt ht2Lt hpc9s hnt9s hnp9s hld8 h2_9s h1_9s (by decide) h10_9s h11_9s
        h12_9s
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hrdR8 (by decide) (by decide) (by decide) hrdDv (by decide)
  let y3 := natToWords32 8 (fpSub (montMul (words32Nat rW) (words32Nat dv)) (words32Nat t2))
  have ⟨hy3L, _⟩ := c0_natToWords_lt
    (fpSub_lt (montMul (words32Nat rW) (words32Nat dv)) (words32Nat t2))
  have hrdX9 : readWords im9 (c0Slot 0) 8 = x3 :=
    (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hag9).trans hrdX8
  have hra9 : im9.readWord ((c0Sp + 0x138#32).extractLsb' 2 10) = ra :=
    (c0Word_agree_mul (by decide) hag9 _ (by decide)).trans hra8
  -- 10. j 0xa54 -> c0_dbl_tail_exec
  have hjT := coreIoExec_jal_tgt 0 0xb1e .x0 (c0RelI64 0xa54 0xb1e) 2 0xa54#32 0xb20#32
    cert_maddContJT (by decide) (by decide) (by decide) c9 im9 hpc9 hnt9 hnp9 hld9
  let cJT := { c9 with pc := 0xa54#32 }
  obtain ⟨trT, cT, imT, hcmT, hexT, hpcT, hntT, hnpT, hldT, hspT, hrdXT, hrdYT, hrdZT, hpresT⟩ :=
    c0_dbl_tail_exec cJT im9 ra x3 y3 z3 hx3L hy3L hz3L hrdX9 hrdY3 hraEv hra9 rfl hnt9 hnp9 hld9
      (by rw [getSReg_with_pc]; exact hsp9)
  have hexAll : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cT .x13 v) ∧ im = imT) :=
    (((((((((((((((hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hex1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hex2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex3s).trans
      (hex3m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex4s).trans
      (hex4m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex5s).trans
      (hex5f.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex6s).trans
      (hex6f.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hex7.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex8s).trans
      (hex8f.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hex9s).trans
      (hex9m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans
      (hjT.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hexT
  refine ⟨_, cT, imT, ?_, hexAll, hpcT, hntT, hnpT, hldT, hspT, hrdXT, hrdYT, hrdZT, ?_⟩
  · simp only [commProj_append, hcm0, hcm1, hcm2, hcm3s, hcm3m, hcm4s, hcm4m, hcm5s, hcm5f, hcm6s,
      hcm6f, hcm7, hcm8s, hcm8f, hcm9s, hcm9m, show commProj [(0xb1e#32, .pure)] = [] from rfl,
      hcmT, List.nil_append, List.append_assoc, c0MulMasterComm,
      c0DispSubfifoComm, c0WaitComm, ↓reduceIte, show (2 = 0) = False from by decide,
      v, x3a, x3b, x3, dv, y3]
  · intro w hw
    have hw1008 : 1008 ≤ w.toNat := by omega
    have h0N : (c0Slot 0).toNat / 4 = 944 := by decide
    have h3N : (c0Slot 3).toNat / 4 = 968 := by decide
    rw [hpresT w hw, c0Word_agree_mul (by decide) hag9 w hw1008,
      hag8 w (Or.inr (by omega)), hag6 w (Or.inr (by omega)), hag5 w (Or.inr (by omega)),
      c0Word_agree_mul (by decide) hag4 w hw1008, c0Word_agree_mul (by decide) hag3 w hw1008]

theorem c0_do_madd4c_exec (c0 : CSt) (im0 : Imem) (ra : W32) (x1 y1 z1 : L32) (isInf : Bool)
    (m : C0MaddData) (hm : m.valid)
    (hxL : x1.length = 8) (hxLt : words32Nat x1 < p256)
    (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdY : readWords im0 (c0Slot 1) 8 = y1)
    (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hinfM : im0.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hraEv : ra &&& ~~~1#32 = ra)
    (hpc : c0.pc = 0xa68#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (hra : getSReg c0 .x1 = ra) :
    let res := c0MaddBodySpec x1 y1 z1 isInf m
    ∃ tr c1 im1,
      commProj tr = res.1 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      readWords im1 (c0Slot 0) 8 = res.2.1 ∧
      readWords im1 (c0Slot 1) 8 = res.2.2.1 ∧
      readWords im1 (c0Slot 2) 8 = res.2.2.2.1 ∧
      im1.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) =
        (if res.2.2.2.2 then 1#32 else 0#32) ∧
      c0P1PreservesNoInf im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  obtain ⟨trP, cP, imP, hcmP, hexP, hpcP, hntP, hnpP, hldP, hspP, h10P, hraP,
    hrdXP, hrdYP, hrdZP, hrdHHP, hrdHP, hrdRP, hpresP⟩ :=
    c0_do_madd4c_pre_exec c0 im0 ra x1 y1 z1 m hm hxL hxLt hzL hzLt hrdX hrdY hrdZ
      hpc hnt hnp hld hsp hra
  let z1z1 := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
  let u2 := natToWords32 8 (montMul (words32Nat m.x2Full) (words32Nat z1z1))
  let h := natToWords32 8 (fpSub (words32Nat u2) (words32Nat x1))
  let hh := natToWords32 8 (montMul (words32Nat h) (words32Nat h))
  have ⟨hhL0, _⟩ := c0_natToWords_lt (fpSub_lt (words32Nat u2) (words32Nat x1))
  have ⟨hhhL0, hhhLt0⟩ := c0_natToWords_lt (montMul_lt (words32Nat h) (words32Nat h))
  have hinfP : imP.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32 :=
    (hpresP _ (Or.inr (Or.inr (by decide)))).trans hinfM
  have hbrH := coreIoExec_branch_tgt 0 0xaae 0 .x10 .x0 40 2 0xad6#32 0xab0#32 cert_maddBrH
    (by decide) (by decide) (by decide) cP imP hpcP hntP hnpP hldP
  by_cases hHz : words32Nat h = 0
  · have hcHF : branchCond 0 (getSReg cP .x10) (getSReg cP .x0) = false := by
      rw [h10P, ite_eq_left hHz, c0p1_getSReg_x0]; rfl
    let cH0 := { cP with pc := 0xab0#32 }
    have hbrH1 : CoreIoExec 0 [(0xaae#32, .pure)] (fun c im => c = cP ∧ im = imP)
        (fun c im => c = cH0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcHF, cH0] using hbrH
    have hbrH' : CoreIoExec 0 [(0xaae#32, .pure)] (fun c im => c = cP ∧ im = imP)
        (fun c im => c = cH0 ∧ im = imP) :=
      hbrH1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    obtain ⟨trZR, cZR, hcmZR, hexZR, hpcZR, hntZR, hnpZR, hspZR, h10ZR⟩ :=
      c0_call_is_zero8_exec 0xab0 5 (by decide) (by decide) (.imm .addi .x10 .x2 0xa0)
        cert_maddIsZR (fun c im hpc hsp => by
          refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
          simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
            i64w (0xa0 : Int64) 0xa0#32, show c0Sp + 0xa0#32 = c0Slot 5 from by decide,
            show (0xab0#32 : W32) + 2#32 = 0xab2#32 from rfl])
        cert_maddIsZRJ (by decide) (by decide) cH0 imP m.rW hm.2.2.1 hrdRP rfl hntP hnpP hldP
        (by rw [getSReg_with_pc]; exact hspP)
    have hbrR := coreIoExec_branch_tgt 0 0xab4 0 .x10 .x0 14 2 0xac2#32 0xab6#32 cert_maddBrR
      (by decide) (by decide) (by decide) cZR imP hpcZR hntZR hnpZR hldP
    by_cases hRz : words32Nat m.rW = 0
    · have hcRF : branchCond 0 (getSReg cZR .x10) (getSReg cZR .x0) = false := by
        rw [h10ZR, ite_eq_left hRz, c0p1_getSReg_x0]; rfl
      let cR0 := { cZR with pc := 0xab6#32 }
      have hbrR1 : CoreIoExec 0 [(0xab4#32, .pure)] (fun c im => c = cZR ∧ im = imP)
          (fun c im => c = cR0 ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcRF, cR0] using hbrR
      have hbrR' : CoreIoExec 0 [(0xab4#32, .pure)] (fun c im => c = cZR ∧ im = imP)
          (fun c im => c = cR0 ∧ im = imP) :=
        hbrR1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      have hloc138 : isLocalWordAddr (c0Sp + 0x138#32) := by refine ⟨?_, ?_⟩ <;> decide
      let rD := evalMegaBlock maddOpsDbl cR0 imP []
      have hblkD := coreIoExec_of_megaBlock 0 4 0xab6 maddOpsDbl cert_maddDbl cR0 imP []
        rfl hntZR hnpZR hldP (by
          simp only [maddOpsDbl, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, cR0, hspZR,
            i64w (0x138 : Int64) 0x138#32, hloc138, and_self])
      dsimp only at hblkD
      have hpcD : rD.1.pc = 0xac0#32 := by rw [evalMegaBlock_pc]; dsimp [cR0]; decide
      have hntD : rD.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZR
      have hnpD : rD.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZR
      have h1D : getSReg rD.1 .x1 = ra := by
        simp only [rD, maddOpsDbl, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_same _ hw1, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
          cR0, hspZR, i64w (0x138 : Int64) 0x138#32, hraP]
      have h2D : getSReg rD.1 .x2 = c0Sp := by
        simp only [rD, maddOpsDbl, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
          cR0, hspZR]
      have hcmD : commProj (evalMegaBlock maddOpsDbl cR0 imP []).2.2.2 =
          [.fifoPush 0 1#32, .fifoPush 2 1#32] := by
        simp only [maddOpsDbl, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
          BioIoOp.isComm, ↓reduceIte, Bool.false_eq_true, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, c0p1_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32]
      have hjD := coreIoExec_jal_tgt 0 0xac0 .x0 (c0RelI64 0x9e8 0xac0) 2 0x9e8#32 0xac2#32
        cert_maddDblJ (by decide) (by decide) (by decide) rD.1 imP hpcD hntD hnpD hldP
      let cJD := { rD.1 with pc := 0x9e8#32 }
      obtain ⟨trDb, cDb, imDb, hcmDb, hexDb, hpcDb, hntDb, hnpDb, hldDb, hspDb,
        hrdXDb, hrdYDb, hrdZDb, hpresDb⟩ :=
        c0_do_dbl4c_exec cJD imP ra x1 y1 z1 m.dblData hm.2.2.2.2.2.2.2.2.2.2 hxL hxLt hzL hzLt
          hrdXP hrdZP hraEv rfl hntD hnpD hldP (by rw [getSReg_with_pc]; exact h2D)
          (by rw [getSReg_with_pc]; exact h1D)
      have hexAll :=
        (((((hexP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrH').trans
          (hexZR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbrR').trans
          (hblkD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjD.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)) |>.trans hexDb
      have hresEq : c0MaddBodySpec x1 y1 z1 isInf m =
          (c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
           c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
           c0MulMasterComm h h ++ m.rW.map (.fifoPop 3) ++
           [.fifoPush 0 1#32, .fifoPush 2 1#32] ++ (c0DblBodySpec x1 y1 z1 m.dblData).1,
           (c0DblBodySpec x1 y1 z1 m.dblData).2.1, (c0DblBodySpec x1 y1 z1 m.dblData).2.2.1,
           (c0DblBodySpec x1 y1 z1 m.dblData).2.2.2, isInf) := by
        unfold c0MaddBodySpec
        rw [ite_eq_left hHz, ite_eq_left hRz]
      refine ⟨_, cDb, imDb, ?_, hexAll, hpcDb, hntDb, hnpDb, hldDb, hspDb, ?_, ?_, ?_, ?_,
        c0P1Preserves_to_noInf (c0P1Preserves_trans hpresP hpresDb)⟩
      · rw [hresEq]
        simp only [commProj_append, hcmP, show commProj [(0xaae#32, .pure)] = [] from rfl, hcmZR,
          show commProj [(0xab4#32, .pure)] = [] from rfl, hcmD,
          show commProj [(0xac0#32, .pure)] = [] from rfl, hcmDb, List.nil_append,
          List.append_assoc, z1z1, u2, h]
      · rw [hresEq]; exact hrdXDb
      · rw [hresEq]; exact hrdYDb
      · rw [hresEq]; exact hrdZDb
      · rw [hresEq]; exact (hpresDb _ (Or.inr (Or.inr (by decide)))).trans hinfP
    · have hcRT : branchCond 0 (getSReg cZR .x10) (getSReg cZR .x0) = true := by
        rw [h10ZR, ite_eq_right hRz, c0p1_getSReg_x0]; rfl
      let cRN := { cZR with pc := 0xac2#32 }
      have hbrR1 : CoreIoExec 0 [(0xab4#32, .pure)] (fun c im => c = cZR ∧ im = imP)
          (fun c im => c = cRN ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcRT, cRN] using hbrR
      have hbrR' : CoreIoExec 0 [(0xab4#32, .pure)] (fun c im => c = cZR ∧ im = imP)
          (fun c im => c = cRN ∧ im = imP) :=
        hbrR1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      have h130S : isMegaStackWordAddr 0 (c0Sp + 0x130#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
      let rI := evalMegaBlock maddOpsInf cRN imP []
      have hblkI := coreIoExec_of_megaBlock 0 5 0xac2 maddOpsInf cert_maddInf cRN imP []
        rfl hntZR hnpZR hldP (by
          simp only [maddOpsInf, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, cRN, hspZR,
            i64w (0x130 : Int64) 0x130#32, h130S, and_self])
      dsimp only at hblkI
      let imI := imP.writeWord ((c0Sp + 0x130#32).extractLsb' 2 10) 1#32
      have himI : rI.2.1 = imI := by
        simp only [rI, maddOpsInf, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
          cRN, hspZR, c0p1_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32,
          i64w (0x130 : Int64) 0x130#32, imI]
      have hagI : imemAgreeOutside imP imI 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c0Sp + 0x130#32) (by decide) (by decide) (by decide)
      have hldI : MegaImemLoaded 0 imI := megaImemLoaded_writeWord_stack hldP h130S
      have hpcI : rI.1.pc = 0xace#32 := by rw [evalMegaBlock_pc]; dsimp [cRN]; decide
      have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZR
      have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZR
      have hspI : getSReg rI.1 .x2 = c0Sp := by
        simp only [rI, maddOpsInf, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, cRN, hspZR]
      have hcmI : commProj (evalMegaBlock maddOpsInf cRN imP []).2.2.2 =
          [.fifoPush 0 2#32, .fifoPush 2 2#32] := by
        simp only [maddOpsInf, evalMegaBlock, execMegaMini, evalMegaImmOp, commProj,
          BioIoOp.isComm, ↓reduceIte, Bool.false_eq_true, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, c0p1_getSReg_x0, BitVec.zero_add, i64w (2 : Int64) 2#32]
      obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW⟩ :=
        c0_call_wait_c1_exec 0xace (by decide) cert_maddInfW (by decide) (by decide)
          rI.1 imI hpcI hntI hnpI hldI hspI
      obtain ⟨trR, cR, hcmR, hexR, hpcR, hntR, hnpR, _, hspR⟩ :=
        c0_lw138_ret_x13_exec 0xad0 cert_maddInfLw cert_maddInfRet (by decide) cW imI ra hraEv
          ((hagI _ (Or.inr (by decide))).trans hraP) hpcW hntW hnpW hldI hspW
      have hexAll :=
        (((((hexP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrH').trans
          (hexZR.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hbrR').trans
          (hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
            himI ▸ h.2.1⟩))).trans hexW |>.trans hexR
      have hresEq : c0MaddBodySpec x1 y1 z1 isInf m =
          (c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
           c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
           c0MulMasterComm h h ++ m.rW.map (.fifoPop 3) ++
           [.fifoPush 0 2#32, .fifoPush 2 2#32] ++ c0WaitComm, x1, y1, z1, true) := by
        unfold c0MaddBodySpec
        rw [ite_eq_left hHz, ite_eq_right hRz]
      refine ⟨_, cR, imI, ?_, hexAll, hpcR, hntR, hnpR, hldI, hspR, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hresEq]
        simp only [commProj_append, hcmP, show commProj [(0xaae#32, .pure)] = [] from rfl, hcmZR,
          show commProj [(0xab4#32, .pure)] = [] from rfl, hcmI, hcmW, hcmR, List.nil_append,
          List.append_nil, List.append_assoc, z1z1, u2, h]
      · rw [hresEq]
        exact (readWords_eq_of_agreeOutside hagI (by decide) (by decide) (Or.inl (by decide))).trans
          hrdXP
      · rw [hresEq]
        exact (readWords_eq_of_agreeOutside hagI (by decide) (by decide) (Or.inl (by decide))).trans
          hrdYP
      · rw [hresEq]
        exact (readWords_eq_of_agreeOutside hagI (by decide) (by decide) (Or.inl (by decide))).trans
          hrdZP
      · rw [hresEq]; exact WordMem.readWord_writeWord_same ..
      · intro w hw
        rw [hagI w (Or.inl (by omega)),
          hpresP w (by rcases hw with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))]
  · have hcHT : branchCond 0 (getSReg cP .x10) (getSReg cP .x0) = true := by
      rw [h10P, ite_eq_right hHz, c0p1_getSReg_x0]; rfl
    let cHN := { cP with pc := 0xad6#32 }
    have hbrH1 : CoreIoExec 0 [(0xaae#32, .pure)] (fun c im => c = cP ∧ im = imP)
        (fun c im => c = cHN ∧ im = imP ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcHT, cHN] using hbrH
    have hbrH' : CoreIoExec 0 [(0xaae#32, .pure)] (fun c im => c = cP ∧ im = imP)
        (fun c im => c = cHN ∧ im = imP) :=
      hbrH1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    obtain ⟨trC, cC, imC, hcmC, hexC, hpcC, hntC, hnpC, hldC, hspC, hrdXC, hrdYC, hrdZC, hpresC⟩ :=
      c0_do_madd4c_cont_exec cHN imP ra x1 h hh m.rW m.hhh m.t2 m.z3 hxL hxLt hhL0 hhhL0 hhhLt0
        hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1
        hm.2.2.2.2.2.2.2.2.1 hrdXP hrdHHP hrdHP hrdRP hraEv hraP rfl hntP hnpP hldP
        (by rw [getSReg_with_pc]; exact hspP)
    have hexAll :=
      ((hexP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hbrH').trans hexC
    let v := natToWords32 8 (montMul (words32Nat x1) (words32Nat hh))
    let x3a := natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat m.rW)) (words32Nat
      m.hhh))
    let x3b := natToWords32 8 (fpSub (words32Nat x3a) (words32Nat v))
    let x3 := natToWords32 8 (fpSub (words32Nat x3b) (words32Nat v))
    let dv := natToWords32 8 (fpSub (words32Nat v) (words32Nat x3))
    let y3 := natToWords32 8 (fpSub (montMul (words32Nat m.rW) (words32Nat dv)) (words32Nat m.t2))
    have hresEq : c0MaddBodySpec x1 y1 z1 isInf m =
        ((c0MulMasterComm z1 z1 ++ z1z1.map (.fifoPush 2) ++ z1z1.map (.fifoPush 0) ++
          c0WaitComm ++ (m.x2Full.take 3).map (.fifoPop 0) ++ c0NodispComm m.x2Full z1z1 ++
          c0MulMasterComm h h ++ m.rW.map (.fifoPop 3)) ++
         ([.fifoPush 0 0#32, .fifoPush 2 0#32] ++ h.map (.fifoPush 2) ++ hh.map (.fifoPush 2) ++
          c0MulMasterComm x1 hh ++ c0DispSubfifoComm m.rW m.rW m.hhh ++ x3.map (.fifoPush 2) ++
          c0DispSubfifoComm m.rW dv m.t2 ++ c0DblTailComm x3 y3 m.z3),
         x3, y3, m.z3, isInf) := by
      unfold c0MaddBodySpec
      rw [ite_eq_right hHz]
    refine ⟨_, cC, imC, ?_, hexAll, hpcC, hntC, hnpC, hldC, hspC, ?_, ?_, ?_, ?_,
      c0P1Preserves_to_noInf (c0P1Preserves_trans hpresP hpresC)⟩
    · rw [hresEq]
      rw [commProj_append, commProj_append, hcmP,
        show commProj [(0xaae#32, .pure)] = [] from rfl, List.append_nil, hcmC]
    · rw [hresEq]; exact hrdXC
    · rw [hresEq]; exact hrdYC
    · rw [hresEq]; exact hrdZC
    · rw [hresEq]; exact (hpresC _ (Or.inr (Or.inr (by decide)))).trans hinfP

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
