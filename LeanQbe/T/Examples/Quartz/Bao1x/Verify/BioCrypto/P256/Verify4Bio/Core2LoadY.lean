/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Subrs

/-!
# Core 2 `c2_load_y` Subroutine (`P256.Verify4Bio.Core2LoadY`)

Exact `CoreIoExec` proof for Core 2 `c2_load_y` (`0x724`): table lookup from `tbl_y_G[0..15]` or
`tbl_y_Q[0..3]` with optional mod-`P` negation via `fe_sub`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 3. `c2_load_y` (`0x724`): Table Lookup & Optional Mod-`P` Negation -/

private noncomputable def c2LoadYProOpsA : List (Nat × MegaMiniOp × Nat) :=
  [(0x724, .imm .addi .x2 .x2 (-16), 2), (0x726, .sw .x1 .x2 0, 2),
   (0x728, .sw .x10 .x2 4, 2), (0x72a, .imm .srli .x13 .x11 2, 4)]

private noncomputable def c2LoadYProOpsB : List (Nat × MegaMiniOp × Nat) :=
  [(0x72e, .imm .andi .x13 .x13 31, 2), (0x730, .imm .srli .x14 .x11 7, 4),
   (0x734, .imm .andi .x14 .x14 1, 2), (0x736, .imm .addi .x15 .x0 16, 2)]

private noncomputable def c2LoadYQOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x73c, .imm .addi .x13 .x13 (-16), 2), (0x73e, .imm .slli .x13 .x13 5, 2),
   (0x740, .imm .addi .x11 .x2 240, 2), (0x742, .bin .add .x11 .x11 .x13, 2)]

private noncomputable def c2LoadYGOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x746, .imm .slli .x13 .x13 5, 2), (0x748, .imm .auipc .x11 .x0 0, 4),
   (0x74c, .imm .addi .x11 .x11 568, 4), (0x750, .bin .add .x11 .x11 .x13, 2)]

private noncomputable def c2LoadYNegOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x754, .lw .x10 .x2 4, 2), (0x756, .bin .add .x12 .x0 .x11, 2),
   (0x758, .imm .auipc .x11 .x0 0, 4), (0x75c, .imm .addi .x11 .x11 488, 4)]

private noncomputable def c2LoadYEpiOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x768, .lw .x1 .x2 0, 2), (0x76a, .imm .addi .x2 .x2 16, 2)]

private theorem cert_c2LoadYProA : decodeMegaBlock 2 0x724 4 = some c2LoadYProOpsA := by decide
private theorem cert_c2LoadYProB : decodeMegaBlock 2 0x72e 4 = some c2LoadYProOpsB := by decide
private theorem cert_c2LoadYBrTbl : checkBranchAt 2 0x738 2 .x13 .x15 14 4 = true := by decide
private theorem cert_c2LoadYQ : decodeMegaBlock 2 0x73c 4 = some c2LoadYQOps := by decide
private theorem cert_c2LoadYQJmp : checkJalAt 2 0x744 .x0 14 2 = true := by decide
private theorem cert_c2LoadYG : decodeMegaBlock 2 0x746 4 = some c2LoadYGOps := by decide
private theorem cert_c2LoadYBrNeg : checkBranchAt 2 0x752 0 .x14 .x0 18 2 = true := by decide
private theorem cert_c2LoadYNeg : decodeMegaBlock 2 0x754 4 = some c2LoadYNegOps := by decide
private theorem cert_c2LoadYNegCall : checkJalAt 2 0x760 .x1 (-1880) 2 = true := by decide
private theorem cert_c2LoadYNegJmp : checkJalAt 2 0x762 .x0 6 2 = true := by decide
private theorem cert_c2LoadYPosLd :
    decodeMegaBlock 2 0x764 1 = some [(0x764, .lw .x10 .x2 4, 2)] := by decide
private theorem cert_c2LoadYPosCall : checkJalAt 2 0x766 .x1 (-242) 2 = true := by decide
private theorem cert_c2LoadYEpi : decodeMegaBlock 2 0x768 2 = some c2LoadYEpiOps := by decide
private theorem cert_c2LoadYRet : checkJalrAt 2 0x76c .x1 = true := by decide

private theorem tblYG_head_ne_zero : ∀ i : Fin 16, (tblYGWords i).headD 0#32 ≠ 0#32 := by decide

private theorem tblYG_pos (i : Fin 16) : 1 ≤ words32Nat (tblYGWords i) := by
  have hne := tblYG_head_ne_zero i
  cases h : tblYGWords i with
  | nil => simp [h] at hne
  | cons w rest =>
    rw [h] at hne
    simp only [List.headD_cons] at hne
    have hw : 1 ≤ w.toNat :=
      Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    simp only [words32Nat]
    omega

private theorem tblYG_len (i : Fin 16) : (tblYGWords i).length = 8 := by
  simp [tblYGWords, rodataSlice]

private theorem c2_load_y_pro_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra cmd : W32)
    (hpc : c0.pc = 0x724#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = cmd)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000) :
    let sp := sp0 - 16#32
    let imS := (im0.writeWord ((sp + 0#32).extractLsb' 2 10) ra).writeWord
      ((sp + 4#32).extractLsb' 2 10) dstPtr
    ∃ tr cPB,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cPB ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cPB.pc = 0x738#32 ∧ cPB.trapped = false ∧ cPB.pendingWb = none ∧ MegaImemLoaded 2 imS ∧
      imemAgreeOutside im0 imS ((sp0.toNat - 16) / 4) (sp0.toNat / 4) ∧
      getSReg cPB .x2 = sp ∧ getSReg cPB .x13 = (cmd.ushiftRight 2) &&& 31#32 ∧
      getSReg cPB .x14 = (cmd.ushiftRight 7) &&& 1#32 ∧ getSReg cPB .x15 = 16#32 := by
  dsimp only
  let sp := sp0 - 16#32
  have hspNat : sp.toNat = sp0.toNat - 16 := by
    change (sp0 - 16#32).toNat = sp0.toNat - 16
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hspAdd : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp := by
    have h16m : (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 := by decide
    apply BitVec.eq_of_toNat_eq
    rw [h16m, BitVec.toNat_add, BitVec.toNat_ofNat, hspNat]; omega
  have hsp4' : sp.toNat % 4 = 0 := by omega
  have hstk0 : isMegaStackWordAddr 2 (sp + 0#32) :=
    addr_off_stack 2 sp 0 (by omega) (by omega) hsp4' (by decide)
  have hstk4 : isMegaStackWordAddr 2 (sp + 4#32) :=
    addr_off_stack 2 sp 4 (by omega) (by omega) hsp4' (by decide)
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have hw15 : isWritableSReg .x15 = true := by decide
  have hpPA : MegaBlockPre 2 c2LoadYProOpsA c0 im0 [] := by
    simp only [c2LoadYProOpsA, MegaBlockPre, MegaMiniPre, execMegaMini, evalMegaImmOp,
      getSReg_with_pc, getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, hspAdd,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32]
    exact ⟨trivial, hstk0, hstk4, trivial, trivial⟩
  let rPA := evalMegaBlock c2LoadYProOpsA c0 im0 []
  have hblkPA := coreIoExec_of_megaBlock 2 4 0x724 c2LoadYProOpsA cert_c2LoadYProA
    c0 im0 [] hpc hnt hnp hld hpPA
  dsimp only at hblkPA
  let imS := (im0.writeWord ((sp + 0#32).extractLsb' 2 10) ra).writeWord
    ((sp + 4#32).extractLsb' 2 10) dstPtr
  have himPA : rPA.2.1 = imS := by
    simp only [rPA, c2LoadYProOpsA, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte, hsp, hra, h10, hspAdd,
      i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, imS]
  have hldS : MegaImemLoaded 2 imS :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld hstk0) hstk4
  have hagS : imemAgreeOutside im0 imS ((sp0.toNat - 16) / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 0 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 0 (by omega)]; omega)
          (by rw [w32_add_nat_eq sp 0 (by omega)]; omega))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 4 (by omega)]; omega)
        (by rw [w32_add_nat_eq sp 4 (by omega)]; omega)
          (by rw [w32_add_nat_eq sp 4 (by omega)]; omega))
  have hpcPA : rPA.1.pc = 0x72e#32 := by
    rw [show rPA.1.pc = c0.pc + w32 (blockBytes c2LoadYProOpsA) from evalMegaBlock_pc ..,
      hpc]; decide
  have htrPA : rPA.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpPA : rPA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hregPA : getSReg rPA.1 .x2 = sp ∧ getSReg rPA.1 .x11 = cmd ∧
      getSReg rPA.1 .x13 = cmd.ushiftRight 2 := by
    simp only [rPA, c2LoadYProOpsA, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw2, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
      hsp, h11, hspAdd, i64n (2 : Int64) 2, and_self]
  have hcmPA : commProj rPA.2.2.2 = [] := rfl
  obtain ⟨cPA, trPA, hblkPA', hpcPA', htrPA', hnpPA', hcmPA', hregPA'⟩ :
      ∃ cPA trPA,
        CoreIoExec 2 trPA (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cPA ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 2 im) ∧
        cPA.pc = 0x72e#32 ∧ cPA.trapped = false ∧ cPA.pendingWb = none ∧ commProj trPA = [] ∧
        (getSReg cPA .x2 = sp ∧ getSReg cPA .x11 = cmd ∧ getSReg cPA .x13 = cmd.ushiftRight 2) :=
    ⟨rPA.1, rPA.2.2.2, hblkPA.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, himPA ▸ h.2.1, h.2.2⟩),
      hpcPA, htrPA, hnpPA, hcmPA, hregPA⟩
  let rPB := evalMegaBlock c2LoadYProOpsB cPA imS []
  have hblkPB := coreIoExec_of_megaBlock 2 4 0x72e c2LoadYProOpsB cert_c2LoadYProB
    cPA imS [] hpcPA' htrPA' hnpPA' hldS (by simp [c2LoadYProOpsB, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkPB
  have hpcPB : rPB.1.pc = 0x738#32 := by
    rw [show rPB.1.pc = cPA.pc + w32 (blockBytes c2LoadYProOpsB) from evalMegaBlock_pc ..,
      hpcPA']; decide
  have htrPB : rPB.1.trapped = false := (evalMegaBlock_trapped ..).trans htrPA'
  have hnpPB : rPB.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpPA'
  have hregPB : getSReg rPB.1 .x2 = sp ∧ getSReg rPB.1 .x13 = (cmd.ushiftRight 2) &&& 31#32 ∧
      getSReg rPB.1 .x14 = (cmd.ushiftRight 7) &&& 1#32 ∧ getSReg rPB.1 .x15 = 16#32 := by
    simp only [rPB, c2LoadYProOpsB, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw15,
      reduceCtorEq, ↓reduceIte, hregPA'.1, hregPA'.2.1, hregPA'.2.2,
      show getSReg cPA .x0 = 0#32 from rfl, BitVec.zero_add,
      i64w (31 : Int64) 31#32, i64n (7 : Int64) 7, i64w (1 : Int64) 1#32, i64w (16 : Int64) 16#32,
      and_self]
  have hcmPB : commProj rPB.2.2.2 = [] := rfl
  exact ⟨trPA ++ rPB.2.2.2, rPB.1, by rw [commProj_append, hcmPA', hcmPB]; rfl,
    hblkPA'.trans (hblkPB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpcPB, htrPB, hnpPB, hldS, hagS, hregPB.1, hregPB.2.1, hregPB.2.2.1, hregPB.2.2.2⟩

private theorem c2_load_y_tbl_exec (cPB : CSt) (im0 imS : Imem) (dstPtr sp0 cmd : W32)
    (tblYQ : Fin 4 → L32) (idx : Nat)
    (hidxEq : ((cmd.ushiftRight 2) &&& 31#32).toNat = idx) (hidxLt : idx < 20)
    (hQRead : ∀ j : Fin 4, readWords im0 (sp0 + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hagS : imemAgreeOutside im0 imS ((sp0.toNat - 16) / 4) (sp0.toNat / 4))
    (hpc : cPB.pc = 0x738#32) (hnt : cPB.trapped = false) (hnp : cPB.pendingWb = none)
    (hldS : MegaImemLoaded 2 imS)
    (hsp : getSReg cPB .x2 = sp0 - 16#32)
    (h13 : getSReg cPB .x13 = (cmd.ushiftRight 2) &&& 31#32)
    (h14 : getSReg cPB .x14 = (cmd.ushiftRight 7) &&& 1#32)
    (h15 : getSReg cPB .x15 = 16#32)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat)
    (hdDisjQ : dstPtr.toNat + 32 ≤ sp0.toNat + 224 ∨ sp0.toNat + 352 ≤ dstPtr.toNat) :
    let yWs := if h : idx < 16 then tblYGWords ⟨idx, h⟩ else tblYQ ⟨idx - 16, by omega⟩
    ∃ trT cT yPtr,
      commProj trT = [] ∧
      CoreIoExec 2 trT (fun c im => c = cPB ∧ im = imS)
        (fun c im => c = cT ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cT.pc = 0x752#32 ∧ cT.trapped = false ∧ cT.pendingWb = none ∧
      getSReg cT .x2 = sp0 - 16#32 ∧ getSReg cT .x11 = yPtr ∧
      getSReg cT .x14 = (cmd.ushiftRight 7) &&& 1#32 ∧
      yPtr.toNat % 4 = 0 ∧ yPtr.toNat + 32 ≤ 0x1000 ∧ readWords imS yPtr 8 = yWs ∧
      (dstPtr = yPtr ∨ dstPtr.toNat + 32 ≤ yPtr.toNat ∨ yPtr.toNat + 32 ≤ dstPtr.toNat) ∧
      yWs.length = 8 ∧ 1 ≤ words32Nat yWs ∧ words32Nat yWs < p256 := by
  dsimp only
  let isNegW := (cmd.ushiftRight 7) &&& 1#32
  have hspNat : (sp0 - 16#32).toNat = sp0.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hbrTbl := coreIoExec_branch_tgt 2 0x738 2 .x13 .x15 14 4 0x746#32 0x73c#32
    cert_c2LoadYBrTbl (by decide) (by decide) (by decide) cPB imS hpc hnt hnp hldS
  have hidxW : ((cmd.ushiftRight 2) &&& 31#32) = w32 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [hidxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  have hslt : ((cmd.ushiftRight 2) &&& 31#32).slt 16#32 = decide (idx < 16) := by
    rw [hidxW]
    unfold BitVec.slt BitVec.toInt
    simp only [BitVec.toNat_ofNat]
    by_cases h16 : idx < 16 <;> simp [h16] <;> omega
  by_cases h16 : idx < 16
  · have hcond : branchCond 2 (getSReg cPB .x13) (getSReg cPB .x15) = true := by
      rw [h13, h15]; dsimp only [branchCond]; rw [hslt]; simp [h16]
    let cG := { cPB with pc := 0x746#32 }
    have hbrG : CoreIoExec 2 [(0x738#32, .pure)] (fun c im => c = cPB ∧ im = imS)
        (fun c im => c = cG ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hcond, cG] using hbrTbl
    let rG := evalMegaBlock c2LoadYGOps cG imS []
    have hblkG := coreIoExec_of_megaBlock 2 4 0x746 c2LoadYGOps cert_c2LoadYG
      cG imS [] rfl hnt hnp hldS (by simp [c2LoadYGOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkG
    have haddrG : (0x748#32 + (0 : Int64).toBitVec.setWidth 32 <<< 12 + 568#32) +
        (w32 idx <<< 5) = w32 (0x0980 + 32 * idx) := by
      have hc : (0x748#32 + (0 : Int64).toBitVec.setWidth 32 <<< 12 + 568#32 : W32) = 0x0980#32 :=
        by
        decide
      rw [hc]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      omega
    have hregG : getSReg rG.1 .x2 = sp0 - 16#32 ∧ getSReg rG.1 .x11 = w32 (0x0980 + 32 * idx) ∧
        getSReg rG.1 .x14 = isNegW := by
      simp only [rG, c2LoadYGOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, cG, hsp, h13, h14, hidxW,
        i64n (5 : Int64) 5, i64w (568 : Int64) 568#32,
        show (0x746#32 + 2#32 : W32) = 0x748#32 from rfl, haddrG, isNegW, and_self]
    have hcmG : commProj rG.2.2.2 = [] := rfl
    have hGRead := c2_rodata_tbl_y_G hldS ⟨idx, h16⟩
    have hdstGt : 0x0980 + 32 * idx + 32 ≤ dstPtr.toNat := by
      change 4 * (590 + 146) ≤ dstPtr.toNat at hdLo; omega
    refine ⟨_, rG.1, w32 (0x0980 + 32 * idx), by rw [commProj_append, hcmG]; rfl,
      hbrG.trans (hblkG.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      by rw [show rG.1.pc = cG.pc + w32 (blockBytes c2LoadYGOps) from evalMegaBlock_pc ..]; rfl,
      (evalMegaBlock_trapped ..).trans hnt, (evalMegaBlock_pendingWb ..).trans hnp,
      hregG.1, hregG.2.1, hregG.2.2,
      by simp only [BitVec.toNat_ofNat]; omega, by simp only [BitVec.toNat_ofNat]; omega,
      by rw [dite_eq_left h16]; exact hGRead,
      Or.inr (Or.inr (by simp only [BitVec.toNat_ofNat]; omega)),
      by rw [dite_eq_left h16]; exact tblYG_len ⟨idx, h16⟩,
      by rw [dite_eq_left h16]; exact tblYG_pos ⟨idx, h16⟩,
      by rw [dite_eq_left h16]; exact tblYG_lt_p256 ⟨idx, h16⟩⟩
  · have hcond : branchCond 2 (getSReg cPB .x13) (getSReg cPB .x15) = false := by
      rw [h13, h15]; dsimp only [branchCond]; rw [hslt]; simp [h16]
    let cQ := { cPB with pc := 0x73c#32 }
    have hbrQ : CoreIoExec 2 [(0x738#32, .pure)] (fun c im => c = cPB ∧ im = imS)
        (fun c im => c = cQ ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) := by simpa [hcond, cQ] using hbrTbl
    let rQ := evalMegaBlock c2LoadYQOps cQ imS []
    have hblkQ := coreIoExec_of_megaBlock 2 4 0x73c c2LoadYQOps cert_c2LoadYQ
      cQ imS [] rfl hnt hnp hldS (by simp [c2LoadYQOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkQ
    have hpcQ : rQ.1.pc = 0x744#32 := by
      dsimp only [rQ]; rw [evalMegaBlock_pc]; rfl
    have htrQ : rQ.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
    have hnpQ : rQ.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
    have haddrQ : (sp0 - 16#32) + 240#32 + ((w32 idx + (-16 : Int64).toBitVec.setWidth 32) <<< 5) =
        sp0 + w32 (224 + 32 * (idx - 16)) := by
      have h16m : (-16 : Int64).toBitVec.setWidth 32 = 0xfffffff0#32 := by decide
      have hsp224 : (sp0 - 16#32) + 240#32 = sp0 + 224#32 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show (-16#32 : W32) + 240#32 = 224#32 from rfl]
      have h4 : idx = 16 ∨ idx = 17 ∨ idx = 18 ∨ idx = 19 := by omega
      rw [h16m, hsp224, BitVec.add_assoc]
      exact congrArg (sp0 + ·) (by rcases h4 with rfl | rfl | rfl | rfl <;> decide)
    have hregQ : getSReg rQ.1 .x2 = sp0 - 16#32 ∧
        getSReg rQ.1 .x11 = sp0 + w32 (224 + 32 * (idx - 16)) ∧
        getSReg rQ.1 .x14 = isNegW := by
      simp only [rQ, c2LoadYQOps, evalMegaBlock, execMegaMini, evalMegaImmOp, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, cQ, hsp, h13, h14, hidxW,
        i64n (5 : Int64) 5, i64w (240 : Int64) 240#32, haddrQ, isNegW, and_self]
    have hcmQ : commProj rQ.2.2.2 = [] := rfl
    obtain ⟨cQ1, trQ, hblkQ', hpcQ', htrQ', hnpQ', hcmQ', hregQ'⟩ :
        ∃ cQ1 trQ,
          CoreIoExec 2 trQ (fun c im => c = cQ ∧ im = imS)
            (fun c im => c = cQ1 ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 2 im) ∧
          cQ1.pc = 0x744#32 ∧ cQ1.trapped = false ∧ cQ1.pendingWb = none ∧ commProj trQ = [] ∧
          (getSReg cQ1 .x2 = sp0 - 16#32 ∧
            getSReg cQ1 .x11 = sp0 + w32 (224 + 32 * (idx - 16)) ∧
            getSReg cQ1 .x14 = isNegW) :=
      ⟨rQ.1, rQ.2.2.2, hblkQ, hpcQ, htrQ, hnpQ, hcmQ, hregQ⟩
    have hjmpQ := coreIoExec_jal_tgt 2 0x744 .x0 14 2 0x752#32 0x746#32
      cert_c2LoadYQJmp (by decide) (by decide) (by decide) cQ1 imS hpcQ' htrQ' hnpQ' hldS
    let qPtr := sp0 + w32 (224 + 32 * (idx - 16))
    have hqNat : qPtr.toNat = sp0.toNat + (224 + 32 * (idx - 16)) :=
      w32_add_nat_eq sp0 (224 + 32 * (idx - 16)) (by omega)
    have hQReadS : readWords imS qPtr 8 = tblYQ ⟨idx - 16, by omega⟩ := by
      rw [← hQRead ⟨idx - 16, by omega⟩]
      exact readWords_eq_of_agreeOutside hagS (by omega) (by omega) (Or.inr (by omega))
    have hQlen : (tblYQ ⟨idx - 16, by omega⟩).length = 8 := by
      rw [← hQReadS, readWords_length]
    have hQP := hQPos ⟨idx - 16, by omega⟩
    refine ⟨_, { cQ1 with pc := 0x752#32 }, qPtr,
      by rw [commProj_append, commProj_append, hcmQ']; rfl,
      (hbrQ.trans (hblkQ'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hjmpQ.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, htrQ', hnpQ',
      by rw [getSReg_with_pc]; exact hregQ'.1,
      by rw [getSReg_with_pc]; exact hregQ'.2.1,
      by rw [getSReg_with_pc]; exact hregQ'.2.2,
      by omega, by omega, by rw [dite_eq_right h16]; exact hQReadS,
      by rcases hdDisjQ with h1 | h2
         · exact Or.inr (Or.inl (by omega))
         · exact Or.inr (Or.inr (by omega)),
      by rw [dite_eq_right h16]; exact hQlen, by rw [dite_eq_right h16]; exact hQP.1,
      by rw [dite_eq_right h16]; exact hQP.2⟩

private theorem c2_load_y_copy_exec (cT : CSt) (imS : Imem) (dstPtr sp0 ra yPtr isNegW : W32)
    (yWs : L32)
    (hpc : cT.pc = 0x752#32) (hnt : cT.trapped = false) (hnp : cT.pendingWb = none)
    (hldS : MegaImemLoaded 2 imS)
    (hsp : getSReg cT .x2 = sp0 - 16#32) (h11 : getSReg cT .x11 = yPtr)
    (h14 : getSReg cT .x14 = isNegW) (hraEv : ra &&& ~~~1#32 = ra)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdDisjSp : dstPtr.toNat + 32 ≤ sp0.toNat - 16 ∨ sp0.toNat ≤ dstPtr.toNat)
    (hy4 : yPtr.toNat % 4 = 0) (hyHi : yPtr.toNat + 32 ≤ 0x1000) (hyRead : readWords imS yPtr 8 =
      yWs)
    (hyDisj : dstPtr = yPtr ∨ dstPtr.toNat + 32 ≤ yPtr.toNat ∨ yPtr.toNat + 32 ≤ dstPtr.toNat)
    (hyLen : yWs.length = 8) (hyPos : 1 ≤ words32Nat yWs) (hyLt : words32Nat yWs < p256)
    (hraS : imS.readWord (((sp0 - 16#32) + 0#32).extractLsb' 2 10) = ra)
    (hdstS : imS.readWord (((sp0 - 16#32) + 4#32).extractLsb' 2 10) = dstPtr) :
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = cT ∧ im = imS)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      imemAgreeOutside imS im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 =
        (if isNegW != 0#32 then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  let sp := sp0 - 16#32
  have hspNat : sp.toNat = sp0.toNat - 16 := by
    change (sp0 - 16#32).toNat = sp0.toNat - 16
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  have hspBack : sp + 16#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq; rw [w32_add_nat_eq sp 16 (by omega), hspNat]; omega
  have hsp4' : sp.toNat % 4 = 0 := by omega
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hbrNeg := coreIoExec_branch_tgt 2 0x752 0 .x14 .x0 18 2 0x764#32 0x754#32
    cert_c2LoadYBrNeg (by decide) (by decide) (by decide) cT imS hpc hnt hnp hldS
  have hcopyStep : ∃ trC cC im1,
      commProj trC = [] ∧
      CoreIoExec 2 trC (fun c im => c = cT ∧ im = imS)
        (fun c im => c = cC ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      cC.pc = 0x768#32 ∧ cC.trapped = false ∧ cC.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      getSReg cC .x2 = sp ∧
      imemAgreeOutside imS im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 =
        (if isNegW != 0#32 then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs) := by
    by_cases hneg : isNegW = 0#32
    · have hcond : branchCond 0 (getSReg cT .x14) (getSReg cT .x0) = true := by
        rw [h14, hneg]; rfl
      let cP := { cT with pc := 0x764#32 }
      have hbrP : CoreIoExec 2 [(0x752#32, .pure)] (fun c im => c = cT ∧ im = imS)
          (fun c im => c = cP ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 2 im) := by simpa [hcond, cP] using hbrNeg
      let ldOps : List (Nat × MegaMiniOp × Nat) := [(0x764, .lw .x10 .x2 4, 2)]
      have hpLd : MegaBlockPre 2 ldOps cP imS [] := by
        simp only [ldOps, MegaBlockPre, MegaMiniPre, cP, getSReg_with_pc, hsp,
          i64w (4 : Int64) 4#32]
        exact ⟨addr_off_local sp 4 (by omega) hsp4' (by decide), trivial⟩
      let rLd := evalMegaBlock ldOps cP imS []
      have hblkLd := coreIoExec_of_megaBlock 2 1 0x764 ldOps cert_c2LoadYPosLd
        cP imS [] rfl hnt hnp hldS hpLd
      dsimp only at hblkLd
      have hpcLd : rLd.1.pc = 0x766#32 := by
        rw [show rLd.1.pc = cP.pc + w32 (blockBytes ldOps) from evalMegaBlock_pc ..]; rfl
      have htrLd : rLd.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpLd : rLd.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have hregLd : getSReg rLd.1 .x2 = sp ∧ getSReg rLd.1 .x10 = dstPtr ∧
          getSReg rLd.1 .x11 = yPtr := by
        simp only [rLd, ldOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, cP, hsp, h11,
          i64w (4 : Int64) 4#32, hdstS, sp, and_self]
      have hcall := coreIoExec_jal_tgt 2 0x766 .x1 (-242) 2 0x674#32 0x768#32
        cert_c2LoadYPosCall (by decide) (by decide) (by decide) rLd.1 imS hpcLd htrLd hnpLd hldS
      let cCall := { setSReg rLd.1 .x1 0x768#32 with pc := 0x674#32 }
      obtain ⟨trCp, cCp, im1, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hld1, hag1, hrd1, hfrCp⟩ :=
        c2_copy8_exec cCall imS dstPtr yPtr 0x768#32 yWs hyLen rfl htrLd hnpLd hldS
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          (by dsimp only [cCall]; rw [getSReg_with_pc,
            getSReg_setSReg_ne _ (by decide)]; exact hregLd.2.1)
          (by dsimp only [cCall]; rw [getSReg_with_pc,
            getSReg_setSReg_ne _ (by decide)]; exact hregLd.2.2)
          hy4 hyHi hyRead hdLo hd4 hdHi hyDisj
      have hcmLd : commProj rLd.2.2.2 = [] := rfl
      refine ⟨_, cCp, im1,
        (by rw [commProj_append, commProj_append, commProj_append, hcmLd, hcmCp]; rfl),
        ((hbrP.trans (hblkLd.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hcall.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        hpcCp, hntCp, hnpCp, hld1,
        (hfrCp .x2 (by decide) (by decide) (by decide) (by decide)).trans
          (by dsimp only [cCall]; rw [getSReg_with_pc,
            getSReg_setSReg_ne _ (by decide)]; exact hregLd.1),
        hag1, by simpa [hneg] using hrd1⟩
    · have hcond : branchCond 0 (getSReg cT .x14) (getSReg cT .x0) = false := by
        rw [h14]; exact beq_false_of_ne hneg
      let cN := { cT with pc := 0x754#32 }
      have hbrN : CoreIoExec 2 [(0x752#32, .pure)] (fun c im => c = cT ∧ im = imS)
          (fun c im => c = cN ∧ im = imS ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 2 im) := by simpa [hcond, cN] using hbrNeg
      have hpN : MegaBlockPre 2 c2LoadYNegOps cN imS [] := by
        simp only [c2LoadYNegOps, MegaBlockPre, MegaMiniPre, cN, getSReg_with_pc, hsp,
          i64w (4 : Int64) 4#32]
        exact ⟨addr_off_local sp 4 (by omega) hsp4' (by decide), trivial, trivial, trivial, trivial⟩
      let rN := evalMegaBlock c2LoadYNegOps cN imS []
      have hblkN := coreIoExec_of_megaBlock 2 4 0x754 c2LoadYNegOps cert_c2LoadYNeg
        cN imS [] rfl hnt hnp hldS hpN
      dsimp only at hblkN
      have hpcN : rN.1.pc = 0x760#32 := by
        rw [show rN.1.pc = cN.pc + w32 (blockBytes c2LoadYNegOps) from evalMegaBlock_pc ..]; rfl
      have htrN : rN.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpN : rN.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have haddrP : (0x758#32 + (0 : Int64).toBitVec.setWidth 32 <<< 12 + 488#32 : W32) =
        0x940#32 := by
        decide
      have hregN : getSReg rN.1 .x2 = sp ∧ getSReg rN.1 .x10 = dstPtr ∧
          getSReg rN.1 .x11 = 0x940#32 ∧ getSReg rN.1 .x12 = yPtr := by
        simp only [rN, c2LoadYNegOps, evalMegaBlock, execMegaMini, evalMegaBinOp, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, cN, hsp, h11,
          show getSReg cT .x0 = 0#32 from rfl, BitVec.zero_add,
          i64w (4 : Int64) 4#32, i64w (488 : Int64) 488#32, hdstS,
          show (0x754#32 + 2#32 + 2#32 : W32) = 0x758#32 from rfl, haddrP, sp, and_self]
      have hcall := coreIoExec_jal_tgt 2 0x760 .x1 (-1880) 2 0x08#32 0x762#32
        cert_c2LoadYNegCall (by decide) (by decide) (by decide) rN.1 imS hpcN htrN hnpN hldS
      let cCall := { setSReg rN.1 .x1 0x762#32 with pc := 0x08#32 }
      obtain ⟨trSub, cSub, im1, hcmSub, hexSub, hpcSub, hntSub, hnpSub, hld1, hag1, hrd1, _,
        h2Sub⟩ :=
        fe_sub_constP_exec 2 (Or.inr (Or.inr rfl)) cCall imS dstPtr 0x940#32 yPtr 0x762#32 yWs
          hyLen hyPos hyLt rfl htrN hnpN hldS
          (by dsimp only [cCall]; rw [getSReg_with_pc,
            getSReg_setSReg_ne _ (by decide)]; exact hregN.2.1)
          (by dsimp only [cCall]; rw [getSReg_with_pc,
            getSReg_setSReg_ne _ (by decide)]; exact hregN.2.2.1)
          (by dsimp only [cCall]; rw [getSReg_with_pc,
            getSReg_setSReg_ne _ (by decide)]; exact hregN.2.2.2)
          (by dsimp only [cCall]; rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          hdLo hd4 hdHi (by decide) (by decide) (c2_rodata_const_P hldS) hy4 hyHi hyRead
      have hjmpE := coreIoExec_jal_tgt 2 0x762 .x0 6 2 0x768#32 0x764#32
        cert_c2LoadYNegJmp (by decide) (by decide) (by decide) cSub im1 hpcSub hntSub hnpSub hld1
      have hcmN : commProj rN.2.2.2 = [] := rfl
      have h2Sub' : getSReg cSub .x2 = sp :=
        h2Sub.trans (by dsimp only [cCall]; rw [getSReg_with_pc,
          getSReg_setSReg_ne _ (by decide)]; exact hregN.1)
      refine ⟨_, { setSReg cSub .x0 0x764#32 with pc := 0x768#32 }, im1,
        by rw [commProj_append, commProj_append, commProj_append, commProj_append, hcmN,
          hcmSub]; rfl,
        (((hbrN.trans (hblkN.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hcall.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hexSub.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
          (hjmpE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        rfl, hntSub, hnpSub, hld1, by rw [getSReg_with_pc]; exact h2Sub', hag1,
        by simp only [bne, beq_false_of_ne hneg, Bool.not_false, ↓reduceIte]; exact hrd1⟩
  obtain ⟨trC, cC, im1, hcmC, hexC, hpcC, hntC, hnpC, hld1, hspC, hagC, hrd1⟩ := hcopyStep
  have hra1 : im1.readWord ((sp + 0#32).extractLsb' 2 10) = ra := by
    rw [hagC _ (by
      rw [w32_extract_eq_of_add sp 0 (by omega)]
      rcases hdDisjSp with h1 | h2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))]
    exact hraS
  have hpE : MegaBlockPre 2 c2LoadYEpiOps cC im1 [] := by
    simp only [c2LoadYEpiOps, MegaBlockPre, MegaMiniPre, hspC, i64w (0 : Int64) 0#32]
    exact ⟨addr_off_local sp 0 (by omega) hsp4' (by decide), trivial, trivial⟩
  let rE := evalMegaBlock c2LoadYEpiOps cC im1 []
  have hblkE := coreIoExec_of_megaBlock 2 2 0x768 c2LoadYEpiOps cert_c2LoadYEpi
    cC im1 [] hpcC hntC hnpC hld1 hpE
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0x76c#32 := by
    rw [show rE.1.pc = cC.pc + w32 (blockBytes c2LoadYEpiOps) from evalMegaBlock_pc ..,
      hpcC]; decide
  have htrE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hntC
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpC
  have hregE : getSReg rE.1 .x1 = ra ∧ getSReg rE.1 .x2 = sp0 := by
    simp only [rE, c2LoadYEpiOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw2, reduceCtorEq, ↓reduceIte,
      hspC, i64w (0 : Int64) 0#32, i64w (16 : Int64) 16#32, hra1, hspBack, and_self]
  have hretStep := coreIoExec_jalr 2 0x76c .x1 cert_c2LoadYRet rE.1 im1 hpcE htrE hnpE hld1
    (by rw [hregE.1]; exact hraEv)
  have hcmE : commProj rE.2.2.2 = [] := rfl
  refine ⟨_, { rE.1 with pc := getSReg rE.1 .x1 }, im1,
    by rw [commProj_append, commProj_append, hcmC, hcmE]; rfl,
    (hexC.trans (hblkE.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hretStep.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hregE.1, htrE, hnpE, hld1, hagC, hrd1,
    by rw [getSReg_with_pc]; exact hregE.1, by rw [getSReg_with_pc]; exact hregE.2⟩

theorem c2_load_y_exec (c0 : CSt) (im0 : Imem) (dstPtr sp0 ra cmd : W32)
    (tblYQ : Fin 4 → L32)
    (hidxLt : ((cmd.ushiftRight 2) &&& 31#32).toNat < 20)
    (hQRead : ∀ j : Fin 4, readWords im0 (sp0 + w32 (224 + 32 * j.val)) 8 = tblYQ j)
    (hQPos : ∀ j : Fin 4, 1 ≤ words32Nat (tblYQ j) ∧ words32Nat (tblYQ j) < p256)
    (hpc : c0.pc = 0x724#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 2 im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr) (h11 : getSReg c0 .x11 = cmd)
    (hspLo : megaImageBytes 2 + 16 ≤ sp0.toNat) (hsp4 : sp0.toNat % 4 = 0)
    (hspHi : sp0.toNat + 352 ≤ 0x1000)
    (hdLo : megaImageBytes 2 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000)
    (hdDisjSp : dstPtr.toNat + 32 ≤ sp0.toNat - 16 ∨ sp0.toNat ≤ dstPtr.toNat)
    (hdDisjQ : dstPtr.toNat + 32 ≤ sp0.toNat + 224 ∨ sp0.toNat + 352 ≤ dstPtr.toNat) :
    let idx := ((cmd.ushiftRight 2) &&& 31#32).toNat
    let isNeg := ((cmd.ushiftRight 7) &&& 1#32) != 0#32
    let yWs := if h : idx < 16 then tblYGWords ⟨idx, h⟩ else tblYQ ⟨idx - 16, by omega⟩
    let resWs := if isNeg then natToWords32 8 (fpSub 0 (words32Nat yWs)) else yWs
    ∃ tr c1 im1,
      commProj tr = [] ∧
      CoreIoExec 2 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 2 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 2 im1 ∧
      (∀ idx : BitVec 10,
        (idx.toNat < (sp0.toNat - 16) / 4 ∨ sp0.toNat / 4 ≤ idx.toNat) →
        (idx.toNat < dstPtr.toNat / 4 ∨ dstPtr.toNat / 4 + 8 ≤ idx.toNat) →
        im1.readWord idx = im0.readWord idx) ∧
      readWords im1 dstPtr 8 = resWs ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  dsimp only
  let sp := sp0 - 16#32
  have hspNat : sp.toNat = sp0.toNat - 16 := by
    change (sp0 - 16#32).toNat = sp0.toNat - 16
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp [BitVec.toNat_ofNat]
  let imS := (im0.writeWord ((sp + 0#32).extractLsb' 2 10) ra).writeWord
    ((sp + 4#32).extractLsb' 2 10) dstPtr
  obtain ⟨trP, cPB, hcmP, hexP, hpcP, hntP, hnpP, hldS, hagS, hspP, h13P, h14P, h15P⟩ :=
    c2_load_y_pro_exec c0 im0 dstPtr sp0 ra cmd hpc hnt hnp hld hsp hra h10 h11 hspLo hsp4 hspHi
  obtain ⟨trT, cT, yPtr, hcmT, hexT, hpcT, hntT, hnpT, hspT, h11T, h14T, hy4, hyHi, hyRead,
    hyDisj, hyLen, hyPos, hyLt⟩ :=
    c2_load_y_tbl_exec cPB im0 imS dstPtr sp0 cmd tblYQ ((cmd.ushiftRight 2) &&& 31#32).toNat
      rfl hidxLt hQRead hQPos hagS
      hpcP hntP hnpP hldS hspP h13P h14P h15P hspLo hsp4 hspHi hdLo hdDisjQ
  have hdstS : imS.readWord ((sp + 4#32).extractLsb' 2 10) = dstPtr :=
    WordMem.readWord_writeWord_same _ _ _
  have hraS : imS.readWord ((sp + 0#32).extractLsb' 2 10) = ra := by
    dsimp only [imS]
    rw [readWord_writeWord_of_ne_addr _ _ _ dstPtr
      (by rw [w32_add_nat_eq sp 4 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 0 (by omega)]; omega)
      (by rw [w32_add_nat_eq sp 4 (by omega), w32_add_nat_eq sp 0 (by omega)]; omega)]
    exact WordMem.readWord_writeWord_same _ _ _
  obtain ⟨trC, c1, im1, hcmC, hexC, hpc1, hnt1, hnp1, hld1, hagC, hrd1, hra1, hsp1⟩ :=
    c2_load_y_copy_exec cT imS dstPtr sp0 ra yPtr ((cmd.ushiftRight 7) &&& 1#32) _
      hpcT hntT hnpT hldS hspT h11T h14T hraEv hspLo hsp4 hspHi hdLo hd4 hdHi hdDisjSp
      hy4 hyHi hyRead hyDisj hyLen hyPos hyLt hraS hdstS
  exact ⟨_, c1, im1, by rw [commProj_append, commProj_append, hcmP, hcmT, hcmC]; rfl,
    (hexP.trans (hexT.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexC.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, fun i hspOut hdOut => (hagC i hdOut).trans (hagS i hspOut),
    hrd1, hra1, hsp1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
