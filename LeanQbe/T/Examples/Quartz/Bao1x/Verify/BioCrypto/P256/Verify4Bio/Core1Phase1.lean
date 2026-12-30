/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Dbl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Wnaf

/-!
# Core 1 Phase-1 Helpers & Command Bodies (`P256.Verify4Bio.Core1Phase1`)

Exact `CoreIoExec 1` verification of every Phase-1 command body and epilogue in
`p256_verify_mega_c1.S`:
1. `.Lc1_done` (`0x798..0x7a0`) and `.Lc1_sh_end` (`0x792..0x7a0`).
2. `.Lc1_tail_lp` (`0x776..0x792`) draining `curPos` doublings to bit 0.
3. `.Lc1_dbl_until` (`0x6bc..0x6fe`) doubling `curPos` down to `tgtBit`.
4. `.Lc1_do_load` (`0x6da..0x652`) loading initial point `x2` into `accX` and pushing to F0.
5. `.Lc1_do_madd` (`0x6fe..0x652`) executing waves 1..6 + status dispatch (`cont`/`dbl`/`inf`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_append readWords_getElem imemAgreeOutside
   readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Data Bundles, Pure Communication Specs & Frame Invariants -/

structure C1DblData where
  w1aHi : L32
  w1b : L32
  z2 : L32
  xPlusZ2 : L32
  y1 : L32
  w3Res : L32
  x3 : L32
  y0 : L32
  x3New : L32

def C1DblData.valid (d : C1DblData) : Prop :=
  d.w1aHi.length = 5 ∧ d.w1b.length = 8 ∧
  d.z2.length = 8 ∧ words32Nat d.z2 < p256 ∧
  d.xPlusZ2.length = 8 ∧ d.y1.length = 8 ∧
  d.w3Res.length = 8 ∧ words32Nat d.w3Res < p256 ∧
  d.x3.length = 8 ∧ words32Nat d.x3 < p256 ∧
  d.y0.length = 8 ∧ words32Nat d.y0 < p256 ∧
  d.x3New.length = 8 ∧ words32Nat d.x3New < p256

noncomputable def c1DblStepComm (accX : L32) (d : C1DblData) : List BioIoOp :=
  [.fifoPush 0 1#32] ++ c1WaitComm ++
  c1DblBodyComm accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3 d.y0 d.x3New

noncomputable def c1DblSeqComm (accX : L32) : List C1DblData → List BioIoOp × L32
  | [] => ([], accX)
  | d :: ds =>
    let (rest, accEnd) := c1DblSeqComm d.x3New ds
    (c1DblStepComm accX d ++ rest, accEnd)

inductive C1MaddResp where
  | cont (w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New : L32)
  | dbl (d : C1DblData)
  | inf

def C1MaddResp.valid : C1MaddResp → Prop
  | .cont w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New =>
    w4aHi.length = 5 ∧ w4b.length = 8 ∧
    w5aHi.length = 5 ∧ w5b.length = 8 ∧ w5F3.length = 8 ∧
    w6aHi.length = 5 ∧ w6b.length = 8 ∧ w6F3.length = 8 ∧
    x3New.length = 8 ∧ words32Nat x3New < p256
  | .dbl d => d.valid
  | .inf => True

structure C1MaddData where
  w1aHi : L32
  w1b : L32
  z1z1 : L32
  w3aHi : L32
  w3b : L32
  resp : C1MaddResp

def C1MaddData.valid (m : C1MaddData) : Prop :=
  m.w1aHi.length = 5 ∧ m.w1b.length = 8 ∧ m.z1z1.length = 8 ∧
  m.w3aHi.length = 5 ∧ m.w3b.length = 8 ∧ m.resp.valid

noncomputable def c1MaddRespSpec (accX : L32) : C1MaddResp → List BioIoOp × L32 × Bool
  | .cont w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New =>
    let ops :=
      [.fifoPop 0 0#32] ++
      c1SlaveMulComm w4aHi w4b ++ c1WaitComm ++
      c1SlaveMulComm w5aHi w5b ++
      w5F3.map (.fifoPop 3) ++ w5F3.map (.fifoPush 0) ++ c1WaitComm ++
      c1SlaveMulComm w6aHi w6b ++
      w6F3.map (.fifoPop 3) ++ w6F3.map (.fifoPush 0) ++
      c1WaitPopAckComm x3New
    (ops, x3New, false)
  | .dbl d =>
    let ops :=
      [.fifoPop 0 1#32] ++
      c1DblBodyComm accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3 d.y0 d.x3New
    (ops, d.x3New, false)
  | .inf =>
    ([.fifoPop 0 2#32, .evSet 0x80#24], accX, true)

noncomputable def c1MaddBodySpec (entry : W32) (x2 accX : L32) (m : C1MaddData) :
    List BioIoOp × L32 × Bool :=
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
  let pre :=
    [.fifoPush 0 cmd] ++ c1WaitComm ++
    c1SlaveMulComm m.w1aHi m.w1b ++
    c1WaitPopAckComm m.z1z1 ++
    (x2.take 3).map (.fifoPush 0) ++
    (slaveProdWords (x2.drop 3) m.z1z1).map (.fifoPush 0) ++
    c1WaitComm ++ c1SlaveMulComm m.w3aHi m.w3b ++ c1WaitComm
  let (tail, acc1, isInf1) := c1MaddRespSpec accX m.resp
  (pre ++ tail, acc1, isInf1)

noncomputable def c1LoadBodyComm (entry : W32) (x2 : L32) : List BioIoOp :=
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
  [.fifoPush 0 cmd] ++ x2.map (.fifoPush 0)

noncomputable def c1XTableWord (tblXQ : Fin 4 → L32) (idx : Nat) (hidx : idx < 20) : L32 :=
  if h : idx < 16 then tblXGWords ⟨idx, h⟩ else tblXQ ⟨idx - 16, by omega⟩

/-- Preserves `tblXQ` (920..951), `wNAF1` (952..973), `wNAF2` (974..1015),
`i1` (1018), `i2` (1019), and `entry` (1023). -/
def c1P1TablePreserves (im0 im1 : Imem) : Prop :=
  ∀ w : BitVec 10, (920 ≤ w.toNat ∧ w.toNat < 1016) ∨
    w.toNat = 1018 ∨ w.toNat = 1019 ∨ w.toNat = 1023 → im1.readWord w = im0.readWord w

theorem c1P1TablePreserves_refl (im : Imem) : c1P1TablePreserves im im := fun _ _ => rfl

theorem c1P1TablePreserves_trans {im0 im1 im2 : Imem}
    (h1 : c1P1TablePreserves im0 im1) (h2 : c1P1TablePreserves im1 im2) :
    c1P1TablePreserves im0 im2 :=
  fun w hw => (h2 w hw).trans (h1 w hw)

theorem c1P1TablePreserves_of_dbl {im0 im1 : Imem} (h : c1DblPreserves im0 im1) :
    c1P1TablePreserves im0 im1 :=
  fun w hw => h w (by omega) (by omega)

theorem c1P1TablePreserves_of_agree_lo {im0 im1 : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hhi : hi ≤ 920) :
    c1P1TablePreserves im0 im1 :=
  fun w hw => hag w (Or.inr (by omega))

theorem c1P1TablePreserves_of_word {im0 im1 : Imem} {idx : Nat}
    (hag : imemAgreeOutside im0 im1 idx (idx + 1))
    (hnot : ¬ ((920 ≤ idx ∧ idx < 1016) ∨ idx = 1018 ∨ idx = 1019 ∨ idx = 1023)) :
    c1P1TablePreserves im0 im1 :=
  fun w hw => hag w (by omega)

private theorem c1_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

private theorem c1_w32_add_neg1 (n : Nat) :
    w32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = w32 n := by
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  rw [hm1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem c1_setSReg_x13_overwrite (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  cases c; rfl

private theorem c1_setSReg_x13_comm (c : CSt) (r : Reg) (v1 v2 : W32) (hr : r ≠ .x13) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  cases c; cases r <;> try exact absurd rfl hr
  all_goals rfl

private theorem c1_cmd_idx (entry low : W32) (hlow : low = 2#32 ∨ low = 3#32) :
    ((((entry &&& 0x3f#32) <<< 2) ||| low).ushiftRight 2) &&& 31#32 = entry &&& 31#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (((entry &&& 0x3f#32) <<< 2) ||| low).ushiftRight 2 =
      (((entry &&& 0x3f#32) <<< 2) ||| low) >>> 2 from rfl]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h5 : i < 5
  · have h63 : (0x3f#32 : W32).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hlow0 : low.getLsbD (2 + i) = false := by
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hlow with rfl | rfl <;> rw [BitVec.getLsbD_ofNat] <;>
        rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    have h2i : decide (2 + i < 32) = true := decide_eq_true (by omega)
    have hlt2 : decide (2 + i < 2) = false := decide_eq_false (by omega)
    have hsub : 2 + i - 2 = i := by omega
    rw [h2i, hlt2, hsub, h63, hlow0]
    simp only [Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_false]
  · have h31 : (31#32 : W32).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit,
        Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 5 ≤ i)))]
      rfl
    rw [h31, Bool.and_false, Bool.and_false]

private theorem c1_tblXQ_read_of_pres {im0 im1 : Imem} {tblXQ : Fin 4 → L32}
    (hpres : c1P1TablePreserves im0 im1)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (j : Fin 4) : readWords im1 (c1Slot (5 + j.val)) 8 = tblXQ j := by
  rw [← htbl j]
  have hS := c1Slot_toNat (k := 5 + j.val) (by omega)
  apply List.ext_getElem (by simp [readWords_length])
  intro i hi _
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by omega), readWords_getElem im0 _ 8 i hi (by omega)]
  apply hpres
  left
  have hadd : ((c1Slot (5 + j.val) + w32 (4 * i)).extractLsb' 2 10).toNat =
      (c1Slot (5 + j.val)).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]
    omega
  omega

private theorem c1_xPtr_read {im : Imem} {tblXQ : Fin 4 → L32}
    (hld : MegaImemLoaded 1 im)
    (htbl : ∀ j : Fin 4, readWords im (c1Slot (5 + j.val)) 8 = tblXQ j)
    (idx : Nat) (hidx : idx < 20) :
    let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
    readWords im xPtr 8 = c1XTableWord tblXQ idx hidx ∧
    xPtr.toNat % 4 = 0 ∧ xPtr.toNat + 32 ≤ 0x1000 := by
  dsimp only [c1XTableWord]
  by_cases hlt : idx < 16
  · rw [ite_eq_left hlt, dite_eq_left hlt]
    have haddr : (w32 (0x08c4 + 32 * idx)).toNat = 0x08c4 + 32 * idx := by
      simp only [BitVec.toNat_ofNat]; omega
    exact ⟨c1_rodata_tbl_x_G hld ⟨idx, hlt⟩, by omega, by omega⟩
  · rw [ite_eq_right hlt, dite_eq_right hlt]
    have hS := c1Slot_toNat (k := 5 + (idx - 16)) (by omega)
    exact ⟨htbl ⟨idx - 16, by omega⟩, by omega, by omega⟩

private theorem c1_xPtr_disj0 (idx : Nat) (hidx : idx < 20) :
    let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
    c1Slot 0 = xPtr ∨ (c1Slot 0).toNat + 32 ≤ xPtr.toNat ∨ xPtr.toNat + 32 ≤ (c1Slot 0).toNat := by
  dsimp only
  by_cases hlt : idx < 16
  · rw [ite_eq_left hlt]
    have haddr : (w32 (0x08c4 + 32 * idx)).toNat = 0x08c4 + 32 * idx := by
      simp only [BitVec.toNat_ofNat]; omega
    have h0 : (c1Slot 0).toNat = 0x0dc0 := by decide
    exact Or.inr (Or.inr (by omega))
  · rw [ite_eq_right hlt]
    have hS := c1Slot_toNat (k := 5 + (idx - 16)) (by omega)
    have h0 : (c1Slot 0).toNat = 0x0dc0 := by decide
    exact Or.inr (Or.inl (by omega))

private theorem c1_setup_addi_ok (pc slot : Nat) (off : Int64)
    (hoff : c1Sp + off.toBitVec.setWidth 32 = c1Slot slot)
    (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c : CSt, c.pc = w32 pc → getSReg c .x2 = c1Sp → ∀ im : Imem,
      MegaBlockPre 1 [(pc, .imm .addi .x10 .x2 off, 2)] c im [] ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im []).1 =
        { setSReg c .x10 (c1Slot slot) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im []).2.1 = im ∧
      (evalMegaBlock [(pc, .imm .addi .x10 .x2 off, 2)] c im []).2.2.2 = [(w32 pc, .pure)] := by
  intro c hpc hsp im
  simp only [MegaBlockPre, MegaMiniPre, evalMegaBlock, execMegaMini, evalMegaImmOp,
    hpc, hsp, hoff, hpc2, and_self]

private theorem c1_setup_mvsp_ok (pc : Nat) (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c : CSt, c.pc = w32 pc → getSReg c .x2 = c1Sp → ∀ im : Imem,
      MegaBlockPre 1 [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).1 =
        { setSReg c .x10 (c1Slot 0) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.1 = im ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.2.2 = [(w32 pc, .pure)] := by
  intro c hpc hsp im
  have hsp0 : (0#32 : W32) + c1Sp = c1Slot 0 := by decide
  simp only [MegaBlockPre, MegaMiniPre, evalMegaBlock, execMegaMini, evalMegaBinOp,
    hpc, hsp, c1_getSReg_x0, hsp0, hpc2, and_self]

/-! ## 2. `.Lc1_done` (`0x798..0x7a0`) & `.Lc1_sh_end` (`0x792..0x7a0`) -/

private noncomputable def c1DoneOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x798, .imm .addi .x13 .x0 8, 2), (0x79a, .evSet .x13, 2),
   (0x79c, .imm .addi .x2 .x2 576, 4)]

private theorem cert_c1Done : decodeMegaBlock 1 0x798 3 = some c1DoneOps := by decide
private theorem cert_c1Halt : checkHaltAt 1 0x7a0 = true := by decide

theorem c1_done_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0x798#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) :
    ∃ tr c1,
      commProj tr = [.evSet 8#24, .halt] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  have hw13 : isWritableSReg .x13 = true := by decide
  let r0 := evalMegaBlock c1DoneOps c0 im0 []
  have hblk := coreIoExec_of_megaBlock 1 3 0x798 c1DoneOps cert_c1Done c0 im0 [] hpc hnt hnp hld
    (by simp only [c1DoneOps, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblk
  have hpc0 : r0.1.pc = 0x7a0#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hhalt := coreIoExec_halt 1 0x7a0 cert_c1Halt r0.1 im0 hpc0 hnt0 hnp0 hld
  have hcm0 : commProj (evalMegaBlock c1DoneOps c0 im0 []).2.2.2 = [.evSet 8#24] := by
    simp only [c1DoneOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, c1_getSReg_x0, BitVec.zero_add, i64w (8 : Int64) 8#32,
      commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨_, { r0.1 with trapped := true }, ?_,
    hblk.trans (hhalt.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun c im h =>
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, by rw [h.1]; exact hnp0, h.2.2.2.2⟩))⟩
  rw [commProj_append, hcm0]; rfl

private theorem cert_c1ShEndPush :
    decodeMegaBlock 1 0x792 1 = some [(0x792, .fifoPushZero 0, 2)] := by decide
private theorem cert_c1ShEndWait : checkJalAt 1 0x794 .x1 (relI64 0x438 0x794) 2 = true := by decide
private theorem cert_c1ShEndHelp : checkJalAt 1 0x796 .x1 (relI64 0x4f0 0x796) 2 = true := by decide

theorem c1_sh_end_exec (c0 : CSt) (im0 : Imem) (st0 : C1HelperState) (p2Ops : List C1HelperOp)
    (hp2 : ∀ op ∈ p2Ops, op.valid) (hmem0 : C1HelperMem im0 st0)
    (hpc : c0.pc = 0x792#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = [.fifoPush 0 0#32] ++ c1WaitComm ++ (c1HelperLoopSpec st0 p2Ops).1 ++
        [.evSet 8#24, .halt] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.pc = megaHaltPc 1 ∧ c.trapped = true ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  let ops0 : List (Nat × MegaMiniOp × Nat) := [(0x792, .fifoPushZero 0, 2)]
  let r0 := evalMegaBlock ops0 c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 1 1 0x792 ops0 cert_c1ShEndPush c0 im0 [] hpc hnt hnp hld
    (by simp only [ops0, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0x794#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hsp0 : getSReg r0.1 .x2 = c1Sp := by
    simp only [r0, ops0, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp]
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
    c1_call_wait_exec 0x794 cert_c1ShEndWait (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
      hsp0
  let cJH := { setSReg cW .x1 0x798#32 with pc := 0x4f0#32 }
  have hjH : CoreIoExec 1 [(0x796#32, .pure)]
      (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJH .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 1 0x796 .x1 (relI64 0x4f0 0x796) 2 0x4f0#32 0x798#32
      cert_c1ShEndHelp (by decide) (by decide) (by decide) (setSReg cW .x13 v) im0
      (by simp only [setSReg_pc, hpcW]) (by simp only [setSReg_trapped, hntW])
      (by simp only [setSReg_pendingWb, hnpW]) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by
      rw [h.1, c1_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
  rcases hspec : c1HelperLoopSpec st0 p2Ops with ⟨hComm, stEnd⟩
  obtain ⟨trH, cH, imH, hcmH, hexH, hpcH, hntH, hnpH, hldH, _, _⟩ := by
    have h := c1_helper_lp_x13_exec cJH im0 st0 0x798#32 p2Ops hp2 hmem0 rfl
      (by simp only [cJH, setSReg_trapped, hntW]) (by simp only [cJH, setSReg_pendingWb, hnpW]) hld
      (by simp only [cJH, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hspW])
      (by simp only [cJH, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    rw [hspec] at h; exact h
  obtain ⟨trD, cD, hcmD, hexD⟩ := c1_done_exec cH imH hpcH hntH hnpH hldH
  have hrun := (((hblk0.trans (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    hjH).trans hexH).trans (hexD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, cD, imH, ?_, hrun⟩
  simp only [commProj_append, show commProj (evalMegaBlock ops0 c0 im0 []).2.2.2 =
    [.fifoPush 0 0#32] from rfl, hcmW, show commProj [(0x796#32, .pure)] = [] from rfl,
    hcmH, hcmD, List.nil_append, List.append_assoc]

/-! ## 3. `.Lc1_tail_lp` (`0x776..0x792`) -/

private theorem cert_c1TailInfL :
    decodeMegaBlock 1 0x776 1 = some [(0x776, .lw .x14 .x2 568, 4)] := by decide
private theorem cert_c1TailInfBr : checkBranchAt 1 0x77a 1 .x14 .x0 24 2 = true := by decide
private theorem cert_c1TailPosL :
    decodeMegaBlock 1 0x77c 1 = some [(0x77c, .lw .x14 .x2 560, 4)] := by decide
private theorem cert_c1TailPosBr : checkBranchAt 1 0x780 0 .x14 .x0 18 2 = true := by decide
private noncomputable def c1TailStepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x782, .imm .addi .x14 .x14 (-1), 2), (0x784, .sw .x14 .x2 560, 4),
   (0x788, .imm .addi .x13 .x0 1, 2), (0x78a, .fifoPush 0 .x13, 2)]
private theorem cert_c1TailStep : decodeMegaBlock 1 0x782 4 = some c1TailStepOps := by decide
private theorem cert_c1TailWait : checkJalAt 1 0x78c .x1 (relI64 0x438 0x78c) 2 = true := by decide
private theorem cert_c1TailDbl : checkJalAt 1 0x78e .x1 (relI64 0x7a4 0x78e) 2 = true := by decide
private theorem cert_c1TailBack : checkJalAt 1 0x790 .x0 (relI64 0x77c 0x790) 2 = true := by decide

private theorem c1_tail_loop_exec (k : Nat) (hk : k ≤ 256) :
    ∀ (c0 : CSt) (im0 : Imem) (accX : L32) (dbls : List C1DblData),
      accX.length = 8 → words32Nat accX < p256 →
      dbls.length = k → (∀ d ∈ dbls, d.valid) →
      readWords im0 (c1Slot 0) 8 = accX →
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 k →
      c0.pc = 0x77c#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 1 im0 → getSReg c0 .x2 = c1Sp →
      ∃ tr c1 im1,
        commProj tr = (c1DblSeqComm accX dbls).1 ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x792#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = (c1DblSeqComm accX dbls).2 ∧
        c1P1TablePreserves im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h560L : isLocalWordAddr (c1Sp + 560#32) := isMegaStackWordAddr_local h560S
  induction k with
  | zero =>
    intro c0 im0 accX dbls _ _ hdL _ haccRd hpos hpc hnt hnp hld hsp
    cases dbls with
    | cons _ _ => simp at hdL
    | nil =>
      let opsL : List (Nat × MegaMiniOp × Nat) := [(0x77c, .lw .x14 .x2 560, 4)]
      let rL := evalMegaBlock opsL c0 im0 []
      have hblkL := coreIoExec_of_megaBlock 1 1 0x77c opsL cert_c1TailPosL c0 im0 []
        hpc hnt hnp hld (by simp only [opsL, MegaBlockPre, MegaMiniPre, hsp,
          i64w (560 : Int64) 560#32, h560L, and_self])
      dsimp only at hblkL
      have hpcL : rL.1.pc = 0x780#32 := by rw [evalMegaBlock_pc, hpc]; decide
      have hntL : rL.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpL : rL.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have h14L : getSReg rL.1 .x14 = 0#32 := by
        simp only [rL, opsL, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, hsp, i64w (560 : Int64) 560#32, hpos]
      have hspL : getSReg rL.1 .x2 = c1Sp := by
        simp only [rL, opsL, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
      have hbr := coreIoExec_branch_tgt 1 0x780 0 .x14 .x0 18 2 0x792#32 0x782#32 cert_c1TailPosBr
        (by decide) (by decide) (by decide) rL.1 im0 hpcL hntL hnpL hld
      have hcT : branchCond 0 (getSReg rL.1 .x14) (getSReg rL.1 .x0) = true := by
        rw [h14L, c1_getSReg_x0]; rfl
      have hbr' : CoreIoExec 1 [(0x780#32, .pure)] (fun c im => c = rL.1 ∧ im = im0)
          (fun c im => c = { rL.1 with pc := 0x792#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbr
      refine ⟨_, { rL.1 with pc := 0x792#32 }, im0, ?_,
        hblkL.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        rfl, hntL, hnpL, hld, by rw [getSReg_with_pc]; exact hspL, haccRd,
        c1P1TablePreserves_refl _⟩
      simp only [commProj_append,
        show commProj (evalMegaBlock opsL c0 im0 []).2.2.2 = [] from rfl,
        show commProj [(0x780#32, .pure)] = [] from rfl, List.nil_append, c1DblSeqComm]
  | succ m ih =>
    intro c0 im0 accX dbls haccL haccLt hdL hdv haccRd hpos hpc hnt hnp hld hsp
    cases dbls with
    | nil => simp at hdL
    | cons d tl =>
      have hdVal : d.valid := hdv d List.mem_cons_self
      let opsL : List (Nat × MegaMiniOp × Nat) := [(0x77c, .lw .x14 .x2 560, 4)]
      let rL := evalMegaBlock opsL c0 im0 []
      have hblkL := coreIoExec_of_megaBlock 1 1 0x77c opsL cert_c1TailPosL c0 im0 []
        hpc hnt hnp hld (by simp only [opsL, MegaBlockPre, MegaMiniPre, hsp,
          i64w (560 : Int64) 560#32, h560L, and_self])
      dsimp only at hblkL
      have hpcL : rL.1.pc = 0x780#32 := by rw [evalMegaBlock_pc, hpc]; decide
      have hntL : rL.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpL : rL.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have h14L : getSReg rL.1 .x14 = w32 (m + 1) := by
        simp only [rL, opsL, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_same _ hw14, hsp, i64w (560 : Int64) 560#32, hpos]
      have hspL : getSReg rL.1 .x2 = c1Sp := by
        simp only [rL, opsL, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
      have hbr := coreIoExec_branch_tgt 1 0x780 0 .x14 .x0 18 2 0x792#32 0x782#32 cert_c1TailPosBr
        (by decide) (by decide) (by decide) rL.1 im0 hpcL hntL hnpL hld
      have hne0 : w32 (m + 1) ≠ 0#32 := fun h => by
        have hN := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hN; omega
      have hcF : branchCond 0 (getSReg rL.1 .x14) (getSReg rL.1 .x0) = false := by
        rw [h14L, c1_getSReg_x0]; exact beq_false_of_ne hne0
      let cS0 := { rL.1 with pc := 0x782#32 }
      have hbr' : CoreIoExec 1 [(0x780#32, .pure)] (fun c im => c = rL.1 ∧ im = im0)
          (fun c im => c = cS0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hcF, cS0] using hbr
      let rS := evalMegaBlock c1TailStepOps cS0 im0 []
      have hblkS := coreIoExec_of_megaBlock 1 4 0x782 c1TailStepOps cert_c1TailStep cS0 im0 []
        rfl hntL hnpL hld (by simp only [c1TailStepOps, MegaBlockPre, MegaMiniPre, execMegaMini,
          getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cS0, hspL,
          i64w (560 : Int64) 560#32]; exact ⟨trivial, h560S, trivial, trivial, trivial⟩)
      dsimp only at hblkS
      let imS := im0.writeWord ((c1Sp + 560#32).extractLsb' 2 10) (w32 m)
      have himS : rS.2.1 = imS := by
        simp only [rS, c1TailStepOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cS0, h14L, hspL, c1_w32_add_neg1,
          i64w (560 : Int64) 560#32, imS]
      have hldS : MegaImemLoaded 1 imS := megaImemLoaded_writeWord_stack hld h560S
      have hagS : imemAgreeOutside im0 imS 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
      have hpcS : rS.1.pc = 0x78c#32 := by rw [evalMegaBlock_pc]; dsimp [cS0]; decide
      have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hntL
      have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpL
      have hspS : getSReg rS.1 .x2 = c1Sp := by
        simp only [rS, c1TailStepOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
          cS0, hspL]
      have hcmS : commProj (evalMegaBlock c1TailStepOps cS0 im0 []).2.2.2 = [.fifoPush 0 1#32] := by
        simp only [c1TailStepOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, c1_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32,
          commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
        c1_call_wait_exec 0x78c cert_c1TailWait (by decide) (by decide) rS.1 imS hpcS hntS hnpS
          hldS hspS
      let cJD := { setSReg cW .x1 0x790#32 with pc := 0x7a4#32 }
      have hjD : CoreIoExec 1 [(0x78e#32, .pure)]
          (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imS)
          (fun c im => (∃ v, c = setSReg cJD .x13 v) ∧ im = imS) := by
        apply CoreIoExec.elim_x13
        intro v
        have h1 := coreIoExec_jal_tgt 1 0x78e .x1 (relI64 0x7a4 0x78e) 2 0x7a4#32 0x790#32
          cert_c1TailDbl (by decide) (by decide) (by decide) (setSReg cW .x13 v) imS
          (by simp only [setSReg_pc, hpcW]) (by simp only [setSReg_trapped, hntW])
          (by simp only [setSReg_pendingWb, hnpW]) hldS
        exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by
          rw [h.1, c1_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
      have haccRdS : readWords imS (c1Slot 0) 8 = accX := by
        rw [readWords_eq_of_agreeOutside hagS (by decide) (by decide) (Or.inl (by decide)), haccRd]
      obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, haccRdD, hpresD⟩ :=
        c1_dbl_body_exec cJD imS 0x790#32 accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3
          d.y0 d.x3New haccL haccLt hdVal.1 hdVal.2.1 hdVal.2.2.1 hdVal.2.2.2.1 hdVal.2.2.2.2.1
          hdVal.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 haccRdS rfl
          (by simp only [cJD, setSReg_trapped, hntW]) (by simp only [cJD, setSReg_pendingWb, hnpW])
          hldS (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hspW])
          (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hjB := coreIoExec_jal_tgt 1 0x790 .x0 (relI64 0x77c 0x790) 2 0x77c#32 0x792#32
        cert_c1TailBack (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
      have hposD : imD.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 m := by
        rw [hpresD _ (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same ..
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, haccE, hpresR⟩ :=
        ih (by omega) { setSReg cD .x0 0x792#32 with pc := 0x77c#32 } imD d.x3New tl
          hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by simp at hdL; exact hdL) (fun x hx => hdv x (List.mem_cons_of_mem _ hx))
          haccRdD hposD rfl (by simp only [setSReg_trapped, hntD])
          (by simp only [setSReg_pendingWb, hnpD]) hldD
          (by rw [getSReg_with_pc]; exact hspD)
      have hblkS' : CoreIoExec 1 (evalMegaBlock c1TailStepOps cS0 im0 []).2.2.2
          (fun c im => c = cS0 ∧ im = im0) (fun c im => c = rS.1 ∧ im = imS) :=
        hblkS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himS ▸ h.2.1⟩)
      have hrun := ((((((hblkL.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
        h))).trans
        (hblkS'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        hexW).trans hjD).trans hexD).trans
        (hjB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
      refine ⟨_, cEnd, imEnd, ?_, hrun, hpcE, hntE, hnpE, hldE, hspE, haccE,
        c1P1TablePreserves_trans (c1P1TablePreserves_of_word hagS (by decide))
          (c1P1TablePreserves_trans (c1P1TablePreserves_of_dbl hpresD) hpresR)⟩
      simp only [commProj_append, show commProj (evalMegaBlock opsL c0 im0 []).2.2.2 = [] from rfl,
        show commProj [(0x780#32, .pure)] = [] from rfl, hcmS, hcmW,
        show commProj [(0x78e#32, .pure)] = [] from rfl, hcmD,
        show commProj [(0x790#32, .pure)] = [] from rfl, hcmR,
        List.nil_append, List.append_assoc, c1DblSeqComm, c1DblStepComm]

theorem c1_tail_exec (c0 : CSt) (im0 : Imem) (isInf : Bool) (curPos : Nat) (hcur : curPos ≤ 256)
    (accX : L32) (dbls : List C1DblData)
    (haccL : isInf = false → accX.length = 8 ∧ words32Nat accX < p256)
    (hdL : dbls.length = if isInf then 0 else curPos)
    (hdv : ∀ d ∈ dbls, d.valid)
    (haccRd : isInf = false → readWords im0 (c1Slot 0) 8 = accX)
    (hinfRd : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hposRd : im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 curPos)
    (hpc : c0.pc = 0x776#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = (if isInf then [] else (c1DblSeqComm accX dbls).1) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x792#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ c1P1TablePreserves im0 im1 := by
  have hw14 : isWritableSReg .x14 = true := by decide
  have h568L : isLocalWordAddr (c1Sp + 568#32) := by refine ⟨?_, ?_⟩ <;> decide
  let opsI : List (Nat × MegaMiniOp × Nat) := [(0x776, .lw .x14 .x2 568, 4)]
  let rI := evalMegaBlock opsI c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 1 1 0x776 opsI cert_c1TailInfL c0 im0 [] hpc hnt hnp hld
    (by simp only [opsI, MegaBlockPre, MegaMiniPre, hsp, i64w (568 : Int64) 568#32, h568L,
      and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0x77a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h14I : getSReg rI.1 .x14 = (if isInf then 1#32 else 0#32) := by
    simp only [rI, opsI, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, hsp, i64w (568 : Int64) 568#32, hinfRd]
  have hspI : getSReg rI.1 .x2 = c1Sp := by
    simp only [rI, opsI, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
  have hbr := coreIoExec_branch_tgt 1 0x77a 1 .x14 .x0 24 2 0x792#32 0x77c#32 cert_c1TailInfBr
    (by decide) (by decide) (by decide) rI.1 im0 hpcI hntI hnpI hld
  cases isInf with
  | true =>
    have hcT : branchCond 1 (getSReg rI.1 .x14) (getSReg rI.1 .x0) = true := by
      rw [h14I, c1_getSReg_x0]; rfl
    have hbr' : CoreIoExec 1 [(0x77a#32, .pure)] (fun c im => c = rI.1 ∧ im = im0)
        (fun c im => c = { rI.1 with pc := 0x792#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbr
    refine ⟨_, { rI.1 with pc := 0x792#32 }, im0, ?_,
      hblkI.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      rfl, hntI, hnpI, hld, by rw [getSReg_with_pc]; exact hspI, c1P1TablePreserves_refl _⟩
    simp only [commProj_append, show commProj (evalMegaBlock opsI c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x77a#32, .pure)] = [] from rfl, List.nil_append, ↓reduceIte]
  | false =>
    have hcF : branchCond 1 (getSReg rI.1 .x14) (getSReg rI.1 .x0) = false := by
      rw [h14I, c1_getSReg_x0]; rfl
    have hbr' : CoreIoExec 1 [(0x77a#32, .pure)] (fun c im => c = rI.1 ∧ im = im0)
        (fun c im => c = { rI.1 with pc := 0x77c#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcF] using hbr
    have ⟨hl, hlt⟩ := haccL rfl
    obtain ⟨trL, cL, imL, hcmL, hexL, hpcL, hntL, hnpL, hldL, hspL, _, hpresL⟩ :=
      c1_tail_loop_exec curPos hcur { rI.1 with pc := 0x77c#32 } im0 accX dbls hl hlt
        (by simpa using hdL) hdv (haccRd rfl) hposRd rfl hntI hnpI hld
        (by rw [getSReg_with_pc]; exact hspI)
    refine ⟨_, cL, imL, ?_,
      (hblkI.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexL.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
      hpcL, hntL, hnpL, hldL, hspL, hpresL⟩
    simp only [commProj_append, show commProj (evalMegaBlock opsI c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x77a#32, .pure)] = [] from rfl, hcmL, List.nil_append, Bool.false_eq_true,
      ↓reduceIte]

/-! ## 4. `.Lc1_dbl_until` (`0x6bc..0x6fe`) -/

private noncomputable def c1DblUntilCmpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6bc, .lw .x14 .x2 560, 4), (0x6c0, .lw .x13 .x2 572, 4),
   (0x6c4, .imm .srli .x13 .x13 7, 2)]
private theorem cert_c1DblUCmp : decodeMegaBlock 1 0x6bc 3 = some c1DblUntilCmpOps := by decide
private theorem cert_c1DblUBr : checkBranchAt 1 0x6c6 3 .x13 .x14 56 4 = true := by decide
private noncomputable def c1DblUntilStepOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6ca, .imm .addi .x14 .x14 (-1), 2), (0x6cc, .sw .x14 .x2 560, 4),
   (0x6d0, .imm .addi .x13 .x0 1, 2), (0x6d2, .fifoPush 0 .x13, 2)]
private theorem cert_c1DblUStep : decodeMegaBlock 1 0x6ca 4 = some c1DblUntilStepOps := by decide
private theorem cert_c1DblUWait : checkJalAt 1 0x6d4 .x1 (relI64 0x438 0x6d4) 2 = true := by decide
private theorem cert_c1DblUDbl : checkJalAt 1 0x6d6 .x1 (relI64 0x7a4 0x6d6) 2 = true := by decide
private theorem cert_c1DblUBack : checkJalAt 1 0x6d8 .x0 (relI64 0x6bc 0x6d8) 2 = true := by decide

private theorem bge_w32_small {a b : Nat} (ha : a ≤ 256) (hb : b ≤ 256) :
    branchCond 3 (w32 a) (w32 b) = decide (b ≤ a) := by
  have hia : (w32 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; omega
  have hib : (w32 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; omega
  simp only [branchCond, BitVec.slt, hia, hib]
  by_cases h : b ≤ a
  · simp [h, show ¬ ((a : Int) < (b : Int)) by omega]
  · simp [h, show (a : Int) < (b : Int) by omega]

theorem c1_dbl_until_exec (k : Nat) :
    ∀ (tgtBit : Nat) (_htgt : tgtBit ≤ 256) (_hk : tgtBit + k ≤ 256)
      (c0 : CSt) (im0 : Imem) (entry : W32) (accX : L32) (dbls : List C1DblData),
      entry.ushiftRight 7 = w32 tgtBit →
      accX.length = 8 → words32Nat accX < p256 →
      dbls.length = k → (∀ d ∈ dbls, d.valid) →
      readWords im0 (c1Slot 0) 8 = accX →
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 (tgtBit + k) →
      im0.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry →
      c0.pc = 0x6bc#32 → c0.trapped = false → c0.pendingWb = none →
      MegaImemLoaded 1 im0 → getSReg c0 .x2 = c1Sp →
      ∃ tr c1 im1,
        commProj tr = (c1DblSeqComm accX dbls).1 ∧
        CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) ∧
        c1.pc = 0x6fe#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
        getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = (c1DblSeqComm accX dbls).2 ∧
        im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 tgtBit ∧
        im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) =
          im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) ∧
        c1P1TablePreserves im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h560L : isLocalWordAddr (c1Sp + 560#32) := isMegaStackWordAddr_local h560S
  have h572L : isLocalWordAddr (c1Sp + 572#32) := by refine ⟨?_, ?_⟩ <;> decide
  induction k with
  | zero =>
    intro tgtBit htgt _ c0 im0 entry accX dbls hent _ _ hdL _ haccRd hpos hentRd hpc hnt hnp hld hsp
    cases dbls with
    | cons _ _ => simp at hdL
    | nil =>
      let rC := evalMegaBlock c1DblUntilCmpOps c0 im0 []
      have hblkC := coreIoExec_of_megaBlock 1 3 0x6bc c1DblUntilCmpOps cert_c1DblUCmp c0 im0 []
        hpc hnt hnp hld (by simp only [c1DblUntilCmpOps, MegaBlockPre, MegaMiniPre, execMegaMini,
          getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp,
          i64w (560 : Int64) 560#32, i64w (572 : Int64) 572#32, h560L, h572L, and_self])
      dsimp only at hblkC
      have hpcC : rC.1.pc = 0x6c6#32 := by rw [evalMegaBlock_pc, hpc]; decide
      have hntC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have hregC : getSReg rC.1 .x13 = w32 tgtBit ∧ getSReg rC.1 .x14 = w32 tgtBit ∧
          getSReg rC.1 .x2 = c1Sp := by
        simp only [rC, c1DblUntilCmpOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
          hsp, i64w (560 : Int64) 560#32, i64w (572 : Int64) 572#32, i64n (7 : Int64) 7,
          hpos, hentRd, Nat.add_zero, hent, and_self]
      have hbr := coreIoExec_branch_tgt 1 0x6c6 3 .x13 .x14 56 4 0x6fe#32 0x6ca#32 cert_c1DblUBr
        (by decide) (by decide) (by decide) rC.1 im0 hpcC hntC hnpC hld
      have hcT : branchCond 3 (getSReg rC.1 .x13) (getSReg rC.1 .x14) = true := by
        rw [hregC.1, hregC.2.1, bge_w32_small htgt htgt]; exact decide_eq_true (Nat.le_refl _)
      have hbr' : CoreIoExec 1 [(0x6c6#32, .pure)] (fun c im => c = rC.1 ∧ im = im0)
          (fun c im => c = { rC.1 with pc := 0x6fe#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 1 im) := by simpa [hcT] using hbr
      refine ⟨_, { rC.1 with pc := 0x6fe#32 }, im0, ?_,
        hblkC.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
        rfl, hntC, hnpC, hld, by rw [getSReg_with_pc]; exact hregC.2.2, haccRd,
        by simpa using hpos, rfl, c1P1TablePreserves_refl _⟩
      simp only [commProj_append, show commProj (evalMegaBlock c1DblUntilCmpOps c0 im0 []).2.2.2 =
        [] from rfl, show commProj [(0x6c6#32, .pure)] = [] from rfl, List.nil_append, c1DblSeqComm]
  | succ m ih =>
    intro tgtBit htgt hk c0 im0 entry accX dbls hent haccL haccLt hdL hdv haccRd hpos hentRd
      hpc hnt hnp hld hsp
    cases dbls with
    | nil => simp at hdL
    | cons d tl =>
      have hdVal : d.valid := hdv d List.mem_cons_self
      let rC := evalMegaBlock c1DblUntilCmpOps c0 im0 []
      have hblkC := coreIoExec_of_megaBlock 1 3 0x6bc c1DblUntilCmpOps cert_c1DblUCmp c0 im0 []
        hpc hnt hnp hld (by simp only [c1DblUntilCmpOps, MegaBlockPre, MegaMiniPre, execMegaMini,
          getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp,
          i64w (560 : Int64) 560#32, i64w (572 : Int64) 572#32, h560L, h572L, and_self])
      dsimp only at hblkC
      have hpcC : rC.1.pc = 0x6c6#32 := by rw [evalMegaBlock_pc, hpc]; decide
      have hntC : rC.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
      have hnpC : rC.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
      have hregC : getSReg rC.1 .x13 = w32 tgtBit ∧
          getSReg rC.1 .x14 = w32 (tgtBit + m + 1) ∧ getSReg rC.1 .x2 = c1Sp := by
        simp only [rC, c1DblUntilCmpOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
          hsp, i64w (560 : Int64) 560#32, i64w (572 : Int64) 572#32, i64n (7 : Int64) 7,
          hpos, hentRd, hent, Nat.add_assoc, and_self]
      have hbr := coreIoExec_branch_tgt 1 0x6c6 3 .x13 .x14 56 4 0x6fe#32 0x6ca#32 cert_c1DblUBr
        (by decide) (by decide) (by decide) rC.1 im0 hpcC hntC hnpC hld
      have hcF : branchCond 3 (getSReg rC.1 .x13) (getSReg rC.1 .x14) = false := by
        rw [hregC.1, hregC.2.1, bge_w32_small htgt (by omega)]
        exact decide_eq_false (by omega)
      let cS0 := { rC.1 with pc := 0x6ca#32 }
      have hbr' : CoreIoExec 1 [(0x6c6#32, .pure)] (fun c im => c = rC.1 ∧ im = im0)
          (fun c im => c = cS0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 1 im) := by simpa [hcF, cS0] using hbr
      let rS := evalMegaBlock c1DblUntilStepOps cS0 im0 []
      have hblkS := coreIoExec_of_megaBlock 1 4 0x6ca c1DblUntilStepOps cert_c1DblUStep cS0 im0 []
        rfl hntC hnpC hld (by simp only [c1DblUntilStepOps, MegaBlockPre, MegaMiniPre, execMegaMini,
          getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cS0, hregC.2.2,
          i64w (560 : Int64) 560#32]; exact ⟨trivial, h560S, trivial, trivial, trivial⟩)
      dsimp only at hblkS
      let imS := im0.writeWord ((c1Sp + 560#32).extractLsb' 2 10) (w32 (tgtBit + m))
      have himS : rS.2.1 = imS := by
        simp only [rS, c1DblUntilStepOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, cS0,
          hregC.2.1, hregC.2.2, c1_w32_add_neg1, i64w (560 : Int64) 560#32, imS]
      have hldS : MegaImemLoaded 1 imS := megaImemLoaded_writeWord_stack hld h560S
      have hagS : imemAgreeOutside im0 imS 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
      have hpcS : rS.1.pc = 0x6d4#32 := by rw [evalMegaBlock_pc]; dsimp [cS0]; decide
      have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hntC
      have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpC
      have hspS : getSReg rS.1 .x2 = c1Sp := by
        simp only [rS, c1DblUntilStepOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte,
          cS0, hregC.2.2]
      have hcmS : commProj (evalMegaBlock c1DblUntilStepOps cS0 im0 []).2.2.2 =
          [.fifoPush 0 1#32] := by
        simp only [c1DblUntilStepOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
          getSReg_setSReg_same _ hw13, c1_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32,
          commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
        c1_call_wait_exec 0x6d4 cert_c1DblUWait (by decide) (by decide) rS.1 imS hpcS hntS hnpS
          hldS hspS
      let cJD := { setSReg cW .x1 0x6d8#32 with pc := 0x7a4#32 }
      have hjD : CoreIoExec 1 [(0x6d6#32, .pure)]
          (fun c im => (∃ v, c = setSReg cW .x13 v) ∧ im = imS)
          (fun c im => (∃ v, c = setSReg cJD .x13 v) ∧ im = imS) := by
        apply CoreIoExec.elim_x13
        intro v
        have h1 := coreIoExec_jal_tgt 1 0x6d6 .x1 (relI64 0x7a4 0x6d6) 2 0x7a4#32 0x6d8#32
          cert_c1DblUDbl (by decide) (by decide) (by decide) (setSReg cW .x13 v) imS
          (by simp only [setSReg_pc, hpcW]) (by simp only [setSReg_trapped, hntW])
          (by simp only [setSReg_pendingWb, hnpW]) hldS
        exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by
          rw [h.1, c1_setSReg_x13_comm _ _ _ _ (by decide), setSReg_with_pc]⟩, h.2.1⟩)
      have haccRdS : readWords imS (c1Slot 0) 8 = accX := by
        rw [readWords_eq_of_agreeOutside hagS (by decide) (by decide) (Or.inl (by decide)), haccRd]
      obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, haccRdD, hpresD⟩ :=
        c1_dbl_body_exec cJD imS 0x6d8#32 accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3
          d.y0 d.x3New haccL haccLt hdVal.1 hdVal.2.1 hdVal.2.2.1 hdVal.2.2.2.1 hdVal.2.2.2.2.1
          hdVal.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.1
          hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 haccRdS rfl
          (by simp only [cJD, setSReg_trapped, hntW]) (by simp only [cJD, setSReg_pendingWb, hnpW])
          hldS (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
            ↓reduceIte, hspW])
          (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      have hjB := coreIoExec_jal_tgt 1 0x6d8 .x0 (relI64 0x6bc 0x6d8) 2 0x6bc#32 0x6da#32
        cert_c1DblUBack (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
      have hposD : imD.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 (tgtBit + m) := by
        rw [hpresD _ (by decide) (by decide)]
        exact WordMem.readWord_writeWord_same ..
      have hentD : imD.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry := by
        rw [hpresD _ (by decide) (by decide), hagS _ (Or.inr (by decide)), hentRd]
      have hinfD : imD.readWord ((c1Sp + 568#32).extractLsb' 2 10) =
          im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) := by
        rw [hpresD _ (by decide) (by decide), hagS _ (Or.inr (by decide))]
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE, hinfE,
          hpresR⟩ :=
        ih tgtBit htgt (by omega) { setSReg cD .x0 0x6da#32 with pc := 0x6bc#32 } imD entry
          d.x3New tl hent hdVal.2.2.2.2.2.2.2.2.2.2.2.2.1 hdVal.2.2.2.2.2.2.2.2.2.2.2.2.2
          (by simp at hdL; exact hdL) (fun x hx => hdv x (List.mem_cons_of_mem _ hx))
          haccRdD hposD hentD rfl (by simp only [setSReg_trapped, hntD])
          (by simp only [setSReg_pendingWb, hnpD]) hldD
          (by rw [getSReg_with_pc]; exact hspD)
      have hblkS' : CoreIoExec 1 (evalMegaBlock c1DblUntilStepOps cS0 im0 []).2.2.2
          (fun c im => c = cS0 ∧ im = im0) (fun c im => c = rS.1 ∧ im = imS) :=
        hblkS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himS ▸ h.2.1⟩)
      have hrun := ((((((hblkC.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h =>
        h))).trans
        (hblkS'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        hexW).trans hjD).trans hexD).trans
        (hjB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
        (hexR.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
      refine ⟨_, cEnd, imEnd, ?_, hrun, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE,
        hinfE.trans hinfD,
        c1P1TablePreserves_trans (c1P1TablePreserves_of_word hagS (by decide))
          (c1P1TablePreserves_trans (c1P1TablePreserves_of_dbl hpresD) hpresR)⟩
      simp only [commProj_append, show commProj (evalMegaBlock c1DblUntilCmpOps c0 im0 []).2.2.2 =
        [] from rfl, show commProj [(0x6c6#32, .pure)] = [] from rfl, hcmS, hcmW,
        show commProj [(0x6d6#32, .pure)] = [] from rfl, hcmD,
        show commProj [(0x6d8#32, .pure)] = [] from rfl, hcmR,
        List.nil_append, List.append_assoc, c1DblSeqComm, c1DblStepComm]

/-! ## 5. `.Lc1_do_load` (`0x6da..0x652`) -/

private noncomputable def c1LoadPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6da, .sw .x13 .x2 560, 4), (0x6de, .sw .x0 .x2 568, 4),
   (0x6e2, .lw .x11 .x2 572, 4), (0x6e6, .imm .andi .x11 .x11 63, 4),
   (0x6ea, .imm .slli .x11 .x11 2, 2), (0x6ec, .imm .ori .x11 .x11 3, 4),
   (0x6f0, .fifoPush 0 .x11, 2)]

private theorem cert_c1LoadPre : decodeMegaBlock 1 0x6da 7 = some c1LoadPreOps := by decide
private theorem cert_c1LoadGetX : checkJalAt 1 0x6f2 .x1 (relI64 0x4c8 0x6f2) 2 = true := by decide
private theorem cert_c1LoadCpA :
    decodeMegaBlock 1 0x6f4 1 = some [(0x6f4, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1LoadCpJ : checkJalAt 1 0x6f6 .x1 (relI64 0x4b8 0x6f6) 2 = true := by decide
private theorem cert_c1LoadPsA :
    decodeMegaBlock 1 0x6f8 1 = some [(0x6f8, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1LoadPsJ : checkJalAt 1 0x6fa .x1 (relI64 0x494 0x6fa) 2 = true := by decide
private theorem cert_c1LoadBack : checkJalAt 1 0x6fc .x0 (relI64 0x652 0x6fc) 2 = true := by decide

theorem c1_do_load_exec (c0 : CSt) (im0 : Imem) (tblXQ : Fin 4 → L32)
    (entry : W32) (tgtBit : Nat)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (hidx : (entry &&& 31#32).toNat < 20)
    (hentRd : im0.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry)
    (hpc : c0.pc = 0x6da#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (h13 : getSReg c0 .x13 = w32 tgtBit) :
    let x2 := c1XTableWord tblXQ (entry &&& 31#32).toNat hidx
    ∃ tr c1 im1,
      commProj tr = c1LoadBodyComm entry x2 ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x652#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = x2 ∧
      im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) = w32 tgtBit ∧
      im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32 ∧
      c1P1TablePreserves im0 im1 := by
  dsimp only
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have h560S : isMegaStackWordAddr 1 (c1Sp + 560#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h568S : isMegaStackWordAddr 1 (c1Sp + 568#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h572L : isLocalWordAddr (c1Sp + 572#32) := by refine ⟨?_, ?_⟩ <;> decide
  let r0 := evalMegaBlock c1LoadPreOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 1 7 0x6da c1LoadPreOps cert_c1LoadPre c0 im0 []
    hpc hnt hnp hld (by simp only [c1LoadPreOps, MegaBlockPre, MegaMiniPre, execMegaMini,
      getSReg_with_pc, hsp, i64w (560 : Int64) 560#32, i64w (568 : Int64) 568#32,
      i64w (572 : Int64) 572#32, h560S, h568S, h572L, and_self])
  dsimp only at hblk0
  let im0a := im0.writeWord ((c1Sp + 560#32).extractLsb' 2 10) (w32 tgtBit)
  let im1 := im0a.writeWord ((c1Sp + 568#32).extractLsb' 2 10) 0#32
  have him1 : r0.2.1 = im1 := by
    simp only [r0, c1LoadPreOps, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, h13,
      c1_getSReg_x0, i64w (560 : Int64) 560#32, i64w (568 : Int64) 568#32, im1, im0a]
  have hld1 : MegaImemLoaded 1 im1 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld h560S) h568S
  have hag0a : imemAgreeOutside im0 im0a 1020 1021 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 560#32) (by decide) (by decide) (by decide)
  have hag1 : imemAgreeOutside im0a im1 1022 1023 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 568#32) (by decide) (by decide) (by decide)
  have hpres1 : c1P1TablePreserves im0 im1 :=
    c1P1TablePreserves_trans (c1P1TablePreserves_of_word hag0a (by decide))
      (c1P1TablePreserves_of_word hag1 (by decide))
  have hpc0 : r0.1.pc = 0x6f2#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 3#32
  have hent1 : im1.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry :=
    (hpres1 _ (Or.inr (Or.inr (Or.inr (by decide))))).trans hentRd
  have h11_0 : getSReg r0.1 .x11 = cmd := by
    simp only [r0, c1LoadPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw11, hsp, h13, c1_getSReg_x0,
      i64w (560 : Int64) 560#32, i64w (568 : Int64) 568#32, i64w (572 : Int64) 572#32,
      i64w (63 : Int64) 63#32, i64n (2 : Int64) 2, i64w (3 : Int64) 3#32]
    change (((im1.readWord ((c1Sp + 572#32).extractLsb' 2 10) &&& 0x3f#32) <<< 2) ||| 3#32) = cmd
    rw [hent1]
  have hsp0 : getSReg r0.1 .x2 = c1Sp := by
    simp only [r0, c1LoadPreOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hsp]
  have hcm0 : commProj (evalMegaBlock c1LoadPreOps c0 im0 []).2.2.2 = [.fifoPush 0 cmd] := by
    simp only [c1LoadPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw11, hsp, h13, c1_getSReg_x0,
      i64w (560 : Int64) 560#32, i64w (568 : Int64) 568#32, i64w (572 : Int64) 572#32,
      i64w (63 : Int64) 63#32, i64n (2 : Int64) 2, i64w (3 : Int64) 3#32,
      commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte]
    change [BioIoOp.fifoPush 0 (((im1.readWord ((c1Sp +
      572#32).extractLsb' 2 10) &&& 0x3f#32) <<< 2) |||
      3#32)] = [BioIoOp.fifoPush 0 cmd]
    rw [hent1]
  have hcmdIdx : (cmd.ushiftRight 2) &&& 31#32 = entry &&& 31#32 :=
    c1_cmd_idx entry 3#32 (Or.inr rfl)
  have hjG := coreIoExec_jal_tgt 1 0x6f2 .x1 (relI64 0x4c8 0x6f2) 2 0x4c8#32 0x6f4#32
    cert_c1LoadGetX (by decide) (by decide) (by decide) r0.1 im1 hpc0 hnt0 hnp0 hld1
  let cJG := { setSReg r0.1 .x1 0x6f4#32 with pc := 0x4c8#32 }
  obtain ⟨trG, cG, hcmG, hexG, hpcG, hntG, hnpG, h11G, hspG, _⟩ :=
    c1_get_x_ptr_exec cJG im1 cmd 0x6f4#32 (by rw [hcmdIdx]; exact hidx) rfl
      (by simp only [cJG, setSReg_trapped, hnt0]) (by simp only [cJG, setSReg_pendingWb, hnp0]) hld1
      (by simp only [cJG, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hsp0])
      (by simp only [cJG, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJG, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h11_0])
  rw [hcmdIdx] at h11G
  let idx := (entry &&& 31#32).toNat
  let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
  let x2 := c1XTableWord tblXQ idx hidx
  have htbl1 : ∀ j : Fin 4, readWords im1 (c1Slot (5 + j.val)) 8 = tblXQ j :=
    c1_tblXQ_read_of_pres hpres1 htbl
  obtain ⟨hxRd1, hx4, hxHi⟩ := c1_xPtr_read hld1 htbl1 idx hidx
  have hx2L : x2.length = 8 := by dsimp only [x2]; rw [← hxRd1, readWords_length]
  let opsCpA : List (Nat × MegaMiniOp × Nat) := [(0x6f4, .bin .add .x10 .x0 .x2, 2)]
  let rCpA := evalMegaBlock opsCpA cG im1 []
  have hblkCpA := coreIoExec_of_megaBlock 1 1 0x6f4 opsCpA cert_c1LoadCpA cG im1 []
    hpcG hntG hnpG hld1 (by simp only [opsCpA, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkCpA
  have hpcCpA : rCpA.1.pc = 0x6f6#32 := by rw [evalMegaBlock_pc, hpcG]; decide
  have hntCpA : rCpA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntG
  have hnpCpA : rCpA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpG
  have hregCpA : getSReg rCpA.1 .x10 = c1Slot 0 ∧ getSReg rCpA.1 .x11 = xPtr ∧
      getSReg rCpA.1 .x2 = c1Sp := by
    have hsp0' : (0#32 : W32) + c1Sp = c1Slot 0 := by decide
    simp only [rCpA, opsCpA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, c1_getSReg_x0, hspG, h11G, hsp0',
      xPtr, idx, and_self]
  have hjCp := coreIoExec_jal_tgt 1 0x6f6 .x1 (relI64 0x4b8 0x6f6) 2 0x4b8#32 0x6f8#32
    cert_c1LoadCpJ (by decide) (by decide) (by decide) rCpA.1 im1 hpcCpA hntCpA hnpCpA hld1
  let cJCp := { setSReg rCpA.1 .x1 0x6f8#32 with pc := 0x4b8#32 }
  obtain ⟨trCp, cCp, im2, hcmCp, hexCp, hpcCp, hntCp, hnpCp, hld2, hag2, hxRd2, hfrCp⟩ :=
    c1_copy8_exec cJCp im1 (c1Slot 0) xPtr 0x6f8#32 x2 hx2L rfl
      (by simp only [cJCp, setSReg_trapped, hntCpA])
      (by simp only [cJCp, setSReg_pendingWb, hnpCpA]) hld1
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregCpA.1])
      (by simp only [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregCpA.2.1]) hx4 hxHi hxRd1 (by decide) (by decide) (by decide) (c1_xPtr_disj0 idx hidx)
  have hspCp : getSReg cCp .x2 = c1Sp := by
    rw [hfrCp .x2 (by decide) (by decide) (by decide) (by decide)]
    simp only [cJCp, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hregCpA.2.2]
  let opsPsA : List (Nat × MegaMiniOp × Nat) := [(0x6f8, .bin .add .x10 .x0 .x2, 2)]
  let rPsA := evalMegaBlock opsPsA cCp im2 []
  have hblkPsA := coreIoExec_of_megaBlock 1 1 0x6f8 opsPsA cert_c1LoadPsA cCp im2 []
    hpcCp hntCp hnpCp hld2 (by simp only [opsPsA, MegaBlockPre, MegaMiniPre, and_self])
  dsimp only at hblkPsA
  have hpcPsA : rPsA.1.pc = 0x6fa#32 := by rw [evalMegaBlock_pc, hpcCp]; decide
  have hntPsA : rPsA.1.trapped = false := (evalMegaBlock_trapped ..).trans hntCp
  have hnpPsA : rPsA.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpCp
  have hregPsA : getSReg rPsA.1 .x10 = c1Slot 0 ∧ getSReg rPsA.1 .x2 = c1Sp := by
    have hsp0' : (0#32 : W32) + c1Sp = c1Slot 0 := by decide
    simp only [rPsA, opsPsA, evalMegaBlock, execMegaMini, evalMegaBinOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte, c1_getSReg_x0, hspCp, hsp0', and_self]
  have hjPs := coreIoExec_jal_tgt 1 0x6fa .x1 (relI64 0x494 0x6fa) 2 0x494#32 0x6fc#32
    cert_c1LoadPsJ (by decide) (by decide) (by decide) rPsA.1 im2 hpcPsA hntPsA hnpPsA hld2
  let cJPs := { setSReg rPsA.1 .x1 0x6fc#32 with pc := 0x494#32 }
  obtain ⟨trPs, cPs, hcmPs, hexPs, hpcPs, hntPs, hnpPs, hfrPs⟩ :=
    c1_push8_x16_exec cJPs im2 (c1Slot 0) 0x6fc#32 x2 hx2L rfl
      (by simp only [cJPs, setSReg_trapped, hntPsA])
      (by simp only [cJPs, setSReg_pendingWb, hnpPsA]) hld2
      (by simp only [cJPs, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJPs, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregPsA.1]) (by decide) (by decide) hxRd2
  have hspPs : getSReg cPs .x2 = c1Sp := by
    rw [hfrPs .x2 (by decide)]
    simp only [cJPs, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
      hregPsA.2]
  have hjBk := coreIoExec_jal_tgt 1 0x6fc .x0 (relI64 0x652 0x6fc) 2 0x652#32 0x6fe#32
    cert_c1LoadBack (by decide) (by decide) (by decide) cPs im2 hpcPs hntPs hnpPs hld2
  have hblk0' : CoreIoExec 1 (evalMegaBlock c1LoadPreOps c0 im0 []).2.2.2
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = r0.1 ∧ im = im1) :=
    hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, him1 ▸ h.2.1⟩)
  have hrun := (((((((hblk0'.trans hjG).trans
    (hexG.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkCpA.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hjCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexCp.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    ((hblkPsA.trans (hjPs.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexPs.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hjBk.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { setSReg cPs .x0 0x6fe#32 with pc := 0x652#32 }, im2, ?_, hrun, rfl,
    by simp only [setSReg_trapped, hntPs], by simp only [setSReg_pendingWb, hnpPs], hld2,
    by rw [getSReg_with_pc]; exact hspPs, hxRd2, ?_, ?_,
    c1P1TablePreserves_trans hpres1 (c1P1TablePreserves_of_agree_lo hag2 (by decide))⟩
  · simp only [commProj_append, hcm0, show commProj [(0x6f2#32, .pure)] = [] from rfl, hcmG,
      show commProj (evalMegaBlock opsCpA cG im1 []).2.2.2 = [] from rfl,
      show commProj [(0x6f6#32, .pure)] = [] from rfl, hcmCp,
      show commProj (evalMegaBlock opsPsA cCp im2 []).2.2.2 = [] from rfl,
      show commProj [(0x6fa#32, .pure)] = [] from rfl, hcmPs,
      show commProj [(0x6fc#32, .pure)] = [] from rfl,
      List.nil_append, List.append_nil, List.append_assoc, c1LoadBodyComm, cmd, x2]
    rfl
  · rw [hag2 _ (Or.inr (by decide)), hag1 _ (Or.inl (by decide))]
    exact WordMem.readWord_writeWord_same ..
  · rw [hag2 _ (Or.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..

/-! ## 6. `.Lc1_do_madd` (`0x6fe..0x652`) -/

private noncomputable def c1MaddPreOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x6fe, .lw .x11 .x2 572, 4), (0x702, .imm .andi .x11 .x11 63, 4),
   (0x706, .imm .slli .x11 .x11 2, 2), (0x708, .imm .ori .x11 .x11 2, 4),
   (0x70c, .fifoPush 0 .x11, 2)]
private noncomputable def c1MaddW2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0x720, .lw .x11 .x2 544, 4), (0x724, .lwFifo 0 .x11 0, 4),
   (0x728, .lwFifo 0 .x11 4, 4), (0x72c, .lwFifo 0 .x11 8, 4),
   (0x730, .imm .addi .x12 .x2 32, 2)]
private noncomputable def c1MaddStatOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x73a, .fifoPop .x13 0, 2), (0x73c, .imm .addi .x14 .x0 1, 2)]
private noncomputable def c1MaddInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0x76c, .imm .addi .x13 .x0 1, 2), (0x76e, .sw .x13 .x2 568, 4)]

private theorem cert_c1MP : decodeMegaBlock 1 0x6fe 5 = some c1MaddPreOps := by decide
private theorem cert_c1MGX : checkJalAt 1 0x70e .x1 (relI64 0x4c8 0x70e) 2 = true := by decide
private theorem cert_c1MSv :
    decodeMegaBlock 1 0x710 1 = some [(0x710, .sw .x11 .x2 544, 4)] := by decide
private theorem cert_c1MW1W : checkJalAt 1 0x714 .x1 (relI64 0x438 0x714) 2 = true := by decide
private theorem cert_c1MW1M : checkJalAt 1 0x716 .x1 (relI64 0x218 0x716) 2 = true := by decide
private theorem cert_c1MW2W : checkJalAt 1 0x718 .x1 (relI64 0x438 0x718) 2 = true := by decide
private theorem cert_c1MW2S :
    decodeMegaBlock 1 0x71a 1 = some [(0x71a, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW2P : checkJalAt 1 0x71c .x1 (relI64 0x470 0x71c) 2 = true := by decide
private theorem cert_c1MW2A : checkJalAt 1 0x71e .x1 (relI64 0x444 0x71e) 2 = true := by decide
private theorem cert_c1MW2B : decodeMegaBlock 1 0x720 5 = some c1MaddW2Ops := by decide
private theorem cert_c1MW2ND : checkJalAt 1 0x732 .x1 (relI64 0x254 0x732) 2 = true := by decide
private theorem cert_c1MW3W : checkJalAt 1 0x734 .x1 (relI64 0x438 0x734) 2 = true := by decide
private theorem cert_c1MW3M : checkJalAt 1 0x736 .x1 (relI64 0x218 0x736) 2 = true := by decide
private theorem cert_c1MStW : checkJalAt 1 0x738 .x1 (relI64 0x438 0x738) 2 = true := by decide
private theorem cert_c1MStPop : decodeMegaBlock 1 0x73a 2 = some c1MaddStatOps := by decide
private theorem cert_c1MBrDbl : checkBranchAt 1 0x73e 0 .x13 .x14 42 4 = true := by decide
private theorem cert_c1MBrInf : checkBranchAt 1 0x742 1 .x13 .x0 42 2 = true := by decide
private theorem cert_c1MW4M : checkJalAt 1 0x744 .x1 (relI64 0x218 0x744) 2 = true := by decide
private theorem cert_c1MW5W : checkJalAt 1 0x746 .x1 (relI64 0x438 0x746) 2 = true := by decide
private theorem cert_c1MW5M : checkJalAt 1 0x748 .x1 (relI64 0x218 0x748) 2 = true := by decide
private theorem cert_c1MW5P19S :
    decodeMegaBlock 1 0x74a 1 = some [(0x74a, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW5P19J : checkJalAt 1 0x74c .x1 (relI64 0x44c 0x74c) 2 = true := by decide
private theorem cert_c1MW5PsS :
    decodeMegaBlock 1 0x74e 1 = some [(0x74e, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW5PsJ : checkJalAt 1 0x750 .x1 (relI64 0x494 0x750) 2 = true := by decide
private theorem cert_c1MW6W : checkJalAt 1 0x752 .x1 (relI64 0x438 0x752) 2 = true := by decide
private theorem cert_c1MW6M : checkJalAt 1 0x754 .x1 (relI64 0x218 0x754) 2 = true := by decide
private theorem cert_c1MW6P19S :
    decodeMegaBlock 1 0x756 1 = some [(0x756, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW6P19J : checkJalAt 1 0x758 .x1 (relI64 0x44c 0x758) 2 = true := by decide
private theorem cert_c1MW6PsS :
    decodeMegaBlock 1 0x75a 1 = some [(0x75a, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_c1MW6PsJ : checkJalAt 1 0x75c .x1 (relI64 0x494 0x75c) 2 = true := by decide
private theorem cert_c1MFinW : checkJalAt 1 0x75e .x1 (relI64 0x438 0x75e) 2 = true := by decide
private theorem cert_c1MFinS :
    decodeMegaBlock 1 0x760 1 = some [(0x760, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_c1MFinP : checkJalAt 1 0x762 .x1 (relI64 0x470 0x762) 2 = true := by decide
private theorem cert_c1MFinA : checkJalAt 1 0x764 .x1 (relI64 0x444 0x764) 2 = true := by decide
private theorem cert_c1MCBk : checkJalAt 1 0x766 .x0 (relI64 0x652 0x766) 2 = true := by decide
private theorem cert_c1MDblJ : checkJalAt 1 0x768 .x1 (relI64 0x7a4 0x768) 2 = true := by decide
private theorem cert_c1MDblBk : checkJalAt 1 0x76a .x0 (relI64 0x652 0x76a) 2 = true := by decide
private theorem cert_c1MInfB : decodeMegaBlock 1 0x76c 2 = some c1MaddInfOps := by decide
private theorem cert_c1MInfA : checkJalAt 1 0x772 .x1 (relI64 0x444 0x772) 2 = true := by decide
private theorem cert_c1MInfBk : checkJalAt 1 0x774 .x0 (relI64 0x652 0x774) 2 = true := by decide

private theorem c1_madd_status_exec (c0 : CSt) (im0 : Imem) (accX : L32) (resp : C1MaddResp)
    (haccL : accX.length = 8) (haccLt : words32Nat accX < p256) (hrv : resp.valid)
    (haccRd : readWords im0 (c1Slot 0) 8 = accX)
    (hinf0 : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32)
    (hpc : c0.pc = 0x73a#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    let (comm, acc1, isInf1) := c1MaddRespSpec accX resp
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x652#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = acc1 ∧
      im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) ∧
      im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = (if isInf1 then 1#32 else 0#32) ∧
      c1P1TablePreserves im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h568S : isMegaStackWordAddr 1 (c1Sp + 568#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let cSt (stW : W32) : CSt :=
    { setSReg (setSReg c0 .x13 stW) .x14 1#32 with pc := 0x73e#32 }
  have hpop : ∀ (stW : W32),
      CoreIoExec 1 [(0x73a#32, .fifoPop 0 stW), (0x73c#32, .pure)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = cSt stW ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      (cSt stW).pc = 0x73e#32 ∧ (cSt stW).trapped = false ∧ (cSt stW).pendingWb = none ∧
      getSReg (cSt stW) .x13 = stW ∧ getSReg (cSt stW) .x14 = 1#32 ∧
      getSReg (cSt stW) .x2 = c1Sp := by
    intro stW
    have hex : CoreIoExec 1 [(0x73a#32, .fifoPop 0 stW), (0x73c#32, .pure)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = cSt stW ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by
      apply CoreIoExec.elim_x13
      intro v
      have h1 := coreIoExec_of_megaBlock 1 2 0x73a c1MaddStatOps cert_c1MStPop
        (setSReg c0 .x13 v) im0 [stW] (by simp only [setSReg_pc, hpc])
        (by simp only [setSReg_trapped, hnt]) (by simp only [setSReg_pendingWb, hnp]) hld
        (by simp only [c1MaddStatOps, MegaBlockPre, MegaMiniPre, List.cons_ne_nil,
          not_false_eq_true, ne_eq, and_self])
      dsimp only [c1MaddStatOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        List.headD_cons] at h1
      have hpc1 : (setSReg c0 .x13 v).pc + 2#32 + 2#32 = 0x73e#32 := by
        rw [setSReg_pc, hpc]; decide
      have h1_eq : { setSReg { setSReg (setSReg c0 .x13 v) .x13 stW with
          pc := (setSReg c0 .x13 v).pc + 2#32 } .x14
            (getSReg { setSReg (setSReg c0 .x13 v) .x13 stW with
              pc := (setSReg c0 .x13 v).pc + 2#32 } .x0 +
              (1 : Int64).toBitVec.setWidth 32) with
          pc := (setSReg c0 .x13 v).pc + 2#32 + 2#32 } = cSt stW := by
        rw [c1_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32, hpc1,
          setSReg_with_pc, with_pc_with_pc, c1_setSReg_x13_overwrite, ← setSReg_with_pc]
      rw [h1_eq] at h1
      exact h1
    refine ⟨hex, rfl, by simp only [cSt, setSReg_trapped, hnt],
      by simp only [cSt, setSReg_pendingWb, hnp],
      by simp only [cSt, getSReg_with_pc, getSReg_setSReg_ite _ hw14, getSReg_setSReg_same _ hw13,
        reduceCtorEq, ↓reduceIte],
      by simp only [cSt, getSReg_with_pc, getSReg_setSReg_same _ hw14],
      by simp only [cSt, getSReg_with_pc, getSReg_setSReg_ite _ hw14, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hsp]⟩
  cases resp with
  | dbl d =>
    dsimp only [c1MaddRespSpec]
    obtain ⟨hexP, hpcP, hntP, hnpP, h13P, h14P, hspP⟩ := hpop 1#32
    have hbr := coreIoExec_branch_tgt 1 0x73e 0 .x13 .x14 42 4 0x768#32 0x742#32 cert_c1MBrDbl
      (by decide) (by decide) (by decide) (cSt 1#32) im0 hpcP hntP hnpP hld
    have hcT : branchCond 0 (getSReg (cSt 1#32) .x13) (getSReg (cSt 1#32) .x14) = true := by
      rw [h13P, h14P]; rfl
    let cD0 := { cSt 1#32 with pc := 0x768#32 }
    have hbr' : CoreIoExec 1 [(0x73e#32, .pure)] (fun c im => c = cSt 1#32 ∧ im = im0)
        (fun c im => c = cD0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hcT, cD0] using hbr
    have hjD := coreIoExec_jal_tgt 1 0x768 .x1 (relI64 0x7a4 0x768) 2 0x7a4#32 0x76a#32
      cert_c1MDblJ (by decide) (by decide) (by decide) cD0 im0 rfl hntP hnpP hld
    let cJD := { setSReg cD0 .x1 0x76a#32 with pc := 0x7a4#32 }
    obtain ⟨trD, cD, imD, hcmD, hexD, hpcD, hntD, hnpD, hldD, hspD, haccD, hpresD⟩ :=
      c1_dbl_body_exec cJD im0 0x76a#32 accX d.w1aHi d.w1b d.z2 d.xPlusZ2 d.y1 d.w3Res d.x3
        d.y0 d.x3New haccL haccLt hrv.1 hrv.2.1 hrv.2.2.1 hrv.2.2.2.1 hrv.2.2.2.2.1
        hrv.2.2.2.2.2.1 hrv.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.2.1
        hrv.2.2.2.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.2.2.2.1 hrv.2.2.2.2.2.2.2.2.2.2.2.1
        hrv.2.2.2.2.2.2.2.2.2.2.2.2.1 haccRd rfl
        (by simp only [cJD, cD0, setSReg_trapped, hntP])
        (by simp only [cJD, cD0, setSReg_pendingWb, hnpP]) hld
        (by simp only [cJD, cD0, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
          ↓reduceIte, hspP])
        (by simp only [cJD, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have hjB := coreIoExec_jal_tgt 1 0x76a .x0 (relI64 0x652 0x76a) 2 0x652#32 0x76c#32
      cert_c1MDblBk (by decide) (by decide) (by decide) cD imD hpcD hntD hnpD hldD
    have hrun := (((hexP.trans (hbr'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjD.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexD.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))).trans
      (hjB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { setSReg cD .x0 0x76c#32 with pc := 0x652#32 }, imD, ?_, hrun, rfl,
      by simp only [setSReg_trapped, hntD], by simp only [setSReg_pendingWb, hnpD], hldD,
      by rw [getSReg_with_pc]; exact hspD, haccD, hpresD _ (by decide) (by decide),
      by rw [hpresD _ (by decide) (by decide), hinf0]; rfl, c1P1TablePreserves_of_dbl hpresD⟩
    simp only [commProj_append, hcmD,
      show commProj [(0x73a#32, .fifoPop 0 1#32), (0x73c#32, .pure)] = [.fifoPop 0 1#32] from rfl,
      show commProj [(0x73e#32, .pure)] = [] from rfl,
      show commProj [(0x768#32, .pure)] = [] from rfl,
      show commProj [(0x76a#32, .pure)] = [] from rfl, List.append_nil]
  | inf =>
    dsimp only [c1MaddRespSpec]
    obtain ⟨hexP, hpcP, hntP, hnpP, h13P, h14P, hspP⟩ := hpop 2#32
    have hbr1 := coreIoExec_branch_tgt 1 0x73e 0 .x13 .x14 42 4 0x768#32 0x742#32 cert_c1MBrDbl
      (by decide) (by decide) (by decide) (cSt 2#32) im0 hpcP hntP hnpP hld
    have hc1F : branchCond 0 (getSReg (cSt 2#32) .x13) (getSReg (cSt 2#32) .x14) = false := by
      rw [h13P, h14P]; rfl
    let cB2 := { cSt 2#32 with pc := 0x742#32 }
    have hbr1' : CoreIoExec 1 [(0x73e#32, .pure)] (fun c im => c = cSt 2#32 ∧ im = im0)
        (fun c im => c = cB2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1F, cB2] using hbr1
    have hbr2 := coreIoExec_branch_tgt 1 0x742 1 .x13 .x0 42 2 0x76c#32 0x744#32 cert_c1MBrInf
      (by decide) (by decide) (by decide) cB2 im0 rfl hntP hnpP hld
    have hc2T : branchCond 1 (getSReg cB2 .x13) (getSReg cB2 .x0) = true := by
      rw [getSReg_with_pc, h13P, c1_getSReg_x0]; rfl
    let cI0 := { cB2 with pc := 0x76c#32 }
    have hbr2' : CoreIoExec 1 [(0x742#32, .pure)] (fun c im => c = cB2 ∧ im = im0)
        (fun c im => c = cI0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc2T, cI0] using hbr2
    let rI := evalMegaBlock c1MaddInfOps cI0 im0 []
    have hblkI := coreIoExec_of_megaBlock 1 2 0x76c c1MaddInfOps cert_c1MInfB cI0 im0 []
      rfl hntP hnpP hld (by simp only [c1MaddInfOps, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, cI0, cB2, hspP,
        i64w (568 : Int64) 568#32]; exact ⟨trivial, h568S, trivial⟩)
    dsimp only at hblkI
    let imI := im0.writeWord ((c1Sp + 568#32).extractLsb' 2 10) 1#32
    have himI : rI.2.1 = imI := by
      simp only [rI, c1MaddInfOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, c1_getSReg_x0, BitVec.zero_add,
        cI0, cB2, hspP, i64w (1 : Int64) 1#32, i64w (568 : Int64) 568#32, imI]
    have hldI : MegaImemLoaded 1 imI := megaImemLoaded_writeWord_stack hld h568S
    have hagI : imemAgreeOutside im0 imI 1022 1023 :=
      imemAgreeOutside_writeWord_addr (a := c1Sp + 568#32) (by decide) (by decide) (by decide)
    have hpcI : rI.1.pc = 0x772#32 := by rw [evalMegaBlock_pc]; dsimp [cI0]; decide
    have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hntP
    have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpP
    have hspI : getSReg rI.1 .x2 = c1Sp := by
      simp only [rI, c1MaddInfOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, cI0, cB2, hspP]
    obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hspA, _⟩ :=
      c1_call_ack_exec 0x772 cert_c1MInfA (by decide) (by decide) rI.1 imI hpcI hntI hnpI hldI hspI
    have hjB := coreIoExec_jal_tgt 1 0x774 .x0 (relI64 0x652 0x774) 2 0x652#32 0x776#32
      cert_c1MInfBk (by decide) (by decide) (by decide) cA imI hpcA hntA hnpA hldI
    have hblkI' : CoreIoExec 1 (evalMegaBlock c1MaddInfOps cI0 im0 []).2.2.2
        (fun c im => c = cI0 ∧ im = im0) (fun c im => c = rI.1 ∧ im = imI) :=
      hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himI ▸ h.2.1⟩)
    have hrun := ((((hexP.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkI'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexA.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2⟩)
        (fun _ _ h => h))).trans
      (hjB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { setSReg cA .x0 0x776#32 with pc := 0x652#32 }, imI, ?_, hrun, rfl,
      by simp only [setSReg_trapped, hntA], by simp only [setSReg_pendingWb, hnpA], hldI,
      by rw [getSReg_with_pc]; exact hspA,
      by rw [readWords_eq_of_agreeOutside hagI (by decide) (by decide) (Or.inl (by decide)),
        haccRd],
      hagI _ (Or.inl (by decide)), by rw [WordMem.readWord_writeWord_same]; rfl,
      c1P1TablePreserves_of_word hagI (by decide)⟩
    simp only [commProj_append, hcmA,
      show commProj [(0x73a#32, .fifoPop 0 2#32), (0x73c#32, .pure)] = [.fifoPop 0 2#32] from rfl,
      show commProj [(0x73e#32, .pure)] = [] from rfl,
      show commProj [(0x742#32, .pure)] = [] from rfl,
      show commProj (evalMegaBlock c1MaddInfOps cI0 im0 []).2.2.2 = [] from rfl,
      show commProj [(0x774#32, .pure)] = [] from rfl, List.append_nil]
    rfl
  | cont w4aHi w4b w5aHi w5b w5F3 w6aHi w6b w6F3 x3New =>
    dsimp only [c1MaddRespSpec]
    rcases hrv with ⟨hw4a, hw4b, hw5a, hw5b, hw5f, hw6a, hw6b, hw6f, hx3n, _⟩
    obtain ⟨hexP, hpcP, hntP, hnpP, h13P, h14P, hspP⟩ := hpop 0#32
    have hbr1 := coreIoExec_branch_tgt 1 0x73e 0 .x13 .x14 42 4 0x768#32 0x742#32 cert_c1MBrDbl
      (by decide) (by decide) (by decide) (cSt 0#32) im0 hpcP hntP hnpP hld
    have hc1F : branchCond 0 (getSReg (cSt 0#32) .x13) (getSReg (cSt 0#32) .x14) = false := by
      rw [h13P, h14P]; rfl
    let cB2 := { cSt 0#32 with pc := 0x742#32 }
    have hbr1' : CoreIoExec 1 [(0x73e#32, .pure)] (fun c im => c = cSt 0#32 ∧ im = im0)
        (fun c im => c = cB2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc1F, cB2] using hbr1
    have hbr2 := coreIoExec_branch_tgt 1 0x742 1 .x13 .x0 42 2 0x76c#32 0x744#32 cert_c1MBrInf
      (by decide) (by decide) (by decide) cB2 im0 rfl hntP hnpP hld
    have hc2F : branchCond 1 (getSReg cB2 .x13) (getSReg cB2 .x0) = false := by
      rw [getSReg_with_pc, h13P, c1_getSReg_x0]; rfl
    let c4 := { cB2 with pc := 0x744#32 }
    have hbr2' : CoreIoExec 1 [(0x742#32, .pure)] (fun c im => c = cB2 ∧ im = im0)
        (fun c im => c = c4 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) := by simpa [hc2F, c4] using hbr2
    -- Wave 4: mul
    obtain ⟨trM4, cM4, im4, hcmM4, hexM4, hpcM4, hntM4, hnpM4, hld4, hspM4, hag4⟩ :=
      c1_call_slave_mul_x13_exec 0x744 cert_c1MW4M (by decide) (by decide) c4 im0 w4aHi w4b
        hw4a hw4b rfl hntP hnpP hld (by simp only [c4, cB2, getSReg_with_pc, hspP])
    -- Wave 5: wait + mul + pop19 slot1 + push16 slot1
    obtain ⟨trW5, cW5, hcmW5, hexW5, hpcW5, hntW5, hnpW5, hspW5, _⟩ :=
      c1_call_wait_exec 0x746 cert_c1MW5W (by decide) (by decide) cM4 im4 hpcM4 hntM4 hnpM4 hld4
        hspM4
    obtain ⟨trM5, cM5, im5, hcmM5, hexM5, hpcM5, hntM5, hnpM5, hld5, hspM5, hag5⟩ :=
      c1_call_slave_mul_x13_exec 0x748 cert_c1MW5M (by decide) (by decide) cW5 im4 w5aHi w5b
        hw5a hw5b hpcW5 hntW5 hnpW5 hld4 hspW5
    obtain ⟨trP5, cP5, im5b, hcmP5, hexP5, hpcP5, hntP5, hnpP5, hld5b, hspP5, hag5b, hrd5b⟩ :=
      c1_call_pop19_slot_exec 0x74a 1 (by decide) 32 (by decide) cert_c1MW5P19S cert_c1MW5P19J
        (by decide) (by decide) cM5 im5 w5F3 hw5f hpcM5 hntM5 hnpM5 hld5 hspM5
    obtain ⟨trPs5, cPs5, hcmPs5, hexPs5, hpcPs5, hntPs5, hnpPs5, hspPs5⟩ :=
      c1_call_push16_slot_exec 0x74e 1 (by decide) 32 (by decide) cert_c1MW5PsS cert_c1MW5PsJ
        (by decide) (by decide) cP5 im5b w5F3 hw5f hrd5b hpcP5 hntP5 hnpP5 hld5b hspP5
    -- Wave 6: wait + mul + pop19 slot1 + push16 slot1 + wait_pop16_ack slot0 + j 0x652
    obtain ⟨trW6, cW6, hcmW6, hexW6, hpcW6, hntW6, hnpW6, hspW6, _⟩ :=
      c1_call_wait_exec 0x752 cert_c1MW6W (by decide) (by decide) cPs5 im5b hpcPs5 hntPs5 hnpPs5
        hld5b hspPs5
    obtain ⟨trM6, cM6, im6, hcmM6, hexM6, hpcM6, hntM6, hnpM6, hld6, hspM6, hag6⟩ :=
      c1_call_slave_mul_x13_exec 0x754 cert_c1MW6M (by decide) (by decide) cW6 im5b w6aHi w6b
        hw6a hw6b hpcW6 hntW6 hnpW6 hld5b hspW6
    obtain ⟨trP6, cP6, im6b, hcmP6, hexP6, hpcP6, hntP6, hnpP6, hld6b, hspP6, hag6b, hrd6b⟩ :=
      c1_call_pop19_slot_exec 0x756 1 (by decide) 32 (by decide) cert_c1MW6P19S cert_c1MW6P19J
        (by decide) (by decide) cM6 im6 w6F3 hw6f hpcM6 hntM6 hnpM6 hld6 hspM6
    obtain ⟨trPs6, cPs6, hcmPs6, hexPs6, hpcPs6, hntPs6, hnpPs6, hspPs6⟩ :=
      c1_call_push16_slot_exec 0x75a 1 (by decide) 32 (by decide) cert_c1MW6PsS cert_c1MW6PsJ
        (by decide) (by decide) cP6 im6b w6F3 hw6f hrd6b hpcP6 hntP6 hnpP6 hld6b hspP6
    obtain ⟨trFin, cFin, im7, hcmFin, hexFin, hpcFin, hntFin, hnpFin, hld7, hspFin, hag7, hx3Rd⟩ :=
      c1_call_wait_pop16_ack_exec 0x75e 0 (by decide) (.bin .add .x10 .x0 .x2)
        cert_c1MFinW (by decide) (by decide) cert_c1MFinS cert_c1MFinP (by decide) (by decide)
        cert_c1MFinA (by decide) (by decide) (c1_setup_mvsp_ok 0x760 (by decide))
        cPs6 im6b x3New hx3n hpcPs6 hntPs6 hnpPs6 hld6b hspPs6
    have hjB := coreIoExec_jal_tgt 1 0x766 .x0 (relI64 0x652 0x766) 2 0x652#32 0x768#32
      cert_c1MCBk (by decide) (by decide) (by decide) cFin im7 hpcFin hntFin hnpFin hld7
    have hhi920 : ∀ w : BitVec 10, 920 ≤ w.toNat → im7.readWord w = im0.readWord w := fun w hw => by
      have h0 : (c1Slot 0).toNat / 4 + 8 = 888 := by decide
      have h1 : (c1Slot 1).toNat / 4 + 8 = 896 := by decide
      have hs : c1Sp.toNat / 4 = 880 := by decide
      rw [hag7 w (Or.inr (by omega)), hag6b w (Or.inr (by omega)), hag6 w (Or.inr (by omega)),
        hag5b w (Or.inr (by omega)), hag5 w (Or.inr (by omega)), hag4 w (Or.inr (by omega))]
    have hs1 := ((((hexP.trans (hbr1'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hbr2'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexM4.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))).trans
      (hexW5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexM5
    have hs2 := ((((hs1.trans (hexP5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexPs5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexW6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexM6).trans
      (hexP6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    have hrun := ((hs2.trans (hexPs6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexFin.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjB.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
    refine ⟨_, { setSReg cFin .x0 0x768#32 with pc := 0x652#32 }, im7, ?_, hrun, rfl,
      by simp only [setSReg_trapped, hntFin], by simp only [setSReg_pendingWb, hnpFin], hld7,
      by rw [getSReg_with_pc]; exact hspFin, hx3Rd, hhi920 _ (by decide),
      by rw [hhi920 _ (by decide), hinf0]; rfl, fun w hw => hhi920 w (by omega)⟩
    simp only [commProj_append, hcmM4, hcmW5, hcmM5, hcmP5, hcmPs5, hcmW6, hcmM6, hcmP6, hcmPs6,
      hcmFin, show commProj [(0x73a#32, .fifoPop 0 0#32), (0x73c#32, .pure)] =
        [.fifoPop 0 0#32] from rfl,
      show commProj [(0x73e#32, .pure)] = [] from rfl,
      show commProj [(0x742#32, .pure)] = [] from rfl,
      show commProj [(0x766#32, .pure)] = [] from rfl,
      List.nil_append, List.append_nil, List.append_assoc]

theorem c1_do_madd_exec (c0 : CSt) (im0 : Imem) (tblXQ : Fin 4 → L32)
    (entry : W32) (accX : L32) (m : C1MaddData)
    (htbl : ∀ j : Fin 4, readWords im0 (c1Slot (5 + j.val)) 8 = tblXQ j)
    (hidx : (entry &&& 31#32).toNat < 20)
    (haccL : accX.length = 8) (haccLt : words32Nat accX < p256) (hmv : m.valid)
    (haccRd : readWords im0 (c1Slot 0) 8 = accX)
    (hinf0 : im0.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32)
    (hentRd : im0.readWord ((c1Sp + 572#32).extractLsb' 2 10) = entry)
    (hpc : c0.pc = 0x6fe#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    let x2 := c1XTableWord tblXQ (entry &&& 31#32).toNat hidx
    let (comm, acc1, isInf1) := c1MaddBodySpec entry x2 accX m
    ∃ tr c1 im1,
      commProj tr = comm ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = 0x652#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = acc1 ∧
      im1.readWord ((c1Sp + 560#32).extractLsb' 2 10) =
        im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) ∧
      im1.readWord ((c1Sp + 568#32).extractLsb' 2 10) = (if isInf1 then 1#32 else 0#32) ∧
      c1P1TablePreserves im0 im1 := by
  dsimp only [c1MaddBodySpec]
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have h544S : isMegaStackWordAddr 1 (c1Sp + 544#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have h544L : isLocalWordAddr (c1Sp + 544#32) := isMegaStackWordAddr_local h544S
  have h572L : isLocalWordAddr (c1Sp + 572#32) := by refine ⟨?_, ?_⟩ <;> decide
  -- 1. Build cmd, push to F0, call c1_get_x_ptr, save xPtr at 0x220(sp)
  let r0 := evalMegaBlock c1MaddPreOps c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 1 5 0x6fe c1MaddPreOps cert_c1MP c0 im0 [] hpc hnt hnp hld
    (by simp only [c1MaddPreOps, MegaBlockPre, MegaMiniPre, hsp,
      i64w (572 : Int64) 572#32, h572L, and_self])
  dsimp only at hblk0
  let cmd : W32 := ((entry &&& 0x3f#32) <<< 2) ||| 2#32
  have hpc0 : r0.1.pc = 0x70e#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h11_0 : getSReg r0.1 .x11 = cmd := by
    simp only [r0, c1MaddPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw11, hsp, i64w (572 : Int64) 572#32, hentRd,
      i64w (63 : Int64) 63#32, i64n (2 : Int64) 2, i64w (2 : Int64) 2#32, cmd]
  have hsp0 : getSReg r0.1 .x2 = c1Sp := by
    simp only [r0, c1MaddPreOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, hsp]
  have hcm0 : commProj (evalMegaBlock c1MaddPreOps c0 im0 []).2.2.2 = [.fifoPush 0 cmd] := by
    simp only [c1MaddPreOps, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw11, hsp, i64w (572 : Int64) 572#32, hentRd,
      i64w (63 : Int64) 63#32, i64n (2 : Int64) 2, i64w (2 : Int64) 2#32,
      commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, cmd]
  have hcmdIdx : (cmd.ushiftRight 2) &&& 31#32 = entry &&& 31#32 :=
    c1_cmd_idx entry 2#32 (Or.inl rfl)
  have hjG := coreIoExec_jal_tgt 1 0x70e .x1 (relI64 0x4c8 0x70e) 2 0x4c8#32 0x710#32 cert_c1MGX
    (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJG := { setSReg r0.1 .x1 0x710#32 with pc := 0x4c8#32 }
  obtain ⟨trG, cG, hcmG, hexG, hpcG, hntG, hnpG, h11G, hspG, _⟩ :=
    c1_get_x_ptr_exec cJG im0 cmd 0x710#32 (by rw [hcmdIdx]; exact hidx) rfl
      (by simp only [cJG, setSReg_trapped, hnt0]) (by simp only [cJG, setSReg_pendingWb, hnp0]) hld
      (by simp only [cJG, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hsp0])
      (by simp only [cJG, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by simp only [cJG, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        h11_0])
  rw [hcmdIdx] at h11G
  let idx := (entry &&& 31#32).toNat
  let xPtr : W32 := if idx < 16 then w32 (0x08c4 + 32 * idx) else c1Slot (5 + (idx - 16))
  let x2 := c1XTableWord tblXQ idx hidx
  let opsSv : List (Nat × MegaMiniOp × Nat) := [(0x710, .sw .x11 .x2 544, 4)]
  let rSv := evalMegaBlock opsSv cG im0 []
  have hblkSv := coreIoExec_of_megaBlock 1 1 0x710 opsSv cert_c1MSv cG im0 [] hpcG hntG hnpG hld
    (by simp only [opsSv, MegaBlockPre, MegaMiniPre, hspG, i64w (544 : Int64) 544#32, h544S,
      and_self])
  dsimp only at hblkSv
  let imSv := im0.writeWord ((c1Sp + 544#32).extractLsb' 2 10) xPtr
  have himSv : rSv.2.1 = imSv := by
    simp only [rSv, opsSv, evalMegaBlock, execMegaMini, hspG, h11G,
      i64w (544 : Int64) 544#32, imSv, xPtr, idx]
  have hldSv : MegaImemLoaded 1 imSv := megaImemLoaded_writeWord_stack hld h544S
  have hagSv : imemAgreeOutside im0 imSv 1016 1017 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 544#32) (by decide) (by decide) (by decide)
  have hpcSv : rSv.1.pc = 0x714#32 := by rw [evalMegaBlock_pc, hpcG]; decide
  have hntSv : rSv.1.trapped = false := (evalMegaBlock_trapped ..).trans hntG
  have hnpSv : rSv.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpG
  have hspSv : getSReg rSv.1 .x2 = c1Sp := by
    simp only [rSv, opsSv, evalMegaBlock, execMegaMini, getSReg_with_pc, hspG]
  -- 2. Wave 1: wait + slave mul; then wait + pop16(slot1 = z1z1) + ack
  obtain ⟨trW1, cW1, hcmW1, hexW1, hpcW1, hntW1, hnpW1, hspW1, _⟩ :=
    c1_call_wait_exec 0x714 cert_c1MW1W (by decide) (by decide) rSv.1 imSv hpcSv hntSv hnpSv
      hldSv hspSv
  obtain ⟨trM1, cM1, im1, hcmM1, hexM1, hpcM1, hntM1, hnpM1, hld1, hspM1, hag1⟩ :=
    c1_call_slave_mul_x13_exec 0x716 cert_c1MW1M (by decide) (by decide) cW1 imSv m.w1aHi m.w1b
      hmv.1 hmv.2.1 hpcW1 hntW1 hnpW1 hldSv hspW1
  obtain ⟨trP2, cP2, im2, hcmP2, hexP2, hpcP2, hntP2, hnpP2, hld2, hspP2, hag2, hz1Rd2⟩ :=
    c1_call_wait_pop16_ack_exec 0x718 1 (by decide) (.imm .addi .x10 .x2 32)
      cert_c1MW2W (by decide) (by decide) cert_c1MW2S cert_c1MW2P (by decide) (by decide)
      cert_c1MW2A (by decide) (by decide) (c1_setup_addi_ok 0x71a 1 32 (by decide) (by decide))
      cM1 im1 m.z1z1 hmv.2.2.1 hpcM1 hntM1 hnpM1 hld1 hspM1
  -- 3. Wave 2: load xPtr, push x2[0..2], call nodisp_slave(xPtr, slot1)
  have hxPtr2 : im2.readWord ((c1Sp + 544#32).extractLsb' 2 10) = xPtr := by
    rw [hag2 _ (Or.inr (by decide)), hag1 _ (Or.inr (by decide))]
    exact WordMem.readWord_writeWord_same ..
  have hpres2 : c1P1TablePreserves im0 im2 :=
    c1P1TablePreserves_trans (c1P1TablePreserves_of_word hagSv (by decide))
      (c1P1TablePreserves_trans (c1P1TablePreserves_of_agree_lo hag1 (by decide))
        (c1P1TablePreserves_of_agree_lo hag2 (by decide)))
  obtain ⟨hxRd2, hx4, hxHi⟩ := c1_xPtr_read hld2 (c1_tblXQ_read_of_pres hpres2 htbl) idx hidx
  have hxRd2' : readWords im2 xPtr 8 = x2 := hxRd2
  have hx4' : xPtr.toNat % 4 = 0 := hx4
  have hxHi' : xPtr.toNat + 32 ≤ 0x1000 := hxHi
  have hx2L : x2.length = 8 := by rw [← hxRd2', readWords_length]
  have hxLoc : ∀ k, k < 3 → isLocalWordAddr (xPtr + w32 (4 * k)) := fun k hk =>
    addr_off_local xPtr (4 * k) (by omega) hx4' (by omega)
  let rW2 := evalMegaBlock c1MaddW2Ops cP2 im2 []
  have hblkW2 := coreIoExec_of_megaBlock 1 5 0x720 c1MaddW2Ops cert_c1MW2B cP2 im2 []
    hpcP2 hntP2 hnpP2 hld2 (by
      simp only [c1MaddW2Ops, MegaBlockPre, MegaMiniPre, execMegaMini,
        getSReg_with_pc, getSReg_setSReg_same _ hw11, hspP2, i64w (544 : Int64) 544#32, hxPtr2,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, h544L]
      exact ⟨trivial, by simpa using hxLoc 0 (by decide), hxLoc 1 (by decide),
        hxLoc 2 (by decide), trivial, trivial⟩)
  dsimp only at hblkW2
  have hpcW2 : rW2.1.pc = 0x732#32 := by rw [evalMegaBlock_pc, hpcP2]; decide
  have hntW2 : rW2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntP2
  have hnpW2 : rW2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpP2
  have hregW2 : getSReg rW2.1 .x2 = c1Sp ∧ getSReg rW2.1 .x11 = xPtr ∧
      getSReg rW2.1 .x12 = c1Slot 1 := by
    simp only [rW2, c1MaddW2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
      hspP2, i64w (544 : Int64) 544#32, hxPtr2, i64w (32 : Int64) 32#32]
    exact ⟨trivial, trivial, by decide⟩
  have hcmW2 : commProj (evalMegaBlock c1MaddW2Ops cP2 im2 []).2.2.2 =
      (x2.take 3).map (.fifoPush 0) := by
    have hsp8 := readWords_append im2 xPtr 3 5 (by omega)
    rw [hxRd2'] at hsp8
    have htk : readWords im2 xPtr 3 = x2.take 3 := by
      have h := congrArg (List.take 3) hsp8
      simpa [List.take_append_of_le_length, readWords_length] using h.symm
    have h0 := readWords_getElem im2 xPtr 3 0 (by decide) (by omega)
    have h1 := readWords_getElem im2 xPtr 3 1 (by decide) (by omega)
    have h2 := readWords_getElem im2 xPtr 3 2 (by decide) (by omega)
    rcases hxEq : x2.take 3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
    · have := congrArg List.length hxEq; simp [hx2L] at this
    · have := congrArg List.length hxEq; simp [hx2L] at this
    · have := congrArg List.length hxEq; simp [hx2L] at this
    · have h0' : im2.readWord (xPtr.extractLsb' 2 10) = a0 := by
        have hv : (readWords im2 xPtr 3)[0]'(by rw [readWords_length]; decide) = a0 := by
          simp [htk, hxEq]
        have hg := h0.symm.trans hv
        simpa [BitVec.add_zero] using hg
      have h1' : im2.readWord ((xPtr + 4#32).extractLsb' 2 10) = a1 := by
        have hv : (readWords im2 xPtr 3)[1]'(by rw [readWords_length]; decide) = a1 := by
          simp [htk, hxEq]
        exact h1.symm.trans hv
      have h2' : im2.readWord ((xPtr + 8#32).extractLsb' 2 10) = a2 := by
        have hv : (readWords im2 xPtr 3)[2]'(by rw [readWords_length]; decide) = a2 := by
          simp [htk, hxEq]
        exact h2.symm.trans hv
      simp only [c1MaddW2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_same _ hw11, hspP2, i64w (544 : Int64) 544#32, hxPtr2,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32, BitVec.add_zero,
        h0', h1', h2', commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte, List.map]
    · have := congrArg List.length hxEq; simp [hx2L] at this
  have hjND := coreIoExec_jal_tgt 1 0x732 .x1 (relI64 0x254 0x732) 2 0x254#32 0x734#32
    cert_c1MW2ND (by decide) (by decide) (by decide) rW2.1 im2 hpcW2 hntW2 hnpW2 hld2
  let cJND := { setSReg rW2.1 .x1 0x734#32 with pc := 0x254#32 }
  have hxDrop : readWords im2 (xPtr + 12#32) 5 = x2.drop 3 := by
    have hsp8 := readWords_append im2 xPtr 3 5 (by omega)
    rw [hxRd2'] at hsp8
    have hdr := congrArg (List.drop 3) hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using hdr.symm
  have hxDisjSp : xPtr.toNat + 32 ≤ c1Sp.toNat - 64 ∨ c1Sp.toNat ≤ xPtr.toNat := by
    dsimp only [xPtr]
    by_cases hlt : idx < 16
    · rw [ite_eq_left hlt]
      have haddr : (w32 (0x08c4 + 32 * idx)).toNat = 0x08c4 + 32 * idx := by
        simp only [BitVec.toNat_ofNat]; omega
      have hspN : c1Sp.toNat = 0x0dc0 := by decide
      exact Or.inl (by omega)
    · rw [ite_eq_right hlt]
      have hS := c1Slot_toNat (k := 5 + (idx - 16)) (by omega)
      have hspN : c1Sp.toNat = 0x0dc0 := by decide
      exact Or.inr (by omega)
  obtain ⟨trND, cND, im3, hcmND, hexND, hpcND, hntND, hnpND, hld3, hag3, _, hspND⟩ :=
    fe_mul_2c_nodisp_slave_exec true cJND im2 (x2.drop 3) m.z1z1 xPtr (c1Slot 1) c1Sp 0x734#32
      (by simp [hx2L]) hmv.2.2.1 rfl
      (by simp only [cJND, setSReg_trapped, hntW2]) (by simp only [cJND, setSReg_pendingWb, hnpW2])
      hld2 (by simp only [cJND, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq,
        ↓reduceIte, hregW2.1])
      (by simp only [cJND, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by simp only [cJND, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregW2.2.1])
      (by simp only [cJND, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregW2.2.2])
      (by decide) (by decide) (by decide) (by decide)
      hx4' hxHi' hxDrop hxDisjSp (by decide) (by decide) hz1Rd2 (Or.inr (by decide))
  -- 4. Wave 3: wait + slave mul + wait
  obtain ⟨trW3, cW3, hcmW3, hexW3, hpcW3, hntW3, hnpW3, hspW3, _⟩ :=
    c1_call_wait_exec 0x734 cert_c1MW3W (by decide) (by decide) cND im3 hpcND hntND hnpND hld3 hspND
  obtain ⟨trM3, cM3, im4, hcmM3, hexM3, hpcM3, hntM3, hnpM3, hld4, hspM3, hag4⟩ :=
    c1_call_slave_mul_x13_exec 0x736 cert_c1MW3M (by decide) (by decide) cW3 im3 m.w3aHi m.w3b
      hmv.2.2.2.1 hmv.2.2.2.2.1 hpcW3 hntW3 hnpW3 hld3 hspW3
  obtain ⟨trWS, cWS, hcmWS, hexWS, hpcWS, hntWS, hnpWS, hspWS, _⟩ :=
    c1_call_wait_exec 0x738 cert_c1MStW (by decide) (by decide) cM3 im4 hpcM3 hntM3 hnpM3 hld4 hspM3
  -- 5. Status dispatch
  have hacc4 : readWords im4 (c1Slot 0) 8 = accX := by
    rw [readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (Or.inl (by decide)),
      readWords_eq_of_agreeOutside hag1 (by decide) (by decide) (Or.inr (by decide)),
      readWords_eq_of_agreeOutside hagSv (by decide) (by decide) (Or.inl (by decide)), haccRd]
  have hinf4 : im4.readWord ((c1Sp + 568#32).extractLsb' 2 10) = 0#32 := by
    rw [hag4 _ (Or.inr (by decide)), hag3 _ (Or.inr (by decide)), hag2 _ (Or.inr (by decide)),
      hag1 _ (Or.inr (by decide)), hagSv _ (Or.inr (by decide)), hinf0]
  have hpos4 : im4.readWord ((c1Sp + 560#32).extractLsb' 2 10) =
      im0.readWord ((c1Sp + 560#32).extractLsb' 2 10) := by
    rw [hag4 _ (Or.inr (by decide)), hag3 _ (Or.inr (by decide)), hag2 _ (Or.inr (by decide)),
      hag1 _ (Or.inr (by decide)), hagSv _ (Or.inr (by decide))]
  have hpres4 : c1P1TablePreserves im0 im4 :=
    c1P1TablePreserves_trans hpres2
      (c1P1TablePreserves_trans (c1P1TablePreserves_of_agree_lo hag3 (by decide))
        (c1P1TablePreserves_of_agree_lo hag4 (by decide)))
  rcases hrSpec : c1MaddRespSpec accX m.resp with ⟨rComm, acc1, isInf1⟩
  obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE, hinfE,
      hpresR⟩ := by
    have h := c1_madd_status_exec cWS im4 accX m.resp haccL haccLt hmv.2.2.2.2.2 hacc4 hinf4
      hpcWS hntWS hnpWS hld4 hspWS
    rw [hrSpec] at h; exact h
  have hblkSv' : CoreIoExec 1 (evalMegaBlock opsSv cG im0 []).2.2.2
      (fun c im => c = cG ∧ im = im0) (fun c im => c = rSv.1 ∧ im = imSv) :=
    hblkSv.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himSv ▸ h.2.1⟩)
  have hs1 := (((((hblk0.trans (hjG.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexG.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hblkSv'.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    hexW1).trans hexM1).trans
    (hexP2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  have hs2 := ((((hs1.trans (hblkW2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hjND.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexND.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
    (hexW3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexM3
  have hrun := (hs2.trans (hexWS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans hexR
  refine ⟨_, cEnd, imEnd, ?_, hrun, hpcE, hntE, hnpE, hldE, hspE, haccE, hposE.trans hpos4, hinfE,
    c1P1TablePreserves_trans hpres4 hpresR⟩
  simp only [commProj_append, hcm0, show commProj [(0x70e#32, .pure)] = [] from rfl, hcmG,
    show commProj (evalMegaBlock opsSv cG im0 []).2.2.2 = [] from rfl,
    hcmW1, hcmM1, hcmP2, hcmW2, show commProj [(0x732#32, .pure)] = [] from rfl,
    hcmND, hcmW3, hcmM3, hcmWS, hcmR, slaveFid, List.nil_append, List.append_assoc, cmd, x2]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
