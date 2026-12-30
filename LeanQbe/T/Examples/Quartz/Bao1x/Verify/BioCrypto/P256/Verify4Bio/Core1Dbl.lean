/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Subrs

/-!
# Core 1 `c1_dbl_body` (`P256.Verify4Bio.Core1Dbl`)

Exact `CoreIoExec 1` verification of `c1_dbl_body` (`0x07a4` → `ret` at `0x0814`),
the 4-wave Pair-A slave Jacobian doubling routine in `p256_verify_mega_c1.S`, plus
reusable Core 1 call wrappers (`c1_call_wait`, `c1_call_ack`, `c1_call_wait_pop16_ack`,
`c1_call_pop19_slot`, `c1_call_push16_slot`, `c1_call_slave_mul`, `c1_call_slave_nodisp`).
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

/-! ## 1. Pure Communication Specification & Frame Helper -/

private theorem commProj_pure_cons (pc : W32) (tr : IoTr) :
    commProj ((pc, .pure) :: tr) = commProj tr := rfl

private theorem getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

def relI64 (tgt pc : Nat) : Int64 := Int64.ofNat tgt - Int64.ofNat pc

private theorem w32_add2 (pc : Nat) : w32 pc + 2#32 = w32 (pc + 2) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

noncomputable def c1SlaveMulComm (aHi b : L32) : List BioIoOp :=
  aHi.map (.fifoPop 0) ++ b.map (.fifoPop 0) ++ [.evSet 0x80#24] ++
  (slaveProdWords aHi b).map (.fifoPush 0)

noncomputable def c1WaitComm : List BioIoOp := [.evWait 0x40#32, .evClr 0x40#24]

noncomputable def c1WaitPopAckComm (ws : L32) : List BioIoOp :=
  c1WaitComm ++ ws.map (.fifoPop 0) ++ [.evSet 0x80#24]

noncomputable def c1DblBodyCommCore (w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New d dX y0h : L32) :
    List BioIoOp :=
  c1SlaveMulComm w1aHi w1b ++
  c1WaitPopAckComm z2 ++
  xPlusZ2.map (.fifoPop 0) ++ [.evSet 0x80#24] ++
  (d.take 3).map (.fifoPush 0) ++
  (slaveProdWords (d.drop 3) xPlusZ2).map (.fifoPush 0) ++
  c1WaitPopAckComm y1 ++
  (slaveProdWords (y1.drop 3) y1).map (.fifoPush 0) ++
  w3Res.map (.fifoPop 3) ++
  c1WaitPopAckComm x3 ++
  (dX.take 3).map (.fifoPush 0) ++
  (slaveProdWords (dX.drop 3) y1).map (.fifoPush 0) ++
  y0.map (.fifoPop 3) ++
  y0h.map (.fifoPush 0) ++
  c1WaitPopAckComm x3New

noncomputable def c1DblBodyComm (accX w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New : L32) :
    List BioIoOp :=
  let d := natToWords32 8 (fpSub (words32Nat accX) (words32Nat z2))
  let dX := natToWords32 8 (fpSub (words32Nat w3Res) (words32Nat x3))
  let y0h := natToWords32 8 ((words32Nat y0 + (words32Nat y0 % 2) * p256) / 2)
  c1DblBodyCommCore w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New d dX y0h

/-- Memory preservation predicate for `c1_dbl_body`: preserves every word `≥ 920` (`c1Slot 5+`)
except the `ra` save slot at word `1017` (`c1Sp + 0x224`). -/
def c1DblPreserves (im0 im1 : Imem) : Prop :=
  ∀ w : BitVec 10, 920 ≤ w.toNat → w.toNat ≠ 1017 → im1.readWord w = im0.readWord w

theorem c1DblPreserves_refl (im : Imem) : c1DblPreserves im im := fun _ _ _ => rfl

theorem c1DblPreserves_trans {im0 im1 im2 : Imem}
    (h1 : c1DblPreserves im0 im1) (h2 : c1DblPreserves im1 im2) : c1DblPreserves im0 im2 :=
  fun w hw hne => (h2 w hw hne).trans (h1 w hw hne)

theorem c1DblPreserves_of_agree {im0 im1 : Imem} {lo hi : Nat}
    (hag : imemAgreeOutside im0 im1 lo hi) (hhi : hi ≤ 920) : c1DblPreserves im0 im1 :=
  fun w hw _ => hag w (Or.inr (by omega))

theorem c1DblPreserves_of_ra {im0 im1 : Imem}
    (hag : imemAgreeOutside im0 im1 1017 1018) : c1DblPreserves im0 im1 :=
  fun w _ hne => hag w (by omega)

/-! ## 2. `c1_pop8_x16_x13_exec` & Reusable Core 1 Call Wrappers -/

private theorem cert_c1Pop16A_d :
    decodeMegaBlock 1 0x470 4 = some (pop8UnrollAOps 0x470 0) := by decide
private theorem cert_c1Pop16B_d :
    decodeMegaBlock 1 0x480 4 = some (pop8UnrollBOps 0x470 0) := by decide
private theorem cert_c1Pop16Ret_d : checkJalrAt 1 0x490 .x1 = true := by decide

private noncomputable def c1Pop16Tr (w0 w1 w2 w3 w4 w5 w6 w7 : W32) : IoTr :=
  [(0x470#32, .fifoPop 0 w0), (0x474#32, .fifoPop 0 w1),
   (0x478#32, .fifoPop 0 w2), (0x47c#32, .fifoPop 0 w3),
   (0x480#32, .fifoPop 0 w4), (0x484#32, .fifoPop 0 w5),
   (0x488#32, .fifoPop 0 w6), (0x48c#32, .fifoPop 0 w7),
   (0x490#32, .pure)]

theorem c1_pop8_x16_x13_exec (c0 : CSt) (im0 : Imem) (dstPtr ra : W32) (ws : L32)
    (hwsLen : ws.length = 8) (hpc : c0.pc = 0x470#32)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 1 im0)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra)
    (h10 : getSReg c0 .x10 = dstPtr)
    (hdLo : megaImageBytes 1 ≤ dstPtr.toNat) (hd4 : dstPtr.toNat % 4 = 0)
    (hdHi : dstPtr.toNat + 32 ≤ 0x1000) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 0) ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (dstPtr.toNat / 4) (dstPtr.toNat / 4 + 8) ∧
      readWords im1 dstPtr 8 = ws ∧
      ∀ reg, getSReg c1 reg = getSReg c0 reg := by
  rcases hws : ws with
    _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hws] at hwsLen)
  subst hws
  have hw13 : isWritableSReg .x13 = true := by decide
  have hstk : ∀ o, o % 4 = 0 → o < 32 → isMegaStackWordAddr 1 (dstPtr + w32 o) := fun o h4 hlt =>
    addr_off_stack 1 dstPtr o hdLo (by omega) hd4 h4
  let imA := (((im0.writeWord ((dstPtr + 0#32).extractLsb' 2 10) w0).writeWord
    ((dstPtr + 4#32).extractLsb' 2 10) w1).writeWord
    ((dstPtr + 8#32).extractLsb' 2 10) w2).writeWord ((dstPtr + 12#32).extractLsb' 2 10) w3
  let im1 := (((imA.writeWord ((dstPtr + 16#32).extractLsb' 2 10) w4).writeWord
    ((dstPtr + 20#32).extractLsb' 2 10) w5).writeWord
    ((dstPtr + 24#32).extractLsb' 2 10) w6).writeWord ((dstPtr + 28#32).extractLsb' 2 10) w7
  have hldA : MegaImemLoaded 1 imA :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld
        (hstk 0 (by decide) (by decide))) (hstk 4 (by decide) (by decide)))
      (hstk 8 (by decide) (by decide))) (hstk 12 (by decide) (by decide))
  have hld1 : MegaImemLoaded 1 im1 :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack
      (megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hldA
        (hstk 16 (by decide) (by decide))) (hstk 20 (by decide) (by decide)))
      (hstk 24 (by decide) (by decide))) (hstk 28 (by decide) (by decide))
  obtain ⟨hrd1, hag1⟩ := readWords_write8 im0 dstPtr w0 w1 w2 w3 w4 w5 w6 w7 hd4 hdHi
  let c1 := { c0 with pc := ra }
  have hex : CoreIoExec 1 (c1Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7)
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) := by
    apply CoreIoExec.elim_x13
    intro v
    let cv := setSReg c0 .x13 v
    have hpcv : cv.pc = 0x470#32 := by cases c0; exact hpc
    have hntv : cv.trapped = false := by cases c0; exact hnt
    have hnpv : cv.pendingWb = none := by cases c0; exact hnp
    have h10v : getSReg cv .x10 = dstPtr := by simp [cv, getSReg_setSReg_ite _ hw13, h10]
    have hrav : getSReg cv .x1 = ra := by simp [cv, getSReg_setSReg_ite _ hw13, hra]
    have hpA : MegaBlockPre 1 (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3] := by
      simp only [pop8UnrollAOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, h10v,
        i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32, i64w (8 : Int64) 8#32,
        i64w (12 : Int64) 12#32, List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
      exact ⟨⟨trivial, hstk 0 (by decide) (by decide)⟩, ⟨trivial, hstk 4 (by decide) (by decide)⟩,
        ⟨trivial, hstk 8 (by decide) (by decide)⟩, ⟨trivial, hstk 12 (by decide) (by decide)⟩,
        trivial⟩
    have hrunA := coreIoExec_of_megaBlock 1 4 0x470 (pop8UnrollAOps 0x470 0) cert_c1Pop16A_d
      cv im0 [w0, w1, w2, w3] hpcv hntv hnpv hld hpA
    dsimp only at hrunA
    let cvA := { cv with pc := 0x480#32 }
    have hcAEq : (evalMegaBlock (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3]).1 = cvA := by
      have hst : (((cv.pc + 4#32) + 4#32) + 4#32) + 4#32 = 0x480#32 := by rw [hpcv]; decide
      simp only [pop8UnrollAOps, evalMegaBlock, execMegaMini, hst, cvA]
    have himAEq : (evalMegaBlock (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3]).2.1 = imA := by
      simp only [pop8UnrollAOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h10v,
        List.headD, List.tail_cons, i64w (0 : Int64) 0#32, i64w (4 : Int64) 4#32,
        i64w (8 : Int64) 8#32, i64w (12 : Int64) 12#32, imA]
    have hpB : MegaBlockPre 1 (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7] := by
      simp only [pop8UnrollBOps, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, cvA,
        h10v, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32, i64w (24 : Int64) 24#32,
        i64w (28 : Int64) 28#32, List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true]
      exact ⟨⟨trivial, hstk 16 (by decide) (by decide)⟩, ⟨trivial, hstk 20 (by decide) (by decide)⟩,
        ⟨trivial, hstk 24 (by decide) (by decide)⟩, ⟨trivial, hstk 28 (by decide) (by decide)⟩,
        trivial⟩
    have hrunB := coreIoExec_of_megaBlock 1 4 0x480 (pop8UnrollBOps 0x470 0) cert_c1Pop16B_d
      cvA imA [w4, w5, w6, w7] rfl hntv hnpv hldA hpB
    dsimp only at hrunB
    let cvB := { cv with pc := 0x490#32 }
    have hcBEq : (evalMegaBlock (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7]).1 = cvB := by
      have hst : (((0x480#32 + 4#32) + 4#32) + 4#32) + 4#32 = 0x490#32 := by decide
      simp only [pop8UnrollBOps, evalMegaBlock, execMegaMini, cvA, hst, cvB]
    have himBEq : (evalMegaBlock (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7]).2.1 = im1 := by
      simp only [pop8UnrollBOps, evalMegaBlock, execMegaMini, getSReg_with_pc, cvA, h10v,
        List.headD, List.tail_cons, i64w (16 : Int64) 16#32, i64w (20 : Int64) 20#32,
        i64w (24 : Int64) 24#32, i64w (28 : Int64) 28#32, im1]
    have hret := coreIoExec_jalr 1 0x490 .x1 cert_c1Pop16Ret_d cvB im1 rfl hntv hnpv hld1
      (by rw [getSReg_with_pc, hrav]; exact hraEv)
    have htrEq :
        ((evalMegaBlock (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3]).2.2.2 ++
         (evalMegaBlock (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7]).2.2.2) ++
        [(0x490#32, .pure)] = c1Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7 := rfl
    have hch1 : CoreIoExec 1 (evalMegaBlock (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3]).2.2.2
        (fun c im => c = cv ∧ im = im0) (fun c im => c = cvA ∧ im = imA) :=
      hrunA.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcAEq ▸ h.1, himAEq ▸ h.2.1⟩)
    have hch2 : CoreIoExec 1 (evalMegaBlock (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7]).2.2.2
        (fun c im => c = cvA ∧ im = imA) (fun c im => c = cvB ∧ im = im1) :=
      hrunB.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcBEq ▸ h.1, himBEq ▸ h.2.1⟩)
    have hch3 : CoreIoExec 1 [(0x490#32, .pure)]
        (fun c im => c = cvB ∧ im = im1)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im1) :=
      hret.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
        rw [h.1, getSReg_with_pc, hrav]; cases c0; rfl⟩, h.2.1⟩)
    have hch := (hch1.trans hch2).trans hch3
    rwa [htrEq] at hch
  exact ⟨c1Pop16Tr w0 w1 w2 w3 w4 w5 w6 w7, c1, im1, rfl, hex, rfl, hnt, hnp, hld1, hag1, hrd1,
    fun _ => rfl⟩

theorem c1_call_wait_exec (pc : Nat) (hjal : checkJalAt 1 pc .x1 (relI64 0x438 pc) 2 = true)
    (htgt : w32 pc + (relI64 0x438 pc).toBitVec.setWidth 32 = 0x438#32)
    (hret : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1,
      commProj tr = c1WaitComm ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c1Sp ∧
      ∀ reg, reg ≠ .x1 → reg ≠ .x27 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hj := coreIoExec_jal_tgt 1 pc .x1 (relI64 0x438 pc) 2 0x438#32 (w32 (pc + 2)) hjal
    (w32_add2 pc) htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x438#32 }
  obtain ⟨trW, c1, hcmW, hexW, hpc1, hnt1, hnp1, hreg1⟩ :=
    c1_wait_c0_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  refine ⟨(w32 pc, .pure) :: trW, c1, by rw [commProj_pure_cons, hcmW]; rfl,
    hj.trans (hexW.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, ?_, fun reg hr1 hr27 hr13 => ?_⟩
  · rw [hreg1 .x2 (by decide) (by decide)]
    simp [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, hsp]
  · rw [hreg1 reg hr27 hr13]
    simp [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, hr1]

theorem c1_call_ack_exec (pc : Nat) (hjal : checkJalAt 1 pc .x1 (relI64 0x444 pc) 2 = true)
    (htgt : w32 pc + (relI64 0x444 pc).toBitVec.setWidth 32 = 0x444#32)
    (hret : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1,
      commProj tr = [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c1Sp ∧
      ∀ reg, reg ≠ .x1 → reg ≠ .x13 → getSReg c1 reg = getSReg c0 reg := by
  have hw1 : isWritableSReg .x1 = true := by decide
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x444#32 }
  have hj : CoreIoExec 1 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 1 pc .x1 (relI64 0x444 pc) 2 0x444#32 (w32 (pc + 2)) hjal
      (w32_add2 pc) htgt (by decide) (setSReg c0 .x13 v) im0
      (by cases c0; exact hpc) (by cases c0; exact hnt) (by cases c0; exact hnp) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hreg1⟩ :=
    c1_ack_c0_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  refine ⟨(w32 pc, .pure) :: trA, c1, by rw [commProj_pure_cons, hcmA],
    hj.trans hexA, hpc1, hnt1, hnp1, ?_, fun reg hr1 hr13 => ?_⟩
  · rw [hreg1 .x2 (by decide)]
    simp [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, hsp]
  · rw [hreg1 reg hr13]
    simp [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, hr1]

theorem c1_call_pop16_ack_x13_exec (pc slot : Nat) (hslot : slot ≤ 4) (setupOp : MegaMiniOp)
    (hset : decodeMegaBlock 1 pc 1 = some [(pc, setupOp, 2)])
    (hjalP : checkJalAt 1 (pc + 2) .x1 (relI64 0x470 (pc + 2)) 2 = true)
    (htgtP : w32 (pc + 2) + (relI64 0x470 (pc + 2)).toBitVec.setWidth 32 = 0x470#32)
    (hretP : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (hjalA : checkJalAt 1 (pc + 4) .x1 (relI64 0x444 (pc + 4)) 2 = true)
    (htgtA : w32 (pc + 4) + (relI64 0x444 (pc + 4)).toBitVec.setWidth 32 = 0x444#32)
    (hretA : w32 (pc + 6) &&& ~~~1#32 = w32 (pc + 6))
    (hsetupOk : ∀ c : CSt, c.pc = w32 pc → getSReg c .x2 = c1Sp →
      ∀ im : Imem,
        MegaBlockPre 1 [(pc, setupOp, 2)] c im [] ∧
        (evalMegaBlock [(pc, setupOp, 2)] c im []).1 =
          { setSReg c .x10 (c1Slot slot) with pc := w32 (pc + 2) } ∧
        (evalMegaBlock [(pc, setupOp, 2)] c im []).2.1 = im ∧
        (evalMegaBlock [(pc, setupOp, 2)] c im []).2.2.2 = [(w32 pc, .pure)])
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 0) ++ [.evSet 0x80#24] ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 6) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧ getSReg c1 .x2 = c1Sp ∧
      imemAgreeOutside im0 im1 ((c1Slot slot).toNat / 4) ((c1Slot slot).toNat / 4 + 8) ∧
      readWords im1 (c1Slot slot) 8 = ws := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let cS := { setSReg c0 .x10 (c1Slot slot) with pc := w32 (pc + 2) }
  let cJ := { setSReg cS .x1 (w32 (pc + 4)) with pc := 0x470#32 }
  have hblkS : CoreIoExec 1 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hpcv : (setSReg c0 .x13 v).pc = w32 pc := by cases c0; exact hpc
    have hntv : (setSReg c0 .x13 v).trapped = false := by cases c0; exact hnt
    have hnpv : (setSReg c0 .x13 v).pendingWb = none := by cases c0; exact hnp
    have hspv : getSReg (setSReg c0 .x13 v) .x2 = c1Sp := by
      simp [getSReg_setSReg_ite _ hw13, hsp]
    have hSv := hsetupOk (setSReg c0 .x13 v) hpcv hspv im0
    have h1 := coreIoExec_of_megaBlock 1 1 pc [(pc, setupOp, 2)] hset
      (setSReg c0 .x13 v) im0 [] hpcv hntv hnpv hld hSv.1
    dsimp only at h1
    rw [hSv.2.2.2] at h1
    exact h1.conseq (fun _ _ h => h) (fun c im h =>
      ⟨⟨v, by rw [h.1, hSv.2.1]; cases c0; rfl⟩, by rw [h.2.1, hSv.2.2.1]⟩)
  have hjP : CoreIoExec 1 [(w32 (pc + 2), .pure)]
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 1 (pc + 2) .x1 (relI64 0x470 (pc + 2)) 2 0x470#32 (w32 (pc + 4))
      hjalP (w32_add2 (pc + 2))
      htgtP (by decide) (setSReg cS .x13 v) im0
      (by cases c0; rfl) (by cases c0; exact hnt) (by cases c0; exact hnp) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  have hSlotN := c1Slot_toNat (k := slot) (by omega)
  have hImg : megaImageBytes 1 = 2756 := by decide
  obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hag1, hrd1, hregP⟩ :=
    c1_pop8_x16_x13_exec cJ im0 (c1Slot slot) (w32 (pc + 4)) ws hwsLen rfl
      (by cases c0; exact hnt) (by cases c0; exact hnp) hld
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hretP
      (by simp [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10])
      (by omega) (by omega) (by omega)
  have hspP : getSReg cP .x2 = c1Sp := by
    rw [hregP .x2]
    simp [cJ, cS, getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, hsp]
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hsp1, _⟩ :=
    c1_call_ack_exec (pc + 4) hjalA htgtA hretA cP im1 hpcP hntP hnpP hld1 hspP
  refine ⟨_, c1, im1, ?_, ((hblkS.trans hjP).trans hexP).trans hexA,
    hpc1, hnt1, hnp1, hld1, hsp1, hag1, hrd1⟩
  simp only [commProj_append, hcmP, hcmA,
    show commProj [(w32 pc, .pure)] = [] from rfl,
    show commProj [(w32 (pc + 2), .pure)] = [] from rfl, List.nil_append]

theorem c1_call_wait_pop16_ack_exec (pc slot : Nat) (hslot : slot ≤ 4) (setupOp : MegaMiniOp)
    (hjalW : checkJalAt 1 pc .x1 (relI64 0x438 pc) 2 = true)
    (htgtW : w32 pc + (relI64 0x438 pc).toBitVec.setWidth 32 = 0x438#32)
    (hretW : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (hset : decodeMegaBlock 1 (pc + 2) 1 = some [(pc + 2, setupOp, 2)])
    (hjalP : checkJalAt 1 (pc + 4) .x1 (relI64 0x470 (pc + 4)) 2 = true)
    (htgtP : w32 (pc + 4) + (relI64 0x470 (pc + 4)).toBitVec.setWidth 32 = 0x470#32)
    (hretP : w32 (pc + 6) &&& ~~~1#32 = w32 (pc + 6))
    (hjalA : checkJalAt 1 (pc + 6) .x1 (relI64 0x444 (pc + 6)) 2 = true)
    (htgtA : w32 (pc + 6) + (relI64 0x444 (pc + 6)).toBitVec.setWidth 32 = 0x444#32)
    (hretA : w32 (pc + 8) &&& ~~~1#32 = w32 (pc + 8))
    (hsetupOk : ∀ c : CSt, c.pc = w32 (pc + 2) → getSReg c .x2 = c1Sp →
      ∀ im : Imem,
        MegaBlockPre 1 [(pc + 2, setupOp, 2)] c im [] ∧
        (evalMegaBlock [(pc + 2, setupOp, 2)] c im []).1 =
          { setSReg c .x10 (c1Slot slot) with pc := w32 (pc + 4) } ∧
        (evalMegaBlock [(pc + 2, setupOp, 2)] c im []).2.1 = im ∧
        (evalMegaBlock [(pc + 2, setupOp, 2)] c im []).2.2.2 = [(w32 (pc + 2), .pure)])
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = c1WaitPopAckComm ws ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 8) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧ getSReg c1 .x2 = c1Sp ∧
      imemAgreeOutside im0 im1 ((c1Slot slot).toNat / 4) ((c1Slot slot).toNat / 4 + 8) ∧
      readWords im1 (c1Slot slot) 8 = ws := by
  obtain ⟨trW, cW, hcmW, hexW, hpcW, hntW, hnpW, hspW, _⟩ :=
    c1_call_wait_exec pc hjalW htgtW hretW c0 im0 hpc hnt hnp hld hsp
  obtain ⟨trP, c1, im1, hcmP, hexP, hpc1, hnt1, hnp1, hld1, hsp1, hag1, hrd1⟩ :=
    c1_call_pop16_ack_x13_exec (pc + 2) slot hslot setupOp hset hjalP htgtP hretP hjalA htgtA
      hretA hsetupOk cW im0 ws hwsLen hpcW hntW hnpW hld hspW
  refine ⟨trW ++ trP, c1, im1, ?_, hexW.trans hexP, hpc1, hnt1, hnp1, hld1, hsp1, hag1, hrd1⟩
  rw [commProj_append, hcmW, hcmP, c1WaitPopAckComm, List.append_assoc]

theorem c1_call_pop19_slot_exec (pc slot : Nat) (hslot : slot ≤ 4) (off : Int64)
    (hoff : c1Sp + off.toBitVec.setWidth 32 = c1Slot slot)
    (hset : decodeMegaBlock 1 pc 1 = some [(pc, .imm .addi .x10 .x2 off, 2)])
    (hjal : checkJalAt 1 (pc + 2) .x1 (relI64 0x44c (pc + 2)) 2 = true)
    (htgt : w32 (pc + 2) + (relI64 0x44c (pc + 2)).toBitVec.setWidth 32 = 0x44c#32)
    (hret : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = ws.map (.fifoPop 3) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧ getSReg c1 .x2 = c1Sp ∧
      imemAgreeOutside im0 im1 ((c1Slot slot).toNat / 4) ((c1Slot slot).toNat / 4 + 8) ∧
      readWords im1 (c1Slot slot) 8 = ws := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x10 .x2 off, 2)]
  let rS := evalMegaBlock ops c0 im0 []
  have hblkS := coreIoExec_of_megaBlock 1 1 pc ops hset c0 im0 [] hpc hnt hnp hld
    (by simp [ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkS
  have hpcS : rS.1.pc = w32 (pc + 2) := by
    rw [evalMegaBlock_pc, hpc]
    apply BitVec.eq_of_toNat_eq; simp [ops, blockBytes, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hj := coreIoExec_jal_tgt 1 (pc + 2) .x1 (relI64 0x44c (pc + 2)) 2 0x44c#32 (w32 (pc + 4))
    hjal
    (w32_add2 (pc + 2))
    htgt (by decide) rS.1 im0 hpcS hntS hnpS hld
  let cJ := { setSReg rS.1 .x1 (w32 (pc + 4)) with pc := 0x44c#32 }
  have hSlotN := c1Slot_toNat (k := slot) (by omega)
  have hImg : megaImageBytes 1 = 2756 := by decide
  obtain ⟨trP, c1, im1, hcmP, hexP, hpc1, hnt1, hnp1, hld1, hag1, hrd1, hreg1⟩ :=
    c1_pop8_x19_exec cJ im0 (c1Slot slot) (w32 (pc + 4)) ws hwsLen rfl hntS hnpS hld
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
      (by simp [cJ, rS, ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, hsp, hoff])
      (by omega) (by omega) (by omega)
  refine ⟨_, c1, im1,
    by rw [commProj_append, commProj_append,
      show commProj (evalMegaBlock ops c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(w32 (pc + 2), .pure)] = [] from rfl, hcmP, List.nil_append, List.nil_append],
    hblkS.trans ((hj.trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, hld1, ?_, hag1, hrd1⟩
  rw [hreg1 .x2]
  simp [cJ, rS, ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
    getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, hsp]

theorem c1_call_push16_slot_exec (pc slot : Nat) (hslot : slot ≤ 4) (off : Int64)
    (hoff : c1Sp + off.toBitVec.setWidth 32 = c1Slot slot)
    (hset : decodeMegaBlock 1 pc 1 = some [(pc, .imm .addi .x10 .x2 off, 2)])
    (hjal : checkJalAt 1 (pc + 2) .x1 (relI64 0x494 (pc + 2)) 2 = true)
    (htgt : w32 (pc + 2) + (relI64 0x494 (pc + 2)).toBitVec.setWidth 32 = 0x494#32)
    (hret : w32 (pc + 4) &&& ~~~1#32 = w32 (pc + 4))
    (c0 : CSt) (im0 : Imem) (ws : L32) (hwsLen : ws.length = 8)
    (hrd : readWords im0 (c1Slot slot) 8 = ws)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1,
      commProj tr = ws.map (.fifoPush 0) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 4) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c1Sp := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  let ops : List (Nat × MegaMiniOp × Nat) := [(pc, .imm .addi .x10 .x2 off, 2)]
  let rS := evalMegaBlock ops c0 im0 []
  have hblkS := coreIoExec_of_megaBlock 1 1 pc ops hset c0 im0 [] hpc hnt hnp hld
    (by simp [ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkS
  have hpcS : rS.1.pc = w32 (pc + 2) := by
    rw [evalMegaBlock_pc, hpc]
    apply BitVec.eq_of_toNat_eq; simp [ops, blockBytes, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hj := coreIoExec_jal_tgt 1 (pc + 2) .x1 (relI64 0x494 (pc + 2)) 2 0x494#32 (w32 (pc + 4))
    hjal
    (w32_add2 (pc + 2))
    htgt (by decide) rS.1 im0 hpcS hntS hnpS hld
  let cJ := { setSReg rS.1 .x1 (w32 (pc + 4)) with pc := 0x494#32 }
  have hSlotN := c1Slot_toNat (k := slot) (by omega)
  obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hreg1⟩ :=
    c1_push8_x16_exec cJ im0 (c1Slot slot) (w32 (pc + 4)) ws hwsLen rfl hntS hnpS hld
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
      (by simp [cJ, rS, ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw10, hsp, hoff])
      (by omega) (by omega) hrd
  refine ⟨_, c1,
    by rw [commProj_append, commProj_append,
      show commProj (evalMegaBlock ops c0 im0 []).2.2.2 = [] from rfl,
      show commProj [(w32 (pc + 2), .pure)] = [] from rfl, hcmP, List.nil_append, List.nil_append],
    hblkS.trans ((hj.trans (hexP.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).conseq
      (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)),
    hpc1, hnt1, hnp1, ?_⟩
  rw [hreg1 .x2 (by decide)]
  simp [cJ, rS, ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
    getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, hsp]

theorem c1_call_slave_mul_x13_exec (pc : Nat)
    (hjal : checkJalAt 1 pc .x1 (relI64 0x218 pc) 2 = true)
    (htgt : w32 pc + (relI64 0x218 pc).toBitVec.setWidth 32 = 0x218#32)
    (hret : w32 (pc + 2) &&& ~~~1#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (aHi b : L32) (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = c1SlaveMulComm aHi b ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 2) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧ getSReg c1 .x2 = c1Sp ∧
      imemAgreeOutside im0 im1 ((c1Sp.toNat - 64) / 4) (c1Sp.toNat / 4) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x218#32 }
  have hj : CoreIoExec 1 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 1 pc .x1 (relI64 0x218 pc) 2 0x218#32 (w32 (pc + 2)) hjal
      (w32_add2 pc)
      htgt (by decide) (setSReg c0 .x13 v) im0
      (by cases c0; exact hpc) (by cases c0; exact hnt) (by cases c0; exact hnp) hld
    exact h1.conseq (fun _ _ h => h) (fun c im h => ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  obtain ⟨trM, c1, im1, hcmM, hexM, hpc1, hnt1, hnp1, hld1, hag1, _, hsp1⟩ :=
    fe_mul_2c_slave_x13_exec true cJ im0 aHi b c1Sp (w32 (pc + 2)) haLen hbLen rfl hnt hnp hld
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, hsp])
      (by simp [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by decide) (by decide) (by decide) hret
  exact ⟨(w32 pc, .pure) :: trM, c1, im1, by rw [commProj_pure_cons, hcmM]; rfl,
    hj.trans hexM, hpc1, hnt1, hnp1, hld1, hsp1, hag1⟩

theorem c1_call_push3_nodisp_exec (pc slotA slotB : Nat) (hA : slotA ≤ 4) (hB : slotB ≤ 4)
    (offA offB : Int64)
    (hoffA : c1Sp + offA.toBitVec.setWidth 32 = c1Slot slotA)
    (hoffB : c1Sp + offB.toBitVec.setWidth 32 = c1Slot slotB)
    (o0 o1 o2 : Int64)
    (ho0 : c1Sp + o0.toBitVec.setWidth 32 = c1Slot slotA + 0#32)
    (ho1 : c1Sp + o1.toBitVec.setWidth 32 = c1Slot slotA + 4#32)
    (ho2 : c1Sp + o2.toBitVec.setWidth 32 = c1Slot slotA + 8#32)
    (hblk : decodeMegaBlock 1 pc 5 = some
      [(pc + 0, .lwFifo 0 .x2 o0, 2), (pc + 2, .lwFifo 0 .x2 o1, 2),
       (pc + 4, .lwFifo 0 .x2 o2, 2), (pc + 6, .imm .addi .x11 .x2 offA, 2),
       (pc + 8, .imm .addi .x12 .x2 offB, 2)])
    (hjal : checkJalAt 1 (pc + 10) .x1 (relI64 0x254 (pc + 10)) 2 = true)
    (htgt : w32 (pc + 10) + (relI64 0x254 (pc + 10)).toBitVec.setWidth 32 = 0x254#32)
    (hret : w32 (pc + 12) &&& ~~~1#32 = w32 (pc + 12))
    (c0 : CSt) (im0 : Imem) (as bs : L32) (haLen : as.length = 8) (hbLen : bs.length = 8)
    (haRd : readWords im0 (c1Slot slotA) 8 = as)
    (hbRd : readWords im0 (c1Slot slotB) 8 = bs)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr c1 im1,
      commProj tr = (as.take 3).map (.fifoPush 0) ++
        (slaveProdWords (as.drop 3) bs).map (.fifoPush 0) ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = w32 (pc + 12) ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded 1 im1 ∧ getSReg c1 .x2 = c1Sp ∧
      imemAgreeOutside im0 im1 ((c1Sp.toNat - 64) / 4) (c1Sp.toNat / 4) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hAN := c1Slot_toNat (k := slotA) (by omega)
  have hBN := c1Slot_toNat (k := slotB) (by omega)
  have hspN : c1Sp.toNat = 0x0dc0 := by decide
  let ops : List (Nat × MegaMiniOp × Nat) :=
    [(pc + 0, .lwFifo 0 .x2 o0, 2), (pc + 2, .lwFifo 0 .x2 o1, 2),
     (pc + 4, .lwFifo 0 .x2 o2, 2), (pc + 6, .imm .addi .x11 .x2 offA, 2),
     (pc + 8, .imm .addi .x12 .x2 offB, 2)]
  have hloc : ∀ k, k < 3 → isLocalWordAddr (c1Slot slotA + w32 (4 * k)) := fun k hk =>
    addr_off_local (c1Slot slotA) (4 * k) (by rw [hAN]; omega) (by rw [hAN]; omega) (by omega)
  have hpre : MegaBlockPre 1 ops c0 im0 [] := by
    simp only [ops, MegaBlockPre, MegaMiniPre, execMegaMini, getSReg_with_pc, hsp,
      ho0, ho1, ho2]
    exact ⟨hloc 0 (by decide), hloc 1 (by decide), hloc 2 (by decide), trivial, trivial, trivial⟩
  let rS := evalMegaBlock ops c0 im0 []
  have hblkS := coreIoExec_of_megaBlock 1 5 pc ops hblk c0 im0 [] hpc hnt hnp hld hpre
  dsimp only at hblkS
  have hpcS : rS.1.pc = w32 (pc + 10) := by
    rw [evalMegaBlock_pc, hpc]
    apply BitVec.eq_of_toNat_eq; simp [ops, blockBytes, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hj := coreIoExec_jal_tgt 1 (pc + 10) .x1 (relI64 0x254 (pc + 10)) 2 0x254#32 (w32 (pc + 12))
    hjal (w32_add2 (pc + 10))
    htgt (by decide) rS.1 im0 hpcS hntS hnpS hld
  let cJ := { setSReg rS.1 .x1 (w32 (pc + 12)) with pc := 0x254#32 }
  have hsp8 := readWords_append im0 (c1Slot slotA) 3 5 (by omega)
  rw [haRd] at hsp8
  have haDrop : readWords im0 (c1Slot slotA + 12#32) 5 = as.drop 3 := by
    have hdr := congrArg (List.drop 3) hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using hdr.symm
  have hregS : getSReg rS.1 .x2 = c1Sp ∧ getSReg rS.1 .x11 = c1Slot slotA ∧
      getSReg rS.1 .x12 = c1Slot slotB := by
    simp only [rS, ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
      hsp, hoffA, hoffB, and_self]
  have hImg : megaImageBytes 1 = 2756 := by decide
  obtain ⟨trM, c1, im1, hcmM, hexM, hpc1, hnt1, hnp1, hld1, hag1, _, hsp1⟩ :=
    fe_mul_2c_nodisp_slave_exec true cJ im0 (as.drop 3) bs (c1Slot slotA) (c1Slot slotB)
      c1Sp (w32 (pc + 12)) (by simp [haLen]) hbLen rfl
      (by simp only [cJ, setSReg_trapped, hntS])
      (by simp only [cJ, setSReg_pendingWb, hnpS]) hld
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregS.1])
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregS.2.1])
      (by simp only [cJ, getSReg_with_pc, getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte,
        hregS.2.2])
      (by change megaImageBytes 1 + 64 ≤ c1Sp.toNat; rw [hImg, hspN]; omega)
      (by omega) (by omega) hret
      (by omega) (by omega) haDrop (Or.inr (by omega))
      (by omega) (by omega) hbRd (Or.inr (by omega))
  have hcmS : commProj (evalMegaBlock ops c0 im0 []).2.2.2 = (as.take 3).map (.fifoPush 0) := by
    have hrdK : ∀ k (hk : k < 3),
        im0.readWord ((c1Slot slotA + w32 (4 * k)).extractLsb' 2 10) = as[k]'(by omega) := by
      intro k hk
      have h := readWords_getElem im0 (c1Slot slotA) 8 k (by omega) (by omega)
      simp only [haRd] at h
      exact h.symm
    rcases has : as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _⟩⟩⟩ <;> try (simp [has] at haLen)
    have h0 := hrdK 0 (by decide)
    have h1 := hrdK 1 (by decide)
    have h2 := hrdK 2 (by decide)
    simp only [has, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    have h0' : im0.readWord ((c1Slot slotA + 0#32).extractLsb' 2 10) = a0 := h0
    have h1' : im0.readWord ((c1Slot slotA + 4#32).extractLsb' 2 10) = a1 := h1
    have h2' : im0.readWord ((c1Slot slotA + 8#32).extractLsb' 2 10) = a2 := h2
    have htrS : (evalMegaBlock ops c0 im0 []).2.2.2 =
        [(w32 (pc + 0), .fifoPush 0 a0), (w32 (pc + 2), .fifoPush 0 a1),
         (w32 (pc + 4), .fifoPush 0 a2), (w32 (pc + 6), .pure), (w32 (pc + 8), .pure)] := by
      simp only [ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp, ho0, ho1, ho2,
        h0', h1', h2']
    rw [htrS]; rfl
  have himS : (evalMegaBlock ops c0 im0 []).2.1 = im0 := rfl
  have hrun : CoreIoExec 1 ((evalMegaBlock ops c0 im0 []).2.2.2 ++ ([(w32 (pc + 10), .pure)] ++
    trM))
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 1 im) :=
    (hblkS.conseq (fun _ _ h => h) (fun c im h => ⟨h.1, himS ▸ h.2.1⟩)).trans
      (hj.trans (hexM.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)))
  have hcmAll : commProj ((evalMegaBlock ops c0 im0 []).2.2.2 ++ ([(w32 (pc + 10), .pure)] ++
    trM)) =
      (as.take 3).map (.fifoPush 0) ++ (slaveProdWords (as.drop 3) bs).map (.fifoPush 0) := by
    rw [commProj_append, commProj_append, hcmS,
      show commProj [(w32 (pc + 10), .pure)] = [] from rfl, hcmM, List.nil_append]
    rfl
  exact ⟨_, c1, im1, hcmAll, hrun, hpc1, hnt1, hnp1, hld1, hsp1, hag1⟩

/-! ## 3. Decode Certificates & `c1_dbl_body_exec` (`0x07a4` → `ret` at `0x0814`) -/

private theorem cert_dblPro : decodeMegaBlock 1 0x7a4 1 = some [(0x7a4, .sw .x1 .x2 548, 4)] := by
  decide
private theorem cert_dblW1J : checkJalAt 1 0x7a8 .x1 (0x218 - 0x7a8) 2 = true := by decide
private theorem cert_dblW1W : checkJalAt 1 0x7aa .x1 (0x438 - 0x7aa) 2 = true := by decide
private theorem cert_dblW1S :
    decodeMegaBlock 1 0x7ac 1 = some [(0x7ac, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_dblW1P : checkJalAt 1 0x7ae .x1 (0x470 - 0x7ae) 2 = true := by decide
private theorem cert_dblW1A : checkJalAt 1 0x7b0 .x1 (0x444 - 0x7b0) 2 = true := by decide
private theorem cert_dblSub1 : decodeMegaBlock 1 0x7b2 3 = some
    [(0x7b2, .imm .addi .x10 .x2 64, 2), (0x7b4, .bin .add .x11 .x0 .x2, 2),
     (0x7b6, .imm .addi .x12 .x2 32, 2)] := by decide
private theorem cert_dblSub1J : checkJalAt 1 0x7b8 .x1 (0x8 - 0x7b8) 2 = true := by decide
private theorem cert_dblPop3S :
    decodeMegaBlock 1 0x7ba 1 = some [(0x7ba, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_dblPop3P : checkJalAt 1 0x7bc .x1 (0x470 - 0x7bc) 2 = true := by decide
private theorem cert_dblPop3A : checkJalAt 1 0x7be .x1 (0x444 - 0x7be) 2 = true := by decide
private theorem cert_dblW2 : decodeMegaBlock 1 0x7c0 5 = some
    [(0x7c0, .lwFifo 0 .x2 64, 2), (0x7c2, .lwFifo 0 .x2 68, 2),
     (0x7c4, .lwFifo 0 .x2 72, 2), (0x7c6, .imm .addi .x11 .x2 64, 2),
     (0x7c8, .imm .addi .x12 .x2 96, 2)] := by decide
private theorem cert_dblW2J : checkJalAt 1 0x7ca .x1 (0x254 - 0x7ca) 2 = true := by decide
private theorem cert_dblW3W : checkJalAt 1 0x7cc .x1 (0x438 - 0x7cc) 2 = true := by decide
private theorem cert_dblW3S :
    decodeMegaBlock 1 0x7ce 1 = some [(0x7ce, .imm .addi .x10 .x2 128, 2)] := by decide
private theorem cert_dblW3P : checkJalAt 1 0x7d0 .x1 (0x470 - 0x7d0) 2 = true := by decide
private theorem cert_dblW3A : checkJalAt 1 0x7d2 .x1 (0x444 - 0x7d2) 2 = true := by decide
private theorem cert_dblW3Set : decodeMegaBlock 1 0x7d4 2 = some
    [(0x7d4, .imm .addi .x11 .x2 128, 2), (0x7d6, .imm .addi .x12 .x2 128, 2)] := by decide
private theorem cert_dblW3J : checkJalAt 1 0x7d8 .x1 (0x254 - 0x7d8) 2 = true := by decide
private theorem cert_dblP19A_S :
    decodeMegaBlock 1 0x7da 1 = some [(0x7da, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_dblP19A_J : checkJalAt 1 0x7dc .x1 (0x44c - 0x7dc) 2 = true := by decide
private theorem cert_dblW4W : checkJalAt 1 0x7de .x1 (0x438 - 0x7de) 2 = true := by decide
private theorem cert_dblW4S :
    decodeMegaBlock 1 0x7e0 1 = some [(0x7e0, .imm .addi .x10 .x2 96, 2)] := by decide
private theorem cert_dblW4P : checkJalAt 1 0x7e2 .x1 (0x470 - 0x7e2) 2 = true := by decide
private theorem cert_dblW4A : checkJalAt 1 0x7e4 .x1 (0x444 - 0x7e4) 2 = true := by decide
private theorem cert_dblSub2 : decodeMegaBlock 1 0x7e6 3 = some
    [(0x7e6, .imm .addi .x10 .x2 64, 2), (0x7e8, .imm .addi .x11 .x2 32, 2),
     (0x7ea, .imm .addi .x12 .x2 96, 2)] := by decide
private theorem cert_dblSub2J : checkJalAt 1 0x7ec .x1 (0x8 - 0x7ec) 2 = true := by decide
private theorem cert_dblW4 : decodeMegaBlock 1 0x7ee 5 = some
    [(0x7ee, .lwFifo 0 .x2 64, 2), (0x7f0, .lwFifo 0 .x2 68, 2),
     (0x7f2, .lwFifo 0 .x2 72, 2), (0x7f4, .imm .addi .x11 .x2 64, 2),
     (0x7f6, .imm .addi .x12 .x2 128, 2)] := by decide
private theorem cert_dblW4J : checkJalAt 1 0x7f8 .x1 (0x254 - 0x7f8) 2 = true := by decide
private theorem cert_dblP19B_S :
    decodeMegaBlock 1 0x7fa 1 = some [(0x7fa, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_dblP19B_J : checkJalAt 1 0x7fc .x1 (0x44c - 0x7fc) 2 = true := by decide
private theorem cert_dblHlv : decodeMegaBlock 1 0x7fe 2 = some
    [(0x7fe, .imm .addi .x10 .x2 32, 2), (0x800, .imm .addi .x11 .x2 32, 2)] := by decide
private theorem cert_dblHlvJ : checkJalAt 1 0x802 .x1 (0x188 - 0x802) 2 = true := by decide
private theorem cert_dblPushS :
    decodeMegaBlock 1 0x804 1 = some [(0x804, .imm .addi .x10 .x2 32, 2)] := by decide
private theorem cert_dblPushJ : checkJalAt 1 0x806 .x1 (0x494 - 0x806) 2 = true := by decide
private theorem cert_dblFinW : checkJalAt 1 0x808 .x1 (0x438 - 0x808) 2 = true := by decide
private theorem cert_dblFinS :
    decodeMegaBlock 1 0x80a 1 = some [(0x80a, .bin .add .x10 .x0 .x2, 2)] := by decide
private theorem cert_dblFinP : checkJalAt 1 0x80c .x1 (0x470 - 0x80c) 2 = true := by decide
private theorem cert_dblFinA : checkJalAt 1 0x80e .x1 (0x444 - 0x80e) 2 = true := by decide
private theorem cert_dblEpi :
    decodeMegaBlock 1 0x810 1 = some [(0x810, .lw .x1 .x2 548, 4)] := by decide
private theorem cert_dblRet : checkJalrAt 1 0x814 .x1 = true := by decide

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
  have h0 : getSReg c .x0 = 0#32 := rfl
  have hsp0 : (0#32 : W32) + c1Sp = c1Slot 0 := by decide
  simp only [MegaBlockPre, MegaMiniPre, evalMegaBlock, execMegaMini, evalMegaBinOp,
    hpc, hsp, h0, hsp0, hpc2, and_self]

private theorem c1_dbl_body_core (c0 : CSt) (im0 : Imem) (ra : W32)
    (accX w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New d dX y0h : L32)
    (haccL : accX.length = 8) (haccLt : words32Nat accX < p256)
    (hw1aL : w1aHi.length = 5) (hw1bL : w1b.length = 8)
    (hz2L : z2.length = 8) (hz2Lt : words32Nat z2 < p256)
    (hxpL : xPlusZ2.length = 8) (hy1L : y1.length = 8)
    (hw3L : w3Res.length = 8) (hw3Lt : words32Nat w3Res < p256)
    (hx3L : x3.length = 8) (hx3Lt : words32Nat x3 < p256)
    (hy0L : y0.length = 8) (hy0Lt : words32Nat y0 < p256)
    (hx3nL : x3New.length = 8)
    (hdEq : natToWords32 8 (fpSub (words32Nat accX) (words32Nat z2)) = d)
    (hdXEq : natToWords32 8 (fpSub (words32Nat w3Res) (words32Nat x3)) = dX)
    (hy0hEq : natToWords32 8 ((words32Nat y0 + (words32Nat y0 % 2) * p256) / 2) = y0h)
    (haccRd : readWords im0 (c1Slot 0) 8 = accX)
    (hpc : c0.pc = 0x7a4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c1DblBodyCommCore w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New d dX y0h ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = x3New ∧
      c1DblPreserves im0 im1 := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h548S : isMegaStackWordAddr 1 (c1Sp + 548#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hdL : d.length = 8 := by rw [← hdEq]; exact natToWords32_length ..
  have hdXL : dX.length = 8 := by rw [← hdXEq]; exact natToWords32_length ..
  have hy0hL : y0h.length = 8 := by rw [← hy0hEq]; exact natToWords32_length ..
  -- 0. Prologue: sw ra, 0x224(sp) (preserving ∃ v on x13)
  let imP := im0.writeWord ((c1Sp + 548#32).extractLsb' 2 10) ra
  let cP := { c0 with pc := 0x7a8#32 }
  have hldP : MegaImemLoaded 1 imP := megaImemLoaded_writeWord_stack hld h548S
  have hagP : imemAgreeOutside im0 imP 1017 1018 :=
    imemAgreeOutside_writeWord_addr (a := c1Sp + 548#32) (by decide) (by decide) (by decide)
  have hpresP : c1DblPreserves im0 imP := c1DblPreserves_of_ra hagP
  have hblkP : CoreIoExec 1 [(0x7a4#32, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cP .x13 v) ∧ im = imP) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_of_megaBlock 1 1 0x7a4 [(0x7a4, .sw .x1 .x2 548, 4)] cert_dblPro
      (setSReg c0 .x13 v) im0 [] (by cases c0; exact hpc) (by cases c0; exact hnt)
      (by cases c0; exact hnp) hld
      (by simp [MegaBlockPre, MegaMiniPre, getSReg_setSReg_ite _ hw13, hsp, h548S])
    dsimp only [evalMegaBlock, execMegaMini] at h1
    have hpcv : (setSReg c0 .x13 v).pc = 0x7a4#32 := by cases c0; exact hpc
    have hspv : getSReg (setSReg c0 .x13 v) .x2 = c1Sp := by
      simp [getSReg_setSReg_ite _ hw13, hsp]
    have hrav : getSReg (setSReg c0 .x13 v) .x1 = ra := by
      simp [getSReg_setSReg_ite _ hw13, hra]
    simp only [hpcv, hspv, hrav, i64w (548 : Int64) 548#32] at h1
    exact h1.conseq (fun _ _ h => h) (fun c im h =>
      ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  -- 1. Wave 1: jal fe_mul_2c_slave (consumes ∃ v on x13)
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hsp1, hag1⟩ :=
    c1_call_slave_mul_x13_exec 0x7a8 cert_dblW1J (by decide) (by decide)
      cP imP w1aHi w1b hw1aL hw1bL rfl hnt hnp hldP hsp
  have hpres1 : c1DblPreserves im0 im1 :=
    c1DblPreserves_trans hpresP (c1DblPreserves_of_agree hag1 (by decide))
  -- 2. Wait + pop z2 into slot 1 + ack
  obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, hag2, hz2Rd2⟩ :=
    c1_call_wait_pop16_ack_exec 0x7aa 1 (by decide) (.imm .addi .x10 .x2 32)
      cert_dblW1W (by decide) (by decide) cert_dblW1S cert_dblW1P (by decide) (by decide)
      cert_dblW1A (by decide) (by decide)
      (c1_setup_addi_ok 0x7ac 1 32 (by decide) (by decide))
      c1 im1 z2 hz2L hpc1 hnt1 hnp1 hld1 hsp1
  have hpres2 : c1DblPreserves im0 im2 :=
    c1DblPreserves_trans hpres1 (c1DblPreserves_of_agree hag2 (by decide))
  have haccRd2 : readWords im2 (c1Slot 0) 8 = accX := by
    rw [c1Slot_agree_ne (by decide) (by decide) (by decide) hag2,
      c1Slot_agree_below (by decide) hag1,
      readWords_eq_of_agreeOutside hagP (by decide) (by decide) (by decide), haccRd]
  -- 3. fe_sub: slot 2 := accX - z2 = d
  let sub1Ops : List (Nat × MegaMiniOp × Nat) :=
    [(0x7b2, .imm .addi .x10 .x2 64, 2), (0x7b4, .bin .add .x11 .x0 .x2, 2),
     (0x7b6, .imm .addi .x12 .x2 32, 2)]
  let rSub1 := evalMegaBlock sub1Ops c2 im2 []
  have hblkSub1 := coreIoExec_of_megaBlock 1 3 0x7b2 sub1Ops cert_dblSub1 c2 im2 []
    hpc2 hnt2 hnp2 hld2 (by simp [sub1Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkSub1
  have hpcS1 : rSub1.1.pc = 0x7b8#32 := by rw [evalMegaBlock_pc, hpc2]; decide
  have hntS1 : rSub1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt2
  have hnpS1 : rSub1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp2
  have hjS1 := coreIoExec_jal_tgt 1 0x7b8 .x1 (0x8 - 0x7b8) 2 0x8#32 0x7ba#32 cert_dblSub1J
    (by decide) (by decide) (by decide) rSub1.1 im2 hpcS1 hntS1 hnpS1 hld2
  let cJS1 := { setSReg rSub1.1 .x1 0x7ba#32 with pc := 0x8#32 }
  obtain ⟨trS1, c3, im3, hcmS1, hexS1, hpc3, hnt3, hnp3, hld3, hag3, hdRd3, _, hsp3⟩ :=
    fe_sub_exec 1 (Or.inr (Or.inl rfl)) cJS1 im2 (c1Slot 2) (c1Slot 0) (c1Slot 1) 0x7ba#32
      accX z2 haccL hz2L haccLt hz2Lt rfl hntS1 hnpS1 hld2
      (by simp [cJS1, rSub1, sub1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_same _ hw10, hsp2]; decide)
      (by simp only [cJS1, rSub1, sub1Ops, evalMegaBlock, execMegaMini, evalMegaBinOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_same _ hw11, getSReg_setSReg_ite _ hw10, reduceCtorEq, ↓reduceIte,
        hsp2, getSReg_x0]; decide)
      (by simp only [cJS1, rSub1, sub1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte,
        hsp2]; decide)
      (by simp [cJS1, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) haccRd2
      (by decide) (by decide) hz2Rd2
  rw [hdEq] at hdRd3
  have hsp3' : getSReg c3 .x2 = c1Sp := by
    rw [hsp3]; simp [cJS1, rSub1, sub1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, hsp2]
  have hpres3 : c1DblPreserves im0 im3 :=
    c1DblPreserves_trans hpres2 (c1DblPreserves_of_agree hag3 (by decide))
  -- 4. Pop xPlusZ2 into slot 3 + ack
  obtain ⟨tr4, c4, im4, hcm4, hex4, hpc4, hnt4, hnp4, hld4, hsp4, hag4, hxpRd4⟩ :=
    c1_call_pop16_ack_x13_exec 0x7ba 3 (by decide) (.imm .addi .x10 .x2 96)
      cert_dblPop3S cert_dblPop3P (by decide) (by decide) cert_dblPop3A (by decide) (by decide)
      (c1_setup_addi_ok 0x7ba 3 96 (by decide) (by decide))
      c3 im3 xPlusZ2 hxpL hpc3 hnt3 hnp3 hld3 hsp3'
  have hpres4 : c1DblPreserves im0 im4 :=
    c1DblPreserves_trans hpres3 (c1DblPreserves_of_agree hag4 (by decide))
  have hdRd4 : readWords im4 (c1Slot 2) 8 = d :=
    (c1Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans hdRd3
  -- 5. Wave 2: push d[0..2] + fe_mul_2c_nodisp_slave(d, xPlusZ2)
  obtain ⟨tr5, c5, im5, hcm5, hex5, hpc5, hnt5, hnp5, hld5, hsp5, hag5⟩ :=
    c1_call_push3_nodisp_exec 0x7c0 2 3 (by decide) (by decide) 64 96 (by decide) (by decide)
      64 68 72 (by decide) (by decide) (by decide)
      cert_dblW2 cert_dblW2J (by decide) (by decide)
      c4 im4 d xPlusZ2 hdL hxpL hdRd4 hxpRd4 hpc4 hnt4 hnp4 hld4 hsp4
  have hpres5 : c1DblPreserves im0 im5 :=
    c1DblPreserves_trans hpres4 (c1DblPreserves_of_agree hag5 (by decide))
  -- 6. Wait + pop y1 into slot 4 + ack
  obtain ⟨tr6, c6, im6, hcm6, hex6, hpc6, hnt6, hnp6, hld6, hsp6, hag6, hy1Rd6⟩ :=
    c1_call_wait_pop16_ack_exec 0x7cc 4 (by decide) (.imm .addi .x10 .x2 128)
      cert_dblW3W (by decide) (by decide) cert_dblW3S cert_dblW3P (by decide) (by decide)
      cert_dblW3A (by decide) (by decide)
      (c1_setup_addi_ok 0x7ce 4 128 (by decide) (by decide))
      c5 im5 y1 hy1L hpc5 hnt5 hnp5 hld5 hsp5
  have hpres6 : c1DblPreserves im0 im6 :=
    c1DblPreserves_trans hpres5 (c1DblPreserves_of_agree hag6 (by decide))
  -- 7. Wave 3: fe_mul_2c_nodisp_slave(y1, y1)
  let w3Ops : List (Nat × MegaMiniOp × Nat) :=
    [(0x7d4, .imm .addi .x11 .x2 128, 2), (0x7d6, .imm .addi .x12 .x2 128, 2)]
  let rW3 := evalMegaBlock w3Ops c6 im6 []
  have hblkW3 := coreIoExec_of_megaBlock 1 2 0x7d4 w3Ops cert_dblW3Set c6 im6 []
    hpc6 hnt6 hnp6 hld6 (by simp [w3Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkW3
  have hpcW3 : rW3.1.pc = 0x7d8#32 := by rw [evalMegaBlock_pc, hpc6]; decide
  have hntW3 : rW3.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt6
  have hnpW3 : rW3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp6
  have hjW3 := coreIoExec_jal_tgt 1 0x7d8 .x1 (0x254 - 0x7d8) 2 0x254#32 0x7da#32 cert_dblW3J
    (by decide) (by decide) (by decide) rW3.1 im6 hpcW3 hntW3 hnpW3 hld6
  let cJW3 := { setSReg rW3.1 .x1 0x7da#32 with pc := 0x254#32 }
  have hy1Drop : readWords im6 (c1Slot 4 + 12#32) 5 = y1.drop 3 := by
    have hsp8 := readWords_append im6 (c1Slot 4) 3 5 (by decide)
    rw [hy1Rd6] at hsp8
    have hdr := congrArg (List.drop 3) hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using hdr.symm
  obtain ⟨tr7, c7, im7, hcm7, hex7, hpc7, hnt7, hnp7, hld7, hag7, _, hsp7⟩ :=
    fe_mul_2c_nodisp_slave_exec true cJW3 im6 (y1.drop 3) y1 (c1Slot 4) (c1Slot 4) c1Sp 0x7da#32
      (by simp [hy1L]) hy1L rfl hntW3 hnpW3 hld6
      (by simp [cJW3, rW3, w3Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, hsp6])
      (by simp [cJW3, getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by simp only [cJW3, rW3, w3Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw12,
        getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, hsp6]; decide)
      (by simp only [cJW3, rW3, w3Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte, hsp6]; decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hy1Drop (Or.inr (by decide))
      (by decide) (by decide) hy1Rd6 (Or.inr (by decide))
  have hpres7 : c1DblPreserves im0 im7 :=
    c1DblPreserves_trans hpres6 (c1DblPreserves_of_agree hag7 (by decide))
  -- 8. Pop w3Res from F3 into slot 1
  obtain ⟨tr8, c8, im8, hcm8, hex8, hpc8, hnt8, hnp8, hld8, hsp8, hag8, hw3Rd8⟩ :=
    c1_call_pop19_slot_exec 0x7da 1 (by decide) 32 (by decide)
      cert_dblP19A_S cert_dblP19A_J (by decide) (by decide)
      c7 im7 w3Res hw3L hpc7 hnt7 hnp7 hld7 hsp7
  have hpres8 : c1DblPreserves im0 im8 :=
    c1DblPreserves_trans hpres7 (c1DblPreserves_of_agree hag8 (by decide))
  -- 9. Wait + pop x3 into slot 3 + ack
  obtain ⟨tr9, c9, im9, hcm9, hex9, hpc9, hnt9, hnp9, hld9, hsp9, hag9, hx3Rd9⟩ :=
    c1_call_wait_pop16_ack_exec 0x7de 3 (by decide) (.imm .addi .x10 .x2 96)
      cert_dblW4W (by decide) (by decide) cert_dblW4S cert_dblW4P (by decide) (by decide)
      cert_dblW4A (by decide) (by decide)
      (c1_setup_addi_ok 0x7e0 3 96 (by decide) (by decide))
      c8 im8 x3 hx3L hpc8 hnt8 hnp8 hld8 hsp8
  have hpres9 : c1DblPreserves im0 im9 :=
    c1DblPreserves_trans hpres8 (c1DblPreserves_of_agree hag9 (by decide))
  have hw3Rd9 : readWords im9 (c1Slot 1) 8 = w3Res :=
    (c1Slot_agree_ne (by decide) (by decide) (by decide) hag9).trans hw3Rd8
  -- 10. fe_sub: slot 2 := w3Res - x3 = dX
  let sub2Ops : List (Nat × MegaMiniOp × Nat) :=
    [(0x7e6, .imm .addi .x10 .x2 64, 2), (0x7e8, .imm .addi .x11 .x2 32, 2),
     (0x7ea, .imm .addi .x12 .x2 96, 2)]
  let rSub2 := evalMegaBlock sub2Ops c9 im9 []
  have hblkSub2 := coreIoExec_of_megaBlock 1 3 0x7e6 sub2Ops cert_dblSub2 c9 im9 []
    hpc9 hnt9 hnp9 hld9 (by simp [sub2Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkSub2
  have hpcS2 : rSub2.1.pc = 0x7ec#32 := by rw [evalMegaBlock_pc, hpc9]; decide
  have hntS2 : rSub2.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt9
  have hnpS2 : rSub2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp9
  have hjS2 := coreIoExec_jal_tgt 1 0x7ec .x1 (0x8 - 0x7ec) 2 0x8#32 0x7ee#32 cert_dblSub2J
    (by decide) (by decide) (by decide) rSub2.1 im9 hpcS2 hntS2 hnpS2 hld9
  let cJS2 := { setSReg rSub2.1 .x1 0x7ee#32 with pc := 0x8#32 }
  obtain ⟨trS2, c10, im10, hcmS2, hexS2, hpc10, hnt10, hnp10, hld10, hag10, hdXRd10, _, hsp10⟩ :=
    fe_sub_exec 1 (Or.inr (Or.inl rfl)) cJS2 im9 (c1Slot 2) (c1Slot 1) (c1Slot 3) 0x7ee#32
      w3Res x3 hw3L hx3L hw3Lt hx3Lt rfl hntS2 hnpS2 hld9
      (by simp only [cJS2, rSub2, sub2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte,
        hsp9]; decide)
      (by simp only [cJS2, rSub2, sub2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte,
        hsp9]; decide)
      (by simp only [cJS2, rSub2, sub2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw11, getSReg_setSReg_same _ hw12, reduceCtorEq, ↓reduceIte,
        hsp9]; decide)
      (by simp [cJS2, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hw3Rd9
      (by decide) (by decide) hx3Rd9
  rw [hdXEq] at hdXRd10
  have hsp10' : getSReg c10 .x2 = c1Sp := by
    rw [hsp10]; simp [cJS2, rSub2, sub2Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, hsp9]
  have hpres10 : c1DblPreserves im0 im10 :=
    c1DblPreserves_trans hpres9 (c1DblPreserves_of_agree hag10 (by decide))
  have hy1Rd10 : readWords im10 (c1Slot 4) 8 = y1 := by
    rw [c1Slot_agree_ne (by decide) (by decide) (by decide) hag10,
      c1Slot_agree_ne (by decide) (by decide) (by decide) hag9,
      c1Slot_agree_ne (by decide) (by decide) (by decide) hag8,
      c1Slot_agree_below (by decide) hag7, hy1Rd6]
  -- 11. Wave 4: push dX[0..2] + fe_mul_2c_nodisp_slave(dX, y1)
  obtain ⟨tr11, c11, im11, hcm11, hex11, hpc11, hnt11, hnp11, hld11, hsp11, hag11⟩ :=
    c1_call_push3_nodisp_exec 0x7ee 2 4 (by decide) (by decide) 64 128 (by decide) (by decide)
      64 68 72 (by decide) (by decide) (by decide)
      cert_dblW4 cert_dblW4J (by decide) (by decide)
      c10 im10 dX y1 hdXL hy1L hdXRd10 hy1Rd10 hpc10 hnt10 hnp10 hld10 hsp10'
  have hpres11 : c1DblPreserves im0 im11 :=
    c1DblPreserves_trans hpres10 (c1DblPreserves_of_agree hag11 (by decide))
  -- 12. Pop y0 from F3 into slot 1
  obtain ⟨tr12, c12, im12, hcm12, hex12, hpc12, hnt12, hnp12, hld12, hsp12, hag12, hy0Rd12⟩ :=
    c1_call_pop19_slot_exec 0x7fa 1 (by decide) 32 (by decide)
      cert_dblP19B_S cert_dblP19B_J (by decide) (by decide)
      c11 im11 y0 hy0L hpc11 hnt11 hnp11 hld11 hsp11
  have hpres12 : c1DblPreserves im0 im12 :=
    c1DblPreserves_trans hpres11 (c1DblPreserves_of_agree hag12 (by decide))
  -- 13. fe_halve: slot 1 := y0h
  let hlvOps : List (Nat × MegaMiniOp × Nat) :=
    [(0x7fe, .imm .addi .x10 .x2 32, 2), (0x800, .imm .addi .x11 .x2 32, 2)]
  let rHlv := evalMegaBlock hlvOps c12 im12 []
  have hblkHlv := coreIoExec_of_megaBlock 1 2 0x7fe hlvOps cert_dblHlv c12 im12 []
    hpc12 hnt12 hnp12 hld12 (by simp [hlvOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkHlv
  have hpcHlv : rHlv.1.pc = 0x802#32 := by rw [evalMegaBlock_pc, hpc12]; decide
  have hntHlv : rHlv.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt12
  have hnpHlv : rHlv.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp12
  have hjHlv := coreIoExec_jal_tgt 1 0x802 .x1 (0x188 - 0x802) 2 0x188#32 0x804#32 cert_dblHlvJ
    (by decide) (by decide) (by decide) rHlv.1 im12 hpcHlv hntHlv hnpHlv hld12
  let cJHlv := { setSReg rHlv.1 .x1 0x804#32 with pc := 0x188#32 }
  obtain ⟨tr13, c13, im13, hcm13, hex13, hpc13, hnt13, hnp13, hld13, hag13, hy0hRd13, _, hsp13⟩ :=
    c1_fe_halve_exec cJHlv im12 (c1Slot 1) (c1Slot 1) 0x804#32 y0 hy0L hy0Lt rfl hntHlv hnpHlv
      hld12
      (by simp only [cJHlv, rHlv, hlvOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hsp12]; decide)
      (by simp only [cJHlv, rHlv, hlvOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, hsp12]; decide)
      (by simp [cJHlv, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hy0Rd12 (Or.inr (Or.inr rfl))
  rw [hy0hEq] at hy0hRd13
  have hsp13' : getSReg c13 .x2 = c1Sp := by
    rw [hsp13]; simp [cJHlv, rHlv, hlvOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11, hsp12]
  have hpres13 : c1DblPreserves im0 im13 :=
    c1DblPreserves_trans hpres12 (c1DblPreserves_of_agree hag13 (by decide))
  -- 14. Push y0h to F0
  obtain ⟨tr14, c14, hcm14, hex14, hpc14, hnt14, hnp14, hsp14⟩ :=
    c1_call_push16_slot_exec 0x804 1 (by decide) 32 (by decide)
      cert_dblPushS cert_dblPushJ (by decide) (by decide)
      c13 im13 y0h hy0hL hy0hRd13 hpc13 hnt13 hnp13 hld13 hsp13'
  -- 15. Wait + pop x3New into slot 0 + ack
  obtain ⟨tr15, c15, im15, hcm15, hex15, hpc15, hnt15, hnp15, hld15, hsp15, hag15, hx3nRd15⟩ :=
    c1_call_wait_pop16_ack_exec 0x808 0 (by decide) (.bin .add .x10 .x0 .x2)
      cert_dblFinW (by decide) (by decide) cert_dblFinS cert_dblFinP (by decide) (by decide)
      cert_dblFinA (by decide) (by decide)
      (c1_setup_mvsp_ok 0x80a (by decide))
      c14 im13 x3New hx3nL hpc14 hnt14 hnp14 hld13 hsp14
  have hpres15 : c1DblPreserves im0 im15 :=
    c1DblPreserves_trans hpres13 (c1DblPreserves_of_agree hag15 (by decide))
  -- 16. Epilogue: lw ra, 0x224(sp); ret
  have hra15 : im15.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra := by
    have hidx : ((c1Sp + 548#32).extractLsb' 2 10).toNat = 1017 := by decide
    have hlo : ∀ {mA mB : Imem} {lo hi : Nat}, imemAgreeOutside mA mB lo hi → hi ≤ 1017 →
        mB.readWord ((c1Sp + 548#32).extractLsb' 2 10) =
        mA.readWord ((c1Sp + 548#32).extractLsb' 2 10) := fun hag hhi =>
      hag _ (Or.inr (by omega))
    rw [hlo hag15 (by decide), hlo hag13 (by decide), hlo hag12 (by decide),
      hlo hag11 (by decide), hlo hag10 (by decide), hlo hag9 (by decide),
      hlo hag8 (by decide), hlo hag7 (by decide), hlo hag6 (by decide),
      hlo hag5 (by decide), hlo hag4 (by decide), hlo hag3 (by decide),
      hlo hag2 (by decide), hlo hag1 (by decide)]
    exact WordMem.readWord_writeWord_same ..
  let epiOps : List (Nat × MegaMiniOp × Nat) := [(0x810, .lw .x1 .x2 548, 4)]
  let rEpi := evalMegaBlock epiOps c15 im15 []
  have hblkEpi := coreIoExec_of_megaBlock 1 1 0x810 epiOps cert_dblEpi c15 im15 []
    hpc15 hnt15 hnp15 hld15
    (by simp [epiOps, MegaBlockPre, MegaMiniPre, hsp15, isMegaStackWordAddr_local h548S])
  dsimp only at hblkEpi
  have hpcEpi : rEpi.1.pc = 0x814#32 := by rw [evalMegaBlock_pc, hpc15]; decide
  have hntEpi : rEpi.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt15
  have hnpEpi : rEpi.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp15
  have h1Epi : getSReg rEpi.1 .x1 = ra := by
    simp only [rEpi, epiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw1, hsp15, i64w (548 : Int64) 548#32, hra15]
  have h2Epi : getSReg rEpi.1 .x2 = c1Sp := by
    simp only [rEpi, epiOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, reduceCtorEq, ↓reduceIte, hsp15]
  have hret := coreIoExec_jalr 1 0x814 .x1 cert_dblRet rEpi.1 im15 hpcEpi hntEpi hnpEpi hld15
    (by rw [h1Epi]; exact hraEv)
  -- Chain all 26 segments cleanly in 4 chunks
  have hs1 :=
    ((((hblkP.trans hex1).trans
      (hex2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkSub1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjS1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexS1.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  have hs2 :=
    (((((hs1.trans
      (hex4.conseq (fun c im h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
        (fun _ _ h => h))).trans
      (hex5.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex6.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkW3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjW3.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex7.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  have hs3 :=
    ((((((hs2.trans
      (hex8.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex9.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkSub2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjS2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hexS2.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex11.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex12.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  have hrun :=
    ((((((hs3.trans
      (hblkHlv.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hjHlv.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex13.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex14.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hex15.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hblkEpi.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))).trans
      (hret.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
  refine ⟨_, { rEpi.1 with pc := getSReg rEpi.1 .x1 }, im15, ?_, hrun,
    h1Epi, hntEpi, hnpEpi, hld15, by rw [getSReg_with_pc]; exact h2Epi, hx3nRd15, hpres15⟩
  simp only [commProj_append, hcm1, hcm2, hcmS1, hcm4, hcm5,
    hcm6, hcm7, hcm8, hcm9, hcmS2, hcm11, hcm12, hcm13, hcm14, hcm15,
    show commProj [(0x7a4#32, .pure)] = [] from rfl,
    show commProj [(0x7b8#32, .pure)] = [] from rfl,
    show commProj [(0x7d8#32, .pure)] = [] from rfl,
    show commProj [(0x7ec#32, .pure)] = [] from rfl,
    show commProj [(0x802#32, .pure)] = [] from rfl,
    show commProj [(0x814#32, .pure)] = [] from rfl,
    show commProj (evalMegaBlock sub1Ops c2 im2 []).2.2.2 = [] from rfl,
    show commProj (evalMegaBlock w3Ops c6 im6 []).2.2.2 = [] from rfl,
    show commProj (evalMegaBlock sub2Ops c9 im9 []).2.2.2 = [] from rfl,
    show commProj (evalMegaBlock hlvOps c12 im12 []).2.2.2 = [] from rfl,
    show commProj (evalMegaBlock epiOps c15 im15 []).2.2.2 = [] from rfl,
    List.nil_append, List.append_nil, List.append_assoc, c1DblBodyCommCore]
  rfl

theorem c1_dbl_body_exec (c0 : CSt) (im0 : Imem) (ra : W32)
    (accX w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New : L32)
    (haccL : accX.length = 8) (haccLt : words32Nat accX < p256)
    (hw1aL : w1aHi.length = 5) (hw1bL : w1b.length = 8)
    (hz2L : z2.length = 8) (hz2Lt : words32Nat z2 < p256)
    (hxpL : xPlusZ2.length = 8) (hy1L : y1.length = 8)
    (hw3L : w3Res.length = 8) (hw3Lt : words32Nat w3Res < p256)
    (hx3L : x3.length = 8) (hx3Lt : words32Nat x3 < p256)
    (hy0L : y0.length = 8) (hy0Lt : words32Nat y0 < p256)
    (hx3nL : x3New.length = 8)
    (haccRd : readWords im0 (c1Slot 0) 8 = accX)
    (hpc : c0.pc = 0x7a4#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp)
    (hra : getSReg c0 .x1 = ra) (hraEv : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr = c1DblBodyComm accX w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New ∧
      CoreIoExec 1 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 1 im1 ∧
      getSReg c1 .x2 = c1Sp ∧ readWords im1 (c1Slot 0) 8 = x3New ∧
      c1DblPreserves im0 im1 :=
  c1_dbl_body_core c0 im0 ra accX w1aHi w1b z2 xPlusZ2 y1 w3Res x3 y0 x3New _ _ _
    haccL haccLt hw1aL hw1bL hz2L hz2Lt hxpL hy1L hw3L hw3Lt hx3L hx3Lt hy0L hy0Lt hx3nL
    rfl rfl rfl haccRd hpc hnt hnp hld hsp hra hraEv

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
