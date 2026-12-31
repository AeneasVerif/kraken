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

def relI64 (tgt pc : Nat) : Int64 := Int64.ofNat tgt - Int64.ofNat pc

private theorem w32_add_nat (pc k : Nat) : w32 pc + w32 k = w32 (pc + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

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
  fun w hw _ => hag w (Or.inr (by lia))

theorem c1DblPreserves_of_ra {im0 im1 : Imem}
    (hag : imemAgreeOutside im0 im1 1017 1018) : c1DblPreserves im0 im1 :=
  fun w _ hne => hag w (by lia)

/-! ## 2. Compact Step Kit & Continuation Helpers -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private theorem pre_swFifo {pc sz fid base ofs ofs32 rest c im v pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr 1 (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre 1 rest (stepPc c sz) im' pops) :
    MegaBlockPre 1 ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10) v)
  unfold stepPc at h
  exact ⟨⟨List.cons_ne_nil _ _, hstk⟩, h⟩
private theorem pre_lwFifo {pc sz fid base ofs ofs32 rest c im bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : MegaBlockPre 1 rest (stepPc c sz) im []) :
    MegaBlockPre 1 ((pc, .lwFifo fid base ofs, sz) :: rest) c im [] := by
  subst hb hofs
  unfold stepPc at hrest
  exact ⟨hloc, hrest⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem) (pops : L32)
    (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF pops cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : evalMegaBinOp bop v1 v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF pops cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF pops cm P := ev_imm h1 hv hr
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_lwFifo {pc sz fid base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepPc c sz) im imF [] cm P) :
    EvBlk ((pc, .lwFifo fid base ofs, sz) :: rest) c im imF [] (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem evT_swFifo {pc sz fid base ofs ofs32 rest c im v pops cF imF tr bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) =
      (cF, imF, [], (w32 pc, .fifoPop fid v) :: tr) := by
  subst hb hofs
  unfold stepPc at hr
  exact eval_cons rfl hr
private theorem run_blk {n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock 1 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 1 im)
    (hpre : MegaBlockPre 1 ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 1 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 1 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 1 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 1 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 1 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 1 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
private theorem ct13 {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 1 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 1 tr2 (fun c im => (∃ v, c = setSReg cM .x13 v) ∧ im = imM) Q') :
    CoreIoExec 1 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨⟨_, h.1.trans (c1_setSReg_x13_self _).symm⟩, h.2.1⟩)
    (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

/-! ## 3. `c1_pop8_x16_x13_exec` & Reusable Core 1 Call Wrappers -/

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
  have hstk : ∀ o, o % 4 = 0 → o < 32 → isMegaStackWordAddr 1 (dstPtr + w32 o) := fun o h4 hlt =>
    addr_off_stack 1 dstPtr o hdLo (by lia) hd4 h4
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
    have hpcv : cv.pc = 0x470#32 := by rw [setSReg_pc, hpc]
    have hntv : cv.trapped = false := by rw [setSReg_trapped, hnt]
    have hnpv : cv.pendingWb = none := by rw [setSReg_pendingWb, hnp]
    have h10v : getSReg cv .x10 = dstPtr := by rw [getSReg_setSReg_ne _ (by decide), h10]
    have hrav : getSReg cv .x1 = ra := by rw [getSReg_setSReg_ne _ (by decide), hra]
    have hpA : MegaBlockPre 1 (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3] :=
      pre_swFifo h10v (i64w 0 0#32) (hstk 0 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg) (i64w 4 4#32) (hstk 4 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg) (i64w 8 8#32) (hstk 8 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg) (i64w 12 12#32) (hstk 12 (by decide) (by decide)) fun _ => trivial
    have hevA : evalMegaBlock (pop8UnrollAOps 0x470 0) cv im0 [w0, w1, w2, w3] =
        (stepPc (stepPc (stepPc (stepPc cv 4) 4) 4) 4, imA, [],
         [(0x470#32, .fifoPop 0 w0), (0x474#32, .fifoPop 0 w1),
          (0x478#32, .fifoPop 0 w2), (0x47c#32, .fifoPop 0 w3)]) :=
      evT_swFifo h10v (i64w 0 0#32) <| evT_swFifo (by sreg) (i64w 4 4#32) <|
      evT_swFifo (by sreg) (i64w 8 8#32) <| evT_swFifo (by sreg) (i64w 12 12#32) rfl
    have hrunA := coreIoExec_of_megaBlock 1 4 0x470 (pop8UnrollAOps 0x470 0) (by decide)
      cv im0 [w0, w1, w2, w3] hpcv hntv hnpv hld hpA
    rw [hevA] at hrunA
    let cvA := { cv with pc := 0x480#32 }
    have hcAEq : stepPc (stepPc (stepPc (stepPc cv 4) 4) 4) 4 = cvA := by
      unfold stepPc
      dsimp only [cvA]
      congr 1
      rw [hpcv]
      decide
    rw [hcAEq] at hrunA
    have h10A : getSReg cvA .x10 = dstPtr := by rw [getSReg_with_pc, h10v]
    have hpB : MegaBlockPre 1 (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7] :=
      pre_swFifo h10A (i64w 16 16#32) (hstk 16 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg) (i64w 20 20#32) (hstk 20 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg) (i64w 24 24#32) (hstk 24 (by decide) (by decide)) fun _ =>
      pre_swFifo (by sreg) (i64w 28 28#32) (hstk 28 (by decide) (by decide)) fun _ => trivial
    have hevB : evalMegaBlock (pop8UnrollBOps 0x470 0) cvA imA [w4, w5, w6, w7] =
        (stepPc (stepPc (stepPc (stepPc cvA 4) 4) 4) 4, im1, [],
         [(0x480#32, .fifoPop 0 w4), (0x484#32, .fifoPop 0 w5),
          (0x488#32, .fifoPop 0 w6), (0x48c#32, .fifoPop 0 w7)]) :=
      evT_swFifo h10A (i64w 16 16#32) <| evT_swFifo (by sreg) (i64w 20 20#32) <|
      evT_swFifo (by sreg) (i64w 24 24#32) <| evT_swFifo (by sreg) (i64w 28 28#32) rfl
    have hrunB := coreIoExec_of_megaBlock 1 4 0x480 (pop8UnrollBOps 0x470 0) (by decide)
      cvA imA [w4, w5, w6, w7] rfl hntv hnpv hldA hpB
    rw [hevB] at hrunB
    let cvB := { cv with pc := 0x490#32 }
    have hcBEq : stepPc (stepPc (stepPc (stepPc cvA 4) 4) 4) 4 = cvB := by
      unfold stepPc
      dsimp only [cvA, cvB]
      congr 1
    rw [hcBEq] at hrunB
    have hret := coreIoExec_jalr 1 0x490 .x1 (by decide) cvB im1 rfl hntv hnpv hld1
      (by rw [getSReg_with_pc, hrav]; exact hraEv)
    exact ct (ct hrunA hrunB) (hret.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨⟨v, by rw [h.1, getSReg_with_pc, hrav]; cases c0; rfl⟩, h.2.1⟩))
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
    (w32_add_nat pc 2) htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x438#32 }
  obtain ⟨trW, c1, hcmW, hexW, hpc1, hnt1, hnp1, hreg1⟩ :=
    c1_wait_c0_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  exact ⟨(w32 pc, .pure) :: trW, c1, by rw [commProj_pure_cons, hcmW]; rfl, ct hj hexW,
    hpc1, hnt1, hnp1,
    by rw [hreg1 .x2 (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide),
      hsp],
    fun reg hr1 hr27 hr13 => by
      rw [hreg1 reg hr27 hr13, getSReg_with_pc, getSReg_setSReg_ne _ hr1.symm]⟩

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
      (w32_add_nat pc 2) htgt (by decide) (setSReg c0 .x13 v) im0
      (by rw [setSReg_pc, hpc]) (by rw [setSReg_trapped, hnt]) (by rw [setSReg_pendingWb, hnp]) hld
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hreg1⟩ :=
    c1_ack_c0_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  exact ⟨(w32 pc, .pure) :: trA, c1, by rw [commProj_pure_cons, hcmA], hj.trans hexA,
    hpc1, hnt1, hnp1,
    by rw [hreg1 .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp],
    fun reg hr1 hr13 => by
      rw [hreg1 reg hr13, getSReg_with_pc, getSReg_setSReg_ne _ hr1.symm]⟩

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
  let cS := { setSReg c0 .x10 (c1Slot slot) with pc := w32 (pc + 2) }
  let cJ := { setSReg cS .x1 (w32 (pc + 4)) with pc := 0x470#32 }
  have hblkS : CoreIoExec 1 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have hpcv : (setSReg c0 .x13 v).pc = w32 pc := by rw [setSReg_pc, hpc]
    have hspv : getSReg (setSReg c0 .x13 v) .x2 = c1Sp := by
      rw [getSReg_setSReg_ne _ (by decide), hsp]
    have hSv := hsetupOk (setSReg c0 .x13 v) hpcv hspv im0
    have h1 := coreIoExec_of_megaBlock 1 1 pc [(pc, setupOp, 2)] hset
      (setSReg c0 .x13 v) im0 [] hpcv (by rw [setSReg_trapped, hnt])
      (by rw [setSReg_pendingWb, hnp]) hld hSv.1
    dsimp only at h1
    rw [hSv.2.2.2] at h1
    exact h1.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨⟨v, by rw [h.1, hSv.2.1]; cases c0; rfl⟩, by rw [h.2.1, hSv.2.2.1]⟩)
  have hjP : CoreIoExec 1 [(w32 (pc + 2), .pure)]
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJ .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 1 (pc + 2) .x1 (relI64 0x470 (pc + 2)) 2 0x470#32 (w32 (pc + 4))
      hjalP (w32_add_nat (pc + 2) 2) htgtP (by decide) (setSReg cS .x13 v) im0
      (by rw [setSReg_pc]) (by rw [setSReg_trapped]; exact hnt)
      (by rw [setSReg_pendingWb]; exact hnp) hld
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  have hSlotN := c1Slot_toNat (k := slot) (by lia)
  have hImg : megaImageBytes 1 = 2756 := by decide
  obtain ⟨trP, cP, im1, hcmP, hexP, hpcP, hntP, hnpP, hld1, hag1, hrd1, hregP⟩ :=
    c1_pop8_x16_x13_exec cJ im0 (c1Slot slot) (w32 (pc + 4)) ws hwsLen rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) hretP
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_with_pc,
        getSReg_setSReg_same _ hw10]) (by lia) (by lia) (by lia)
  have hspP : getSReg cP .x2 = c1Sp := by
    rw [hregP .x2, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_with_pc,
      getSReg_setSReg_ne _ (by decide), hsp]
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hsp1, _⟩ :=
    c1_call_ack_exec (pc + 4) hjalA htgtA hretA cP im1 hpcP hntP hnpP hld1 hspP
  exact ⟨_, c1, im1,
    by
      rw [commProj_append, commProj_append, commProj_append, hcmP, hcmA]
      rfl,
    ((hblkS.trans hjP).trans hexP).trans hexA, hpc1, hnt1, hnp1, hld1, hsp1, hag1, hrd1⟩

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
  exact ⟨trW ++ trP, c1, im1, by rw [commProj_append, hcmW, hcmP, c1WaitPopAckComm,
    List.append_assoc],
    hexW.trans hexP, hpc1, hnt1, hnp1, hld1, hsp1, hag1, hrd1⟩

private theorem c1_setup_a0_jal (pc tgt slot : Nat) (off : Int64)
    (hoff : c1Sp + off.toBitVec.setWidth 32 = c1Slot slot)
    (hset : decodeMegaBlock 1 pc 1 = some [(pc, .imm .addi .x10 .x2 off, 2)])
    (hjal : checkJalAt 1 (pc + 2) .x1 (relI64 tgt (pc + 2)) 2 = true)
    (htgt : w32 (pc + 2) + (relI64 tgt (pc + 2)).toBitVec.setWidth 32 = w32 tgt)
    (htgtEv : w32 tgt &&& ~~~1#32 = w32 tgt)
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 1 im0) (hsp : getSReg c0 .x2 = c1Sp) :
    ∃ tr cJ,
      commProj tr = [] ∧
      CoreIoExec 1 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cJ ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 1 im) ∧
      cJ.pc = w32 tgt ∧ cJ.trapped = false ∧ cJ.pendingWb = none ∧
      getSReg cJ .x1 = w32 (pc + 4) ∧ getSReg cJ .x2 = c1Sp ∧
      getSReg cJ .x10 = c1Slot slot := by
  have hw1 : isWritableSReg .x1 = true := by decide
  obtain ⟨cS, trS, hcmS, hblkS, hpcS, hntS, hnpS, h2S, h10S⟩ :=
    run_blk (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Slot slot)
      hset hpc hnt hnp hld ⟨trivial, trivial⟩
      (ev_addi (v := c1Slot slot) hsp hoff <| ev_done ⟨by sreg, by sreg⟩)
  have hpcS' : cS.pc = w32 (pc + 2) := hpcS.trans (w32_add_nat pc 2)
  have hj := coreIoExec_jal_tgt 1 (pc + 2) .x1 (relI64 tgt (pc + 2)) 2 (w32 tgt) (w32 (pc + 4))
    hjal (w32_add_nat (pc + 2) 2) htgt htgtEv cS im0 hpcS' hntS hnpS hld
  exact ⟨_, { setSReg cS .x1 (w32 (pc + 4)) with pc := w32 tgt },
    by
      rw [commProj_append, hcmS]
      rfl, ct hblkS hj, rfl, hntS, hnpS,
    by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2S],
    by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10S]⟩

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
  obtain ⟨trS, cJ, hcmS, hexS, hpcJ, hntJ, hnpJ, h1J, h2J, h10J⟩ :=
    c1_setup_a0_jal pc 0x44c slot off hoff hset hjal htgt (by decide) c0 im0 hpc hnt hnp hld hsp
  have hSlotN := c1Slot_toNat (k := slot) (by lia)
  have hImg : megaImageBytes 1 = 2756 := by decide
  obtain ⟨trP, c1, im1, hcmP, hexP, hpc1, hnt1, hnp1, hld1, hag1, hrd1, hreg1⟩ :=
    c1_pop8_x19_exec cJ im0 (c1Slot slot) (w32 (pc + 4)) ws hwsLen hpcJ hntJ hnpJ hld
      h1J hret h10J (by lia) (by lia) (by lia)
  exact ⟨_, c1, im1, by rw [commProj_append, hcmS, hcmP, List.nil_append], ct hexS hexP,
    hpc1, hnt1, hnp1, hld1, (hreg1 .x2).trans h2J, hag1, hrd1⟩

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
  obtain ⟨trS, cJ, hcmS, hexS, hpcJ, hntJ, hnpJ, h1J, h2J, h10J⟩ :=
    c1_setup_a0_jal pc 0x494 slot off hoff hset hjal htgt (by decide) c0 im0 hpc hnt hnp hld hsp
  have hSlotN := c1Slot_toNat (k := slot) (by lia)
  obtain ⟨trP, c1, hcmP, hexP, hpc1, hnt1, hnp1, hreg1⟩ :=
    c1_push8_x16_exec cJ im0 (c1Slot slot) (w32 (pc + 4)) ws hwsLen hpcJ hntJ hnpJ hld
      h1J hret h10J (by lia) (by lia) hrd
  exact ⟨_, c1, by rw [commProj_append, hcmS, hcmP, List.nil_append], ct hexS hexP,
    hpc1, hnt1, hnp1, (hreg1 .x2 (by decide)).trans h2J⟩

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
      (w32_add_nat pc 2) htgt (by decide) (setSReg c0 .x13 v) im0
      (by rw [setSReg_pc, hpc]) (by rw [setSReg_trapped, hnt]) (by rw [setSReg_pendingWb, hnp]) hld
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by rw [h.1]; cases c0; rfl⟩, h.2.1⟩)
  obtain ⟨trM, c1, im1, hcmM, hexM, hpc1, hnt1, hnp1, hld1, hag1, _, hsp1⟩ :=
    fe_mul_2c_slave_x13_exec true cJ im0 aHi b c1Sp (w32 (pc + 2)) haLen hbLen rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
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
  have hAN := c1Slot_toNat (k := slotA) (by lia)
  have hBN := c1Slot_toNat (k := slotB) (by lia)
  have hspN : c1Sp.toNat = 0x0dc0 := by decide
  have hImg : megaImageBytes 1 = 2756 := by decide
  have hloc : ∀ k, k < 3 → isLocalWordAddr (c1Slot slotA + w32 (4 * k)) := fun k hk =>
    addr_off_local (c1Slot slotA) (4 * k) (by lia) (by lia) (by lia)
  rcases has : as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, aRest⟩⟩⟩ <;> try (simp [has] at haLen)
  subst has
  have hrdK : ∀ k (hk : k < 3),
      im0.readWord ((c1Slot slotA + w32 (4 * k)).extractLsb' 2 10) =
        (a0 :: a1 :: a2 :: aRest)[k]'(by simp only [List.length_cons]; lia) := fun k hk => by
    have h := readWords_getElem im0 (c1Slot slotA) 8 k (by lia) (by lia)
    simp only [haRd] at h
    exact h.symm
  have h0' : im0.readWord ((c1Sp + o0.toBitVec.setWidth 32).extractLsb' 2 10) = a0 := by
    rw [ho0]
    exact hrdK 0 (by decide)
  have h1' : im0.readWord ((c1Sp + o1.toBitVec.setWidth 32).extractLsb' 2 10) = a1 := by
    rw [ho1]
    exact hrdK 1 (by decide)
  have h2' : im0.readWord ((c1Sp + o2.toBitVec.setWidth 32).extractLsb' 2 10) = a2 := by
    rw [ho2]
    exact hrdK 2 (by decide)
  obtain ⟨cS, trS, hcmS, hblkS, hpcS, hntS, hnpS, h2S, h11S, h12S⟩ :=
    run_blk (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x11 = c1Slot slotA ∧
        getSReg c .x12 = c1Slot slotB)
      hblk hpc hnt hnp hld
      (pre_lwFifo hsp rfl (ho0 ▸ hloc 0 (by decide)) <|
       pre_lwFifo (by sreg) rfl (ho1 ▸ hloc 1 (by decide)) <|
       pre_lwFifo (by sreg) rfl (ho2 ▸ hloc 2 (by decide)) ⟨trivial, trivial, trivial⟩)
      (ev_lwFifo hsp rfl h0' <| ev_lwFifo (by sreg) rfl h1' <| ev_lwFifo (by sreg) rfl h2' <|
       ev_addi (v := c1Slot slotA) (by sreg) hoffA <|
       ev_addi (v := c1Slot slotB) (by sreg) hoffB <|
       ev_done ⟨by sreg, by sreg, by sreg⟩)
  have hpcS' : cS.pc = w32 (pc + 10) := hpcS.trans (w32_add_nat pc 10)
  have hj := coreIoExec_jal_tgt 1 (pc + 10) .x1 (relI64 0x254 (pc + 10)) 2 0x254#32 (w32 (pc + 12))
    hjal (w32_add_nat (pc + 10) 2) htgt (by decide) cS im0 hpcS' hntS hnpS hld
  let cJ := { setSReg cS .x1 (w32 (pc + 12)) with pc := 0x254#32 }
  have haDrop : readWords im0 (c1Slot slotA + 12#32) 5 = aRest := by
    have hsp8 := readWords_append im0 (c1Slot slotA) 3 5 (by lia)
    rw [haRd] at hsp8
    have hdr := congrArg (List.drop 3) hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using hdr.symm
  obtain ⟨trM, c1, im1, hcmM, hexM, hpc1, hnt1, hnp1, hld1, hag1, _, hsp1⟩ :=
    fe_mul_2c_nodisp_slave_exec true cJ im0 aRest bs (c1Slot slotA) (c1Slot slotB)
      c1Sp (w32 (pc + 12)) (by have := congrArg List.length haRd; simp only [readWords_length,
        List.length_cons] at this; lia) hbLen rfl hntS hnpS hld
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2S])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11S])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h12S])
      (by change megaImageBytes 1 + 64 ≤ c1Sp.toNat; lia) (by lia) (by lia) hret (by lia) (by lia)
      haDrop (Or.inr (by lia)) (by lia) (by lia) hbRd (Or.inr (by lia))
  exact ⟨_, c1, im1,
    by
      rw [commProj_append, commProj_append, hcmS, hcmM]
      rfl,
    ct (ct hblkS hj) hexM, hpc1, hnt1, hnp1, hld1, hsp1, hag1⟩

/-! ## 4. `c1_dbl_body_exec` (`0x07a4` → `ret` at `0x0814`) -/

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
  have he := eval_cons (pc := pc) (sz := 2) (op := .imm .addi .x10 .x2 off) (rest := [])
    (c := c) (im := im) (pops := []) rfl rfl
  rw [he]
  refine ⟨⟨trivial, trivial⟩, ?_, rfl, rfl⟩
  change { setSReg c .x10 (getSReg c .x2 + off.toBitVec.setWidth 32) with pc := c.pc + 2#32 } = _
  rw [hsp, hoff, hpc, hpc2]

private theorem c1_setup_mvsp_ok (pc : Nat) (hpc2 : w32 pc + 2#32 = w32 (pc + 2)) :
    ∀ c : CSt, c.pc = w32 pc → getSReg c .x2 = c1Sp → ∀ im : Imem,
      MegaBlockPre 1 [(pc, .bin .add .x10 .x0 .x2, 2)] c im [] ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).1 =
        { setSReg c .x10 (c1Slot 0) with pc := w32 (pc + 2) } ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.1 = im ∧
      (evalMegaBlock [(pc, .bin .add .x10 .x0 .x2, 2)] c im []).2.2.2 = [(w32 pc, .pure)] := by
  intro c hpc hsp im
  have he := eval_cons (pc := pc) (sz := 2) (op := .bin .add .x10 .x0 .x2) (rest := [])
    (c := c) (im := im) (pops := []) rfl rfl
  rw [he]
  refine ⟨⟨trivial, trivial⟩, ?_, rfl, rfl⟩
  change { setSReg c .x10 (0#32 + getSReg c .x2) with pc := c.pc + 2#32 } = _
  rw [hsp, hpc, hpc2, BitVec.zero_add]
  rfl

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
  have h548S : isMegaStackWordAddr 1 (c1Sp + 548#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hdL : d.length = 8 := by
    rw [← hdEq]
    exact natToWords32_length ..
  have hdXL : dX.length = 8 := by
    rw [← hdXEq]
    exact natToWords32_length ..
  have hy0hL : y0h.length = 8 := by
    rw [← hy0hEq]
    exact natToWords32_length ..
  -- 0. Prologue: sw ra, 0x224(sp)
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
    have hpcv : (setSReg c0 .x13 v).pc = 0x7a4#32 := by rw [setSReg_pc, hpc]
    have hspv : getSReg (setSReg c0 .x13 v) .x2 = c1Sp := by
      rw [getSReg_setSReg_ne _ (by decide), hsp]
    have hrav : getSReg (setSReg c0 .x13 v) .x1 = ra := by
      rw [getSReg_setSReg_ne _ (by decide), hra]
    have hpre : MegaBlockPre 1 [(0x7a4, .sw .x1 .x2 548, 4)] (setSReg c0 .x13 v) im0 [] := by
      change isMegaStackWordAddr 1 (getSReg (setSReg c0 .x13 v) .x2 +
        (548 : Int64).toBitVec.setWidth 32) ∧ True
      rw [hspv, i64w 548 548#32]
      exact ⟨h548S, trivial⟩
    have h1 := coreIoExec_of_megaBlock 1 1 0x7a4 [(0x7a4, .sw .x1 .x2 548, 4)] (by decide)
      (setSReg c0 .x13 v) im0 [] hpcv (by rw [setSReg_trapped, hnt])
      (by rw [setSReg_pendingWb, hnp]) hld hpre
    have he := eval_cons (pc := 0x7a4) (sz := 4) (op := .sw .x1 .x2 548) (rest := [])
      (c := setSReg c0 .x13 v) (im := im0) (pops := []) rfl rfl
    rw [he] at h1
    exact h1.conseq (fun _ _ h => h) (fun _ _ h =>
      ⟨⟨v, by rw [h.1]; change { setSReg c0 .x13 v with pc := (setSReg c0 .x13 v).pc + 4#32 } = _
              rw [hpcv]
              cases c0
              rfl⟩,
       by rw [h.2.1]; change im0.writeWord ((getSReg (setSReg c0 .x13 v) .x2 +
            (548 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) (getSReg (setSReg c0 .x13 v) .x1)
              = imP
          rw [hspv, hrav, i64w 548 548#32]⟩)
  -- 1-2. Wave 1 + wait/pop z2/ack
  obtain ⟨tr1, c1, im1, hcm1, hex1, hpc1, hnt1, hnp1, hld1, hsp1, hag1⟩ :=
    c1_call_slave_mul_x13_exec 0x7a8 (by decide) (by decide) (by decide)
      cP imP w1aHi w1b hw1aL hw1bL rfl hnt hnp hldP hsp
  have hpres1 := c1DblPreserves_trans hpresP (c1DblPreserves_of_agree hag1 (by decide))
  obtain ⟨tr2, c2, im2, hcm2, hex2, hpc2, hnt2, hnp2, hld2, hsp2, hag2, hz2Rd2⟩ :=
    c1_call_wait_pop16_ack_exec 0x7aa 1 (by decide) (.imm .addi .x10 .x2 32)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (c1_setup_addi_ok 0x7ac 1 32 (by decide) (by decide))
      c1 im1 z2 hz2L hpc1 hnt1 hnp1 hld1 hsp1
  have hpres2 := c1DblPreserves_trans hpres1 (c1DblPreserves_of_agree hag2 (by decide))
  have haccRd2 : readWords im2 (c1Slot 0) 8 = accX := by
    rw [c1Slot_agree_ne (by decide) (by decide) (by decide) hag2,
      c1Slot_agree_below (by decide) hag1,
      readWords_eq_of_agreeOutside hagP (by decide) (by decide) (by decide), haccRd]
  -- 3. fe_sub: slot 2 := accX - z2 = d
  obtain ⟨cS1, trS1p, hcmS1p, hblkS1, hpcS1, hntS1, hnpS1, h2S1, h10S1, h11S1, h12S1⟩ :=
    run_blk (n := 3) (pc := 0x7b2) (ops :=
      [(0x7b2, .imm .addi .x10 .x2 64, 2), (0x7b4, .bin .add .x11 .x0 .x2, 2),
       (0x7b6, .imm .addi .x12 .x2 32, 2)])
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Slot 2 ∧
        getSReg c .x11 = c1Slot 0 ∧ getSReg c .x12 = c1Slot 1)
      (by decide) hpc2 hnt2 hnp2 hld2 ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := c1Slot 2) hsp2 (by decide) <|
       ev_bin (v := c1Slot 0) (by sreg) (by sreg) (by decide) <|
       ev_addi (v := c1Slot 1) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩)
  have hjS1 := coreIoExec_jal_tgt 1 0x7b8 .x1 (0x8 - 0x7b8) 2 0x8#32 0x7ba#32 (by decide)
    (by decide) (by decide) (by decide) cS1 im2 (hpcS1.trans (by decide)) hntS1 hnpS1 hld2
  let cJS1 := { setSReg cS1 .x1 0x7ba#32 with pc := 0x8#32 }
  obtain ⟨trS1, c3, im3, hcmS1, hexS1, hpc3, hnt3, hnp3, hld3, hag3, hdRd3, _, hsp3⟩ :=
    fe_sub_exec 1 (Or.inr (Or.inl rfl)) cJS1 im2 (c1Slot 2) (c1Slot 0) (c1Slot 1) 0x7ba#32
      accX z2 haccL hz2L haccLt hz2Lt rfl hntS1 hnpS1 hld2
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10S1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11S1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h12S1])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) haccRd2
      (by decide) (by decide) hz2Rd2
  rw [hdEq] at hdRd3
  have hsp3' : getSReg c3 .x2 = c1Sp := by
    rw [hsp3, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2S1]
  have hpres3 := c1DblPreserves_trans hpres2 (c1DblPreserves_of_agree hag3 (by decide))
  -- 4-6. Pop xPlusZ2/ack + Wave 2 + wait/pop y1/ack
  obtain ⟨tr4, c4, im4, hcm4, hex4, hpc4, hnt4, hnp4, hld4, hsp4, hag4, hxpRd4⟩ :=
    c1_call_pop16_ack_x13_exec 0x7ba 3 (by decide) (.imm .addi .x10 .x2 96)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (c1_setup_addi_ok 0x7ba 3 96 (by decide) (by decide))
      c3 im3 xPlusZ2 hxpL hpc3 hnt3 hnp3 hld3 hsp3'
  have hpres4 := c1DblPreserves_trans hpres3 (c1DblPreserves_of_agree hag4 (by decide))
  have hdRd4 : readWords im4 (c1Slot 2) 8 = d :=
    (c1Slot_agree_ne (by decide) (by decide) (by decide) hag4).trans hdRd3
  obtain ⟨tr5, c5, im5, hcm5, hex5, hpc5, hnt5, hnp5, hld5, hsp5, hag5⟩ :=
    c1_call_push3_nodisp_exec 0x7c0 2 3 (by decide) (by decide) 64 96 (by decide) (by decide)
      64 68 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c4 im4 d xPlusZ2 hdL hxpL hdRd4 hxpRd4 hpc4 hnt4 hnp4 hld4 hsp4
  have hpres5 := c1DblPreserves_trans hpres4 (c1DblPreserves_of_agree hag5 (by decide))
  obtain ⟨tr6, c6, im6, hcm6, hex6, hpc6, hnt6, hnp6, hld6, hsp6, hag6, hy1Rd6⟩ :=
    c1_call_wait_pop16_ack_exec 0x7cc 4 (by decide) (.imm .addi .x10 .x2 128)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (c1_setup_addi_ok 0x7ce 4 128 (by decide) (by decide))
      c5 im5 y1 hy1L hpc5 hnt5 hnp5 hld5 hsp5
  have hpres6 := c1DblPreserves_trans hpres5 (c1DblPreserves_of_agree hag6 (by decide))
  -- 7. Wave 3: fe_mul_2c_nodisp_slave(y1, y1)
  obtain ⟨cW3, trW3, hcmW3, hblkW3, hpcW3, hntW3, hnpW3, h2W3, h11W3, h12W3⟩ :=
    run_blk (n := 2) (pc := 0x7d4) (ops :=
      [(0x7d4, .imm .addi .x11 .x2 128, 2), (0x7d6, .imm .addi .x12 .x2 128, 2)])
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x11 = c1Slot 4 ∧
        getSReg c .x12 = c1Slot 4)
      (by decide) hpc6 hnt6 hnp6 hld6 ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c1Slot 4) hsp6 (by decide) <|
       ev_addi (v := c1Slot 4) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg, by sreg⟩)
  have hjW3 := coreIoExec_jal_tgt 1 0x7d8 .x1 (0x254 - 0x7d8) 2 0x254#32 0x7da#32 (by decide)
    (by decide) (by decide) (by decide) cW3 im6 (hpcW3.trans (by decide)) hntW3 hnpW3 hld6
  let cJW3 := { setSReg cW3 .x1 0x7da#32 with pc := 0x254#32 }
  have hy1Drop : readWords im6 (c1Slot 4 + 12#32) 5 = y1.drop 3 := by
    have hsp8 := readWords_append im6 (c1Slot 4) 3 5 (by decide)
    rw [hy1Rd6] at hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using (congrArg (List.drop 3) hsp8).symm
  obtain ⟨tr7, c7, im7, hcm7, hex7, hpc7, hnt7, hnp7, hld7, hag7, _, hsp7⟩ :=
    fe_mul_2c_nodisp_slave_exec true cJW3 im6 (y1.drop 3) y1 (c1Slot 4) (c1Slot 4) c1Sp 0x7da#32
      (by simp [hy1L]) hy1L rfl hntW3 hnpW3 hld6
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2W3])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11W3])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h12W3])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy1Drop
      (Or.inr (by decide)) (by decide) (by decide) hy1Rd6 (Or.inr (by decide))
  have hpres7 := c1DblPreserves_trans hpres6 (c1DblPreserves_of_agree hag7 (by decide))
  -- 8-9. Pop w3Res + wait/pop x3/ack
  obtain ⟨tr8, c8, im8, hcm8, hex8, hpc8, hnt8, hnp8, hld8, hsp8, hag8, hw3Rd8⟩ :=
    c1_call_pop19_slot_exec 0x7da 1 (by decide) 32 (by decide)
      (by decide) (by decide) (by decide) (by decide) c7 im7 w3Res hw3L hpc7 hnt7 hnp7 hld7 hsp7
  have hpres8 := c1DblPreserves_trans hpres7 (c1DblPreserves_of_agree hag8 (by decide))
  obtain ⟨tr9, c9, im9, hcm9, hex9, hpc9, hnt9, hnp9, hld9, hsp9, hag9, hx3Rd9⟩ :=
    c1_call_wait_pop16_ack_exec 0x7de 3 (by decide) (.imm .addi .x10 .x2 96)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (c1_setup_addi_ok 0x7e0 3 96 (by decide) (by decide))
      c8 im8 x3 hx3L hpc8 hnt8 hnp8 hld8 hsp8
  have hpres9 := c1DblPreserves_trans hpres8 (c1DblPreserves_of_agree hag9 (by decide))
  have hw3Rd9 : readWords im9 (c1Slot 1) 8 = w3Res :=
    (c1Slot_agree_ne (by decide) (by decide) (by decide) hag9).trans hw3Rd8
  -- 10. fe_sub: slot 2 := w3Res - x3 = dX
  obtain ⟨cS2, trS2p, hcmS2p, hblkS2, hpcS2, hntS2, hnpS2, h2S2, h10S2, h11S2, h12S2⟩ :=
    run_blk (n := 3) (pc := 0x7e6) (ops :=
      [(0x7e6, .imm .addi .x10 .x2 64, 2), (0x7e8, .imm .addi .x11 .x2 32, 2),
       (0x7ea, .imm .addi .x12 .x2 96, 2)])
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Slot 2 ∧
        getSReg c .x11 = c1Slot 1 ∧ getSReg c .x12 = c1Slot 3)
      (by decide) hpc9 hnt9 hnp9 hld9 ⟨trivial, trivial, trivial, trivial⟩
      (ev_addi (v := c1Slot 2) hsp9 (by decide) <|
       ev_addi (v := c1Slot 1) (by sreg) (by decide) <|
       ev_addi (v := c1Slot 3) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩)
  have hjS2 := coreIoExec_jal_tgt 1 0x7ec .x1 (0x8 - 0x7ec) 2 0x8#32 0x7ee#32 (by decide)
    (by decide) (by decide) (by decide) cS2 im9 (hpcS2.trans (by decide)) hntS2 hnpS2 hld9
  let cJS2 := { setSReg cS2 .x1 0x7ee#32 with pc := 0x8#32 }
  obtain ⟨trS2, c10, im10, hcmS2, hexS2, hpc10, hnt10, hnp10, hld10, hag10, hdXRd10, _, hsp10⟩ :=
    fe_sub_exec 1 (Or.inr (Or.inl rfl)) cJS2 im9 (c1Slot 2) (c1Slot 1) (c1Slot 3) 0x7ee#32
      w3Res x3 hw3L hx3L hw3Lt hx3Lt rfl hntS2 hnpS2 hld9
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10S2])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11S2])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h12S2])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hw3Rd9
      (by decide) (by decide) hx3Rd9
  rw [hdXEq] at hdXRd10
  have hsp10' : getSReg c10 .x2 = c1Sp := by
    rw [hsp10, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2S2]
  have hpres10 := c1DblPreserves_trans hpres9 (c1DblPreserves_of_agree hag10 (by decide))
  have hy1Rd10 : readWords im10 (c1Slot 4) 8 = y1 := by
    rw [c1Slot_agree_ne (by decide) (by decide) (by decide) hag10,
      c1Slot_agree_ne (by decide) (by decide) (by decide) hag9,
      c1Slot_agree_ne (by decide) (by decide) (by decide) hag8,
      c1Slot_agree_below (by decide) hag7, hy1Rd6]
  -- 11-12. Wave 4 + pop y0
  obtain ⟨tr11, c11, im11, hcm11, hex11, hpc11, hnt11, hnp11, hld11, hsp11, hag11⟩ :=
    c1_call_push3_nodisp_exec 0x7ee 2 4 (by decide) (by decide) 64 128 (by decide) (by decide)
      64 68 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      c10 im10 dX y1 hdXL hy1L hdXRd10 hy1Rd10 hpc10 hnt10 hnp10 hld10 hsp10'
  have hpres11 := c1DblPreserves_trans hpres10 (c1DblPreserves_of_agree hag11 (by decide))
  obtain ⟨tr12, c12, im12, hcm12, hex12, hpc12, hnt12, hnp12, hld12, hsp12, hag12, hy0Rd12⟩ :=
    c1_call_pop19_slot_exec 0x7fa 1 (by decide) 32 (by decide)
      (by decide) (by decide) (by decide) (by decide) c11 im11 y0 hy0L hpc11 hnt11 hnp11 hld11 hsp11
  have hpres12 := c1DblPreserves_trans hpres11 (c1DblPreserves_of_agree hag12 (by decide))
  -- 13. fe_halve: slot 1 := y0h
  obtain ⟨cHlv, trHlv, hcmHlv, hblkHlv, hpcHlv, hntHlv, hnpHlv, h2Hlv, h10Hlv, h11Hlv⟩ :=
    run_blk (n := 2) (pc := 0x7fe) (ops :=
      [(0x7fe, .imm .addi .x10 .x2 32, 2), (0x800, .imm .addi .x11 .x2 32, 2)])
      (P := fun c => getSReg c .x2 = c1Sp ∧ getSReg c .x10 = c1Slot 1 ∧
        getSReg c .x11 = c1Slot 1)
      (by decide) hpc12 hnt12 hnp12 hld12 ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c1Slot 1) hsp12 (by decide) <|
       ev_addi (v := c1Slot 1) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg, by sreg⟩)
  have hjHlv := coreIoExec_jal_tgt 1 0x802 .x1 (0x188 - 0x802) 2 0x188#32 0x804#32 (by decide)
    (by decide) (by decide) (by decide) cHlv im12 (hpcHlv.trans (by decide)) hntHlv hnpHlv hld12
  let cJHlv := { setSReg cHlv .x1 0x804#32 with pc := 0x188#32 }
  obtain ⟨tr13, c13, im13, hcm13, hex13, hpc13, hnt13, hnp13, hld13, hag13, hy0hRd13, _, hsp13⟩ :=
    c1_fe_halve_exec cJHlv im12 (c1Slot 1) (c1Slot 1) 0x804#32 y0 hy0L hy0Lt rfl hntHlv hnpHlv
      hld12
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10Hlv])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11Hlv])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hy0Rd12 (Or.inr (Or.inr rfl))
  rw [hy0hEq] at hy0hRd13
  have hsp13' : getSReg c13 .x2 = c1Sp := by
    rw [hsp13, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2Hlv]
  have hpres13 := c1DblPreserves_trans hpres12 (c1DblPreserves_of_agree hag13 (by decide))
  -- 14-16. Push y0h + wait/pop x3New/ack + epilogue lw ra; ret
  obtain ⟨tr14, c14, hcm14, hex14, hpc14, hnt14, hnp14, hsp14⟩ :=
    c1_call_push16_slot_exec 0x804 1 (by decide) 32 (by decide)
      (by decide) (by decide) (by decide) (by decide)
      c13 im13 y0h hy0hL hy0hRd13 hpc13 hnt13 hnp13 hld13 hsp13'
  obtain ⟨tr15, c15, im15, hcm15, hex15, hpc15, hnt15, hnp15, hld15, hsp15, hag15, hx3nRd15⟩ :=
    c1_call_wait_pop16_ack_exec 0x808 0 (by decide) (.bin .add .x10 .x0 .x2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (c1_setup_mvsp_ok 0x80a (by decide))
      c14 im13 x3New hx3nL hpc14 hnt14 hnp14 hld13 hsp14
  have hpres15 := c1DblPreserves_trans hpres13 (c1DblPreserves_of_agree hag15 (by decide))
  have hra15 : im15.readWord ((c1Sp + 548#32).extractLsb' 2 10) = ra := by
    have hlo : ∀ {mA mB : Imem} {lo hi : Nat}, imemAgreeOutside mA mB lo hi → hi ≤ 1017 →
        mB.readWord ((c1Sp + 548#32).extractLsb' 2 10) =
        mA.readWord ((c1Sp + 548#32).extractLsb' 2 10) := fun hag hhi =>
      hag _ (Or.inr (by have h := (show ((c1Sp + 548#32).extractLsb' 2 10).toNat =
        1017 by decide); lia))
    rw [hlo hag15 (by decide), hlo hag13 (by decide), hlo hag12 (by decide),
      hlo hag11 (by decide), hlo hag10 (by decide), hlo hag9 (by decide),
      hlo hag8 (by decide), hlo hag7 (by decide), hlo hag6 (by decide),
      hlo hag5 (by decide), hlo hag4 (by decide), hlo hag3 (by decide),
      hlo hag2 (by decide), hlo hag1 (by decide)]
    exact WordMem.readWord_writeWord_same ..
  obtain ⟨cEpi, trEpi, hcmEpi, hblkEpi, hpcEpi, hntEpi, hnpEpi, h1Epi, h2Epi⟩ :=
    run_blk (n := 1) (pc := 0x810) (ops := [(0x810, .lw .x1 .x2 548, 4)])
      (P := fun c => getSReg c .x1 = ra ∧ getSReg c .x2 = c1Sp)
      (by decide) hpc15 hnt15 hnp15 hld15
      (by change isLocalWordAddr (getSReg c15 .x2 + (548 : Int64).toBitVec.setWidth 32) ∧ True
          rw [hsp15, i64w 548 548#32]
          exact ⟨isMegaStackWordAddr_local h548S, trivial⟩)
      (ev_lw hsp15 (i64w 548 548#32) hra15 <| ev_done ⟨by sreg, by sreg⟩)
  have hret := coreIoExec_jalr 1 0x814 .x1 (by decide) cEpi im15
    (hpcEpi.trans (by decide)) hntEpi hnpEpi hld15 (by rw [h1Epi]; exact hraEv)
  have hs1 := ct (ct (ct (ct (hblkP.trans hex1) hex2) hblkS1) hjS1) hexS1
  have hs2 := ct (ct (ct (ct (ct (ct13 hs1 hex4) hex5) hex6) hblkW3) hjW3) hex7
  have hs3 := ct (ct (ct (ct (ct (ct (ct hs2 hex8) hex9) hblkS2) hjS2) hexS2) hex11) hex12
  have hrun := ct (ct (ct (ct (ct (ct (ct hs3 hblkHlv) hjHlv) hex13) hex14) hex15) hblkEpi) hret
  refine ⟨_, { cEpi with pc := getSReg cEpi .x1 }, im15, ?_, hrun,
    h1Epi, hntEpi, hnpEpi, hld15, by rw [getSReg_with_pc]; exact h2Epi, hx3nRd15, hpres15⟩
  simp only [commProj_append, hcm1, hcm2, hcmS1p, hcmS1, hcm4, hcm5, hcm6, hcmW3, hcm7, hcm8,
    hcm9, hcmS2p, hcmS2, hcm11, hcm12, hcmHlv, hcm13, hcm14, hcm15, hcmEpi,
    show commProj [(0x7a4#32, .pure)] = [] from rfl,
    show commProj [(0x7b8#32, .pure)] = [] from rfl,
    show commProj [(0x7d8#32, .pure)] = [] from rfl,
    show commProj [(0x7ec#32, .pure)] = [] from rfl,
    show commProj [(0x802#32, .pure)] = [] from rfl,
    show commProj [(0x814#32, .pure)] = [] from rfl,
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
