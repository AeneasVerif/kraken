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

/-! ## 1. Compact Step Kit & Block Helpers -/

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
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF pops cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF pops cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF pops cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hv hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_pop {pc sz rd fid rest c im imF v pops cm P}
    (hr : EvBlk rest (stepC c rd v sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPop rd fid, sz) :: rest) c im imF (v :: pops) (.fifoPop fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem ev_push {pc sz fid rs rest c im imF pops cm P v}
    (h1 : getSReg c rs = v) (hr : EvBlk rest (stepPc c sz) im imF pops cm P) :
    EvBlk ((pc, .fifoPush fid rs, sz) :: rest) c im imF pops (.fifoPush fid v :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock 0 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 0 im)
    (hpre : MegaBlockPre 0 ops c im pops) (hev : EvBlk ops c im imF pops cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 0 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 0 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 0 n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im pops
  have htrF := (evalMegaBlock_trapped ops c im pops).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im pops).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 0 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))
private theorem ct13 {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 0 tr2 (fun c im => (∃ v, c = setSReg cM .x13 v) ∧ im = imM) Q') :
    CoreIoExec 0 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h =>
    ⟨⟨getSReg cM .x13, by rw [h.1]; cases cM; rfl⟩, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private noncomputable def p1HdrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xcc0, .fifoPop .x10 0, 2), (0xcc2, .fifoPush 2 .x10, 2)]
private noncomputable def p1Disp1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xcc6, .imm .andi .x13 .x10 3, 4), (0xcca, .imm .addi .x14 .x0 1, 2)]
private noncomputable def p1Disp2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xcd0, .imm .addi .x14 .x0 3, 2)]
private noncomputable def p1LoadInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xce2, .sw .x0 .x2 0x130, 4), (0xce6, .bin .add .x10 .x0 .x2, 2)]

/-! ## 2. Loop Helpers (`ack`, `jmp`, `hdr`, `disp2`, `nil`) -/

private theorem c0_call_ack_c1_exec (pc : Nat)
    (hjal : checkJalAt 0 pc .x1 (c0RelI64 0x8a8 pc) 2 = true)
    (hnext : w32 pc + 2#32 = w32 (pc + 2))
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
    hjal hnext htgt (by decide) c0 im0 hpc hnt hnp hld
  let cJ := { setSReg c0 .x1 (w32 (pc + 2)) with pc := 0x8a8#32 }
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hfr1⟩ :=
    c0_ack_c1_exec cJ im0 (w32 (pc + 2)) rfl hnt hnp hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) hret
  exact ⟨_, c1, by rw [commProj_append, hcmA]; rfl, ct13 hj hexA, hpc1, hnt1, hnp1,
    by rw [hfr1 .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hsp]⟩

private theorem c0_jmp_cc0_x13_exec (pc : Nat)
    (hjal : checkJalAt 0 pc .x0 (c0RelI64 0xcc0 pc) 2 = true)
    (htgt : w32 pc + (c0RelI64 0xcc0 pc).toBitVec.setWidth 32 = 0xcc0#32)
    (hnext : w32 pc + 2#32 = w32 (pc + 2))
    (c0 : CSt) (im0 : Imem) (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false)
    (hnp : c0.pendingWb = none) (hld : MegaImemLoaded 0 im0) :
    CoreIoExec 0 [(w32 pc, .pure)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg { c0 with pc := 0xcc0#32 } .x13 v) ∧ im = im0) := by
  apply CoreIoExec.elim_x13
  intro v
  have h1 := coreIoExec_jal_tgt 0 pc .x0 (c0RelI64 0xcc0 pc) 2 0xcc0#32 (w32 (pc + 2))
    hjal hnext htgt (by decide) (setSReg c0 .x13 v) im0 (by rw [setSReg_pc, hpc])
    (by rw [setSReg_trapped, hnt]) (by rw [setSReg_pendingWb, hnp]) hld
  exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by rw [h.1]; rfl⟩, h.2.1⟩)

private theorem c0_p1_hdr_exec (c0 : CSt) (im0 : Imem) (cmdW : W32)
    (hpc : c0.pc = 0xcc0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr cH,
      commProj tr = [.fifoPop 0 cmdW, .fifoPush 2 cmdW] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg cH .x13 v) ∧ im = im0) ∧
      cH.pc = (if cmdW = 0#32 then 0xcf8#32 else 0xcc6#32) ∧
      cH.trapped = false ∧ cH.pendingWb = none ∧
      getSReg cH .x2 = c0Sp ∧ getSReg cH .x10 = cmdW := by
  have hw13 : isWritableSReg .x13 = true := by decide
  have hev : EvBlk p1HdrOps c0 im0 im0 [cmdW] [.fifoPop 0 cmdW, .fifoPush 2 cmdW]
      (fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = cmdW) :=
    ev_pop <| ev_push (by sreg) <| ev_done ⟨by sreg, by sreg⟩
  obtain ⟨cR, trH, hrH, hcmH, h2H, h10H⟩ := hev
  have hblkH := coreIoExec_of_megaBlock_x13 0 2 0xcc0 p1HdrOps (by decide) (by decide) c0 im0 [cmdW]
    hpc hnt hnp hld ⟨List.cons_ne_nil _ _, trivial, trivial⟩
  have hpcH : cR.pc = 0xcc4#32 := by
    have h := evalMegaBlock_pc p1HdrOps c0 im0 [cmdW]
    rw [hrH, hpc] at h
    exact h.trans (by decide)
  have hntH : cR.trapped = false := by
    have h := (evalMegaBlock_trapped p1HdrOps c0 im0 [cmdW]).trans hnt
    rw [hrH] at h
    exact h
  have hnpH : cR.pendingWb = none := by
    have h := (evalMegaBlock_pendingWb p1HdrOps c0 im0 [cmdW]).trans hnp
    rw [hrH] at h
    exact h
  rw [hrH] at hblkH
  let cNext := { cR with pc := if cmdW = 0#32 then 0xcf8#32 else 0xcc6#32 }
  have hbr : CoreIoExec 0 [(0xcc4#32, .pure)]
      (fun c im => (∃ v, c = setSReg cR .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cNext .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_branch_tgt 0 0xcc4 0 .x10 .x0 52 2 0xcf8#32 0xcc6#32 (by decide)
      (by decide) (by decide) (by decide) (setSReg cR .x13 v) im0
      (by rw [setSReg_pc, hpcH]) (by rw [setSReg_trapped, hntH])
      (by rw [setSReg_pendingWb, hnpH]) hld
    have hcnd : branchCond 0 (getSReg (setSReg cR .x13 v) .x10)
        (getSReg (setSReg cR .x13 v) .x0) = decide (cmdW = 0#32) := by
      rw [getSReg_setSReg_ne _ (by decide), h10H, gr_x0]
      rfl
    have h1' : CoreIoExec 0 [(0xcc4#32, .pure)] (fun c im => c = setSReg cR .x13 v ∧ im = im0)
        (fun c im => c = { setSReg cR .x13 v with pc := cNext.pc } ∧ im = im0 ∧
          c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im) := by
      simpa [hcnd, cNext] using h1
    exact h1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by rw [h.1]; rfl⟩, h.2.1⟩)
  exact ⟨_, cNext, by rw [commProj_append, hcmH]; rfl, hblkH.trans hbr, rfl, hntH, hnpH,
    by rw [getSReg_with_pc]; exact h2H, by rw [getSReg_with_pc]; exact h10H⟩

private theorem c0_p1_disp1_exec (c0 : CSt) (im0 : Imem) (cmdW : W32) (hnz : cmdW ≠ 0#32)
    (hpc : c0.pc = 0xcc0#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr cD,
      commProj tr = [.fifoPop 0 cmdW, .fifoPush 2 cmdW] ∧
      CoreIoExec 0 tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = cD ∧ im = im0) ∧
      cD.pc = 0xccc#32 ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
      getSReg cD .x2 = c0Sp ∧ getSReg cD .x13 = (cmdW &&& 3#32) ∧ getSReg cD .x14 = 1#32 := by
  obtain ⟨trH, cF, hcmH, hexH, hpcF, hntF, hnpF, h2F, h10F⟩ :=
    c0_p1_hdr_exec c0 im0 cmdW hpc hnt hnp hld hsp
  have hpcF' : cF.pc = 0xcc6#32 := by simpa [hnz] using hpcF
  have hev : EvBlk p1Disp1Ops cF im0 im0 [] []
      (fun cD => getSReg cD .x2 = c0Sp ∧ getSReg cD .x13 = (cmdW &&& 3#32) ∧
        getSReg cD .x14 = 1#32) :=
    ev_imm (v := cmdW &&& 3#32) h10F (by change cmdW &&& _ = _; rw [i64w 3 3#32]) <|
    ev_addi (v := 1#32) (by sreg) (by decide) <|
    ev_done ⟨by sreg, by sreg, by sreg⟩
  obtain ⟨cD, trD, hrD, hcmD, h2D, h13D, h14D⟩ := hev
  have hblkD : CoreIoExec 0 trD
      (fun c im => (∃ v, c = setSReg cF .x13 v) ∧ im = im0)
      (fun c im => c = cD ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_of_megaBlock 0 2 0xcc6 p1Disp1Ops (by decide) (setSReg cF .x13 v) im0 []
      (by rw [setSReg_pc, hpcF']) (by rw [setSReg_trapped, hntF])
      (by rw [setSReg_pendingWb, hnpF]) hld ⟨trivial, trivial, trivial⟩
    have heqV : evalMegaBlock p1Disp1Ops (setSReg cF .x13 v) im0 [] =
        evalMegaBlock p1Disp1Ops cF im0 [] := by
      have h10v : getSReg (setSReg cF .x13 v) .x10 = getSReg cF .x10 :=
        getSReg_setSReg_ne _ (by decide) _
      have hstep1 : execMegaMini (.imm .andi .x13 .x10 3) 4 (setSReg cF .x13 v) im0 [] =
          execMegaMini (.imm .andi .x13 .x10 3) 4 cF im0 [] := by
        change ({ setSReg (setSReg cF .x13 v) .x13 _ with pc := (setSReg cF .x13 v).pc + 4#32 },
          im0, [], BioIoOp.pure) = ({ setSReg cF .x13 _ with pc := cF.pc + 4#32 }, im0, [],
          BioIoOp.pure)
        rw [setSReg_pc, h10v]
        simp only [setSReg, regFile_set_x13_ow]
      dsimp only [p1Disp1Ops]
      unfold evalMegaBlock
      rw [hstep1]
    rw [heqV, hrD] at h1
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
  have hpcD : cD.pc = 0xccc#32 := by
    have h := evalMegaBlock_pc p1Disp1Ops cF im0 []
    rw [hrD, hpcF'] at h
    exact h.trans (by decide)
  have hntD : cD.trapped = false := by
    have h := (evalMegaBlock_trapped p1Disp1Ops cF im0 []).trans hntF
    rw [hrD] at h
    exact h
  have hnpD : cD.pendingWb = none := by
    have h := (evalMegaBlock_pendingWb p1Disp1Ops cF im0 []).trans hnpF
    rw [hrD] at h
    exact h
  exact ⟨_, cD, by rw [commProj_append, hcmH, hcmD, List.append_nil], hexH.trans hblkD,
    hpcD, hntD, hnpD, h2D, h13D, h14D⟩

private theorem c0_p1_disp2_exec (cD : CSt) (im0 : Imem) (lo : W32) (hne1 : lo ≠ 1#32)
    (hpc : cD.pc = 0xccc#32) (hnt : cD.trapped = false) (hnp : cD.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (h2 : getSReg cD .x2 = c0Sp)
    (h13 : getSReg cD .x13 = lo) (h14 : getSReg cD .x14 = 1#32) :
    ∃ tr cN,
      commProj tr = [] ∧
      CoreIoExec 0 tr (fun c im => c = cD ∧ im = im0) (fun c im => c = cN ∧ im = im0) ∧
      cN.pc = (if lo = 3#32 then 0xce2#32 else 0xcd6#32) ∧
      cN.trapped = false ∧ cN.pendingWb = none ∧ getSReg cN .x2 = c0Sp := by
  have hbr1 := coreIoExec_branch_tgt 0 0xccc 0 .x13 .x14 16 4 0xcdc#32 0xcd0#32 (by decide)
    (by decide) (by decide) (by decide) cD im0 hpc hnt hnp hld
  have hc1F : branchCond 0 (getSReg cD .x13) (getSReg cD .x14) = false := by
    rw [h13, h14]
    exact beq_eq_false_iff_ne.mpr hne1
  let cD2 := { cD with pc := 0xcd0#32 }
  have hbr1' : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
      (fun c im => c = cD2 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hc1F, cD2] using hbr1
  obtain ⟨c2, tr2, hcm2, hblk2, hpc2, hnt2, hnp2, h2_2, h13_2, h14_2⟩ :=
    run_blk (n := 1) (pc := 0xcd0) (ops := p1Disp2Ops)
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x13 = lo ∧ getSReg c .x14 = 3#32)
      (by decide) (c := cD2) rfl hnt hnp hld ⟨trivial, trivial⟩
      (ev_addi (v := 3#32) (by sreg) (by decide) <|
       ev_done ⟨by rw [gr_ne _ rfl, getSReg_with_pc]; exact h2,
         by rw [gr_ne _ rfl, getSReg_with_pc]; exact h13, by sreg⟩)
  have hbr2 := coreIoExec_branch_tgt 0 0xcd2 0 .x13 .x14 16 4 0xce2#32 0xcd6#32 (by decide)
    (by decide) (by decide) (by decide) c2 im0 (hpc2.trans (by decide)) hnt2 hnp2 hld
  have hc2 : branchCond 0 (getSReg c2 .x13) (getSReg c2 .x14) = decide (lo = 3#32) := by
    rw [h13_2, h14_2]
    rfl
  let cN := { c2 with pc := if lo = 3#32 then 0xce2#32 else 0xcd6#32 }
  have hbr2a : CoreIoExec 0 [(0xcd2#32, .pure)] (fun c im => c = c2 ∧ im = im0)
      (fun c im => c = cN ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hc2, cN] using hbr2
  have hbr2' : CoreIoExec 0 [(0xcd2#32, .pure)] (fun c im => c = c2 ∧ im = im0)
      (fun c im => c = cN ∧ im = im0) :=
    hbr2a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
  exact ⟨_, cN, by rw [commProj_append, commProj_append, hcm2]; rfl,
    ct (ct hbr1' hblk2) hbr2', rfl, hnt2, hnp2, by rw [getSReg_with_pc]; exact h2_2⟩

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
    · rw [ite_eq_left hR]
      dsimp only [c0DblBodySpec]
      exact ⟨c0_natToWords_lt (fpSub_lt ..), c0_natToWords_lt (fpSub_lt ..),
        ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
    · rw [ite_eq_right hR]
      exact ⟨⟨hxL, hxLt⟩, ⟨hyL, hyLt⟩, ⟨hzL, hzLt⟩⟩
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
  obtain ⟨trH, cDone, hcmH, hexH, hpcD, hntD, hnpD, h2D, _⟩ :=
    c0_p1_hdr_exec c0 im0 0#32 hpc hnt hnp hld hsp
  have hpcD' : cDone.pc = 0xcf8#32 := by simpa using hpcD
  let cJA := { setSReg cDone .x1 0xcfa#32 with pc := 0x8a8#32 }
  have hjA : CoreIoExec 0 [(0xcf8#32, .pure)]
      (fun c im => (∃ v, c = setSReg cDone .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg cJA .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h1 := coreIoExec_jal_tgt 0 0xcf8 .x1 (c0RelI64 0x8a8 0xcf8) 2 0x8a8#32 0xcfa#32
      (by decide) (by decide) (by decide) (by decide) (setSReg cDone .x13 v) im0
      (by rw [setSReg_pc, hpcD']) (by rw [setSReg_trapped, hntD])
      (by rw [setSReg_pendingWb, hnpD]) hld
    exact h1.conseq (fun _ _ h => h) (fun _ _ h => ⟨⟨v, by
      rw [h.1]
      dsimp only [cJA]
      simp only [setSReg]
      rw [regFile_set_x13_comm (r := .x1) (by decide)]⟩, h.2.1⟩)
  obtain ⟨trA, c1, hcmA, hexA, hpc1, hnt1, hnp1, hfr1⟩ :=
    c0_ack_c1_exec cJA im0 0xcfa#32 rfl hntD hnpD hld
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  exact ⟨_, c1, im0, by rw [commProj_append, commProj_append, hcmH, hcmA]; rfl,
    (hexH.trans hjA).trans hexA, hpc1, hnt1, hnp1, hld,
    by rw [hfr1 .x2 (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2D],
    hrdX, hrdY, hrdZ, hinfM, fun _ _ => rfl⟩

/-! ## 3. Main Phase-1 Command Loop Theorem (`c0_p1_loop_exec`) -/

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
  induction cmds generalizing c0 im0 x1 y1 z1 isInf with
  | nil =>
    exact c0_p1_loop_nil_exec c0 im0 x1 y1 z1 isInf hrdX hrdY hrdZ hinfM hpc hnt hnp hld hsp
  | cons cmd rest ih =>
    have hcmdV : cmd.valid := hcmds cmd (List.Mem.head ..)
    have hrestV : ∀ c ∈ rest, c.valid := fun c hc => hcmds c (List.Mem.tail _ hc)
    cases cmd with
    | dbl d =>
      obtain ⟨trH, cD, hcmH, hexH, hpcD, hntD, hnpD, h2D, h13D, h14D⟩ :=
        c0_p1_disp1_exec c0 im0 1#32 (by decide) hpc hnt hnp hld hsp
      have hbr1 := coreIoExec_branch_tgt 0 0xccc 0 .x13 .x14 16 4 0xcdc#32 0xcd0#32 (by decide)
        (by decide) (by decide) (by decide) cD im0 hpcD hntD hnpD hld
      have hcT : branchCond 0 (getSReg cD .x13) (getSReg cD .x14) = true := by
        rw [h13D, h14D]
        rfl
      let cA0 := { cD with pc := 0xcdc#32 }
      have hbr1' : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
          (fun c im => c = cA0 ∧ im = im0) :=
        have hbr1a : CoreIoExec 0 [(0xccc#32, .pure)] (fun c im => c = cD ∧ im = im0)
            (fun c im => c = cA0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 0 im) := by simpa [hcT, cA0] using hbr1
        hbr1a.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
      obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hspA⟩ :=
        c0_call_ack_c1_exec 0xcdc (by decide) (by decide) (by decide) (by decide) cA0 im0
          rfl hntD hnpD hld (by rw [getSReg_with_pc]; exact h2D)
      have hjD := coreIoExec_jal_tgt 0 0xcde .x1 (c0RelI64 0x9e8 0xcde) 2 0x9e8#32 0xce0#32
        (by decide) (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
      let cJD := { setSReg cA .x1 0xce0#32 with pc := 0x9e8#32 }
      obtain ⟨trDb, cDb, imDb, hcmDb, hexDb, hpcDb, hntDb, hnpDb, hldDb, hspDb,
        hrdXDb, hrdYDb, hrdZDb, hpresDb⟩ :=
        c0_do_dbl4c_exec cJD im0 0xce0#32 x1 y1 z1 d hcmdV hxL hxLt hzL hzLt hrdX hrdZ (by decide)
          rfl hntA hnpA hld
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspA])
          (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
      have hjBk := c0_jmp_cc0_x13_exec 0xce0 (by decide) (by decide) (by decide)
        cDb imDb hpcDb hntDb hnpDb hldDb
      let dRes := c0DblBodySpec x1 y1 z1 d
      have hXDb : dRes.2.1.length = 8 ∧ words32Nat dRes.2.1 < p256 := by
        dsimp only [dRes, c0DblBodySpec]
        exact c0_natToWords_lt (fpSub_lt ..)
      have hYDb : dRes.2.2.1.length = 8 ∧ words32Nat dRes.2.2.1 < p256 := by
        dsimp only [dRes, c0DblBodySpec]
        exact c0_natToWords_lt (fpSub_lt ..)
      obtain ⟨trR, cEnd, imEnd, hcmR, hexR, hpcE, hntE, hnpE, hldE, hspE,
        hrdXE, hrdYE, hrdZE, hinfE, hpresE⟩ :=
        ih hrestV { cDb with pc := 0xcc0#32 } imDb dRes.2.1 dRes.2.2.1 dRes.2.2.2 isInf
          hXDb.1 hXDb.2 hYDb.1 hYDb.2
          hcmdV.2.2.2.2.2.2.2.2.1 hcmdV.2.2.2.2.2.2.2.2.2 hrdXDb hrdYDb hrdZDb
          ((hpresDb _ (Or.inr (Or.inr (by decide)))).trans hinfM) rfl hntDb hnpDb hldDb
          (by rw [getSReg_with_pc]; exact hspDb)
      refine ⟨_, cEnd, imEnd, ?_,
        ((((ct (ct ((hexH.trans hbr1').trans hexA) hjD) hexDb).trans hjBk).trans hexR)),
        hpcE, hntE, hnpE, hldE, hspE, hrdXE, hrdYE, hrdZE, hinfE,
        c0P1PreservesNoInf_trans (c0P1Preserves_to_noInf hpresDb) hpresE⟩
      simp only [commProj_append, hcmH, hcmA, hcmDb, hcmR,
        show ∀ p t, commProj ((p, BioIoOp.pure) :: t) = commProj t from fun _ _ => rfl,
        List.nil_append, List.cons_append, List.append_assoc, c0P1LoopSpec]
      rfl
    | load cmdW nx ny nz =>
      obtain ⟨hnz, hlo3, hnxL, hnxLt, hnyL, hnyLt, hnzL, hnzLt⟩ := hcmdV
      obtain ⟨trH, cD, hcmH, hexH, hpcD, hntD, hnpD, h2D, h13D, h14D⟩ :=
        c0_p1_disp1_exec c0 im0 cmdW hnz hpc hnt hnp hld hsp
      obtain ⟨trD2, cL0, hcmD2, hexD2, hpcL0, hntL0, hnpL0, h2L0⟩ :=
        c0_p1_disp2_exec cD im0 3#32 (by decide) hpcD hntD hnpD hld h2D (h13D.trans hlo3) h14D
      have h130S : isMegaStackWordAddr 0 (c0Sp + 0x130#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
      let imI := im0.writeWord ((c0Sp + 0x130#32).extractLsb' 2 10) 0#32
      obtain ⟨cLI, trLI, hcmLI, hblkLI, hpcLI, hntLI, hnpLI, h2LI, h10LI⟩ :=
        run_blk (n := 2) (pc := 0xce2) (ops := p1LoadInfOps)
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 0) (by decide)
          (by simpa using hpcL0) hntL0 hnpL0 hld
          (by
            rw [show MegaBlockPre 0 p1LoadInfOps cL0 im0 [] ↔
              isMegaStackWordAddr 0 (getSReg cL0 .x2 + (0x130 : Int64).toBitVec.setWidth 32) ∧
              True ∧ True from Iff.rfl, h2L0, i64w 0x130 0x130#32]
            exact ⟨h130S, trivial, trivial⟩)
          (ev_sw h2L0 (by sreg) (i64w 0x130 0x130#32) <|
           ev_bin (v := c0Slot 0) (by sreg) (by sreg) (BitVec.zero_add _) <|
           ev_done ⟨by sreg, by sreg⟩)
      have hagI : imemAgreeOutside im0 imI 1020 1021 :=
        imemAgreeOutside_writeWord_addr (a := c0Sp + 0x130#32) (by decide) (by decide) (by decide)
      have hldI : MegaImemLoaded 0 imI := megaImemLoaded_writeWord_stack hld h130S
      have hjPX := coreIoExec_jal_tgt 0 0xce8 .x1 (c0RelI64 0x8b0 0xce8) 2 0x8b0#32 0xcea#32
        (by decide) (by decide) (by decide) (by decide) cLI imI (hpcLI.trans (by decide))
        hntLI hnpLI hldI
      let cJPX := { setSReg cLI .x1 0xcea#32 with pc := 0x8b0#32 }
      obtain ⟨trPX, cPX, imX, hcmPX, hexPX, hpcPX, hntPX, hnpPX, hldX, hagX, hrdNX, hfrPX⟩ :=
        c0_pop8_x16_exec cJPX imI (c0Slot 0) 0xcea#32 nx hnxL rfl hntLI hnpLI hldI
          (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10LI])
          (by decide) (by decide) (by decide)
      have h2PX : getSReg cPX .x2 = c0Sp := by
        rw [hfrPX .x2, getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2LI]
      obtain ⟨trPush, cPush, hcmPush, hexPush, hpcPush, hntPush, hnpPush, hspPush⟩ :=
        c0_call_1arg_push_exec 0xcea 0 2 (by decide) (Or.inr ⟨rfl, by decide⟩)
          (.bin .add .x10 .x0 .x2) (by decide) (fun c im hpc hsp => ⟨⟨trivial, trivial⟩,
            by
              have he := eval_cons (pc := 0xcea) (sz := 2) (op := .bin .add .x10 .x0 .x2)
                (rest := []) (c := c) (im := im) (pops := []) rfl rfl
              rw [he]; change { setSReg c .x10 (0#32 + getSReg c .x2) with pc := c.pc + 2#32 } = _
              rw [hsp, hpc, BitVec.zero_add]
              rfl, rfl⟩)
          0x8f8 rfl (by decide) (by decide) (by decide) cPX imX nx hnxL hrdNX hpcPX hntPX hnpPX
          hldX h2PX
      obtain ⟨trPY, cPY, imY, hcmPY, hexPY, hpcPY, hntPY, hnpPY, hldY, hspPY, hagY, hrdNY⟩ :=
        c0_call_1arg_pop19_exec 0xcee 1 (by decide) (by decide) (.imm .addi .x10 .x2 0x20)
          (by decide) (fun c im hpc hsp => ⟨⟨trivial, trivial⟩,
            by
              have he := eval_cons (pc := 0xcee) (sz := 2) (op := .imm .addi .x10 .x2 0x20)
                (rest := []) (c := c) (im := im) (pops := []) rfl rfl
              rw [he]
              change { setSReg c .x10 (getSReg c .x2 + (0x20 : Int64).toBitVec.setWidth 32)
                with pc := c.pc + 2#32 } = _
              rw [hsp, hpc, i64w 0x20 0x20#32]
              rfl, rfl⟩)
          (by decide) (by decide) (by decide) cPush imX ny hnyL hpcPush hntPush hnpPush hldX hspPush
      obtain ⟨trPZ, cPZ, imZ, hcmPZ, hexPZ, hpcPZ, hntPZ, hnpPZ, hldZ, hspPZ, hagZ, hrdNZ⟩ :=
        c0_call_1arg_pop19_exec 0xcf2 2 (by decide) (by decide) (.imm .addi .x10 .x2 0x40)
          (by decide) (fun c im hpc hsp => ⟨⟨trivial, trivial⟩,
            by
              have he := eval_cons (pc := 0xcf2) (sz := 2) (op := .imm .addi .x10 .x2 0x40)
                (rest := []) (c := c) (im := im) (pops := []) rfl rfl
              rw [he]
              change { setSReg c .x10 (getSReg c .x2 + (0x40 : Int64).toBitVec.setWidth 32)
                with pc := c.pc + 2#32 } = _
              rw [hsp, hpc, i64w 0x40 0x40#32]
              rfl, rfl⟩)
          (by decide) (by decide) (by decide) cPY imY nz hnzL hpcPY hntPY hnpPY hldY hspPY
      have hjBk := coreIoExec_jal_tgt 0 0xcf6 .x0 (c0RelI64 0xcc0 0xcf6) 2 0xcc0#32 0xcf8#32
        (by decide) (by decide) (by decide) (by decide) cPZ imZ hpcPZ hntPZ hnpPZ hldZ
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
        rw [hagZ w (Or.inr (by lia)), hagY w (Or.inr (by lia)), hagX w (Or.inr (by lia)),
          hagI w (Or.inl (by lia))]
      refine ⟨_, cEnd, imEnd, ?_,
        ct13 (ct (ct (ct (ct (ct (ct ((hexH.trans hexD2).trans hblkLI) hjPX) hexPX) hexPush)
          hexPY) hexPZ) hjBk) hexR,
        hpcE, hntE, hnpE, hldE, hspE, hrdXE, hrdYE, hrdZE, hinfE,
        c0P1PreservesNoInf_trans hpresL hpresE⟩
      simp only [commProj_append, hcmH, hcmD2, hcmLI,
        show commProj [(0xce8#32, .pure)] = [] from rfl, hcmPX, hcmPush, hcmPY, hcmPZ,
        show commProj [(0xcf6#32, .pure)] = [] from rfl, hcmR,
        List.nil_append, List.append_assoc, c0P1LoopSpec]
      rfl
    | madd cmdW m =>
      obtain ⟨hnz, hlo2, hmV⟩ := hcmdV
      obtain ⟨trH, cD, hcmH, hexH, hpcD, hntD, hnpD, h2D, h13D, h14D⟩ :=
        c0_p1_disp1_exec c0 im0 cmdW hnz hpc hnt hnp hld hsp
      obtain ⟨trD2, cA0, hcmD2, hexD2, hpcA0, hntA0, hnpA0, h2A0⟩ :=
        c0_p1_disp2_exec cD im0 2#32 (by decide) hpcD hntD hnpD hld h2D (h13D.trans hlo2) h14D
      obtain ⟨trA, cA, hcmA, hexA, hpcA, hntA, hnpA, hspA⟩ :=
        c0_call_ack_c1_exec 0xcd6 (by decide) (by decide) (by decide) (by decide) cA0 im0
          (by simpa using hpcA0) hntA0 hnpA0 hld h2A0
      have hjM := coreIoExec_jal_tgt 0 0xcd8 .x1 (c0RelI64 0xa68 0xcd8) 2 0xa68#32 0xcda#32
        (by decide) (by decide) (by decide) (by decide) cA im0 hpcA hntA hnpA hld
      let cJM := { setSReg cA .x1 0xcda#32 with pc := 0xa68#32 }
      obtain ⟨trM, cM, imM, hcmM, hexM, hpcM, hntM, hnpM, hldM, hspM,
        hrdXM, hrdYM, hrdZM, hinfM', hpresM⟩ :=
        c0_do_madd4c_exec cJM im0 0xcda#32 x1 y1 z1 isInf m hmV hxL hxLt hzL hzLt
          hrdX hrdY hrdZ hinfM (by decide) rfl hntA hnpA hld
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspA])
          (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1])
      have hjBk := c0_jmp_cc0_x13_exec 0xcda (by decide) (by decide) (by decide)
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
        (((ct (ct ((hexH.trans hexD2).trans hexA) hjM) hexM).trans hjBk).trans hexR),
        hpcE, hntE, hnpE, hldE, hspE, by rw [hspecEq]; exact hrdXE, by rw [hspecEq]; exact hrdYE,
        by rw [hspecEq]; exact hrdZE, by rw [hspecEq]; exact hinfE,
        c0P1PreservesNoInf_trans hpresM hpresE⟩
      rw [hspecEq]
      simp only [commProj_append, hcmH, hcmD2, hcmA,
        show commProj [(0xcd8#32, .pure)] = [] from rfl, hcmM,
        show commProj [(0xcda#32, .pure)] = [] from rfl, hcmR,
        List.append_nil, List.nil_append, List.cons_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
