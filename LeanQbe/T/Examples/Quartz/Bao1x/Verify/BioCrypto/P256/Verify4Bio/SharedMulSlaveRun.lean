/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SharedFieldSubrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.SyncKit

/-!
# Shared 2-Core Distributed Multiplier Slave Entrypoints (`P256.Verify4Bio.SharedMulSlaveRun`)

Composes `SharedMulSlaveLoops` into full `CoreIoExec` theorems for `fe_mul_2c_slave` and
`fe_mul_2c_nodisp_slave` across both Core 1 (`F0`, `0x0218`/`0x0254`) and Core 3
(`F1`, `0x0008`/`0x0044`), producing the exact 13-word product `slaveProdWords aHi b`.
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

/-! ## 0. Compact Continuation Step Kit -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r

private theorem setSReg_x13_comm (c : CSt) {r : Reg} (hr : r ≠ .x13) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) r v2 = setSReg (setSReg c r v2) .x13 v1 := by
  rcases c with ⟨pc, regs, g, e, t, p⟩
  cases regs
  cases r <;> first | rfl | exact absurd rfl hr

private theorem setSReg_x13_overwrite (c : CSt) (v1 v2 : W32) :
    setSReg (setSReg c .x13 v1) .x13 v2 = setSReg c .x13 v2 := by
  rcases c with ⟨pc, regs, g, e, t, p⟩
  cases regs
  rfl

private theorem setSReg_x13_self (c : CSt) :
    setSReg c .x13 (getSReg c .x13) = c := by
  rcases c with ⟨pc, regs, g, e, t, p⟩
  cases regs
  rfl

private theorem stepC_x13_comm (c : CSt) {r : Reg} (hr : (r != .x13) = true) (v1 v2 : W32)
    (sz : Nat) : stepC (setSReg c .x13 v1) r v2 sz = setSReg (stepC c r v2 sz) .x13 v1 := by
  unfold stepC
  rw [setSReg_pc, setSReg_x13_comm c (reg_bne_ne hr) v1 v2]
  cases r <;> rfl
private theorem stepPc_x13_comm (c : CSt) (v1 : W32) (sz : Nat) :
    stepPc (setSReg c .x13 v1) sz = setSReg (stepPc c sz) .x13 v1 := by
  unfold stepPc
  rw [setSReg_pc]
  rfl
private theorem stepC_x13_overwrite (c : CSt) (v1 v2 : W32) (sz : Nat) :
    stepC (setSReg c .x13 v1) .x13 v2 sz = stepC c .x13 v2 sz := by
  unfold stepC
  rw [setSReg_pc, setSReg_x13_overwrite]
private theorem pre_bin_skip {cid pc sz bop rd rs1 rs2 rest c im pops}
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops := by
  have h := hrest (evalMegaBinOp bop (getSReg c rs1) (getSReg c rs2))
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_imm_skip {cid pc sz iop rd rs1 imm rest c im pops}
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops := by
  have h := hrest (evalMegaImmOp c.pc iop (getSReg c rs1) imm)
  unfold stepC at h
  exact ⟨trivial, h⟩
private theorem pre_addi_val {cid pc sz rd rs1 imm rest c im pops v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v)
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops := by
  subst h1 hv
  unfold stepC at hrest
  exact ⟨trivial, hrest⟩
private theorem pre_lw {cid pc sz rd base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hrest : ∀ v, MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
  unfold stepC at h
  exact ⟨hloc, h⟩
private theorem pre_sw {cid pc sz rs2 base ofs ofs32 rest c im pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr cid (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre cid rest (stepPc c sz) im' pops) :
    MegaBlockPre cid ((pc, .sw rs2 base ofs, sz) :: rest) c im pops := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    (getSReg c rs2))
  unfold stepPc at h
  exact ⟨hstk, h⟩
private theorem pre_pop {cid pc sz rd fid rest c im v pops}
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) := by
  unfold stepC at hrest
  exact ⟨List.cons_ne_nil _ _, hrest⟩
private theorem pre_swFifo {cid pc sz fid base ofs ofs32 rest c im v pops bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hstk : isMegaStackWordAddr cid (bv + ofs32))
    (hrest : ∀ im', MegaBlockPre cid rest (stepPc c sz) im' pops) :
    MegaBlockPre cid ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) := by
  subst hb hofs
  have h := hrest (im.writeWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10) v)
  unfold stepPc at h
  exact ⟨⟨List.cons_ne_nil _ _, hstk⟩, h⟩
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im : Imem) (pops : L32)
    (imF : Imem) (cm : List BioIoOp) (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im pops = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im [] im [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im pops imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : evalMegaBinOp bop v1 v2 = v)
    (hrest : EvBlk rest (stepC c rd v sz) im pops imF cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 h2 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_add {pc sz rd rs1 rs2 rest c im pops imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops imF cm P) :
    EvBlk ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im pops imF cm P := ev_bin h1 h2 hv hrest
private theorem ev_imm {pc sz iop rd rs1 imm rest c im pops imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v)
    (hrest : EvBlk rest (stepC c rd v sz) im pops imF cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst h1 hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_addi {pc sz rd rs1 imm rest c im pops imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : EvBlk rest (stepC c rd v sz) im pops imF cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops imF cm P := ev_imm h1 hv hrest
private theorem ev_nop {pc sz rest c im pops imF cm P}
    (hrest : EvBlk rest (stepPc c sz) im pops imF cm P) :
    EvBlk ((pc, .nop, sz) :: rest) c im pops imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im pops imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : EvBlk rest (stepC c rd v sz) im pops imF cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im pops imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hofs hv
  unfold stepC at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ im pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im pops imF cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hrest : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v)
      pops imF cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im pops imF cm P := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hrest
  subst hb hv hofs
  unfold stepPc at hr
  refine ⟨cF, (w32 pc, .pure) :: trF, ?_, hcm, hp⟩
  change (let r := evalMegaBlock rest _ _ pops
    (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2)) = _
  rw [hr]
private theorem run_blk {cid n pc ops c im pops imF cm P}
    (hcert : decodeMegaBlock cid pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded cid im)
    (hpre : MegaBlockPre cid ops c im pops) (hev : EvBlk ops c im pops imF cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec cid trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded cid im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock cid n pc ops hcert c im pops hpc hnt hnp hld hpre
  have hpcF : cF.pc = w32 pc + w32 (blockBytes ops) := by
    have h := evalMegaBlock_pc ops c im pops
    rw [hr, hpc] at h
    exact h
  have htrF : cF.trapped = false := by
    have h := evalMegaBlock_trapped ops c im pops
    rw [hr, hnt] at h
    exact h
  have hnpF : cF.pendingWb = none := by
    have h := evalMegaBlock_pendingWb ops c im pops
    rw [hr, hnp] at h
    exact h
  rw [hr] at hblk
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {cid tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec cid tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec cid tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec cid (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne' _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private theorem w32_add_neg64 (sp0 : W32) (hlo : 64 ≤ sp0.toNat) :
    sp0 + (-64 : Int64).toBitVec.setWidth 32 = sp0 - 64#32 := by
  rw [i64w (-64) 0xffffffc0#32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
  simp only [BitVec.toNat_ofNat]
  lia

private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private theorem evT_done {c : CSt} {im : Imem} :
    evalMegaBlock [] c im [] = (c, im, [], []) := rfl
private theorem evT_add {pc sz rd rs1 rs2 rest c im pops cF imF tr v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) (hv : v1 + v2 = v := by rfl)
    (hrest : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .bin .add rd rs1 rs2, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: tr) := by
  subst h1 h2 hv
  unfold stepC at hrest
  exact eval_cons rfl hrest
private theorem evT_addi {pc sz rd rs1 imm rest c im pops cF imF tr v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hrest : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: tr) := by
  subst h1 hv
  unfold stepC at hrest
  exact eval_cons rfl hrest
private theorem evT_sw {pc sz rs2 base ofs ofs32 rest c im pops cF imF tr bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hrest : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .sw rs2 base ofs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .pure) :: tr) := by
  subst hb hv hofs
  unfold stepPc at hrest
  exact eval_cons rfl hrest
private theorem evT_pop {pc sz rd fid rest c im v pops cF imF tr}
    (hrest : evalMegaBlock rest (stepC c rd v sz) im pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .fifoPop rd fid, sz) :: rest) c im (v :: pops) =
      (cF, imF, [], (w32 pc, .fifoPop fid v) :: tr) := by
  unfold stepC at hrest
  exact eval_cons rfl hrest
private theorem evT_swFifo {pc sz fid base ofs ofs32 rest c im v pops cF imF tr bv}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hrest : evalMegaBlock rest (stepPc c sz)
      (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .swFifo fid base ofs, sz) :: rest) c im (v :: pops) =
      (cF, imF, [], (w32 pc, .fifoPop fid v) :: tr) := by
  subst hb hofs
  unfold stepPc at hrest
  exact eval_cons rfl hrest
private theorem evT_evSet {pc sz rs rest c im pops cF imF tr v ev}
    (h1 : getSReg c rs = v) (hev : v.extractLsb' 0 24 = ev)
    (hrest : evalMegaBlock rest (stepPc c sz) im pops = (cF, imF, [], tr)) :
    evalMegaBlock ((pc, .evSet rs, sz) :: rest) c im pops =
      (cF, imF, [], (w32 pc, .evSet ev) :: tr) := by
  subst h1 hev
  unfold stepPc at hrest
  exact eval_cons rfl hrest

/-! ## 1. Shared Slave Body (`pc = base + 0x54` → `ret`) -/

private theorem slave_body_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 a7 : W32) (b : L32) (bPtr sp ra : W32)
    (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x54))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ha2 : getSReg c0 .x12 = bPtr) (hsp : getSReg c0 .x2 = sp)
    (hspLo : megaImageBytes (slaveCid isC1) ≤ sp.toNat)
    (hspAlign : sp.toNat % 4 = 0) (hspHi : sp.toNat + 64 ≤ 0x1000)
    (ha7Val : im0.readWord ((sp + 48#32).extractLsb' 2 10) = a7)
    (hraVal : im0.readWord ((sp + 52#32).extractLsb' 2 10) = ra)
    (hraEven : ra &&& ~~~1#32 = ra)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hbRead : readWords im0 bPtr 8 = b)
    (hbDisj : bPtr.toNat + 32 ≤ sp.toNat + 32 ∨ sp.toNat + 60 ≤ bPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = (slaveProdWords [a3, a4, a5, a6, a7] b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 (sp.toNat / 4 + 8) (sp.toNat / 4 + 15) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp + 64#32 := by
  -- 1. bodyInitOps (6 ops)
  have hstk56 : isMegaStackWordAddr (slaveCid isC1) (sp + 56#32) :=
    addr_off_stack (slaveCid isC1) sp 56 hspLo (by lia) hspAlign (by decide)
  have hpreI0 : MegaBlockPre (slaveCid isC1) (bodyInitOps isC1) c0 im0 [] :=
    pre_imm_skip fun _ => pre_imm_skip fun _ => pre_imm_skip fun _ => pre_imm_skip fun _ =>
    pre_sw (by sreg) (i64w 56 56#32) hstk56 fun _ => ⟨trivial, trivial⟩
  let imI0 := im0.writeWord ((sp + 56#32).extractLsb' 2 10) bPtr
  have hevI0 : EvBlk (bodyInitOps isC1) c0 im0 [] imI0 [] (fun cI =>
      getSReg cI .x2 = sp ∧ getSReg cI .x8 = a3 ∧ getSReg cI .x9 = a4 ∧
      getSReg cI .x3 = a5 ∧ getSReg cI .x4 = a6 ∧ getSReg cI .x6 = 0#32 ∧
      getSReg cI .x7 = 0#32 ∧ getSReg cI .x26 = 0#32 ∧ getSReg cI .x5 = 0#32 ∧
      getSReg cI .x12 = bPtr ∧ getSReg cI .x27 = 4#32) :=
    ev_addi (v := 0#32) (by sreg) (by rw [i64w 0 0#32, BitVec.zero_add]) <|
    ev_addi (v := 0#32) (by sreg) (by rw [i64w 0 0#32, BitVec.zero_add]) <|
    ev_addi (v := 0#32) (by sreg) (by rw [i64w 0 0#32, BitVec.zero_add]) <|
    ev_addi (v := 0#32) (by sreg) (by rw [i64w 0 0#32, BitVec.zero_add]) <|
    ev_sw (by sreg) (by sreg) (i64w 56 56#32) <|
    ev_addi (v := 4#32) (by sreg) (by rw [i64w 4 4#32, BitVec.zero_add]) <|
    ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
      by sreg, by sreg, by sreg⟩
  obtain ⟨cI0, trI0, hcmI0, hblkI0, hpcI0, htrI0, hnpI0,
    h2I0, h8I0, h9I0, h3I0, h4I0, h6I0, h7I0, h26I0, h5I0, h12I0, h27I0⟩ :=
    run_blk (cert_bodyInit isC1) hpc hnt hnp hld hpreI0 hevI0
  have hpcI0' : cI0.pc = w32 (slaveBase isC1 + 0x60) := hpcI0.trans (by cases isC1 <;> decide)
  have hldI0 : MegaImemLoaded (slaveCid isC1) imI0 := megaImemLoaded_writeWord_stack hld hstk56
  have hagI0 : imemAgreeOutside im0 imI0 (sp.toNat / 4 + 14) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 56 (by lia)]; lia)
  have hbLoL : (b.take 4).length = 4 := by simp [hbLen]
  have hbHiL : (b.drop 4).length = 4 := by simp [hbLen]
  have hbReadI0 : readWords imI0 bPtr 8 = b := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hagI0 (by lia) hbAlign
    rcases hbDisj with h1 | h2
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)
  have hbLoReadI0 : readWords imI0 bPtr 4 = b.take 4 := by
    have hsp8 := readWords_append imI0 bPtr 4 4 (by lia)
    rw [hbReadI0] at hsp8
    simpa [List.take_append_of_le_length, readWords_length] using (congrArg (List.take 4) hsp8).symm
  have hbHiReadI0 : readWords imI0 (bPtr + 16#32) 4 = b.drop 4 := by
    have hsp8 := readWords_append imI0 bPtr 4 4 (by lia)
    rw [hbReadI0] at hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using (congrArg (List.drop 4) hsp8).symm
  -- 2. Pass 1a loop
  have hp1a := p1a_loop_exec isC1 cI0 imI0 a3 a4 a5 a6 bPtr (b.take 4) 0#32 0#32 0#32 0#32
    (by lia) (by lia) hpcI0' htrI0 hnpI0 hldI0 h8I0 h9I0 h3I0 h4I0 h6I0 h7I0 h26I0 h5I0
    h12I0 (by rw [hbLoL]; exact h27I0) hbAlign (by lia) (by rw [hbLoL]; exact hbLoReadI0)
  rcases hr1 : p1Run a3 a4 a5 a6 (b.take 4) (0#32, 0#32, 0#32, 0#32) with ⟨paLo, ⟨m1, m2, m3, m4⟩⟩
  rw [hr1] at hp1a
  dsimp only at hp1a
  obtain ⟨tr1a, c1a, hcm1a, hex1a, hpc1a, hnt1a, hnp1a, h2_1a, h8_1a, h9_1a, h3_1a, h4_1a,
    h6_1a, h7_1a, h26_1a, h5_1a, h12_1a⟩ := hp1a
  rw [h2I0] at h2_1a
  rw [hbLoL] at h12_1a
  -- 3. p1bInitOps (3 ops)
  have hevI1 : EvBlk (p1bInitOps isC1) c1a imI0 [] imI0 [] (fun cI =>
      getSReg cI .x2 = sp ∧ getSReg cI .x8 = a3 ∧ getSReg cI .x9 = a4 ∧
      getSReg cI .x3 = a5 ∧ getSReg cI .x4 = a6 ∧ getSReg cI .x6 = m1 ∧
      getSReg cI .x7 = m2 ∧ getSReg cI .x26 = m3 ∧ getSReg cI .x5 = m4 ∧
      getSReg cI .x12 = bPtr + 16#32 ∧ getSReg cI .x11 = sp + 32#32 ∧
      getSReg cI .x27 = 4#32) :=
    ev_addi (v := sp + 32#32) h2_1a (by rw [i64w 32 32#32]) <|
    ev_addi (v := 4#32) (by sreg) (by rw [i64w 4 4#32, BitVec.zero_add]) <|
    ev_nop <|
    ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
      by sreg, by sreg, by sreg, by sreg⟩
  obtain ⟨cI1, trI1, hcmI1, hblkI1, hpcI1, htrI1, hnpI1,
    h2I1, h8I1, h9I1, h3I1, h4I1, h6I1, h7I1, h26I1, h5I1, h12I1, h11I1, h27I1⟩ :=
    run_blk (cert_p1bInit isC1) hpc1a hnt1a hnp1a hldI0 ⟨trivial, trivial, trivial, trivial⟩ hevI1
  have hpcI1' : cI1.pc = w32 (slaveBase isC1 + 0xd8) := hpcI1.trans (by cases isC1 <;> decide)
  -- 4. Pass 1b loop
  have hb16Nat : (bPtr + 16#32).toNat = bPtr.toNat + 16 := w32_add_nat_eq bPtr 16 (by lia)
  have hsp32Nat : (sp + 32#32).toNat = sp.toNat + 32 := w32_add_nat_eq sp 32 (by lia)
  have hp1b := p1b_loop_exec isC1 cI1 imI0 a3 a4 a5 a6 (bPtr + 16#32) (sp + 32#32) (b.drop 4)
    m1 m2 m3 m4 (by lia) (by lia) hpcI1' htrI1 hnpI1 hldI0
    h8I1 h9I1 h3I1 h4I1 h6I1 h7I1 h26I1 h5I1 h12I1 h11I1 (by rw [hbHiL]; exact h27I1)
    (by lia) (by rw [hbHiL, hb16Nat]; lia) (by rw [hbHiL]; exact hbHiReadI0)
    (by lia) (by lia) (by rw [hbHiL, hsp32Nat]; lia)
    (by rw [hbHiL, hb16Nat, hsp32Nat]; lia)
  rcases hr2 : p1Run a3 a4 a5 a6 (b.drop 4) (m1, m2, m3, m4) with ⟨paHi, ⟨t1, t2, x26, t0⟩⟩
  rw [hr2] at hp1b
  dsimp only at hp1b
  obtain ⟨tr1b, c1b, im1b, hcm1b, hex1b, hpc1b, hnt1b, hnp1b, hld1b, hag1b, hpaHiRead,
    h2_1b, h6_1b, h7_1b, h26_1b, h5_1b⟩ := hp1b
  rw [h2I1] at h2_1b
  rw [hbHiL] at hag1b hpaHiRead
  have hag01b : imemAgreeOutside im0 im1b (sp.toNat / 4 + 8) (sp.toNat / 4 + 15) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_mono hagI0 (by lia) (Nat.le_refl _))
      (imemAgreeOutside_mono hag1b (by lia) (by lia))
  -- 5. p2aInitOps (5 ops)
  have ha7_1b : im1b.readWord ((sp + 48#32).extractLsb' 2 10) = a7 := by
    have hi : (sp + 32#32).toNat / 4 + 4 ≤ ((sp + 48#32).extractLsb' 2 10).toNat := by
      rw [w32_extract_eq_of_add sp 48 (by lia), hsp32Nat]
      lia
    rw [hag1b _ (Or.inr hi), hagI0 _ (Or.inl (by
      rw [w32_extract_eq_of_add sp 48 (by lia)]
      lia))]
    exact ha7Val
  have hbPtr_1b : im1b.readWord ((sp + 56#32).extractLsb' 2 10) = bPtr := by
    have hi : (sp + 32#32).toNat / 4 + 4 ≤ ((sp + 56#32).extractLsb' 2 10).toNat := by
      rw [w32_extract_eq_of_add sp 56 (by lia), hsp32Nat]
      lia
    rw [hag1b _ (Or.inr hi)]
    exact WordMem.readWord_writeWord_same _ _ _
  have hra_1b : im1b.readWord ((sp + 52#32).extractLsb' 2 10) = ra := by
    have hi : (sp + 32#32).toNat / 4 + 4 ≤ ((sp + 52#32).extractLsb' 2 10).toNat := by
      rw [w32_extract_eq_of_add sp 52 (by lia), hsp32Nat]
      lia
    rw [hag1b _ (Or.inr hi), hagI0 _ (Or.inl (by
      rw [w32_extract_eq_of_add sp 52 (by lia)]
      lia))]
    exact hraVal
  have hpreI2 : MegaBlockPre (slaveCid isC1) (p2aInitOps isC1) c1b im1b [] :=
    pre_lw h2_1b (i64w 48 48#32) (addr_off_local sp 48 (by lia) hspAlign (by decide)) fun _ =>
    pre_lw (by sreg) (i64w 56 56#32) (addr_off_local sp 56 (by lia) hspAlign (by decide)) fun _ =>
    ⟨trivial, trivial, trivial, trivial⟩
  have hevI2 : EvBlk (p2aInitOps isC1) c1b im1b [] im1b [] (fun cI =>
      getSReg cI .x8 = a7 ∧ getSReg cI .x12 = bPtr ∧ getSReg cI .x3 = sp + 32#32 ∧
      getSReg cI .x1 = 0#32 ∧ getSReg cI .x27 = 4#32 ∧ getSReg cI .x2 = sp ∧
      getSReg cI .x6 = t1 ∧ getSReg cI .x7 = t2 ∧ getSReg cI .x26 = x26 ∧ getSReg cI .x5 = t0) :=
    ev_lw (v := a7) h2_1b (i64w 48 48#32) ha7_1b <|
    ev_lw (v := bPtr) (by sreg) (i64w 56 56#32) hbPtr_1b <|
    ev_addi (v := 0#32) (by sreg) (by rw [i64w 0 0#32, BitVec.zero_add]) <|
    ev_addi (v := 4#32) (by sreg) (by rw [i64w 4 4#32, BitVec.zero_add]) <|
    ev_addi (v := sp + 32#32) (by sreg) (by rw [i64w 32 32#32]) <|
    ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg, by sreg,
      by sreg, by sreg⟩
  obtain ⟨cI2, trI2, hcmI2, hblkI2, hpcI2, htrI2, hnpI2,
    h8I2, h12I2, h3I2, h1I2, h27I2, h2I2, h6I2, h7I2, h26I2, h5I2⟩ :=
    run_blk (cert_p2aInit isC1) hpc1b hnt1b hnp1b hld1b hpreI2 hevI2
  have hpcI2' : cI2.pc = w32 (slaveBase isC1 + 0x158) := hpcI2.trans (by cases isC1 <;> decide)
  have hbRead1b : readWords im1b bPtr 8 = b := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hag01b (by lia) hbAlign
    rcases hbDisj with h1 | h2
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)
  have hbLoRead1b : readWords im1b bPtr 4 = b.take 4 := by
    have hsp8 := readWords_append im1b bPtr 4 4 (by lia)
    rw [hbRead1b] at hsp8
    simpa [List.take_append_of_le_length, readWords_length] using (congrArg (List.take 4) hsp8).symm
  have hbHiRead1b : readWords im1b (bPtr + 16#32) 4 = b.drop 4 := by
    have hsp8 := readWords_append im1b bPtr 4 4 (by lia)
    rw [hbRead1b] at hsp8
    simpa [List.drop_append_of_le_length, readWords_length] using (congrArg (List.drop 4) hsp8).symm
  have hpaHiLen : paHi.length = 4 := by
    have := congrArg List.length hpaHiRead
    simpa [readWords_length] using this.symm
  -- 6. Pass 2a loop
  have hp2a := p2a_loop_exec isC1 cI2 im1b a7 bPtr (sp + 32#32) (b.take 4) paHi 0#32
    (by lia) (by lia) (by lia) hpcI2' htrI2 hnpI2 hld1b
    h8I2 h12I2 h3I2 h1I2 (by rw [hbLoL]; exact h27I2)
    hbAlign (by lia) (by rw [hbLoL]; exact hbLoRead1b)
    (by lia) (by rw [hbLoL, hsp32Nat]; lia) (by rw [hbLoL]; exact hpaHiRead)
  rcases hr3 : p2Run a7 (b.take 4) paHi 0#32 with ⟨p2Lo, cMid⟩
  rw [hr3] at hp2a
  dsimp only at hp2a
  obtain ⟨tr2a, c2a, hcm2a, hex2a, hpc2a, hnt2a, hnp2a, h8_2a, h12_2a, h1_2a,
    h2_2a, h6_2a, h7_2a, h26_2a, h5_2a⟩ := hp2a
  rw [hbLoL] at h12_2a
  rw [h2I2] at h2_2a
  rw [h6I2] at h6_2a
  rw [h7I2] at h7_2a
  rw [h26I2] at h26_2a
  rw [h5I2] at h5_2a
  -- 7. Pass 2b epilogue + ret
  rcases hbHiEq : b.drop 4 with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;>
    try (simp [hbHiEq] at hbHiL)
  rw [hbHiEq] at hbHiRead1b
  have hp2b := p2b_epilogue_exec isC1 c2a im1b a7 b4 b5 b6 b7 t1 t2 x26 t0 cMid (bPtr + 16#32)
    sp ra hpc2a hnt2a hnp2a hld1b h8_2a h12_2a h2_2a h1_2a h6_2a h7_2a h26_2a h5_2a
    (by lia) (by lia) hbHiRead1b hspAlign hspHi hra_1b hraEven
  rcases hr4 : p2Run a7 [b4, b5, b6, b7] [t1, t2, x26, t0] cMid with ⟨p2Hi, cFin⟩
  rw [hr4] at hp2b
  dsimp only at hp2b
  obtain ⟨tr2b, c2b, hcm2b, hex2b, hpc2b, hnt2b, hnp2b, h1_2b, h2_2b⟩ := hp2b
  -- 8. Chain all 7 segments + apply slave_full_eq
  have hfull := slave_full_eq a3 a4 a5 a6 a7 b hbLen
  dsimp only at hfull
  rw [hr1, hbHiEq] at hfull
  rw [hbHiEq] at hr2
  rw [hr2, hr3, hr4] at hfull
  dsimp only at hfull
  have hrun := ct (ct (ct (ct (ct (ct hblkI0 hex1a) hblkI1) hex1b) hblkI2) hex2a) hex2b
  have hcmAll : commProj ((((((trI0 ++ tr1a) ++ trI1) ++ tr1b) ++ trI2) ++ tr2a) ++ tr2b) =
      (slaveProdWords [a3, a4, a5, a6, a7] b).map (.fifoPush (slaveFid isC1)) := by
    rw [commProj_append, commProj_append, commProj_append, commProj_append,
      commProj_append, commProj_append, hcmI0, hcm1a, hcmI1, hcm1b, hcmI2, hcm2a, hcm2b, ← hfull]
    simp [List.map_append, List.append_assoc]
  exact ⟨_, c2b, im1b, hcmAll, hrun, hpc2b, hnt2b, hnp2b, hld1b, hag01b, h1_2b, h2_2b⟩

/-! ## 2. Public Entry Theorems: `fe_mul_2c_slave` & `fe_mul_2c_nodisp_slave` -/

@[expose] public section

private noncomputable def dispEntryTr (isC1 : Bool)
    (a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : W32) : IoTr :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  [(w32 (b + 0x00), .pure), (w32 (b + 0x02), .pure),
   (w32 (b + 0x04), .fifoPop f a3), (w32 (b + 0x06), .fifoPop f a4),
   (w32 (b + 0x08), .fifoPop f a5), (w32 (b + 0x0a), .fifoPop f a6),
   (w32 (b + 0x0c), .fifoPop f a7), (w32 (b + 0x10), .fifoPop f b0),
   (w32 (b + 0x14), .fifoPop f b1), (w32 (b + 0x18), .fifoPop f b2),
   (w32 (b + 0x1c), .fifoPop f b3), (w32 (b + 0x20), .fifoPop f b4),
   (w32 (b + 0x24), .fifoPop f b5), (w32 (b + 0x28), .fifoPop f b6),
   (w32 (b + 0x2c), .fifoPop f b7), (w32 (b + 0x30), .pure),
   (w32 (b + 0x34), .evSet (slaveAck isC1)), (w32 (b + 0x36), .pure)]

private noncomputable def dispEntryC (isC1 : Bool) (c0 : CSt) (sp a3 a4 a5 a6 : W32) : CSt :=
  stepC (stepPc (stepC (stepPc (stepPc (stepPc (stepPc (stepPc (stepPc (stepPc (stepPc (stepPc
    (stepC (stepC (stepC (stepC (stepPc (stepC c0 .x2 sp 2) 2) .x8 a3 2) .x9 a4 2) .x3 a5 2)
      .x4 a6 2) 4) 4) 4) 4) 4) 4) 4) 4) 4)
    .x13 (if isC1 then 0x80#32 else 0x200#32) 4) 2) .x12 sp 2

private noncomputable def dispEntryIm (im0 : Imem) (sp ra a7 b0 b1 b2 b3 b4 b5 b6 b7 : W32) :
    Imem :=
  ((((((((((im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).writeWord
    ((sp + 48#32).extractLsb' 2 10) a7).writeWord
    ((sp + 0#32).extractLsb' 2 10) b0).writeWord
    ((sp + 4#32).extractLsb' 2 10) b1).writeWord
    ((sp + 8#32).extractLsb' 2 10) b2).writeWord
    ((sp + 12#32).extractLsb' 2 10) b3).writeWord
    ((sp + 16#32).extractLsb' 2 10) b4).writeWord
    ((sp + 20#32).extractLsb' 2 10) b5).writeWord
    ((sp + 24#32).extractLsb' 2 10) b6).writeWord
    ((sp + 28#32).extractLsb' 2 10) b7)

private theorem dispEntry_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 sp0 ra : W32)
    (hpc : c0.pc = w32 (slaveBase isC1))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000) :
    let sp := sp0 - 64#32
    let imD := dispEntryIm im0 sp ra a7 b0 b1 b2 b3 b4 b5 b6 b7
    let cD := dispEntryC isC1 c0 sp a3 a4 a5 a6
    commProj (dispEntryTr isC1 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) =
      [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7].map (.fifoPop (slaveFid isC1)) ++
      [.evSet (slaveAck isC1)] ∧
    CoreIoExec (slaveCid isC1) (dispEntryTr isC1 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = cD ∧ im = imD ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) ∧
    cD.pc = w32 (slaveBase isC1 + 0x38) ∧ cD.trapped = false ∧ cD.pendingWb = none ∧
    MegaImemLoaded (slaveCid isC1) imD ∧
    getSReg cD .x2 = sp ∧ getSReg cD .x8 = a3 ∧ getSReg cD .x9 = a4 ∧
    getSReg cD .x3 = a5 ∧ getSReg cD .x4 = a6 ∧ getSReg cD .x12 = sp := by
  dsimp only
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hstk : ∀ off, off % 4 = 0 → off < 64 →
      isMegaStackWordAddr (slaveCid isC1) (sp + w32 off) := fun off h4 hlt =>
    addr_off_stack (slaveCid isC1) sp off (by lia) (by lia) (by lia) h4
  have hpre : MegaBlockPre (slaveCid isC1) (dispEntryOps isC1) c0 im0
      [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] :=
    pre_addi_val (v := sp) hsp (w32_add_neg64 sp0 (by lia)) <|
    pre_sw (by sreg) (i64w 52 52#32) (hstk 52 (by decide) (by decide)) fun _ =>
    pre_pop <| pre_pop <| pre_pop <| pre_pop <|
    pre_swFifo (by sreg) (i64w 48 48#32) (hstk 48 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 0 0#32) (hstk 0 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 4 4#32) (hstk 4 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 8 8#32) (hstk 8 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 12 12#32) (hstk 12 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 16 16#32) (hstk 16 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 20 20#32) (hstk 20 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 24 24#32) (hstk 24 (by decide) (by decide)) fun _ =>
    pre_swFifo (by sreg) (i64w 28 28#32) (hstk 28 (by decide) (by decide)) fun _ =>
    ⟨trivial, trivial, trivial, trivial⟩
  have hev : evalMegaBlock (dispEntryOps isC1) c0 im0
      [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] =
      (dispEntryC isC1 c0 sp a3 a4 a5 a6, dispEntryIm im0 sp ra a7 b0 b1 b2 b3 b4 b5 b6 b7, [],
       dispEntryTr isC1 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) :=
    evT_addi (v := sp) hsp (w32_add_neg64 sp0 (by lia)) <|
    evT_sw (by sreg) (by sreg) (i64w 52 52#32) <|
    evT_pop <| evT_pop <| evT_pop <| evT_pop <|
    evT_swFifo (by sreg) (i64w 48 48#32) <|
    evT_swFifo (by sreg) (i64w 0 0#32) <|
    evT_swFifo (by sreg) (i64w 4 4#32) <|
    evT_swFifo (by sreg) (i64w 8 8#32) <|
    evT_swFifo (by sreg) (i64w 12 12#32) <|
    evT_swFifo (by sreg) (i64w 16 16#32) <|
    evT_swFifo (by sreg) (i64w 20 20#32) <|
    evT_swFifo (by sreg) (i64w 24 24#32) <|
    evT_swFifo (by sreg) (i64w 28 28#32) <|
    evT_addi (v := if isC1 then 0x80#32 else 0x200#32) (by sreg) (by cases isC1 <;> decide) <|
    evT_evSet (by sreg) (by cases isC1 <;> decide) <|
    evT_add (by sreg) (by sreg) (BitVec.zero_add _) <|
    evT_done
  have hblk := coreIoExec_of_megaBlock (slaveCid isC1) 18 (slaveBase isC1) (dispEntryOps isC1)
    (cert_dispEntry isC1) c0 im0 [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
    hpc hnt hnp hld hpre
  have hpcD : (dispEntryC isC1 c0 sp a3 a4 a5 a6).pc = w32 (slaveBase isC1 + 0x38) := by
    have h := evalMegaBlock_pc (dispEntryOps isC1) c0 im0
      [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
    rw [hev, hpc] at h; exact h.trans (by cases isC1 <;> decide)
  have htrD : (dispEntryC isC1 c0 sp a3 a4 a5 a6).trapped = false := by
    have h := evalMegaBlock_trapped (dispEntryOps isC1) c0 im0
      [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
    rw [hev, hnt] at h
    exact h
  have hnpD : (dispEntryC isC1 c0 sp a3 a4 a5 a6).pendingWb = none := by
    have h := evalMegaBlock_pendingWb (dispEntryOps isC1) c0 im0
      [a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
    rw [hev, hnp] at h
    exact h
  have hldD : MegaImemLoaded (slaveCid isC1)
      (dispEntryIm im0 sp ra a7 b0 b1 b2 b3 b4 b5 b6 b7) := by
    have ws : ∀ im v off, off % 4 = 0 → off < 64 → MegaImemLoaded (slaveCid isC1) im →
        MegaImemLoaded (slaveCid isC1) (im.writeWord ((sp + w32 off).extractLsb' 2 10) v) :=
      fun _ _ off h4 hlt hm => megaImemLoaded_writeWord_stack hm (hstk off h4 hlt)
    exact ws _ _ 28 (by decide) (by decide) <| ws _ _ 24 (by decide) (by decide) <|
      ws _ _ 20 (by decide) (by decide) <| ws _ _ 16 (by decide) (by decide) <|
      ws _ _ 12 (by decide) (by decide) <| ws _ _ 8 (by decide) (by decide) <|
      ws _ _ 4 (by decide) (by decide) <| ws _ _ 0 (by decide) (by decide) <|
      ws _ _ 48 (by decide) (by decide) <| ws _ _ 52 (by decide) (by decide) hld
  rw [hev] at hblk
  refine ⟨by cases isC1 <;> rfl, hblk, hpcD, htrD, hnpD, hldD,
    by dsimp only [dispEntryC]; sreg, by dsimp only [dispEntryC]; sreg,
    by dsimp only [dispEntryC]; sreg, by dsimp only [dispEntryC]; sreg,
    by dsimp only [dispEntryC]; sreg, by dsimp only [dispEntryC]; sreg⟩

theorem fe_mul_2c_slave_x13_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (aHi b : L32) (sp0 ra : W32)
    (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hraEven : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr =
        aHi.map (.fifoPop (slaveFid isC1)) ++
        b.map (.fifoPop (slaveFid isC1)) ++
        [.evSet (slaveAck isC1)] ++
        (slaveProdWords aHi b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  rcases haEq : aHi with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  rcases hbEq : b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [hbEq] at hbLen)
  subst haEq
  subst hbEq
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hspBack : sp + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [w32_add_nat_eq sp 64 (by lia), hspNat]
    lia
  have hsp4 : sp.toNat % 4 = 0 := by lia
  let imD := dispEntryIm im0 sp ra a7 b0 b1 b2 b3 b4 b5 b6 b7
  let cD := dispEntryC isC1 c0 sp a3 a4 a5 a6
  obtain ⟨hcmD, _, hpcD, hntD, hnpD, hldD, hspD, h8D, h9D, h3D, h4D, h12D⟩ :=
    dispEntry_exec isC1 c0 im0 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 sp0 ra
      hpc hnt hnp hld hsp hra hspLo hspAlign hspHi
  have hexD : CoreIoExec (slaveCid isC1)
      (dispEntryTr isC1 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7)
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c = cD ∧ im = imD ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) := by
    have hE := CoreIoExec.exists_elim
      (P := fun (v : W32) c im => c = setSReg c0 .x13 v ∧ im = im0)
      (Q := fun c im => c = cD ∧ im = imD ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded (slaveCid isC1) im) fun v => by
      obtain ⟨_, hexv, _⟩ :=
        dispEntry_exec isC1 (setSReg c0 .x13 v) im0 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 sp0 ra
          (by rw [setSReg_pc, hpc]) (by rw [setSReg_trapped, hnt])
          (by rw [setSReg_pendingWb, hnp]) hld
          (by rw [getSReg_setSReg_ne _ (by decide), hsp])
          (by rw [getSReg_setSReg_ne _ (by decide), hra]) hspLo hspAlign hspHi
      have hcDEqV : dispEntryC isC1 (setSReg c0 .x13 v) sp a3 a4 a5 a6 = cD := by
        dsimp only [cD, dispEntryC]
        repeat first
          | rw [stepPc_x13_comm]
          | rw [stepC_x13_overwrite]
          | rw [stepC_x13_comm _ rfl]
      exact hexv.conseq (fun _ _ h => h) (fun _ _ h => ⟨hcDEqV ▸ h.1, h.2⟩)
    exact hE.conseq (fun _ _ ⟨⟨v, hc⟩, hi⟩ => ⟨v, hc, hi⟩) (fun _ _ h => h)
  let im0' := (im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra).writeWord
    ((sp + 48#32).extractLsb' 2 10) a7
  obtain ⟨hbD, hagB8⟩ := readWords_write8 im0' sp b0 b1 b2 b3 b4 b5 b6 b7 hsp4 (by lia)
  have hag0' : imemAgreeOutside im0 im0' (sp.toNat / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 52 (by lia)]; lia))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia))
  have hagD : imemAgreeOutside im0 imD (sp.toNat / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans hag0' (imemAgreeOutside_mono hagB8 (Nat.le_refl _) (by lia))
  have hraD : imD.readWord ((sp + 52#32).extractLsb' 2 10) = ra := by
    dsimp only [im0'] at hagB8
    dsimp only [imD, dispEntryIm]
    rw [hagB8 _ (Or.inr (by rw [w32_extract_eq_of_add sp 52 (by lia)]; lia))]
    rw [readWord_writeWord_of_ne_addr _ _ _ a7
      (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 48 (by lia), w32_add_nat_eq sp 52 (by lia)]; lia)]
    exact WordMem.readWord_writeWord_same _ _ _
  have ha7D : imD.readWord ((sp + 48#32).extractLsb' 2 10) = a7 := by
    dsimp only [im0'] at hagB8
    dsimp only [imD, dispEntryIm]
    rw [hagB8 _ (Or.inr (by rw [w32_extract_eq_of_add sp 48 (by lia)]; lia))]
    exact WordMem.readWord_writeWord_same _ _ _
  have hjmp := coreIoExec_jal_tgt (slaveCid isC1) (slaveBase isC1 + 0x38) .x0 28 2
    (w32 (slaveBase isC1 + 0x54)) (w32 (slaveBase isC1 + 0x3a)) (cert_dispJump isC1)
    ((fun x : Bool => show w32 (slaveBase x + 0x38) + 2#32 =
      w32 (slaveBase x + 0x3a) by cases x <;> decide) isC1)
    ((fun x : Bool => show w32 (slaveBase x + 0x38) + (28 : Int64).toBitVec.setWidth 32 =
      w32 (slaveBase x + 0x54) by cases x <;> decide) isC1)
    (slave_pc_even isC1 0x54 (by decide) (by decide)) cD imD hpcD hntD hnpD hldD
  let cJ := { setSReg cD .x0 (w32 (slaveBase isC1 + 0x3a)) with pc := w32 (slaveBase isC1 + 0x54) }
  have hgetJ : ∀ r, getSReg cJ r = getSReg cD r := fun r => by simp [cJ, setSReg, getSReg_with_pc]
  obtain ⟨trBody, c1, im1, hcmBody, hexBody, hpc1, hnt1, hnp1, hld1, hagB, h1_1, h2_1⟩ :=
    slave_body_exec isC1 cJ imD a3 a4 a5 a6 a7 [b0, b1, b2, b3, b4, b5, b6, b7] sp sp ra
      rfl rfl hntD hnpD hldD ((hgetJ .x8).trans h8D) ((hgetJ .x9).trans h9D)
      ((hgetJ .x3).trans h3D) ((hgetJ .x4).trans h4D) ((hgetJ .x12).trans h12D)
      ((hgetJ .x2).trans hspD) (by lia) hsp4 (by lia) ha7D hraD hraEven hsp4 (by lia)
      hbD (Or.inl (Nat.le_refl _))
  have hagAll : imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) := by
    rw [← hspNat]
    exact imemAgreeOutside_trans hagD (imemAgreeOutside_mono hagB (by lia) (by lia))
  refine ⟨_, c1, im1,
    by rw [commProj_append, commProj_append, hcmD, hcmBody]
       simp only [commProj, BioIoOp.isComm, Bool.false_eq_true, ↓reduceIte,
         List.map, List.cons_append, List.nil_append],
    ct (ct hexD hjmp) hexBody, hpc1, hnt1, hnp1, hld1, hagAll, h1_1, by rw [h2_1, hspBack]⟩

theorem fe_mul_2c_slave_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (aHi b : L32) (sp0 ra : W32)
    (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hraEven : ra &&& ~~~1#32 = ra) :
    ∃ tr c1 im1,
      commProj tr =
        aHi.map (.fifoPop (slaveFid isC1)) ++
        b.map (.fifoPop (slaveFid isC1)) ++
        [.evSet (slaveAck isC1)] ++
        (slaveProdWords aHi b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  obtain ⟨tr, c1, im1, hcm, hex, hrest⟩ :=
    fe_mul_2c_slave_x13_exec isC1 c0 im0 aHi b sp0 ra haLen hbLen hpc hnt hnp hld hsp hra
      hspLo hspAlign hspHi hraEven
  exact ⟨tr, c1, im1, hcm,
    hex.conseq (fun _ _ ⟨hc, hi⟩ => ⟨⟨getSReg c0 .x13, by rw [setSReg_x13_self]; exact hc⟩, hi⟩)
      (fun _ _ h => h),
    hrest⟩

theorem fe_mul_2c_nodisp_slave_exec (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (aHi b : L32) (aPtr bPtr sp0 ra : W32)
    (haLen : aHi.length = 5) (hbLen : b.length = 8)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x3c))
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded (slaveCid isC1) im0)
    (hsp : getSReg c0 .x2 = sp0) (hra : getSReg c0 .x1 = ra)
    (ha1 : getSReg c0 .x11 = aPtr) (ha2 : getSReg c0 .x12 = bPtr)
    (hspLo : megaImageBytes (slaveCid isC1) + 64 ≤ sp0.toNat)
    (hspAlign : sp0.toNat % 4 = 0) (hspHi : sp0.toNat ≤ 0x1000)
    (hraEven : ra &&& ~~~1#32 = ra)
    (haAlign : aPtr.toNat % 4 = 0) (haHi : aPtr.toNat + 32 ≤ 0x1000)
    (haRead : readWords im0 (aPtr + 12#32) 5 = aHi)
    (haDisj : aPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ aPtr.toNat)
    (hbAlign : bPtr.toNat % 4 = 0) (hbHi : bPtr.toNat + 32 ≤ 0x1000)
    (hbRead : readWords im0 bPtr 8 = b)
    (hbDisj : bPtr.toNat + 32 ≤ sp0.toNat - 64 ∨ sp0.toNat ≤ bPtr.toNat) :
    ∃ tr c1 im1,
      commProj tr = (slaveProdWords aHi b).map (.fifoPush (slaveFid isC1)) ∧
      CoreIoExec (slaveCid isC1) tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded (slaveCid isC1) im) ∧
      c1.pc = ra ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      MegaImemLoaded (slaveCid isC1) im1 ∧
      imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) ∧
      getSReg c1 .x1 = ra ∧ getSReg c1 .x2 = sp0 := by
  rcases haEq : aHi with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp [haEq] at haLen)
  let sp := sp0 - 64#32
  have hspNat : sp.toNat = sp0.toNat - 64 := by
    change (sp0 - 64#32).toNat = sp0.toNat - 64
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; lia)]
    simp [BitVec.toNat_ofNat]
  have hspBack : sp + 64#32 = sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [w32_add_nat_eq sp 64 (by lia), hspNat]
    lia
  have hsp4 : sp.toNat % 4 = 0 := by lia
  have hstk52 : isMegaStackWordAddr (slaveCid isC1) (sp + 52#32) :=
    addr_off_stack (slaveCid isC1) sp 52 (by lia) (by lia) hsp4 (by decide)
  have hstk48 : isMegaStackWordAddr (slaveCid isC1) (sp + 48#32) :=
    addr_off_stack (slaveCid isC1) sp 48 (by lia) (by lia) hsp4 (by decide)
  have ha12Nat : (aPtr + 12#32).toNat = aPtr.toNat + 12 := w32_add_nat_eq aPtr 12 (by lia)
  have haCell : ∀ (k : Nat) (hk : k < 5),
      im0.readWord ((aPtr + w32 (12 + 4 * k)).extractLsb' 2 10) =
        [a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    have hg := readWords_getElem im0 (aPtr + 12#32) 5 k hk (by lia)
    have hadd : aPtr + 12#32 + w32 (4 * k) = aPtr + w32 (12 + 4 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    rw [hadd] at hg
    rw [← hg]
    simp only [haRead, haEq]
  let imN1 := im0.writeWord ((sp + 52#32).extractLsb' 2 10) ra
  let imN := imN1.writeWord ((sp + 48#32).extractLsb' 2 10) a7
  have haReadAfterRa : ∀ (k : Nat) (hk : k < 5),
      imN1.readWord ((aPtr + w32 (12 + 4 * k)).extractLsb' 2 10) =
        [a3, a4, a5, a6, a7][k]'hk := fun k hk => by
    rw [readWord_writeWord_of_ne_addr im0 _ _ ra
      (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
      (by rw [w32_add_nat_eq aPtr (12 + 4 * k) (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 52 (by lia), w32_add_nat_eq aPtr (12 + 4 * k) (by lia)]; lia)]
    exact haCell k hk
  have hpreN : MegaBlockPre (slaveCid isC1) (nodispEntryOps isC1) c0 im0 [] :=
    pre_addi_val (v := sp) hsp (w32_add_neg64 sp0 (by lia)) <|
    pre_sw (by sreg) (i64w 52 52#32) hstk52 fun _ =>
    pre_lw (by sreg) (i64w 12 12#32) (addr_off_local aPtr 12 (by lia) haAlign (by decide)) fun _ =>
    pre_lw (by sreg) (i64w 16 16#32) (addr_off_local aPtr 16 (by lia) haAlign (by decide)) fun _ =>
    pre_lw (by sreg) (i64w 20 20#32) (addr_off_local aPtr 20 (by lia) haAlign (by decide)) fun _ =>
    pre_bin_skip fun _ =>
    pre_lw (by sreg) (i64w 24 24#32) (addr_off_local aPtr 24 (by lia) haAlign (by decide)) fun _ =>
    pre_lw (by sreg) (i64w 28 28#32) (addr_off_local aPtr 28 (by lia) haAlign (by decide)) fun _ =>
    pre_sw (by sreg) (i64w 48 48#32) hstk48 fun _ => trivial
  have hevN : EvBlk (nodispEntryOps isC1) c0 im0 [] imN [] (fun cN =>
      getSReg cN .x2 = sp ∧ getSReg cN .x8 = a3 ∧ getSReg cN .x9 = a4 ∧
      getSReg cN .x3 = a5 ∧ getSReg cN .x4 = a6 ∧ getSReg cN .x12 = bPtr) :=
    ev_addi (v := sp) hsp (w32_add_neg64 sp0 (by lia)) <|
    ev_sw (by sreg) (by sreg) (i64w 52 52#32) <|
    ev_lw (v := a3) (by sreg) (i64w 12 12#32) (haReadAfterRa 0 (by decide)) <|
    ev_lw (v := a4) (by sreg) (i64w 16 16#32) (haReadAfterRa 1 (by decide)) <|
    ev_lw (v := a5) (by sreg) (i64w 20 20#32) (haReadAfterRa 2 (by decide)) <|
    ev_add (by sreg) (by sreg) (BitVec.zero_add _) <|
    ev_lw (v := a6) (by sreg) (i64w 24 24#32) (haReadAfterRa 3 (by decide)) <|
    ev_lw (v := a7) (by sreg) (i64w 28 28#32) (haReadAfterRa 4 (by decide)) <|
    ev_sw (by sreg) (by sreg) (i64w 48 48#32) <|
    ev_done ⟨by sreg, by sreg, by sreg, by sreg, by sreg, by sreg⟩
  obtain ⟨cN, trN, hcmN', hblkN, hpcN, htrN', hnpN', h2N, h8N, h9N, h3N, h4N, h12N⟩ :=
    run_blk (cert_nodispEntry isC1) hpc hnt hnp hld hpreN hevN
  have hpcN' : cN.pc = w32 (slaveBase isC1 + 0x54) := hpcN.trans (by cases isC1 <;> decide)
  have hldN : MegaImemLoaded (slaveCid isC1) imN :=
    megaImemLoaded_writeWord_stack (megaImemLoaded_writeWord_stack hld hstk52) hstk48
  have hagN : imemAgreeOutside im0 imN (sp.toNat / 4) (sp0.toNat / 4) :=
    imemAgreeOutside_trans
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 52 (by lia)]; lia))
      (imemAgreeOutside_writeWord_addr (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
        (by rw [w32_add_nat_eq sp 48 (by lia)]; lia))
  have ha7N : imN.readWord ((sp + 48#32).extractLsb' 2 10) = a7 :=
    WordMem.readWord_writeWord_same _ _ _
  have hraN : imN.readWord ((sp + 52#32).extractLsb' 2 10) = ra := by
    rw [readWord_writeWord_of_ne_addr _ _ _ a7
      (by rw [w32_add_nat_eq sp 48 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 52 (by lia)]; lia)
      (by rw [w32_add_nat_eq sp 48 (by lia), w32_add_nat_eq sp 52 (by lia)]; lia)]
    exact WordMem.readWord_writeWord_same _ _ _
  have hbReadN : readWords imN bPtr 8 = b := by
    rw [← hbRead]
    apply readWords_eq_of_agreeOutside hagN (by lia) hbAlign
    rcases hbDisj with h1 | h2
    · exact Or.inl (by lia)
    · exact Or.inr (by lia)
  obtain ⟨trB, c1, im1, hcmB, hexB, hpc1, hnt1, hnp1, hld1, hagB, h1_1, h2_1⟩ :=
    slave_body_exec isC1 cN imN a3 a4 a5 a6 a7 b bPtr sp ra
      hbLen hpcN' htrN' hnpN' hldN h8N h9N h3N h4N h12N h2N
      (by lia) hsp4 (by lia) ha7N hraN hraEven hbAlign hbHi
      hbReadN (by rcases hbDisj with h1 | h2; exact Or.inl (by lia); exact Or.inr (by lia))
  have hagAll : imemAgreeOutside im0 im1 ((sp0.toNat - 64) / 4) (sp0.toNat / 4) := by
    rw [← hspNat]
    exact imemAgreeOutside_trans hagN (imemAgreeOutside_mono hagB (by lia) (by lia))
  refine ⟨trN ++ trB, c1, im1,
    by rw [commProj_append, hcmN', hcmB, List.nil_append],
    ct hblkN hexB, hpc1, hnt1, hnp1, hld1, hagAll, h1_1, by rw [h2_1, hspBack]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
